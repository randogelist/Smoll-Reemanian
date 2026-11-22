#!/usr/bin/env python3
"""Archive live codex branches whose complete branch delta is already on main.

This runs only on the authorized external maintenance workflow.  It performs no
Lean/Lake execution.  A non-ancestor branch is eligible only when every final
tree entry changed since its merge base is byte- and mode-identical on main.
All exact tips are tagged before any force-with-lease branch deletion.
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.parse

import archive_merged_branches as common

OUTPUT_DIR = Path("maintenance-results/content-subsumed")
TAG_PREFIX = "archive/2026-11-22/heads"
common.OUTPUT_DIR = OUTPUT_DIR


def run_git(*args: str, check: bool = True, binary: bool = False):
    proc = subprocess.run(
        ["git", *args], capture_output=True, text=not binary
    )
    if check and proc.returncode != 0:
        stderr = proc.stderr.decode(errors="replace") if binary else proc.stderr
        common.reject("git %s failed: %s" % (" ".join(args), stderr[-1200:]))
    return proc


def require_context() -> None:
    if (os.environ.get("GITHUB_ACTIONS") != "true" or
            os.environ.get("GITHUB_REPOSITORY") != common.OWNER_REPO or
            os.environ.get("GITHUB_REF_NAME") != common.MAINT_BRANCH):
        common.reject("not in authorized maintenance-branch GitHub Action")
    repository = common.api("GET", "")
    if repository.get("default_branch") != "main" or repository.get("archived"):
        common.reject("default branch changed or repository is archived")


def live_codex_refs() -> list[dict]:
    refs = common.api("GET", "/git/matching-refs/heads/codex/")
    if not isinstance(refs, list):
        common.reject("unexpected codex ref response")
    result = []
    seen = set()
    for item in refs:
        prefix = "refs/heads/"
        ref = item.get("ref", "")
        name = ref[len(prefix):] if ref.startswith(prefix) else ""
        obj = item.get("object") or {}
        sha = obj.get("sha", "")
        if (not re.fullmatch(r"codex/[a-z0-9][a-z0-9-]+", name) or
                not re.fullmatch(r"[0-9a-f]{40}", sha) or
                obj.get("type") != "commit" or name in seen):
            common.reject("unsafe, duplicate, or noncommit codex ref")
        seen.add(name)
        result.append({"name": name, "sha": sha})
    return sorted(result, key=lambda item: item["name"])


def open_pr_branches() -> set[str]:
    active = set()
    for pr in common.api("GET", "/pulls?state=open&per_page=100"):
        head = pr.get("head") or {}
        base = pr.get("base") or {}
        head_repo = head.get("repo") or {}
        if head_repo.get("full_name") == common.OWNER_REPO:
            active.add(head.get("ref"))
        active.add(base.get("ref"))
    return {name for name in active if isinstance(name, str)}


def workflow_branches() -> set[str]:
    active = set()
    for status in ("in_progress", "queued", "waiting", "requested", "pending"):
        runs = common.api("GET", "/actions/runs?status=" + status + "&per_page=100")
        for run in runs.get("workflow_runs", []):
            name = run.get("head_branch")
            if isinstance(name, str):
                active.add(name)
    return active


def fetch_branch_trees() -> None:
    run_git(
        "fetch", "--prune", "--no-tags", "origin",
        "+refs/heads/main:refs/remotes/origin/main",
        "+refs/heads/codex/*:refs/remotes/origin/codex/*"
    )


def tree_entry(revision: str, path: str) -> bytes | None:
    proc = run_git("ls-tree", "-z", revision, "--", path, binary=True)
    if not proc.stdout:
        return None
    records = [record for record in proc.stdout.split(b"\0") if record]
    if len(records) != 1 or b"\t" not in records[0]:
        common.reject("ambiguous tree entry for " + path)
    return records[0].split(b"\t", 1)[0]


def changed_paths(base: str, branch: str) -> list[str]:
    proc = run_git(
        "diff", "--name-only", "-z", "--no-renames", base + ".." + branch,
        binary=True
    )
    raw = [part for part in proc.stdout.split(b"\0") if part]
    try:
        return [part.decode("utf-8") for part in raw]
    except UnicodeDecodeError:
        common.reject("non-UTF-8 repository path encountered")
    raise AssertionError("unreachable")


def content_subsumed(branch_revision: str, main_revision: str) -> tuple[bool, str, list[str]]:
    ancestor = run_git(
        "merge-base", "--is-ancestor", branch_revision, main_revision,
        check=False
    )
    if ancestor.returncode == 0:
        return True, "ancestor_of_main", []
    if ancestor.returncode not in (0, 1):
        common.reject("unable to test main ancestry")

    base_proc = run_git("merge-base", branch_revision, main_revision, check=False)
    if base_proc.returncode != 0 or not base_proc.stdout.strip():
        return False, "no_merge_base", []
    base = base_proc.stdout.strip()
    paths = changed_paths(base, branch_revision)
    mismatches = []
    for path in paths:
        if tree_entry(branch_revision, path) != tree_entry(main_revision, path):
            mismatches.append(path)
    return not mismatches, "exact_delta_on_main", mismatches[:20]


def review() -> tuple[str, list[dict], list[dict]]:
    require_context()
    refs = live_codex_refs()
    open_branches = open_pr_branches()
    active_branches = workflow_branches()
    main_ref = common.remote_ref("heads", "main")
    if not main_ref or main_ref["object"].get("type") != "commit":
        common.reject("unable to resolve main")
    main_sha = main_ref["object"]["sha"]

    fetch_branch_trees()
    local_main = run_git("rev-parse", "--verify", "refs/remotes/origin/main").stdout.strip()
    if local_main != main_sha:
        common.reject("fetched main differs from live main")

    eligible = []
    skipped = []
    for item in refs:
        name, expected = item["name"], item["sha"]
        if name in open_branches:
            skipped.append({**item, "reason": "open_pr"})
            continue
        if name in active_branches:
            skipped.append({**item, "reason": "active_ci"})
            continue
        detail = common.api(
            "GET", "/branches/" + urllib.parse.quote(name, safe="/"))
        if detail.get("protected"):
            skipped.append({**item, "reason": "protected"})
            continue
        revision = "refs/remotes/origin/" + name
        local_sha = run_git("rev-parse", "--verify", revision).stdout.strip()
        if local_sha != expected:
            common.reject("fetched branch differs from live ref: " + name)
        ok, reason, mismatches = content_subsumed(
            revision, "refs/remotes/origin/main")
        if not ok:
            skipped.append({**item, "reason": reason,
                            "mismatched_paths": mismatches})
            continue
        tag = TAG_PREFIX + "/" + name
        archived = common.remote_ref("tags", tag)
        if archived is not None and archived["object"]["sha"] != expected:
            common.reject("archive tag SHA conflict: " + tag)
        eligible.append({"name": name, "sha": expected, "tag": tag,
                         "status": "eligible", "basis": reason})
    return main_sha, eligible, skipped


def archive_with_ref_visibility_retry(eligible: list[dict]) -> dict:
    try:
        return common.archive(eligible)
    except SystemExit as exc:
        if "deleted branch still resolves:" not in str(exc):
            raise
        # Git's authenticated delete can complete before the REST ref endpoint
        # reflects the 404. Reconcile exact tags and live refs after propagation.
        time.sleep(5)
        reconciled = []
        for entry in eligible:
            tag_ref = common.remote_ref("tags", entry["tag"])
            if tag_ref is None or tag_ref["object"]["sha"] != entry["sha"]:
                common.reject("missing exact archive after deletion retry: " + entry["name"])
            live_ref = common.remote_ref("heads", entry["name"])
            if live_ref is None:
                reconciled.append({**entry, "status": "already_archived"})
            elif live_ref["object"]["sha"] == entry["sha"]:
                reconciled.append({**entry, "status": "eligible"})
            else:
                common.reject("branch moved during deletion retry: " + entry["name"])
        return common.archive(reconciled)


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("preflight", "archive"):
        common.reject("usage: archive_content_subsumed_branches.py preflight|archive")
    main_sha, eligible, skipped = review()
    common.write_json("content-subsumed-preflight.json", {
        "main_sha": main_sha,
        "eligible": eligible,
        "skipped": skipped,
    })
    print("SMOLL_CONTENT_SWEEP_PREFLIGHT=PASS|ELIGIBLE=%d|SKIPPED=%d" %
          (len(eligible), len(skipped)), flush=True)
    if sys.argv[1] == "archive":
        result = archive_with_ref_visibility_retry(eligible)
        common.write_json("content-subsumed-results.json", result)
        completed = (len(result["deleted_branches"]) +
                     len(result["already_archived"]))
        if completed != len(eligible):
            common.reject("incomplete content-subsumed branch retirement")
        print("SMOLL_CONTENT_SWEEP_ARCHIVE=PASS|RETIRED=%d|RECONCILED=%d" %
              (len(result["deleted_branches"]),
               len(result["already_archived"])), flush=True)


if __name__ == "__main__":
    main()
