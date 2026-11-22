#!/usr/bin/env python3
"""Archive codex branch tips wholly retained by live successor branches.

A candidate may be retired only when its exact commit is either duplicated by
another retained live branch or is a strict ancestor of a retained maximal
live branch. Open-PR, active-CI, and protected branches are never candidates.
Every retired exact tip is tagged before force-with-lease deletion.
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

OUTPUT_DIR = Path("maintenance-results/successor-subsumed")
TAG_PREFIX = "archive/2026-11-22/heads"
common.OUTPUT_DIR = OUTPUT_DIR


def run_git(*args: str, check: bool = True):
    proc = subprocess.run(["git", *args], capture_output=True, text=True)
    if check and proc.returncode != 0:
        common.reject("git %s failed: %s" %
                      (" ".join(args), proc.stderr[-1200:]))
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
    result = set()
    for pr in common.api("GET", "/pulls?state=open&per_page=100"):
        head = pr.get("head") or {}
        base = pr.get("base") or {}
        head_repo = head.get("repo") or {}
        if head_repo.get("full_name") == common.OWNER_REPO:
            result.add(head.get("ref"))
        result.add(base.get("ref"))
    return {name for name in result if isinstance(name, str)}


def workflow_branches() -> set[str]:
    result = set()
    for status in ("in_progress", "queued", "waiting", "requested", "pending"):
        runs = common.api("GET", "/actions/runs?status=" + status + "&per_page=100")
        for run in runs.get("workflow_runs", []):
            name = run.get("head_branch")
            if isinstance(name, str):
                result.add(name)
    return result


def fetch_codex_refs() -> None:
    run_git("fetch", "--prune", "--no-tags", "origin",
            "+refs/heads/codex/*:refs/remotes/origin/codex/*")


def is_ancestor(old_sha: str, new_sha: str) -> bool:
    proc = run_git("merge-base", "--is-ancestor", old_sha, new_sha,
                   check=False)
    if proc.returncode not in (0, 1):
        common.reject("unable to compare branch ancestry")
    return proc.returncode == 0


def commit_distance(old_sha: str, new_sha: str) -> int:
    proc = run_git("rev-list", "--count", old_sha + ".." + new_sha)
    try:
        return int(proc.stdout.strip())
    except ValueError:
        common.reject("invalid rev-list distance")
    raise AssertionError("unreachable")


def review() -> tuple[list[dict], list[dict], list[dict]]:
    require_context()
    refs = live_codex_refs()
    open_branches = open_pr_branches()
    active_branches = workflow_branches()
    fetch_codex_refs()

    protected = set()
    for item in refs:
        detail = common.api(
            "GET", "/branches/" + urllib.parse.quote(item["name"], safe="/"))
        if detail.get("protected"):
            protected.add(item["name"])
        local_sha = run_git(
            "rev-parse", "--verify", "refs/remotes/origin/" + item["name"]
        ).stdout.strip()
        if local_sha != item["sha"]:
            common.reject("fetched branch differs from live ref: " + item["name"])

    by_sha: dict[str, list[str]] = {}
    for item in refs:
        by_sha.setdefault(item["sha"], []).append(item["name"])

    def keep_priority(name: str) -> tuple[int, int, int, int, str]:
        return (
            0 if name in open_branches else 1,
            0 if name in active_branches else 1,
            0 if name in protected else 1,
            0 if name.startswith("codex/main-") else 1,
            name,
        )

    canonical = {
        sha: min(names, key=keep_priority) for sha, names in by_sha.items()
    }
    unique_shas = sorted(by_sha)
    maximal = set()
    for sha in unique_shas:
        if not any(other != sha and is_ancestor(sha, other)
                   for other in unique_shas):
            maximal.add(sha)

    eligible = []
    skipped = []
    retained = []
    for item in refs:
        name, sha = item["name"], item["sha"]
        protected_reason = (
            "open_pr" if name in open_branches else
            "active_ci" if name in active_branches else
            "protected" if name in protected else None
        )
        if protected_reason:
            retained.append({**item, "reason": protected_reason})
            continue

        successor = None
        basis = None
        if name != canonical[sha]:
            successor = canonical[sha]
            basis = "duplicate_tip"
        elif sha not in maximal:
            descendants = [
                max_sha for max_sha in maximal if is_ancestor(sha, max_sha)
            ]
            if not descendants:
                common.reject("nonmaximal tip lacks retained maximal descendant")
            descendants.sort(
                key=lambda max_sha: (-commit_distance(sha, max_sha),
                                     canonical[max_sha])
            )
            successor = canonical[descendants[0]]
            basis = "strict_ancestor_of_retained_tip"

        if successor is None:
            skipped.append({**item, "reason": "maximal_live_tip"})
            continue
        successor_ref = next(
            (entry for entry in refs if entry["name"] == successor), None
        )
        if successor_ref is None:
            common.reject("selected successor is not live: " + successor)
        tag = TAG_PREFIX + "/" + name
        archived = common.remote_ref("tags", tag)
        if archived is not None and archived["object"]["sha"] != sha:
            common.reject("archive tag SHA conflict: " + tag)
        eligible.append({
            "name": name,
            "sha": sha,
            "tag": tag,
            "status": "eligible",
            "basis": basis,
            "retained_successor": successor,
            "successor_sha": successor_ref["sha"],
        })
    return eligible, retained, skipped


def review_with_ref_race_retry() -> tuple[list[dict], list[dict], list[dict]]:
    """Retry only when a branch moved between the REST snapshot and git fetch.

    A moving branch is never retired from stale evidence.  Re-running the full
    review obtains a fresh open-PR/active-CI snapshot and recomputes all
    ancestry before any archive mutation is attempted.
    """
    last_error: SystemExit | None = None
    for attempt in range(4):
        try:
            return review()
        except SystemExit as exc:
            if "fetched branch differs from live ref:" not in str(exc):
                raise
            last_error = exc
            if attempt < 3:
                time.sleep(3)
    assert last_error is not None
    raise last_error


def archive_with_ref_visibility_retry(eligible: list[dict]) -> dict:
    try:
        return common.archive(eligible)
    except SystemExit as exc:
        if "deleted branch still resolves:" not in str(exc):
            raise
        time.sleep(5)
        reconciled = []
        for entry in eligible:
            tag_ref = common.remote_ref("tags", entry["tag"])
            if tag_ref is None or tag_ref["object"]["sha"] != entry["sha"]:
                common.reject("missing exact archive after deletion retry: " +
                              entry["name"])
            live_ref = common.remote_ref("heads", entry["name"])
            if live_ref is None:
                reconciled.append({**entry, "status": "already_archived"})
            elif live_ref["object"]["sha"] == entry["sha"]:
                reconciled.append({**entry, "status": "eligible"})
            else:
                common.reject("branch moved during deletion retry: " +
                              entry["name"])
        return common.archive(reconciled)


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("preflight", "archive"):
        common.reject("usage: archive_successor_subsumed_branches.py preflight|archive")
    eligible, retained, skipped = review_with_ref_race_retry()
    common.write_json("successor-subsumed-preflight.json", {
        "eligible": eligible,
        "retained_by_policy": retained,
        "maximal_unsubsumed": skipped,
    })
    print("SMOLL_SUCCESSOR_SWEEP_PREFLIGHT=PASS|ELIGIBLE=%d|RETAINED=%d|MAXIMAL=%d" %
          (len(eligible), len(retained), len(skipped)), flush=True)
    if sys.argv[1] == "archive":
        result = archive_with_ref_visibility_retry(eligible)
        common.write_json("successor-subsumed-results.json", result)
        completed = (len(result["deleted_branches"]) +
                     len(result["already_archived"]))
        if completed != len(eligible):
            common.reject("incomplete successor-subsumed branch retirement")
        print("SMOLL_SUCCESSOR_SWEEP_ARCHIVE=PASS|RETIRED=%d|RECONCILED=%d" %
              (len(result["deleted_branches"]),
               len(result["already_archived"])), flush=True)


if __name__ == "__main__":
    main()
