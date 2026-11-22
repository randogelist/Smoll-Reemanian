#!/usr/bin/env python3
"""Archive ONLY exact-sha pinned, already-merged Smoll-Reemanian branch tips.

Run exclusively via explicit maintenance-branch GitHub Actions.
No Lean/Lake execution. This performs GitHub ref changes, not proof changes.

Safety: source SHA pin, ancestor-of-main, no open PR, no active workflow,
not protected, all archival tags written+verified before any branch deletion,
and atomic git push --force-with-lease for each retired branch reference.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

OWNER_REPO = "randogelist/Smoll-Reemanian"
MAINT_BRANCH = "maintenance/archive-merged-20261122"
CANDIDATES_FILE = Path("maintenance/archive-2026-11-22/candidates.json")
OUTPUT_DIR = Path("maintenance-results")
API_BASE = "https://api.github.com/repos/" + OWNER_REPO


def reject(message: str) -> None:
    raise SystemExit("ARCHIVE_PREFLIGHT_REJECTED: " + message)


def api(method: str, path: str, payload: object | None = None,
        optional: bool = False):
    token = os.environ.get("GITHUB_TOKEN")
    if not token:
        reject("GITHUB_TOKEN is absent")
    data = json.dumps(payload).encode() if payload is not None else None
    req = urllib.request.Request(
        API_BASE + path, data=data, method=method,
        headers={
            "Accept": "application/vnd.github+json",
            "Authorization": "Bearer " + token,
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "smoll-merged-branch-archiver"
        })
    try:
        with urllib.request.urlopen(req, timeout=60) as response:
            raw = response.read()
            return json.loads(raw) if raw else None
    except urllib.error.HTTPError as exc:
        if optional and exc.code == 404:
            return None
        body = exc.read().decode(errors="replace")[:900]
        reject("GitHub API " + method + " " + path + " returned " +
               str(exc.code) + ": " + body)


def ref_path(category: str, name: str) -> str:
    return "/git/ref/" + category + "/" + urllib.parse.quote(name, safe="/")


def remote_ref(category: str, name: str):
    return api("GET", ref_path(category, name), optional=True)


def snapshot(manifest: dict) -> tuple[str, list[dict]]:
    if (os.environ.get("GITHUB_ACTIONS") != "true"
            or os.environ.get("GITHUB_REPOSITORY") != OWNER_REPO
            or os.environ.get("GITHUB_REF_NAME") != MAINT_BRANCH):
        reject("expected the authorized maintenance-branch GitHub Action")
    if manifest.get("schema") != "SMOLL_ARCHIVAL_CANDIDATES_V1":
        reject("unrecognized candidates manifest schema")
    if manifest.get("repo") != OWNER_REPO:
        reject("repository mismatch")
    if manifest.get("archive_tag_prefix") != "archive/2026-11-22/heads":
        reject("unexpected archive tag namespace")
    entries = manifest.get("candidates")
    if not isinstance(entries, list) or len(entries) != 14:
        reject("expected exactly 14 reviewed candidates")

    current_main = remote_ref("heads", "main")
    if not current_main or current_main["object"]["type"] != "commit":
        reject("unable to verify main")
    main_sha = current_main["object"]["sha"]

    repository = api("GET", "")
    if repository.get("default_branch") != "main" or repository.get("archived"):
        reject("default branch changed or repository is archived")

    open_prs = api("GET", "/pulls?state=open&per_page=100")
    active_branches = set()
    for status in ("in_progress", "queued", "waiting", "requested", "pending"):
        runs = api("GET", "/actions/runs?status=" + status + "&per_page=100")
        for run in runs.get("workflow_runs", []):
            active_branches.add(run.get("head_branch"))

    reviewed = []
    used = set()
    for candidate in entries:
        name = candidate["name"]
        expected = candidate["sha"]
        if (not re.fullmatch(r"codex/[a-z0-9][a-z0-9-]+", name)
                or not re.fullmatch(r"[a-f0-9]{40}", expected)
                or name in used):
            reject("unsafe or duplicate branch specification")
        used.add(name)
        if name in active_branches:
            reject("candidate branch has queued/running CI: " + name)
        if any(
            (pr["head"]["ref"] == name and
             pr["head"]["repo"] and pr["head"]["repo"]["full_name"] == OWNER_REPO)
            or (pr["base"]["ref"] == name)
            for pr in open_prs
        ):
            reject("candidate has an open PR: " + name)
        tag = manifest["archive_tag_prefix"] + "/" + name
        branch_ref = remote_ref("heads", name)
        archive_ref = remote_ref("tags", tag)
        if branch_ref is None:
            if archive_ref is None or archive_ref["object"]["sha"] != expected:
                reject("branch missing without matching existing archive tag: " + name)
            reviewed.append({"name": name, "sha": expected, "tag": tag,
                             "status": "already_archived"})
            continue
        if branch_ref["object"]["sha"] != expected:
            reject("candidate SHA changed since audited snapshot: " + name)
        branch_detail = api(
            "GET", "/branches/" + urllib.parse.quote(name, safe="/"))
        if branch_detail.get("protected"):
            reject("candidate is protected: " + name)
        comp = api("GET", "/compare/main..." + expected)
        if (comp.get("ahead_by") != 0
                or comp.get("status") not in ("behind", "identical")):
            reject("branch no longer wholly contained in main: " + name)
        if archive_ref is not None and archive_ref["object"]["sha"] != expected:
            reject("archive tag already exists for different commit: " + name)
        reviewed.append({"name": name, "sha": expected, "tag": tag,
                         "status": "eligible", "compare": comp["status"]})
    return main_sha, reviewed


def write_json(name: str, data: object) -> None:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUTPUT_DIR / name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def wait_for_deleted_ref(name: str, attempts: int = 20,
                         delay_seconds: float = 1.0) -> bool:
    """Allow GitHub's ref read path to converge after a successful git delete."""
    for attempt in range(attempts):
        if remote_ref("heads", name) is None:
            if attempt:
                print("REF_DELETE_CONFIRMED_AFTER_RETRIES=%s|%s" %
                      (name, attempt), flush=True)
            return True
        if attempt + 1 < attempts:
            time.sleep(delay_seconds)
    return False


def archive(reviewed: list[dict]) -> dict:
    eligible = [x for x in reviewed if x["status"] == "eligible"]
    result = {"created_tags": [], "deleted_branches": [],
              "already_archived": [x["name"] for x in reviewed
                                   if x["status"] == "already_archived"]}

    # FIRST create all exact-SHA archival refs, before deleting even one branch.
    for entry in eligible:
        tag_ref = remote_ref("tags", entry["tag"])
        if tag_ref is None:
            api("POST", "/git/refs", {
                "ref": "refs/tags/" + entry["tag"], "sha": entry["sha"]
            })
        match = remote_ref("tags", entry["tag"])
        if match is None or match["object"]["sha"] != entry["sha"]:
            reject("archival tag did not resolve to exact tip: " + entry["name"])
        result["created_tags"].append(entry["tag"])
    write_json("tag-receipts.json", result)

    # Exactly one branch at a time, protected by Git's remote SHA lease.
    for entry in eligible:
        live_ref = remote_ref("heads", entry["name"])
        if live_ref is None or live_ref["object"]["sha"] != entry["sha"]:
            reject("branch moved while tags were being created: " + entry["name"])
        args = [
            "git", "push",
            "--force-with-lease=refs/heads/" + entry["name"] + ":" + entry["sha"],
            "origin", ":refs/heads/" + entry["name"]
        ]
        proc = subprocess.run(args, capture_output=True, text=True)
        if proc.returncode != 0:
            write_json("archive-partial.json", result)
            reject("lease-protected deletion failed for " + entry["name"] +
                   ":\n" + proc.stderr[-1000:])
        if not wait_for_deleted_ref(entry["name"]):
            reject("deleted branch still resolves after bounded polling: " +
                   entry["name"])
        result["deleted_branches"].append(entry["name"])
        write_json("archive-partial.json", result)
        print("ARCHIVED_WITH_TAG=" + entry["name"] + "|" + entry["sha"],
              flush=True)
    return result


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ("preflight", "archive"):
        reject("usage: archive_merged_branches.py preflight|archive")
    manifest = json.loads(CANDIDATES_FILE.read_text())
    main_sha, entries = snapshot(manifest)
    receipt = {
        "main_sha": main_sha,
        "manifest_sha_audit": manifest.get("expected_main_at_audit"),
        "all_verified": True,
        "reviewed": entries
    }
    write_json("preflight.json", receipt)
    print("SMOLL_ARCHIVE_PREFLIGHT=PASS|ELIGIBLE=%s|ALREADY_ARCHIVED=%s" %
          (sum(x["status"] == "eligible" for x in entries),
           sum(x["status"] == "already_archived" for x in entries)),
          flush=True)
    if sys.argv[1] == "archive":
        result = archive(entries)
        write_json("archive-results.json", result)
        if len(result["deleted_branches"]) + len(result["already_archived"]) != 14:
            reject("unexpected final archived branch count")
        print("SMOLL_ARCHIVE_REFS=PASS|RETIRED=%s|PREVIOUSLY_RETIRED=%s" %
              (len(result["deleted_branches"]), len(result["already_archived"])),
              flush=True)


if __name__ == "__main__":
    main()
