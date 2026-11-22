#!/usr/bin/env python3
"""Retire exact-SHA ancestor branches only if retained successors still exist.

Run only on the authorized external GitHub Actions maintenance branch.
Never delete divergent tips without preserving exact SHA archival refs first.
The original module provides tag creation and Git force-with-lease deletion.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys

import archive_merged_branches as common

CANDIDATES_FILE = Path("maintenance/archive-2026-11-22/superseded_candidates.json")
common.OUTPUT_DIR = Path("maintenance-results/superseded")


def checked_candidates() -> list[dict]:
    if (os.environ.get("GITHUB_ACTIONS") != "true" or
            os.environ.get("GITHUB_REPOSITORY") != common.OWNER_REPO or
            os.environ.get("GITHUB_REF_NAME") != common.MAINT_BRANCH):
        common.reject("not in authorized maintenance-branch GitHub Action")

    spec = json.loads(CANDIDATES_FILE.read_text())
    if (spec.get("schema") != "SMOLL_SUPERSEDED_BRANCHES_V1" or
            spec.get("repo") != common.OWNER_REPO or
            spec.get("archive_tag_prefix") != "archive/2026-11-22/heads"):
        common.reject("unexpected branch archive manifest")
    entries = spec.get("candidates")
    if not isinstance(entries, list) or len(entries) != 3:
        common.reject("expected exactly three already-reviewed ancestors")

    repo = common.api("GET", "")
    if repo.get("default_branch") != "main":
        common.reject("default branch changed")
    prs = common.api("GET", "/pulls?state=open&per_page=100")
    active = set()
    for status in ("in_progress", "queued", "waiting", "requested", "pending"):
        runs = common.api("GET", "/actions/runs?status=" + status + "&per_page=100")
        active.update(x.get("head_branch") for x in runs.get("workflow_runs", []))

    seen = set()
    results = []
    for item in entries:
        old, sha = item["name"], item["sha"]
        successor, new_sha = item["retained_successor"], item["successor_sha"]
        if any(not re.fullmatch(r"codex/[a-z0-9][a-z0-9-]+", v)
               for v in (old, successor)):
            common.reject("disallowed branch name")
        if (old == successor or old in seen or
                not all(re.fullmatch(r"[0-9a-f]{40}", v) for v in (sha, new_sha))):
            common.reject("invalid or duplicate branch/SHA")
        seen.add(old)
        if old in active:
            common.reject("old branch has active CI: " + old)
        if any(
            ((pr["head"]["ref"] == old) and pr["head"].get("repo") and
             pr["head"]["repo"]["full_name"] == common.OWNER_REPO)
            or pr["base"]["ref"] == old
            for pr in prs
        ):
            common.reject("old branch has open PR: " + old)

        live_successor = common.remote_ref("heads", successor)
        if (not live_successor or
                live_successor["object"]["sha"] != new_sha):
            common.reject("retained successor missing or changed: " + successor)

        live_old = common.remote_ref("heads", old)
        tag = spec["archive_tag_prefix"] + "/" + old
        archived = common.remote_ref("tags", tag)
        if archived and archived["object"]["sha"] != sha:
            common.reject("archive tag SHA conflict: " + tag)

        if live_old is None:
            if archived is None or archived["object"]["sha"] != sha:
                common.reject("old branch missing without exact archive: " + old)
            status = "already_archived"
        else:
            if live_old["object"]["sha"] != sha:
                common.reject("old source branch changed: " + old)
            branch_info = common.api("GET", "/branches/" + old)
            if branch_info.get("protected"):
                common.reject("old branch now protected: " + old)
            # HEAD must contain the *exact* ancestor commit, not merely
            # similar working-tree contents or a cherry-picked replacement.
            compare = common.api("GET", "/compare/" + sha + "..." + new_sha)
            if (compare.get("behind_by") != 0 or
                    compare.get("status") not in ("ahead", "identical")):
                common.reject("older tip is no longer in successor ancestry: " + old)
            status = "eligible"

        results.append({
            "name": old, "sha": sha, "tag": tag,
            "retained_successor": successor, "successor_sha": new_sha,
            "status": status
        })
    return results


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("preflight", "archive"):
        common.reject("usage: archive_superseded_branches.py preflight|archive")

    entries = checked_candidates()
    common.write_json("superseded-preflight.json", {"reviewed": entries})
    count = sum(x["status"] == "eligible" for x in entries)
    print("SMOLL_SUPERSEDED_PREFLIGHT=PASS|ELIGIBLE=" + str(count),
          flush=True)

    if sys.argv[1] == "archive":
        result = common.archive(entries)
        common.write_json("superseded-results.json", result)
        if len(result["deleted_branches"]) + len(result["already_archived"]) != 3:
            common.reject("incomplete second-phase archival")
        print("SMOLL_SUPERSEDED_ARCHIVE=PASS|RETIRED=%d|PREVIOUSLY_RETIRED=%d" %
              (len(result["deleted_branches"]),
               len(result["already_archived"])), flush=True)


if __name__ == "__main__":
    main()
