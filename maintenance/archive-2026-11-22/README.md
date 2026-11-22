# Smoll-Reemanian merged-branch archival — 2026-11-22

Authorized scoped cleanup. Only branches fully contained in `main` were
selected after reviewing exact commit reachability, open PR heads and active
runner jobs. This is not an assertion that divergent mathematical experiments
are obsolete. Their independent work is deliberately preserved.

## Procedure

- `candidates.json`: SHA-pinned list of the 14 merged branch tips.
- `archive_merged_branches.py preflight`: rejects changed source SHAs,
  branch protection, new open PRs, queued/in-progress CI, main ancestry
  changes, conflicting archive tags and repository identity changes.
- `archive_merged_branches.py archive`: writes and verifies all tags
  `refs/tags/archive/2026-11-22/heads/<old-branch>` before deleting any
  branch. Each deletion uses `git push --force-with-lease` with the old exact
  SHA, so concurrent changes block retirement rather than being discarded.
- Evidence: GitHub Actions retains SHA receipts and branch-retirement status.

The original commit ancestry stays preserved by `main` as well as by the
archival tags. The tags are references, not an independent cold-storage copy.

Cleanup runs only in GitHub Actions on the maintenance branch. There is
**no local Lean or Lake execution**, no theorem/proof modification, and no
change to the project goal or `main`.

## Exclusions

The open PR heads `codex/ci-audit-exact-markers` (#4) and
`codex/lead-bernstein-energy-window` (#2) are excluded.
All divergent research branches and currently running experiment branches
are excluded, even when their work resembles an integrated or later branch.

## Recover

A retained commit may be re-exposed as a branch with:

```bash
git fetch origin refs/tags/archive/2026-11-22/heads/codex/OLD
git push origin FETCH_HEAD:refs/heads/codex/OLD
```

This recipe is documentation only; it is not executed by CI.
