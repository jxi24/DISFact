# Several sessions at once: who works on what

Project lead, 2026-12-27: sessions must see each other's work before they start their own.
**The live state is on GitHub, not in this file** (it needs no merge and is visible from every machine and account).
This file holds only the rules.

## Before you start a task
1. Run `scripts/lead/claims.sh`. It prints the claimed issues with their claim, the open PRs, recently pushed branches
   without a PR, files changed by more than one open PR, and the next free blocker number.
2. The task has no issue: open one first (`gh issue create`). Work without an issue or an open PR is invisible to the others.
3. The task is claimed: do not start it. Take another one, or ask the project lead.
4. Claim it: `scripts/lead/claims.sh claim <issue> "<branch>; <part>; <main files>; blockers B<n>–B<m>"`.
   This sets the label `in-progress` and writes a comment starting with `Claim:`. Then run the script again: if two
   claims for the same part crossed, the earlier comment wins.

Claim only work that starts now. If an issue has several parts (e.g. #266 a–g), name the parts; the others stay free.

## While you work
- Push the branch within the first hour, also unfinished; open a draft PR at the first green build.
- Scope or files change: write a new claim comment.
- **Blocker numbers:** reserve them in the claim. The next free number must count open branches, not only `main`
  (B130 was given twice); the script does that.
- **Files that many tasks touch:** `Renorm/Hypotheses.lean`, `Regions/Hypotheses.lean`, `Graphs/GraphExpr.lean`, `Regions/Approximator.lean`,
  `Assembly/Factorize.lean`. Name them in the claim; only one open branch at a time changes such a file. Put new lemmas in new files.
- `PROGRESS.md` and `DISFact/*/INDEX.md` are generated: on a conflict, regenerate them, never merge by hand.
- ICER runs one of our jobs at a time for all sessions together. Build single modules while iterating.
- Another session's branch, worktree, agents and ICER jobs are not yours: do not push to, delete or stop them.

## When you stop
- The PR closes the issue when it merges (`Closes #n`), or, for a part, comment what is done and what is left.
- You stop without finishing: `scripts/lead/claims.sh release <issue> "<state, branch, how to resume>"`.
- A claim without a push or comment for 48 hours is stale. Ask the project lead before you take it over.

## Merging
- Only on the project lead's word, by the session that received it. Announce a merge that changes a definition or a
  hypothesis as a comment on the claimed issues it affects: their branches must merge `main` and rebuild.
- A decision of the project lead goes into `NOTES/blockers/B<n>.md` or `NOTES/questions/<ID>.md` in a PR the same day.
  A decision that exists only in one session's chat does not exist for the others.

Contributors from outside use `/claim` on `task` issues instead (`CONTRIBUTING-AGENTS.md`).
