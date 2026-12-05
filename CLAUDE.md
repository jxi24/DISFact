# DISFact — working rules

Lean 4 + Mathlib formalization of leading-twist collinear factorization for inclusive DIS
(Collins–Soper–Sterman; Collins, *Foundations of Perturbative QCD*, 2011).
Specification: `docs/blueprint.md`. Progress tracker: `PROGRESS.md`. Blockers: `NOTES/blockers.md`.
Open physics/convention questions: `NOTES/questions.md`.

## Ground rules

- The blueprint is the source of truth. Never change the statement of a hypothesis (H1–H5),
  the main theorem `dis_factorization`, or any definition the project lead has approved without
  asking first. Never make a statement weaker, more special or vacuous just to get a proof
  through. If a statement looks false or unprovable as written, stop work on it and write the
  reason in `NOTES/blockers.md`.
- Never use `axiom`, `admit`, `native_decide` or `implemented_by`. Hypotheses are `structure`s
  passed as arguments. `sorry` is allowed only in lemmas marked TODO in `PROGRESS.md`.
- `lake build` must pass before every commit. Commit small and often, with messages that name the
  blueprint lemma (e.g. "P0a: radial integral agrees with Lebesgue at integer dimension").
- Find Mathlib lemmas with `exact?`, `apply?`, `rw?`, and by grepping `.lake/packages/mathlib`.
  Never invent lemma names. Check them by compiling.
- After 3 failed approaches to one lemma, record what you tried in `NOTES/blockers.md`, leave the
  `sorry`, and move on.
- Keep `PROGRESS.md` current: one row per blueprint item with columns Lean name, file, status
  (stated / sorry / proved), and notes.
- Don't guess at physics: if a definition depends on a convention (normalizations, signs,
  light-cone conventions), ask and record the question in `NOTES/questions.md`.

## Memory safety (laptop)

This section and the ICER rules below apply to the project lead's machine and the project's own
agents. Outside contributors do not need ICER: they follow `CONTRIBUTING-AGENTS.md` (a local build
with a memory cap, or the GitHub CI result on their PR).


- Never run plain `lake build` (or `lake env lean …`) on the laptop: use `scripts/lake-capped.sh
  build`. It serializes lake runs across all worktrees and caps memory (default 8 GB, override
  with `LAKE_MEM_MAX`); exit code 137 means the cap was hit. Without a systemd user session (containers,
  cloud sessions) it falls back to an RSS watchdog on the lake process group.
- Iterate with the lean-lsp MCP tools; do not use the MCP `lean_build` tool.
- Full builds (including the one before every commit), the axiom check and profiling go to the
  ICER cluster by default: `scripts/icer/remote.sh build` (or any lake args), run from the
  worktree root. It syncs the worktree to scratch, runs lake through SLURM (8 cores, 16 GB, one
  of our jobs at a time) and returns the log and exit status. A full build takes about a minute
  plus queue wait. Use the local capped build only if ICER is unavailable.
- Fast checks in a worktree: after an ICER build, `PULL=1 scripts/icer/remote.sh build` (or later
  `scripts/icer/remote.sh pull-build`, file transfer only) copies the compiled DISFact files from
  scratch into the worktree's `.lake/build/`. Then iterate with the lean-lsp tools on absolute
  paths in that worktree; only the edited file and its dependents are rechecked. This does not
  replace the full ICER build before every push. (If lean_diagnostic_messages reports failed
  dependencies for main's files, the MCP server is still rooted at the main checkout, not the worktree.)
- Be a good ICER user: don't change the resource request or run anything else on the cluster
  without asking, don't run compute on the dev nodes, and leave nothing behind on compute nodes
  (jobs use the per-job `$TMPDIR`). One-time setup: `scripts/icer/remote.sh setup` (needs the
  user's go-ahead; it uses their ICER account).

## Git workflow: pull requests (project lead, 2026-12-02)

The project lead works from several agent sessions at once, so all changes reach `main` through
GitHub pull requests on `jxi24/DISFact`:
- Work on a branch named for the task (e.g. `agent-g-lightfront`, `lead/<topic>`), never
  directly on `main`. Start from the current `origin/main`.
- Before opening or updating a PR, the full build must pass (ICER for the project's own agents, see
  above; outside contributors: a local capped build or GitHub CI). GitHub CI also
  builds every PR.
- Push the branch and open the PR with `gh pr create`. In the PR description, list:
  - the blueprint IDs touched and their status (proved / sorry / TODO-def);
  - every statement or definition changed, old → new, with the decision that approved it;
  - anything that needs the project lead's decision.
- Do not merge your own PR. The lead reviews it. The lead merges after review and a green build,
  unless the project lead says otherwise.
- Never force-push to `main`. Rebase or merge `origin/main` into your branch to resolve conflicts.
- After a PR merges, regenerate `PROGRESS.md` in a follow-up commit (the lead does this).

## Project conventions

- Every declaration has a docstring that starts with its blueprint ID in bold, e.g. `**[P0a]**`.
- Definitions marked **TODO-def** in their docstring have a `sorry` body because they depend on an
  unresolved convention question. They are listed in `PROGRESS.md` and must be filled before the
  statement freeze is meaningful.
- Axiom check: `lake env lean scripts/check_axioms.lean` (fails while any `sorry` remains).
- Pinned toolchain: Lean / Mathlib `v4.36.0`.

## Decisions agents take themselves (project lead, 2026-12-05)

Agents stop for the lead only when a choice would change a statement or hypothesis (H1–H5, the
main theorems, a blueprint lemma statement, an approved definition) or needs a physics convention
not settled in `NOTES/questions.md`. Anything else (proof route, helper lemmas, file layout,
naming, implementation choices inside a decided option) the agent decides: it takes the option it
would recommend, records it in one line in the PR description ("Decided by agent: …"), and keeps
going. While a question is open, it keeps working on whatever does not depend on the answer.

## Working economically

- Open items live in `NOTES/blockers.md` and `NOTES/questions.md`; settled ones are in
  `NOTES/archive/`. Read only the entries a task names (`grep -n "^## B21"`, then `sed -n`), and
  search `PROGRESS.md` with `grep` instead of reading it.
- `scripts/icer/remote.sh` prints only errors and a summary; `FULL=1` gives the log tail.
- Agents' reports and PR comments are short bullets; they do not restate the task.

## Outside contributions (project lead, 2026-12-05)

Community contributors run their own agents on public `task` issues (frozen statements, proof
missing); see `CONTRIBUTING-AGENTS.md`, `.github/workflows/{task-claim,task-lease-expiry,contrib-check}.yml`.

- Contributor PRs are untrusted until reviewed. Never build or run a contributor branch on the
  laptop or on ICER before the lead has read the whole diff; use GitHub CI only.
- The lead (an AI lead engineer) labels issues `task` (only frozen statements, with allowed
  files) and may merge a green proof-only PR (CI `scan`, `build`, `freeze` all pass, no existing
  statement changed, only allowed files touched) without asking. Anything else, including any
  `statement-change-approved` label, goes to the project lead.
- Questions from contributors are answered in GitHub Discussions; contributors never change a
  statement.
