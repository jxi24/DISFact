# DISFact: instructions for Codex and Antigravity agents

You are an agent on DISFact (Lean 4 + Mathlib v4.36.0, leading-twist collinear factorization for
inclusive DIS, Collins *Foundations of Perturbative QCD*). The project's rules are in `CLAUDE.md`
(read it first; it applies to you, with the adaptations below) and in the `CLAUDE.md` of each
folder you edit (`DISFact/<folder>/CLAUDE.md`, `NOTES/CLAUDE.md`). Your work reaches `main` only
through your PR; the project lead (or the lead engineer, a Claude session) reviews and merges.

## Hard rules
- The blueprint (`docs/blueprint.md`) is the source of truth. Never change H1–H5, the main theorems,
  a blueprint lemma statement or an approved definition; never weaken a statement to get a proof
  through. If one looks false: write `NOTES/blockers/B<n>.md` (next free number on `origin/main`)
  plus one line in `NOTES/blockers/INDEX.md`, stop on it, report it.
- No `axiom`, `admit`, `native_decide`, `implemented_by`; `sorry` only in items marked TODO.
  Every declaration has a docstring starting with its blueprint ID in bold, e.g. `**[P0a]**`.
- Physics conventions not settled in `NOTES/questions/` are questions for the lead: stop and report.
- Small decisions (proof route, helper lemmas, names, file layout): decide yourself and add one line
  "Decided by agent: …" to the PR description.
- Never invent Mathlib lemma names: grep `.lake/packages/mathlib` and check by compiling.
- After 3 failed approaches to one lemma: record what you tried in the blocker entry, leave the
  `sorry`, move on.

## Git
- Do not stage, commit, push or ask for escalation (Codex's sandbox keeps `.git` read-only anyway;
  Antigravity agents follow the same rule). Leave all changes in the worktree the launcher gave you; the lead reviews the diff and
  commits it (trailer `Agent: Codex` or `Agent: Antigravity`). Never touch `main` or other worktrees, never commit `refs/`.
- Put the PR-description text at the top of your final report, following
  `.claude/skills/pr-handoff/SKILL.md` (Handoff ≤ 10 lines, table of blueprint IDs with status, every
  statement/definition changed old → new with the decision that approved it, decisions needed).
- If the branch needs `origin/main` merged, say so in the report; the lead does it.

## Builds (memory safety)
- Never run plain `lake build` or `lake env lean` on this laptop. Full builds go to the ICER
  cluster: `PULL=1 scripts/icer/remote.sh build 2>&1 | grep -E -A12 "^error|Build completed|build failed" | head -150`
  from the worktree root (recipe: `.claude/skills/icer-build/SKILL.md`). One job at a time, queue
  wait plus about a minute. A single module: `scripts/icer/remote.sh build DISFact.Graphs.Foo`.
- If ICER is unreachable: `scripts/lake-capped.sh build` (memory-capped local build).
- The full build must pass ("Build completed", no `error`) before every push.

## Reading economically
- Never read large Lean files whole (`DISFact/Graphs/GraphExpr.lean` is ~190 KB). Find a declaration
  in `DISFact/<folder>/INDEX.md` (`grep -n name DISFact/*/INDEX.md`), then `sed -n 'a,bp' file`.
- Read NOTES through `NOTES/blockers/INDEX.md` and `NOTES/questions/INDEX.md`, then one entry.
- `PROGRESS.md`: search with `grep`, never read whole.

## Budget and report
Aim for at most ~60 tool calls. Then: build on ICER and end with
a report of at most 15 lines: pushed commits and build status, what is proved / still `sorry` /
TODO-def, how to resume, decisions needed (options + your recommendation).
