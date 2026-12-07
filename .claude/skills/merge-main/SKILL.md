---
name: merge-main
description: Merge origin/main into your task branch (never rebase a pushed branch), resolve the usual conflicts, build, and push. Use when GitHub shows conflicts or main has moved.
---

# Merge main into the branch

1. `git fetch origin && git merge origin/main` on your own branch (never on `main`, never force-push).
2. Typical conflicts:
   - `DISFact.lean` imports: keep both sides' imports, sorted as in the file.
   - `NOTES/blockers/INDEX.md`, `NOTES/questions/INDEX.md`: keep both sets of lines; a clash on a new
     `B<n>` number means rename yours to the next free number (file and INDEX line, and references).
   - `PROGRESS.md`, `DISFact/*/INDEX.md`: generated; take main's, then rerun
     `python3 scripts/progress_table.py` / `python3 scripts/decl_index.py` after the merge.
   - Lean files: resolve by hand; never drop the other side's declarations or change a frozen statement.
3. Finish with `git commit` (the merge message names the branch), run the skill `icer-build`, and push.
4. Update the PR description (skill `pr-handoff`) if the merge changed what you touched.
