---
name: pr-handoff
description: Write or refresh the short PR description (Handoff, ID table, changes, decisions) at every push; put WIP that does not build in a collapsed PR comment. Use whenever you push, open a PR, or reach your tool-call budget.
---

# PR handoff

Refresh the PR description at every push with `gh pr edit <n> --body-file <file>` (write the file in the
scratchpad). At most ~60 lines. Longer explanations go into `NOTES/blockers/B<n>.md`, not here.

```
## Handoff
(at most 10 lines: done, half-done, how to resume, next step, files to open first)

## Blueprint IDs touched
| ID | status (proved / sorry / TODO-def) |
|---|---|

## Statements / definitions changed
old -> new, decision that approved it (or "none")

## Decisions needed from the lead
Each with options and your recommendation (or "none")

Decided by agent: one line per small decision (proof route, helper shape, naming).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01E6gUDZjJk5Qt4Eu6WkPeFN
```

- WIP that does not build or is not ready: post it as a collapsed comment
  (`gh pr comment <n> --body "<details><summary>WIP: ...</summary> ... </details>"`), never in the description,
  and never push a broken build to the branch.
- Comments are short bullets; write agent names as plain text, never `@name`.
- Before stopping: full ICER build passes (skill `icer-build`), INDEX files regenerated
  (`python3 scripts/decl_index.py`), push, refresh the description, then give a report of at most 15 lines.
