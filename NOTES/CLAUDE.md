# NOTES (decisions, blockers, design notes, agent reports)

Read through the INDEX files; do not open whole files.

## Layout
- `COORDINATION.md`: rules for several sessions at once; claim an issue before starting it.
- `blockers/INDEX.md` -> `blockers/B<n>.md`: one file per blocker (statement that looks false, unprovable or
  vacuous, with the options and the lead's decision). Status: open | decided-work-open | revisit | parked | resolved.
- `questions/INDEX.md` -> `questions/<ID>.md`: one file per convention/physics question and its decision.
  Section headings and notes: `questions/sections.md`.
- `blockers.md`, `questions.md`: 5-line pointers to the above (kept for old links).
- `archive/`: settled entries moved verbatim (`blockers-decided.md`, `questions-decided.md`).
- `design-*.md`: design notes (dimreg, dimreg-dis-class, graph-values, lightfront, qd, hypotheses-roadmap).
  `plan-dimreg-open-tasks.md`: DimReg task plan. `audit-b3-one-loop.md`: B3 audit.
- `agent-A.md` … `agent-F.md`, `report-agent-*.md`, `review-*.md`: historical reports of earlier agents and
  reviews. Read one only when a blocker or question names it.

## Conventions
- New blocker: next free `B<n>` (`scripts/lead/claims.sh`; the INDEX on `main` misses open branches), file `blockers/B<n>.md` starting `## B<n> — title — STATUS`,
  plus one INDEX line. Never edit the statement text of an old entry; append a dated "Decision" or "Done" paragraph.
- Before a new question: look in Collins (`docs/references/collins/README.md`, `scripts/collins.sh`); an entry says what he states and where.
- New question: `questions/<ID>.md` starting `- **<ID> — title. STATUS (who, date).**`, plus one INDEX line.
- Keep long explanations here, not in PR descriptions. When an entry is settled and done, move it to `archive/`
  and leave a one-line stub with the same heading.
- Lean docstrings cite `NOTES/blockers.md` B<n> or `NOTES/questions.md` Q<n>: that means the file `B<n>.md` / `Q<n>.md`.
