Task: <one line: what to prove/define, with blueprint IDs>.

Context: <PR number and branch if the work continues a PR; read its `## Handoff`
(`gh pr view N --json body --jq .body | head -25`) and the last lead comment
(`gh pr view N --json comments --jq '.comments[-1].body'`)>. Notes to read: <NOTES/blockers/B<n>.md
section, NOTES/questions/<ID>.md>. Files: <paths, with the INDEX.md lines to look up>.

Decided (by the project lead, date): <decisions that bind this run, or "none">.

Steps, in order:
1. <first concrete step>
2. <...>
3. Full ICER build, push, open or refresh the draft PR (AGENTS.md "Git").

Stop conditions: a statement looks false → blocker entry and report; a physics convention is
missing → report; after 3 failed approaches on a lemma → record and move on. No statement or
definition changes beyond: <list, or "none">.

Budget ~60 tool calls; finish with the ≤15-line report described in AGENTS.md.
