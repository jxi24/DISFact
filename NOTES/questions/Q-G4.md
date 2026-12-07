<!-- section: Open from Agent M, B12 report (2026-12-03; `NOTES/report-agent-M-B12.md`) -->
- **Q-G4 — does `T.amp` include its leg propagators? DECIDED (project lead, 2026-12-03, relayed):
  yes.** `T.amp` is the full, unamputated blob; target-leg lines carry no extra `1/(k² + i0)`.
  Original question: The
  evaluator `GE.termEval` must decide whether a target-leg line (from the target blob to a hard
  vertex) carries a propagator `1/(k² + i0)`. Proposal: no. `T.amp` is the full, unamputated
  blob, so its legs' propagators are inside it, as H3's decay in the leg virtualities suggests. An
  amputated `T.amp` would put `1/(k² + i0)` on every leg line, which is singular at `k² = 0` inside
  the target-leg integration. (G.29 `TargetSubgraph.amp`, `GE.termEval`, `GE.termEvalD`)
