- **Q-FLOW — order of matrix products along fermion lines. DECIDED (project lead, 2026-12-17).**
  Rule: always follow the line backwards along the fermion direction. Every Dirac and colour product
  along a fermion line is written by starting at the end of the fermion flow (the `ψ̄` end) and following
  the line backwards against the flow: the element at the end of the flow is leftmost, row indices sit at
  the end of the flow and column indices at its start (`ū(p') ⋯ u(p)`). This holds for open chains,
  closed loops (traces), both sides of the cut, the PDF operator chains, and Wilson lines, whose colour
  generators `Tᵃ[out,in]` follow the colour flow of the quark they continue (antiquark operators by
  charge conjugation, Q7 and Q-G8).
  Status at decision: the hadronic quark chains ([GE.E24f], [GE.E24d], [GE.E33h], [GE.E33j]) already follow
  it (walk along the flow, then reverse). The right-side Wilson emission in [GE.E25] `colorFactorD`
  (ordered by `eInf`, `eOp`) does not (B80). Every evaluator (hadronic, partonic [G.37/G.38], PDF [GE.E32],
  eikonal colour [GE.E9]/[GE.E25], closed loops) is to be audited and brought to this rule; each deviation
  and fix is listed old → new in NOTES/blockers/B80.md.
