- **Q-CUTSIGN: sign of a quark line that crosses the cut and returns. DECIDED (a), project lead 2026-12-25: own PR after Q-IDFERM (raised the same day by the lead agent).**
  Affects: [GE.E12b] `closedFermionLoops` (exponent in every evaluator, hadronic, PDF and partonic). Found by hand and by
  `scripts/qidferm_check.py`; nothing below is proved in Lean.

  **Problem.** Cut quark numerators use the positive-energy momentum whatever the flow (B49, [GE.E10a]). For a line whose flow
  crosses the cut from right to left the path-ordered contraction is minus that. One such sign is absorbed by convention: the
  antiquark correlator (Q-G8) for an open chain from right to left, the missing loop sign for a cut closed loop ([GE.E12b]).
  Every further one is a `−1` that no evaluator has: `(−1)^r` with `r = min(#LR, #RL)` of the flow's cut crossings for an open
  chain, `r − 1` for a cut closed loop.

  **Example** (order two, target legs `q q̄ | q q̄`): chain 1 = target, v (left), cut, w (right), cut, y (left), target; chain 2 =
  target, z (right), target; gluon y–z cut. It is an interference of scattering and annihilation, as in Bhabha
  scattering, and needs a relative `−1` to graphs with the same legs and no returning line. Q-IDFERM's crossing number is `0` for it.

  **What it does not affect** (power counting and kinematics, not proved): lines crossing the cut once; the one-loop hard kernels.
  Cut loops with four cut lines at order two have a photon alone on one side and vanish (`q² < 0`).
  Options: (a) add `r` (open chains) and `r − 1` (cut loops) to the exponent in all evaluators, hadronic and partonic together, so
  that [P4] stays consistent; about 60 files mention the exponent; (b) document the restriction. Recommendation: (a), own PR.

  **Status (2026-12-25, branch agent-cutsign):** (a) implemented in `closedFermionLoops` [GE.E12b] = `uncutFermionLoops` [GE.E12b1]
  (the old count) + `openReturns` [GE.E12b2] + `loopReturns` [GE.E12b3]. Definitions in `GraphExpr.lean`.
  - The walk follows `signNext` [GE.E11h]. Side changes are counted on each non-target line and at the jump between the PDF
    operators ([GE.E12b5]). A closed line is a set of half-edges ([GE.E12b6]), so no least label is needed.
  - Criterion: if the quark lines cross the cut in one direction only (`noSideStep`, [GE.E12b7]), the exponent is the old count
    ([GE.E12b14]).
  - The returns are independent of the labels on every graph ([GE.E12b19], [GE.E12b21]); the exponent is, if no non-target vertex
    has two outgoing quark half-edges of a flavour ([GE.E12b30]).
  - The example above has exponent `1`, old count `0` ([GE.E12b25]). `scripts/qidferm_check.py` also checks closed loops.
  - "No closed quark walk ⟹ exponent 0" is false now (the example is a counterexample).
  - The struck-line graph (order `T, x, p, q, y, T`) with `x`, `q` left and `p`, `y` right has exponent `1` ([GE.E12b31]), so its
    prefactor is not the same on every cut; it is on the cuts without a return ([P5.V.d2c]).
  - Statements corrected with this (approved by the project lead, 2026-12-25): the four "acyclic ⟹ exponent 0" lemmas
    ([P4.h13.l12], [R.15a.3.p3.s89c], [R.15a.3.E.h2n13b] twice) take `noSideStep`; ten lemmas on the struck-line graph
    ([P5.V.d2], [P5.V.d2b], [P5.V.d2c]) take cuts without a return, or equal prefactors.
