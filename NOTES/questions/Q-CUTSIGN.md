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
