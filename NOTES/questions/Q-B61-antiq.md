- **Q-B61-antiq — Quark pair projection for antiquark targets (reversed fermion flow): which orientation does [GE.E10c] use? DECIDED (a), implemented (branch agent-antiq-flow, 2026-12-12).**
  Agent (agent-b61-pairext), 2026-12-11, found while extending [GE.E24u]/[GE.E26c] to pair projections
  on any chain line (B61 option (a), project lead 2026-12-09).
  - [GE.E10c] `pairFactor (.quark hL hR)` assumes the quark leaves `A` at `hL` (left) and enters `A` at
    `hR` (right): it calls `quarkLineMat` on `hL` and `pair hR`, which [GE.E10a] reads as outgoing
    quark half-edges. For an antiquark target (Q-G8: the quark leg leaves the target on the right) the
    flow is reversed: the quark leaves `A` on the right. With Q-B61-ends (a) `approxTerm` passes the
    left `A` end `hL`, which is then an incoming half-edge, so `quarkLineMat hL` uses the reversed
    momentum (`p̸ → −p̸` on an off-target line) and the trace form is contracted transposed
    (`Σ M[u,v] (γ⁻/2)[u,v]` instead of `tr(M γ⁻/2)`).
  - On the target lines the line matrices are the insertions only, so the momentum issue is absent
    there, but the transposed contraction remains. The first `d`-dimensional version ([GE.E26d]) copies
    [GE.E10c] literally, so `d` and 4-d agree for antiquark targets on the target lines.
  - The extension ([GE.E24y1] `pairPos`, [GE.E26e]) uses the fermion-flow (Fierz) form and covers only
    the quark-flow orientation; antiquark-target projections off the target lines have `d`-value `0`.
  Options:
  - (a) [GE.E10c] uses the fermion-flow orientation for both targets (the `A` end where the quark leaves
    `A`, whichever side of the cut), `tr(H γ⁻/2) · (… γ⁺/2 …)[target row, target column]` as in [GE.E26];
    then [GE.E26d] and [GE.E24y1] follow it (definition change of [GE.E10c], [GE.E26d], [GE.E24y1]).
  - (b) Keep [GE.E10c] as is (antiquark-target region terms then contract transposed in 4-d) and leave
    the off-target antiquark case at `0` in `d` dimensions.
  Recommendation: (a) (Collins's trace form is defined along the fermion flow; charge conjugation of
  the antiquark target is already in `T.amp`'s orientation, Q-G8). Affects: [GE.E10c], [GE.E26d],
  [GE.E24y1], [R.15a.3.p2j] (antiquark-target partners), [R.15c.1].

  **Decision (project lead, 2026-12-11): option (a).** [GE.E10c] uses the fermion-flow orientation
  for both quark and antiquark targets (the `A` end where the quark leaves `A`, whichever side of the
  cut): `tr(H γ⁻/2) · (… γ⁺/2 …)` along the quark flow. [GE.E26d] and [GE.E24y1] follow it, so that the
  off-target antiquark case gets its `d`-value. Approved definition change of [GE.E10c], [GE.E26d],
  [GE.E24y1]; not yet implemented.

  **Implemented (agent-antiq-flow, 2026-12-12).** New [GE.E10c.h1] `pairFlow` (`.quark hL hR` →
  `.quark hR hL` when `hL` is an antiquark half-edge, else unchanged); [GE.E10c] = [GE.E10c.h2]
  `quarkPairFactor` (the old body) of the flow pair; [GE.E26d] applies [GE.E24v] to `pairFlow p`;
  [GE.E24y1] = [GE.E24y1.h1] `pairPosAt` (the old body) of the flow pair; [GE.E26e] body unchanged
  (now in scope for antiquark targets). Lemmas `Graphs/PairFlow.lean`: quark targets unchanged
  [GE.15.pf1] (4-d), [GE.15.pf4] (positions), [GE.15.pf6] ([GE.E26d]); antiquark form [GE.15.pf2],
  [GE.15.pf4a]; trace `tr(M γ⁻/2)` along the flow [GE.15.pf5], [GE.15.pf7]. Example
  [GE.15.pf8] (`PairFlowExamples.lean`): the `ctQuark` handbag with reversed quark flow, region
  `{target, ctQuark}`, chain `[1, 5, 3, 7]`, cut positions `[(0, 2)]`, evaluated by [GE.E26e]
  (old `0`). Helper [GE.15.pp1] restated with `pairFlow`.
