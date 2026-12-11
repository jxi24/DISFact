- **Q-B61-antiq — Quark pair projection for antiquark targets (reversed fermion flow): which orientation does [GE.E10c] use? DECIDED (a), work open (project lead, 2026-12-11).**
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

