# Power-suppressed terms: later extension (project lead, 2026-12-23)

The one-loop theorem bounds power-suppressed terms by `O((m/Q)^p log^N(Q/m))` and does not compute them. Decision: treat them
afterwards, as an extension of the formal framework. No work on them in the current milestones. Known sources, for whoever starts:

- **[R.15a.3.p2]** (vertex class, `L Q`): `ε`-slope of the photon projector [GE.E23b] in the `ctCurrent` graphs times the pole of
  `δ₁`. On paper, per side, `c₋₁ · r_i/(2P̃²) · ∫ tr(T · P̸p̸P̸)`, `c₋₁ = Res δ₁ ∝ −ξ C_F g²`, `r_F1 = 1`, `r_F2 = P·q/P̃²`; relative
  size `O(M²/Q²)`. Source: B62, "Ladder V9–V11 for the final definitions" (branch `agent-p3-k2`); B100 case 3.
- **[R.15a.3.E.h2n]** (cat's ears, `L Q = Σ c_fg V_fg^{F1}`): the same slope on the four-leg graphs (B67). In size these are
  higher-twist four-quark terms.
- **[R.15a.3.p3]** (struck-line class): the same slope is expected with `δ₂`; to be checked when p3 is taken up.
- **[P3]**: the 4-dimensional remainder, bounded by H4 and H5 only.

Nothing here is proved in Lean beyond the bounds. The rests in the first three items depend on how the subtraction treats the
`ε`-dependence of the projector, so they are not separately physical; only their sum with [P3] is.
