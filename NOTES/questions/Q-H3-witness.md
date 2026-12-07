<!-- section: Joint non-vacuity (project lead, 2026-12-03) -->
- **Q-H3-witness — witness target for the joint non-vacuity statement [P5.V]. DECIDED (lead
  2026-12-03): quark-only Gaussian.**
  - `gaussQuarkTarget nf f` is nonzero only on the leg pair `[(.quark f, true), (.antiquark f, false)]`.
  - There its amplitude is `(γ⁻)_{ij} δ_{cc'} exp(−(|k⁻| + |k_T|²))` on the H3 support (`P⁺ = m = 1`).
    This is the leading-twist Dirac structure and the colour singlet, so it will also satisfy the
    colour-singlet clause of H3 once that is added (Q-H3-colour).
  - Gluon-leg graphs vanish identically, so only the handbag and its one-loop corrections contribute.
  - Proved: H3 [H3.1.e]; tree-level quark density `Σ_c tr[(γ⁺/2) Φ] = 6` at `k = (½, 0, 0)` [H3.1.f].
  - The H2 witness is `MSbarScheme.oneLoop c P` (valid for every pole coefficient [H2.v14]). The
    QCD values of `c` and `P` follow from finiteness and uniqueness [R.4], not from H2.
  - Open: the finiteness, H4 and H5 clauses of [P5.V] need [G.34]–[G.36] and [A.1].
  - **Amended (project lead, 2026-12-04): spacelike witness for P5.V.** `gaussQuarkTarget` has
    timelike legs (`k⁻ > 0`), which would put B15 (ring zeros, contour deformation (b′)) and B17
    (mixed-sign `i0` limits) on the P5.V path. P5.V uses instead a variant supported on `k⁻ ≤ 0`
    (`k² ≤ 0` for `k⁺ > 0`): every one-loop external invariant is spacelike or lightlike and every
    mass is `≥ 0`. Same Dirac structure, colour singlet and nonzero density. It needs its own H3
    proof (support, decay, Hölder), since a momentum cutoff is outside [H3.2] `mulWeight`.
    `gaussQuarkTarget` stays the H3.1 witness; H3 and the statement of P5.V are unchanged.
