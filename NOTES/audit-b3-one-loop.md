# Audit: does the one-loop massless check need B3? (2026-12-02)

Asked by the project lead after B3 was rescheduled for after the massless case. This is a paper
audit: the graph values (G.34–G.38) are still TODO-defs, so it uses the design that is fixed so far:
- The `D` functional acts on one integration momentum at a time.
- Its parallel space `ℝ^r` is spanned by the **external transverse momenta of that integration**.
- Only the transverse integral is continued (B11, no Wick rotation).
- The light-front form does the `k⁻` integrals first (`NOTES/design-lightfront.md`).

## What triggers B3
Either of these sets it off:
- **(B3-lin)** a sum at `r ≥ 1` in which one summand is scaleless **in the transverse integral**
  (`M² = 0` and no other scale) and another is not;
- **(B3-tr)** at `r ≥ 1`, a translated propagator with `M² = 0` whose singular point lies outside
  the IR ball (the amended spec).

At `r = 0` there is no B3: `radialDimReg_zero` and `masslessTadpole` (scaleless = 0) are proved
for the current construction.

## Case A: partonic check (massless on-shell parton target, `k_T = 0`)
This covers the textbook coefficient function, `Z^(1) = P^(0)/ε` and the one-loop counterterms.
`P_T = q_T = k_T = 0`, so every integration sees no external transverse momentum: **`r = 0`
throughout**.

| Graph class (gPower 2) | Transverse integral | `r` | B3? |
|---|---|---|---|
| Real emission `γ*q → qg`, `γ*g → qq̄` | phase space with cut `δ⁺`, depends on `|l_T|` | 0 | no |
| Virtual vertex correction | three propagators, centres all at `0` | 0 | no |
| Self-energies (internal and external legs) | bubble with `p_T = 0` | 0 | no |
| Bare PDF, one loop | `∫ d^{2−2ε}p_T / p_T²`, scaleless | 0 | no (value 0, proved) |
| UV counterterm graphs | tree | none | no |

The massless bubble P0.M2 (`r = 1`, `p ≠ 0`) is the Euclidean bubble with a nonzero external
momentum. In the transverse-only scheme the partonic external transverse momenta are zero, so
**P0.M2 in that form is not needed for case A**.

**Verdict A: B3 is not needed.**

## Case B: a genuine H3 target (what `dis_factorization_oneLoop` is about)
The blob-leg momentum `k` is integrated, with `k_T ≠ 0`. The hard loop `l` (vertex, self-energy)
or the emitted parton then sees `k_T`. Propagators are centred at `0` and at multiples of `k_T`,
so **`r = 1`**. Multi-leg blobs (gPower 1–2 with 3 or 4 legs) give `r ≥ 1` as well.

B3 is still not the obstacle here:
- At fixed `l⁺, l⁻` the transverse propagators have `M² = −2l⁺l⁻ − i0` (or the analogue for the
  shifted momentum), which is nonzero except on a measure-zero set. So no summand is scaleless, and
  neither B3-lin nor B3-tr arises pointwise.
- A configuration with `M² = 0` is reached only on null sets of the outer variables. It matters
  only through integrability near those sets, which is part of the outer integral's analysis, not
  of B3.

The integrands in case B are **outside the admissible class of `radialDimReg` altogether**. That is
B11 work item 2, and it blocks case B before B3 could:
1. **`M² < 0` with `−i0`.** `propagatorIntegrand` takes `M : ℝ`, so `M² ≥ 0`. Negative `M²` gives
   a ring singularity at `|l_T − c|² = −M²` on the real contour. In the light-front form
   (`k⁻` by residues) the denominators become light-front energy denominators. Whether they can
   vanish at real non-pinch points is open check O1 of `design-lightfront.md`.
2. **Cut deltas.** Real-emission integrands contain `δ⁺(l²)`, or after the `l⁻` integral they have
   `l⁺` fixed as a function of `l_T`. They are not continuous, rational or Gaussian.
3. **Target-amplitude factors.** `T.amp` is defined on `ℝ²` transverse momenta only, and H3 does
   not make it rotation-invariant. So the blob-leg integrals cannot be continued as they stand.
   They are UV-finite by H3 decay. The natural choice is to keep them **2-dimensional and
   uncontinued**, and continue only the hard loops. That is a definition decision for G.34 and G.36
   (question for the lead).

**Verdict B: B3 is not on the path. B11 item 2 (and O1) is.**

## Where B3 could still enter later
- A combination at `r ≥ 1` of a full-`k_T` integrand and a scaleless one under a single `D` call.
  For example, region subtractions written as one integrand, or Collins §9.5 integrand-level UV
  subtractions if their asymptotes are evaluated at `M² = 0`. Graph values should apply `D` to each
  term separately. The collinear approximator sets the hard-part `k_T = 0`, so its terms are at
  `r = 0`.
- Massive quarks (heavy-flavour DIS) at `r ≥ 1` with massless lines in the same integral: the
  original B3 scenario.
- Two-loop and LHC (`pp`) kinematics with nonzero external transverse momenta.

## Recommendation (accepted by the project lead, 2026-12-02: item 2 moved forward, blob legs kept 2D)
- Keep B3 after the massless case.
- Move **B11 item 2** forward, together with O1 and the decision on blob-leg integrals. It sits
  directly on the path to the one-loop theorem with a real target.
- Case A (partonic) can proceed now on the existing `r = 0` construction. One caveat: without Wick
  rotation, even the partonic transverse integrals at fixed `l^±` have `M² = −2l⁺l⁻` of either sign.
  So case A also needs either the light-front form (residues first, if O1 comes out clean) or the
  `M² < 0` extension.
