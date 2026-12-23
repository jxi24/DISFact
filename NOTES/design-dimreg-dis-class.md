# Design: extending `radialDimReg` to the DIS integrand class (B11 work item 2)

Status: DRAFT for project-lead review (2026-12-02). Item 2 was moved ahead of B3 by the project
lead on 2026-12-02. The definition changes listed in §6 need approval before any Lean change.

## Decisions this builds on (project lead, 2026-12-02)
- B11 option (a): graph values use `radialDimReg`. There is no Wick rotation; only the transverse
  integral is continued.
- B3 stays after the massless case (`NOTES/audit-b3-one-loop.md`).
- **Blob legs stay 2-dimensional.** The integrals over the target-leg momenta,
  `∫ dk⁺ dk⁻ d²k_T` against `T.amp`, are ordinary 4-dimensional Lebesgue integrals and are not
  continued. They are UV-finite by H3 decay, and `T.amp` is defined only on `ℝ²` transverse
  momenta. Only the hard loops and the phase space of emitted partons are continued.

## 0. Scope: collinear limit first (project lead, 2026-12-03)
- **Phase C (now): collinear limit.** Every target leg enters the hard part exactly collinear and
  on shell, `k = (ξP⁺, 0, 0_T)`. These are the partonic kinematics, and the same ones the collinear
  approximator produces for region terms. All hard integrations are then at **`r = 0`**: no B3, no
  translations. Phase C covers:
  - the one-loop coefficient functions C⁽¹⁾ for `F₂` and `F_L` (G.37);
  - `Z⁽¹⁾ = P⁽⁰⁾/ε` and the one-loop counterterms (roadmap step 3);
  - the hard parts of the region terms (R.15, P4).
- **Phase T (later): real target**, with `k_T ≠ 0` and `k² ≠ 0`. This is where `r ≤ 2`, the
  off-centre sphere, E3 (proposal 4) and the `i0`-limit lemma with `k² ≠ 0` come in. It is needed
  for the full graph value in `F` and for R.15.
- H4 and H5 bound the 4-dimensional integrand, so they are independent of this phasing.
- In phase C the denominators of the one-loop partonic DIS graphs may all have `B ≥ 0` (`q`
  spacelike, on-shell massless partons). E1(b) might then matter only at `B = 0`. To be confirmed
  by Agent G's O1 check.

## 1. What remains to be regulated
- The hard part is evaluated at fixed target-leg momenta `k_j`. Its loop and emission integrals
  are the only `D`-integrals.
- The external transverse momenta of a hard integration are the `k_{j,T} ∈ ℝ²` (`P_T = q_T = 0`).
  So **`r ≤ 2`**: the parallel space is the plane of the target legs, and the complement has
  dimension `d − 2 − r`.
- At one loop (gPower ≤ 2) each graph has at most one hard loop or one emitted parton. Only
  single regulated integrals occur.

## 2. Order of integration: DECIDED (project lead, 2026-12-02)
For each hard integration:
1. **`l⁻` first**, by residues for a virtual loop (G.35b) or by the cut `δ⁺` for an emitted
   parton. This is the same light-front step as for the 4-dimensional integrand
   (`design-lightfront.md`), so `disIntegrand` and `disGraphValue` share it.
2. **`l_T` by `radialDimReg`** at fixed `l⁺`, at `r ≤ 2`.
3. **`l⁺`** as a real integral, continued in `ε` at its endpoints (E2(b), 2026-12-03). It has bounded support (light-front support property).

With this order every UV divergence sits in the transverse integral, which is where `D` acts.
`k⁺, k⁻` remain real integrals, as B11 requires: `l⁻` is integrated exactly, by residues.

The alternative is `l_T` innermost at fixed `(l⁺, l⁻)`. There, part of the UV divergence lands in
the `l^±` integral and has to be continued in `s` there, and the transverse masses
`M² = −2l⁺l⁻` sweep through zero. Not recommended.

**Decisions (project lead, 2026-12-02):**
- **(a)** G.34 and G.36 use the order `l⁻ → l_T → l⁺` above. This is standard dim reg written in
  light-cone coordinates (`d^d l = dl⁺ dl⁻ d^{d−2}l_T`), so the scheme is ordinary MS-bar.
- **(b)** R1 (zero modes) is handled by splitting off the instantaneous term. Write the
  numerator as the on-shell spinor sum plus `γ⁺/(2l⁺)` times the denominator; the second piece
  cancels a propagator and is treated separately. Before definitions are written, Agent G checks
  at one loop, together with O1, every numerator whose `l⁻` integrand decays only like `1/l⁻`.
- **(c)** New agreement lemma: where the integral converges absolutely in a strip of `ε`, this
  order gives the covariant dim-reg value (Fubini plus residue lemma G.35b).

## 3. Extensions of the admissible class
- **E1. Complex masses.** Propagators `((v + p)² + ρ² + μ)^{−b}` with `μ ∈ ℂ ∖ (−∞, 0]`.
  - The denominator does not vanish on the real contour, so the radial construction
    (continuity, power expansions at `0` and `∞`) goes through unchanged.
  - The Feynman prescription is the boundary value `μ = M² − i0`: the limit of `μ = M² − iη` as
    `η → 0⁺`.
  - Lemma to prove: the regulated value is analytic in `μ` on the slit plane, and the boundary
    value exists for every real `M² ≠ 0` off the poles in `s`. For example, the tadpole gives
    `(M² − i0)^{s/2 − b}`.
  - After the `l⁻` residues, the light-front energy denominators have the form `A(l_T − c)² + B`
    with `A > 0` and `B` real. So E1 covers them, including the vanishing denominators of O1,
    provided the `i0` is kept.
  **Decisions on E1 (project lead, 2026-12-03):**
  - **(a)** Allow complex `μ` in the open lower half plane, or `μ ≥ 0`. Add it through a new
    `propagatorIntegrandC` (`μ : ℂ`); the real-`M` version is the special case `μ = M²`. The
    admissible span of `radialDimReg` (P0) grows. The H1 statement does not change: Wilson's
    axioms only require real masses, which is a lower bound on the class. With `μᵢ` in the lower
    half plane, Feynman-parameter combinations stay there (the half plane is convex), so they
    never reach the cut.
  - **(b)** The `i0` is the limit `η → 0⁺` of `μᵢ = (Bᵢ − iη)/Aᵢ`, taken **last**: after the `l⁺`
    and target-leg integrals, at each `ε` off the poles. Proof obligation: the limit exists.
  - **(c)** Branch: principal, reached from below (`arg μ → −π`). Never evaluate at a negative real
    `μ`. Mathlib's `cpow` takes `arg ∈ (−π, π]` and so returns the value from above there.
    Record this in the docstring.
- **E2. Emission phase space: DECIDED (project lead, 2026-12-03), phase C form at `r = 0`.**
  Example: `γ*q → qg`, `K = k + q`, gluon `l`, final quark `p = K − l`.
  - `δ⁺(l²)` fixes `l⁻ = l_T²/(2l⁺)` (Jacobian `1/(2l⁺)`, `θ(l⁺)`).
  - At fixed `l⁺`, `p² = −(K⁺/l⁺)(l_T − c)² + R(l⁺)` with `c = (l⁺/K⁺)k_T`. So `δ⁺(p²)` puts
    `l_T` on a sphere `|l_T − c|² = a(l⁺)`.
  - **(a)** The second delta fixes the radius, so the transverse integral is a **sphere
    integral** with a closed form. This is a new definition; no approved definition changes. In
    phase C, `c = 0` and `r = 0`, and the value is `sphereArea(s) · a^{(s−2)/2}/2` times the
    integrand. In phase T, after the shift `l_T → l_T + c`, the formula is
    `(sphereArea(s − r)/2) ∫_{|v|<√a} dʳv g(v)(a − v²)^{(s−r−2)/2}`.
  - **(b)** The IR singularities (initial-state collinear, soft, `ŝ → 0`) move to the endpoints
    of the `l⁺` range, as `(l⁺)^{−1−ε}` or `(K⁺ − l⁺)^{−1−ε}`. The `l⁺` integrals, real and
    virtual, are **defined by meromorphic continuation in `ε`** from their convergence half-plane.
    This reuses the one-dimensional endpoint machinery of P0 (subtract the endpoint powers,
    integrate them in closed form). It refines step 3 of §2. Target-leg integrals are not
    continued.
  - **(c)** No change to P0.d8 `RadialAdmissible.cont`. The earlier alternative (fix `l⁺` with
    the second delta, which gives compact support with edges) is rejected.
  - Scope: at gPower ≤ 2 the final state has at most two bodies, and the gPower-1 graphs with
    three-leg blobs have a single cut delta. So (a) and (b) cover every one-loop cut.
- **E3. One singular point per integral: PARKED until phase T (project lead, 2026-12-03).** In
  phase C every integral is centred at the origin.
  - With a massive (off-shell) target leg, the initial-state collinear point is not singular. The
    final-state collinear point is at `l_T = z k_T`.
  - Translate it to the origin (translation invariance). Then the single-origin split applies and
    B3 does not arise.
  - Two distinct massless singular points in one integral (on-shell leg, massive quarks) is B3
    territory.
- **E4. Numerators.** Polynomials in `v` and `ρ²` times the above, from the Dirac traces (B8).
  Admissible already, provided products with E1 and E2 are allowed.

## 4. Agreement with ordinary integrals (item 3)
At the integer dimension, for integrands that converge absolutely, `radialDimReg` equals the
Lebesgue integral over `ℝ^r × ℝ^{2−r}`. This is P0a.4 extended to E1–E4. It ties `disGraphValue`
to `disIntegrand` on the R.15 path.

## 5. Risks (to settle before the definitions)
- **R1. Convergence of the `l⁻` integral (zero modes): DECIDED, fix (b) of §2.** Feynman-gauge numerators that are linear
  in `l⁻` (for example the quark self-energy) leave an `l⁻` integral that decays only like
  `1/l⁻`. That gives an `l⁺ = 0` zero-mode contribution (Yan 1973), which transverse continuation
  does not regulate. Check at one loop together with O1. Possible fixes: separate the
  instantaneous term, or integrate symmetrically in `l⁻`.
- **R2. Rapidity divergences in PDF graphs: PARKED until phase T (project lead, 2026-12-03).** In
  phase C the one-loop partonic PDF corrections are scaleless and vanish, and `Z⁽¹⁾` is fixed by
  requiring the coefficient function to be finite.
  - The light-like Wilson line gives `1/(1 − ξ)` and `δ(1 − ξ) ∫ dz/(1 − z)` terms that
    transverse dim reg does not regulate. They cancel only between the real and virtual graphs,
    as distributions in `ξ`.
  - `pdfGraphValue` and `pdfRenEps` are pointwise in `ξ ∈ (0, 1]`.
  - Decision needed: combine real and virtual Wilson-line graphs at integrand level (plus
    prescription), or make the PDF values `CoeffFn`-valued like the partonic coefficients (G.37).
  - Studied 2026-12-22: real, and wider than the Wilson line. See `NOTES/design-rapidity.md` and B102 (open).
- **R3. Integrability of the outer 4-dimensional blob-leg integral: PARKED until phase T (project
  lead, 2026-12-03).** It only arises when target legs are integrated with `k² ≠ 0`. The hard part has
  singularities where a target leg goes on shell (`k² → 0`, logarithms at one loop). These should
  be integrable against `T.amp`. This needs a lemma, or an addition to H3 if the logarithms are
  worse than expected.

## 6. Definition changes requiring approval
1. [H1.d4] `propagatorIntegrand` stays as it is. New `propagatorIntegrandC` with `μ : ℂ` in the open
   lower half plane or `μ ≥ 0` (approved, E1(a), 2026-12-03). The Wilson axioms (H1) refer to `propagatorProduct`, so the admissible
   class of [P0] `radialDimReg` grows.
2. ~~[P0.d8] `RadialAdmissible.cont`: continuity → piecewise continuity (E2).~~ Withdrawn (E2(c),
   2026-12-03).
3. [P0] `radialDimReg.admissible`: add the E1 generators (approved 2026-12-03). New definitions:
   the `i0` boundary-value functional (E1(b)), the sphere-integral functional (E2(a)) and the
   `ε`-continued `l⁺` endpoint integral (E2(b)).
4. G.34 and G.36 bodies (still TODO-defs): the order of §2, and blob legs in 4 dimensions.

## 7. Wave plan (after approval)
- **Agent J:** E1 in Lean.
  - The slit-plane mass and the analyticity in `μ`.
  - The boundary-value lemma.
  - The tadpole and bubble with complex mass at `r = 0` (extending P0.M4–M6).
- **Agent K (after G's O1 report):** phase C only. Settle R1 at one loop, then E2 at `r = 0`
  (the sphere integral and the `ε`-continued `l⁺` endpoints).
- **Phase T (later):** E2 at `r ≤ 2`, E3, and the `i0` limit with `k² ≠ 0`.
- **R2, R3:** phase T. R2 goes to the lead as a question before the real-target `pdfGraphValue`
  is written.
