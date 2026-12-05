# Blockers

Statements that look false, unprovable or vacuous as currently written, with the reason.
Each must be resolved (by the project lead, or by an approved redesign) before its proof is attempted.

## B1 — H5 `integrable` may be unsatisfiable at d = 4 (risk: vacuous main theorem)

*Affects:* `ApproximatorBounds.integrable` (H5), `F_eq_remainder_add_regionTerms` [R.15], `tendsto_sum_regionTermValue` [P4].

H4/H5 are stated on 4-dimensional integrands (`disIntegrand`, [G.35]). But the collinear-approximated
terms `C_R Γ` contain the k_T integral of the PDF-like factor, which is UV divergent at d = 4.
Collins regulates it in dim reg and removes it with the MS-bar PDF counterterm. If `disIntegrand` is
only UV-renormalized in the QCD sense, `Integrable (regionTerm …)` fails. Then H5 is false, and the main
theorem holds vacuously. Options:
(a) state H4/H5 at ε ≠ 0 with region neighborhoods defined on the light-cone components and the
    radial |k_T| (compatible with the split-at-ρ₀ construction);
(b) define `disIntegrand`/`approx` with integrand-level UV subtractions for the collinear factors and
    prove they reproduce MS-bar up to a finite, target-independent renormalization;
(c) another formulation from D. Soper. → `NOTES/questions.md` Q10.

*Collins (2011), checked 2026-12-02 (`refs/collins-foundations-pqcd.pdf`):* §10.1.4 (p. 317):
"a natural definition of the approximator can lead to extra UV divergences, which are to be removed
by renormalization of parton densities … Therefore we define the approximator to include such
renormalization." A cutoff is the stated alternative (§8.3.1), rejected beyond LO. The remainder
(10.5) `r(Γ) = Γ − Σ_R C_R Γ` is therefore built from renormalized (dim-reg) objects, and power
counting is done "close to ε = 0, ignoring changes in exponents of order ε" (§10.1.2). So the
Collins-faithful version is: region terms include MS-bar PDF counterterms, live at ε ≠ 0, and the
remainder estimate is on the renormalized remainder as ε → 0. The proposed mixed formulation
(4-d remainder) is not what Collins does beyond one loop.

*Decision (project lead, 2026-12-02):* first milestone `dis_factorization_oneLoop` [P5.1] (n ≤ 1,
Feynman gauge) with the mixed formulation, which is exact at one loop: H5 `integrable` now asks
for the integrand and the remainder only (not individual region terms); region terms are
integrated in dim reg with MS-bar PDF renormalization (`regionTermValue` [P4.d1]); R.15 is the
split `F = ∑∫ remainder + lim_ε ∑ regionTermValue` for n ≤ 1; P4 is the ε → 0 limit of the
dim-reg region terms. All-order formulation of H4/H5 → D. Soper (Q10).

*Beyond one loop (Agent M, 2026-12-04, lead's review of #22 item 6):* the option (iii′)
integrand-level UV subtractions need one compensator per divergent subgraph, organized by the
forest structure of nested and overlapping divergences. Not needed for P5.1.

## B2 — main theorem at μ ≤ 0 — RESOLVED (Q16: `0 < μr`, `0 < μf` added) (archived: NOTES/archive/blockers-decided.md)

## B3 — `radialDimReg` violates linearity for r ≥ 1 — DESIGN AMENDED 2026-12-02; full repair now, on the critical path (2026-12-04)

*Affects:* `radialDimReg` [P0], `radialDimReg_wilsonAxioms` [P0b].

For r ≥ 1 parallel dimensions the construction continues the |k_⊥| integral radially. Then it takes the
meromorphic continuation of the v-integral from the open set where that integral converges absolutely
(`splitConvergence`). Take a scaleless summand f = (v² + k_⊥²)^{−1} (r = 1). After the k_⊥ continuation it
behaves like |v|^{s−3}, so its v-integral converges for no s. Then for f + g with g massive, the
convergence set is empty and the value is 0, not I(g). Linearity fails, so P0b is false for this
definition. Proposed fix (Agent A, wave 1): define the functional on the generators (translated,
rescaled Gaussians and propagator products), where each has a nonempty convergence strip or is
scaleless (value 0). Extend linearly, and prove well-definedness. Or continue in the full radius
|k| rather than |k_⊥|. The r = 0 case (all one-loop tadpole-type integrals) is not affected.

**Decision (project lead, 2026-12-02):** continue the IR piece and the UV piece of the split radial
integral separately, each from its own half-plane, and add. A scaleless integral is then
1/ε_IR − 1/ε_UV = 0, and linearity holds because the IR pieces of a sum share a right
half-plane and the UV pieces share a left one. Spec: `NOTES/design-dimreg.md`. Off the one-loop
critical path, since the proofs use only the Wilson axioms.

**Amendment (2026-12-02):** Agent F showed that the single-origin split fails for a translated
massless propagator whose singular point lies in the UV region. Decision: split at **every**
singular point (IR pieces around the origin and each `−p_i`; UV outside all of them),
`NOTES/design-dimreg.md` §4. The scaleless cancellation is proved (P0.B3a).

**Scheduling (project lead, 2026-12-02):** B3 stays off the critical path. The defect needs a massive summand next
to a scaleless one (or, for the amended spec, a translated propagator), so it is done after the
massless one-loop case works. Caveats to check then: (i) the defect is only at `r ≥ 1` parallel
dimensions; one-loop DIS transverse integrals have zero external transverse momentum and are
mostly at `r = 0`, but loops through the target blob (integrated target-leg `k_T`) can have
`r ≥ 1`; (ii) without Wick rotation a massless propagator has transverse mass
`M² = −2k⁺k⁻ ≠ 0`, so "massless" here means scaleless in the transverse integral.

**Audit (2026-12-02, `NOTES/audit-b3-one-loop.md`):** the one-loop massless check does not need
B3. The partonic check is at `r = 0` throughout. With a real H3 target the hard loop is at `r = 1`,
but at fixed `l^±` the transverse masses are generically nonzero, so no summand is scaleless. What
blocks the real-target case is B11 work item 2 (`M² < 0` with `i0`, cut deltas, target-amplitude
factors) together with O1 of `design-lightfront.md`.

**Moved onto the critical path (project lead, 2026-12-04): full repair now.** Decision Q-G9 (b)
puts every hard loop at `r = 2` (`D.integral (2 − 2ε) 2`), so `r ≥ 1` is the normal case. The
computed values are not affected (no one-loop summand is scaleless at fixed `l^±`; argued in G's
`hardValue` docstring, #24), but every proof that splits an `r = 2` integrand needs linearity, and
P0b is false for `r ≥ 1` until the repair. Scope:
1. Repair `radialDimReg` per `NOTES/design-dimreg.md` §4 (IR pieces around every singular point,
   UV piece outside them, each continued from its own half-plane), so that P0b holds for `r ≥ 1`.
2. Re-check every proved lemma about `radialDimReg` values (P0 lemmas, G.35s.6–7, `endpointDR`
   users) against the new definition.
3. Then B11 work item 3 (P0a.4 and the `r = 2` moment identities) on the repaired definition.
Owner: one new agent (the earlier agents are retired; assigned when the new agents start).

**Repair status (2026-12-04, branch `agent-dr-b3`, PR #28).** The definition is repaired
(single-ball form, confirmed by the lead, `design-dimreg.md` §4). What is proved and what is open:
- Proved: linearity at every `r` on integrands with a stable radius (`SplitGood`, P0.S12–S14).
  P0b `linear` is reduced to "every generator has a stable radius and radially admissible profiles"
  (`radialDimReg_linear_of_generators`).
- Proved at `r ≥ 1` (P0.I3–I5): every isotropic integrand of the form
  `A(s) ‖v‖^{2j}(‖v‖² + μ)^{(s−r)/2−c₀}` after the transverse continuation. This covers the
  untranslated complex-mass tadpole and its `‖v‖²` and `k_⊥²` moments, and gives the `r = 2` moment
  identities for N.E5.
- **Open, P0b generators at `r ≥ 1`:** translated generators (`p ≠ 0`), products of several
  propagators with different `p_i`, Gaussians, and massless (scaleless-in-`k_⊥`) factors. For these
  the transverse continuation is not a single isotropic power. One needs, for each, IR continuation
  of the ball integral from a right half-plane (local power expansions around each singular point
  `−p_i`) and UV continuation from a left half-plane (expansion at `|v| → ∞`). This is the §4 local
  analysis around each singular point, and it is real work: no closed form is available.
- **Open, P0a.4 `radialDimReg_eq_lebesgue`.** It quantifies over every admissible `f` at every `r`.
  So it needs (i) P0b-level control of every generator, because an integrable `f` can be a sum of
  non-integrable generators whose divergences cancel, and its value is then only known through
  linearity; (ii) analyticity of the split value at the integer point `s₀ = r + m`. For (ii), the
  ball (and complement) integrals must converge on a connected open set that joins `s₀` to the IR
  (UV) half-plane, so that the identity theorem applies. Integrability at `s₀` alone does not give
  this without uniform bounds on the transverse continuation in `v`. The statement is not believed
  false. If some admissible `f` had no stable radius, though, its value would be the junk `0` and
  P0a.4 would fail for it. So P0a.4 stands or falls with the P0b generator analysis. Still `sorry`.
  The `r = 0` case is closer (`radialDR_eq_radialIntegral` plus analyticity at `s₀`), but is not done.

**Decision (project lead, 2026-12-04, PR #28): the good-class route.** No definition change.
- Agreement with Lebesgue is proved as a **new lemma** for integrands that have a stable radius
  (`radialDimReg_eq_lebesgue_of_good`). P0a.4 and P0b keep their statements and stay TODO.
- Stable radii are proved for the integrand families on the one-loop R.15 path at `r = 2`: the
  hard-loop transverse integrands at fixed `l^±` (complex masses, translated by the external
  transverse momenta), and the (iii′) bump and asymptote terms of `DimReg/UVSubtraction.lean` (#22).
- Full P0b (every generator family) is deferred until after P5.1.
- Also confirmed: in the `r = 2` moment identities `T` is the full transverse moment `⟨l_T²⟩` in
  `d − 2` dimensions, measured at `r = 0`, with Minkowski squares (N.E5c).

**Good-class progress (2026-12-04, PR #28).**
- Done:
  - P0a.4g `radialDimReg_eq_lebesgue_of_good` (`DimReg/SplitLebesgue.lean`);
  - its first instance, P0a.4t: the complex-mass tadpole at `r ≥ 1` for `2 Re b > r + m`;
  - P0.T: a single complex-mass propagator translated by `p` at `r ≥ 1` has stable radius 1, and its
    value is the tadpole, independent of `p` (`DimReg/SplitTranslated.lean`);
  - P0.U: the option (iii′) terms at `r ≥ 1` (constant, asymptote, bump) are good, with value
    `A·T₁ − C·(M²/π)·T₂` (`DimReg/SplitUVTerms.lean`).
- Done (2026-12-05, PR #28), P0.H (`DimReg/SplitHardLoop.lean`): the general hard loop at `r ≥ 1`.
  `∏ₗ ⟨eₗ, v⟩ · ρ^a ∏ᵢ (‖v + pᵢ‖² + ρ² + μᵢ)^{−bᵢ}` with `μᵢ ∈ lowerSlit`, `Re bᵢ > 0`, any `pᵢ`,
  any `a` and any product of linear forms has stable radius 1 and is good (`splitDR_hardLoop`,
  `splitGood_hardLoop`). Products of linear forms span the polynomials in `v`, and `a = 0, 2` gives
  `w₀ + l_ε² w₁`, so by linearity (P0.S12c) every such product with masses in `lowerSlit` and a
  polynomial numerator is good. Not covered: a mass exactly `0` (massless line, `μ ∉ lowerSlit`).
  Value: `prefactor(s) · Σ_S σ_S Γ((r+|S|)/2) Γ(c − (r+|S|)/2)/(2Γ(c)) · J_S(s)`, with sphere moments
  `σ_S` (left uncomputed) and entire simplex integrals `J_S` over `M(x)^{(r+|S|)/2−c}`.
  Route: transverse closed form at every `v` off a `v`-independent pole set (exponents tracked
  through the product expansion), entire ball piece, and on a left half-plane Fubini over
  `ℝʳ × Δ_n`, the shift `v = u − P(x)` and polar coordinates for homogeneous numerators.
- Done (2026-12-05, PR #28), P0a.4h `hardLoop_eq_lebesgue` (`DimReg/SplitHardLoopLebesgue.lean`):
  P0a.4g applies to the hard loop. For `μᵢ ∈ lowerSlit`, `Re bᵢ > 0`, `Re a ≥ 0` and
  `2 Re Σb − Re a − K > r + m`, the regulated value in dimension `r + m` is the Lebesgue integral
  over `ℝʳ × ℝᵐ`. Ball piece `prefactor · I₁` (P0.H4), outer piece `prefactor · (hardLoopFull − I₁)`
  on `Re s < 2 Re Σb − Re a − K` (P0.H9), both holomorphic at `r + m` (all Gamma arguments have
  positive real part there, `1/Γ` entire); the lift is bounded by `C (1 + ‖x‖)^{K + Re a − 2 Re Σb}`
  (P0.Hl1–Hl2).
- Note (2026-12-05): **can an R.15 hard loop have a line with mass exactly 0 at fixed `l^±`?** Not
  at finite `i0 = η`, which is where `hardValue` [GE.E29d] is defined (the `η → 0⁺` limit is taken
  last, GE.15). At fixed `l^±` a line with momentum `k = l + rᵢ` has denominator
  `2k⁺k⁻ − |l_T + r_{iT}|² − ρ² + iη = −(‖v + pᵢ‖² + ρ² + μᵢ)` with `μᵢ = −2k⁺k⁻ − iη`, so
  `Im μᵢ = −η < 0` and `μᵢ ∈ lowerSlit`. After the `l⁻` residue at line `j`, line `i` gives
  `(xᵢ − 1)(‖v + pᵢ‖² + ρ² + μᵢ)` with `xᵢ = (l + rᵢ)⁺/(l + r_j)⁺`, and again
  `Im μᵢ = η(1 − xᵢ)/(xᵢ − 1) = −η`. A mass exactly `0` occurs only at `η = 0`, on the null lines
  `k⁺ = 0` or `k⁻ = 0` (measure zero in `l^±`); at `η = 0` the masses with `k⁺k⁻ > 0` are negative
  reals, also outside `lowerSlit`. So P0.H covers every hard-loop summand at `η > 0`, and the zero
  mass is part of the `η → 0⁺` limit, not of the `r = 2` continuation. Two cases are outside
  P0.H's form at any `η` (checked on paper only, not against `termEvalDAt`): a line with `xᵢ = 1`
  (equal plus momenta, `rᵢ⁺ = r_j⁺`) has a denominator linear in `v`, and the factor
  `(xᵢ − 1)^{−bᵢ}` must be pulled out (harmless for integer `bᵢ`). Not needed now; no proof work.

## B4 — status: the main theorem's content waits on 10 TODO-defs

Not a falsity, but until these are filled the statement of `dis_factorization` has no fixed
meaning: `disGraphValue`, `disIntegrand`, `pdfGraphValue`, `partonicDISValue`,
`partonicPDFValue`, `approx`, `regionScale` (now one per region), `coeff`, `couplingPow`,
`regionTermValue`, and since 2026-12-02 `cutMeasure` (on-shell measure for cut lines, Q-D1); since
2026-12-03 also `quarkSelfEnergy` ([G.34a], the one-loop renormalized off-shell quark self-energy,
on which H1 now depends through `FiniteFor.se_finite`, B16). Each needs the conventions in
`NOTES/questions.md`.

## B5 — the graph-level Ward identity route (P1) is incomplete in QCD, per Collins

*Affects:* P1 (graph-level Ward identity), P4 (assembly into `C ⊗ f`), blueprint chapter "Ward".

Collins (2011) §11.3.2 (pp. 407–408): the diagrammatic Ward-identity extraction of K gluons into
Wilson lines (§11.9, Labastida–Sterman 1985) "only applies in the strictly collinear limit. Since
individual contributing graphs are super-leading, this leaves open the possibility that there is a
non-zero remainder of leading power … Collins and Rogers (2008) recently found … that the remainder
is actually non-zero; the pure K-gluon terms contribute to the gluon density, unlike the case in an
abelian gauge theory. So more powerful methods are needed." Collins's QCD proof instead factorizes
the off-shell Green function `T^{μν}_{off-shell}` into a sum over (possibly multilocal) operators
(11.12) and uses BRST invariance (11.13)–(11.17) to restrict them to gauge-invariant ones (plus
BRST-exact and EOM-vanishing operators with zero physical matrix elements, (11.20)).
Consequence: P1/P4 as planned (graph-by-graph Ward identities ⇒ Wilson lines) cannot be proved as
stated for the non-abelian gluon terms. Options: (a) follow Collins's BRST route (needs BRST
formalism and the Joglekar–Lee classification for non-local operators, which Collins notes is not
fully established); (b) prove the abelian case first (Collins §11.3.1, complete); (c) Soper's view.
*Decision (project lead, 2026-12-02):* not needed for the one-loop milestone (abelian-type Ward
identity suffices at O(α_s)); all-order route (BRST vs. Labastida–Sterman diagrammatics) → D. Soper
(Q18).

## B6 — `dis_factorization_feynmanGauge` [P5.F] and `dis_factorization` [P5] are unprovable for now

*Affects:* P5.F, P5.

Since 2026-12-02, H4 and H5 are stated for `k ≤ 2` only, with orders counted in powers of g_s/(4π)
(one-loop milestone). They say nothing about `k ≥ 3`, so the all-order theorems do not follow from them. This is not vacuity: the hypotheses
are weaker than needed, not false. P5.1 (`dis_factorization_oneLoop`) is the current target. P5.F
and P5 wait on the all-order H4/H5 (Q10, Q14) and the K-gluon route (B5, Q18).

## B7 — region posets at one loop are not chains — RESOLVED 2026-12-02 (archived: NOTES/archive/blockers-decided.md)

## B8 — `DiracTraceRules` too weak for d-dimensional numerator algebra — RESOLVED 2026-12-02 (archived: NOTES/archive/blockers-decided.md)

## B9 — H2 `ct_msbar` / `Z_msbar` force every counterterm and every Z^{(j≥1)} to vanish (RESOLVED 2026-12-02) (archived: NOTES/archive/blockers-decided.md)

## B10 — H3 decay is too weak: tree-level PDFs can diverge, making H2 unsatisfiable (RESOLVED 2026-12-02) (archived: NOTES/archive/blockers-decided.md)

## B11 — H1 does not determine any graph value (admissible class too small) — DECIDED 2026-12-02, work open

*Found in review, 2026-12-02. Affects:* `DimReg.WilsonAxioms` (H1), TODO-defs G.34–G.38, P4.d1,
R.15, P5.1.

The main theorems quantify over **every** `D` obeying `WilsonAxioms`. The axioms constrain
`D.integral` only on the admissible submodule, which must contain Gaussians and Euclidean
propagator products with `M² ≥ 0`; outside it `D.integral` is arbitrary. But
* every DIS/PDF graph integrand contains the target amplitude `T.amp` (an arbitrary function
  obeying H3), which is not in that class; and
* with only the transverse directions continued and `k⁺, k⁻` kept as real integrals (blueprint
  "DimReg" step 5, module docstring of `WilsonAxioms.lean`), a Minkowski propagator becomes
  `(k_T² − 2k⁺k⁻ + m² − i0)^{−1}`: effective mass² `m² − 2k⁺k⁻` of either sign, with an `i0`.
  `propagatorIntegrand` takes a real `M` (so `M² ≥ 0`) and no `i0`.
So `F`, `pdf` and `regionTermValue` are unconstrained by H1, two Wilson-axiom functionals can
give different `F`, and R.15 (which ties `F` to 4-d Lebesgue integrals) cannot be proved for a
general `D`. P0a.4 (agreement with Lebesgue) is only about `radialDimReg`, not about the abstract
`D`. There is also an inconsistency between docs: the blueprint says "no Wick rotation", while
`NOTES/design-dimreg.md` §2(b) restores the Wick rotation "in the graph-value definitions" —
which is unavailable for loops through `T` (no analyticity in `k⁻`; blueprint open question on
H3).

*Options (need approval, H1):* (a) drop the abstract `D` from the main theorem and use the
concrete construction (`radialDimReg`, repaired per B3) extended to the integrand class actually
used, proving the properties needed; (b) enlarge H1: admissible class closed under multiplication
by bounded integrable functions of the uncontinued variables (to admit `T.amp`), Minkowski
propagators with `i0`, plus a consistency field "agrees with the Lebesgue integral as `s` → the
integer dimension for absolutely integrable integrands". Option (b) needs a model (P0b analogue)
to stay non-vacuous.

*Decision (project lead, 2026-12-02): option (a), no Wick rotation.* The main theorems
(`dis_factorization*`) no longer take an abstract `DimReg` with `WilsonAxioms`; they use the
project's construction `radialDimReg` (`MSbarScheme th radialDimReg`). R.15 and P4 likewise. Wilson's
axioms are now a property of the construction (P0b), not a hypothesis. Graph values keep `k⁺, k⁻` as
real integrals with Feynman `+i0` propagators; only the transverse integral is continued (docstring
of `Graphs/FeynmanRules.lean`; `NOTES/design-dimreg.md` §2(b)). This supersedes the bullet "the main
theorems stay general" of `NOTES/design-dimreg.md` §4 and the corollary of roadmap step 1.

*Work this creates (open):*
1. **B3 repair, after the massless case** (project lead, 2026-12-02): `radialDimReg` must be repaired (split at
   every singular point, `design-dimreg.md` §4) for the statement to have its intended meaning
   with massive particles. It is off the critical path; see the scheduling note under B3.
2. **Extend the construction to the DIS integrand class: MOVED FORWARD, ahead of B3** (project lead,
   2026-12-02, after `NOTES/audit-b3-one-loop.md`). This covers propagators with complex mass
   `M² − i0` of either sign, the emission phase space after the cut deltas, and the `k⁻`
   integration with `i0` (light-front form). **Target-amplitude factors are out of scope:** the
   blob-leg integrals stay 2-dimensional transverse, i.e. ordinary 4-dimensional Lebesgue
   integrals that are not continued (project lead, 2026-12-02). Only the hard loops and the
   emitted partons are continued, at `r ≤ 2`. Design draft: `NOTES/design-dimreg-dis-class.md`.
   Collinear limit first (phase C, `r = 0`), with the real target (phase T) later (project lead,
   2026-12-03).
3. **Agreement with ordinary integrals** (P0a.4 extended to that class), needed on the R.15 path to
   tie the dim-reg graph value to the 4-dimensional integrand.
   **Scheduled (project lead, 2026-12-04), after the B3 repair and by the same agent:** prove P0a.4
   `radialDimReg_eq_lebesgue` as stated, and the two `r = 2` moment identities that N.E5
   `same_scheme` takes as inputs, `⟨v²⟩ = (2/(d−2))T` and `⟨l_ε²⟩ = ((d−4)/(d−2))T` for
   `D.integral (2 − 2ε) 2`, both against the repaired definition (see B3). Work item 2 is in progress in G's `termEvalD` (#24) and M's
   `uvSubtraction` (#22).
   *Scope (project lead, 2026-12-04, PR #28):* on the good class only (integrands with a stable
   radius, `radialDimReg_eq_lebesgue_of_good`), plus stable radii for the `r = 2` families on the
   one-loop R.15 path; full P0a.4 / P0b deferred until after P5.1. See the B3 decision.

## B12 — R.15 `F_eq_remainder_add_regionTerms` is probably false as stated — DECIDED 2026-12-03, restated

*Found in review, 2026-12-02. Affects:* R.15, P5.1.

1. It has no integrability hypothesis and holds for all `Q > 0`, but `∫ regionRemainder` is
   Lebesgue's junk `0` when the remainder is not integrable. Integrability is only available from
   H5 `integrable`, and only eventually in `Q`. Proposed statement: add `hLR`, `hPC` and conclude
   `∀ᶠ Q in atTop, F … = …` (enough for P5.1).
2. Scheme mismatch: `F` uses the MS-bar counterterms `ren.ct` in dim reg, while `disIntegrand`
   [G.35] uses integrand-level subtractions that, per its own docstring, "differ from MS-bar by a
   finite renormalization". Then `F − ∑∫(4-d integrand)` is a finite constant times lower-order
   graphs (e.g. `δZ₂ ×` handbag at `k = 2`), and R.15 fails unless (i) `regionTermValue` uses the
   same integrand-level subtraction and `F` is restated accordingly, or (ii) the finite
   differences cancel in the graph sum (Ward identity `Z₁ = Z₂` for the EM vertex) — which must
   then be a stated and proved lemma, and depends on how G.35 subtracts massless self-energies
   (zero-momentum subtraction is IR divergent for massless lines).

*Agent M report, 2026-12-03 (`NOTES/report-agent-M-B12.md`):* item 1 confirmed; fixed statement
drafted (`hLR`, `hPC`, `x : Ioo 0 1`, `∀ᶠ Q in atTop`, `Tendsto` form) and P5.1's plan checked in
Lean ([P5.1a] `oneLoop_bound_of_R15_P4_P3`). Item 2 confirmed: vertex vs. internal self-energy cancels by Ward only for
Ward-compatible subtractions, and a finite field renormalization of the target legs (`−c_Σ H`)
remains inside R.15 unless the subtraction is tuned to MS-bar (recommended option (iii)). Found
B16 (missing current counterterm), which blocks every option.

*Decision (project lead, 2026-12-03): fixed R.15 approved, option (iii).* Done: R.15 restated
(`hLR`, `hPC`, `x : Ioo 0 1`, `∀ᶠ Q in atTop`, `Tendsto` form); G.35 docstring specifies the tuned
fixed-`l⁺` transverse subtractions (instantaneous terms dropped, counterterm graphs `↦ 0`); P4.d1
docstring says `regionTermValue` is built from the same integrand. [P5.1a] proves the per-instance
P5.1 bound from R.15 and P4. Still open: the closed-form constants `B_γ/A_γ` (vertex, quark
self-energy), the scheme lemma `∑_Γ (disGraphValue − DR[disIntegrand]) → 0` (needs G.34,
G.35 and their `d`-dimensional extension), and B12.5 (cut-line convention, H5 per sum of cuts).
Q-M3 decided (lead, 2026-12-03): `d`-dimensional Dirac algebra in the subtraction terms (a
choice, marked in the G.35 docstring).

*Plan for the next PR (project lead, 2026-12-03):* (1) the closed-form constants `B_γ/A_γ` in
`d`-dimensional Dirac algebra; (2) the scheme lemma; (3) the proofs of R.15 and W.1b (after G.34,
G.35); then (4) B12.5, moved forward from phase T: the real-target cut-line convention for G.34 and
G.35 (self-energy and counterterm insertions on the cut quark line), and whether H5 `integrable` is
stated per sum of cuts of each forward graph. W.1b depends on the cut-line convention, so it is
settled together with (3) if needed.

*B12.5, H5 per sum of cuts: SETTLED (project lead, 2026-12-04, B21 condition 1, option (A)).* H5
`integrable` and the remainder are stated per sum of cuts of each forward graph. (The cut-line
convention part of B12.5 is unchanged by this.)

## B16 — no counterterm for the EM current: `FiniteFor` fails at k = 2 with MS-bar `ctQuark` — DECIDED 2026-12-03 (F1), done

*Found by Agent M, 2026-12-03 (`NOTES/report-agent-M-B12.md` §2.2). Affects:* [G.6] `VertexKind`,
[G.34], H1 `FiniteFor`, R.15, P5.1, P5.F, P5.

`j^μ = Z₂ ψ̄γ^μψ` in renormalized fields, so the current vertex needs the counterterm `δ₂` (Ward
`Z₁ = Z₂`). No such vertex kind exists. Per side of the `k = 2` quark handbag: vertex UV `−δ₂ H`,
self-energy on the target leg `+δ₂ H`, `ctQuark` on that leg `−δ₂ H`: net `−δ₂ H`. So `disSum` at
`k = 2` has the pole `−2δ₂ H = 2C_F S_ε H/ε`, and `FiniteFor T` is false for MS-bar `ctQuark` and
every target with a nonzero handbag. Other `ctQuark` values could repair `k = 2` but most likely not
`k = 4` (not checked), so the main theorems are probably vacuous for such targets. Options (Q-M1):
F1 `ctCurrent f j` vertex kind (recommended), F2 a `Z₂` factor in G.34, F3 bare fields.

*Note (project lead, 2026-12-03):* in a massless on-shell calculation the one-loop QCD correction to
the `qqγ` vertex has no UV divergence left: the vertex UV pole cancels against the scaleless
external-leg self-energies, and neither `δ₁^γ` nor `δ₂` is included (`Z_j = Z₁/Z₂ = 1`). B16 is
therefore a bookkeeping mismatch, not a physical divergence: the project includes `δ₂` (`ctQuark`,
the Q-G1 leg factor) without its partner `δ₁^γ`.

*Decision (project lead, 2026-12-03): F1*, to prepare for massive quarks and off-shell legs. Done:
new vertex kind `ctCurrent f j` ([G.6]; signature `{quark f, antiquark f}`, `gPower = 2j`,
`ctOrder = some j`), new [G.9a] `VertexKind.photonFlavor`; [G.20] `IsDIS.currents`, [G.21]
`IsPDF.no_current` and [RG.5] `IsRegion.current_not_mem` now refer to photon vertices (current or
its counterterm). H2 `Valid.ct_msbar` covers `ctCurrent` unchanged. Still open: the one-loop Ward
lemma `ct (ctCurrent f 1) = ct (ctQuark f 1)` (from `FiniteFor` and R.4), once G.34 exists.

*One-loop Ward lemma: not derivable from one-loop finiteness (Agent M, 2026-12-03; stopped, lead
asked).* Write `c := ct (ctQuark f 1)`, `c_γ := ct (ctCurrent f 1)`, `δ₂ᵗ` the true MS-bar value.
With renormalized-field LSZ on the cut line (residue `1 − c`, massless), the `ε`-poles of the
`k = 2` quark-handbag sum, per flavor, are
`[2(c_γ − c) − (c − δ₂ᵗ)] · H_f`:
- the two current vertices with their counterterms give `2(c_γ − δ₂ᵗ)`;
- the two target-leg self-energies with their `ctQuark` give `2(δ₂ᵗ − c)`;
- the cut line gives `−c`, and the remaining IR poles (real emission, vertex IR) give `+δ₂ᵗ`.
`FiniteFor` at `k = 2` therefore pins only the combination `2(c_γ − c) = c − δ₂ᵗ`, not
`c_γ = c`. The free direction is exactly the field renormalization of the quark legs of `T`. The
one-loop PDF finiteness does not help, because `Z⁽¹⁾` absorbs `c`. With other cut-line conventions
the combination changes but stays a single equation. So `ct (ctCurrent f 1) = ct (ctQuark f 1)`
follows only from higher-order finiteness (`k = 4`: internal self-energy subdivergences pin `c`;
not checked) or from an added assumption. Options: (a) prove it from `FiniteFor` at `k = 4` (two
loops, outside phase C); (b) add the Ward identity `ct (ctCurrent f j) = ct (ctQuark f j)` as a
clause of H2 `Valid` (it is a theorem of the renormalized theory, assumed like the rest of H2);
(c) define the one-loop counterterms intrinsically as pole parts of the off-shell quark self-energy
and the off-shell vertex, prove `Λ^μ(p, p) = −∂Σ/∂p_μ` at integrand level, and conclude with R.4,
which needs H2 to say that `ren.ct` equals those pole parts. The same freedom also leaves
`c` itself unpinned at one loop, so the B12 option (iii) tuning should be stated relative to `δ₂ᵗ`.

*Decision (project lead, 2026-12-03): add the self-energy finiteness to H1.* Mass counterterm
deferred. Done: [G.34a] `quarkSelfEnergy` (TODO-def: one-loop renormalized off-shell quark
self-energy, coefficient of `p̸`, `p² < 0`); [H1.fin] `FiniteFor` gains `se_finite` (target
independent); `DISFact/Ward/CurrentWard.lean`: [W.0] `S_ε → 1`, [W.1a] a pure pole with a finite
limit vanishes near `0` (proved), [W.1b] `disSum_two_eq_wardPole` (TODO, needs G.34: the `k = 2`
DIS sum of a flavor-`f` target is `κ (c_γ − c) F⁽⁰⁾` plus a part with a limit, `κ ≠ 0`), and
[W.1] `ct_ctCurrent_eq_ctQuark` (proved from W.1a, W.1b and `dis_finite`; holds on a punctured
neighbourhood of `0`, for a flavor-`f` target with `F⁽⁰⁾ ≠ 0` somewhere).

## B13 — minor: junk values in `accuracyWeight` at `λ* = 0`

`accuracyWeight m a b 0 Q = min (0^a) ((m/0)^b) = 0`, because Lean sets `m / 0 = 0`; physically
`(m/λ*)^b → ∞` there. H5 `hard` therefore demands `regionRemainder = 0` on `{λ* = 0}`. Harmless iff
that set is `cutMeasure`-null, which depends on the TODO-defs `regionScale` and `cutMeasure`.
Suggest either a lemma "`{λ* = 0}` is null" once those are filled, or define the weight with an
explicit `if λ = 0 then 1`-style convention.

**Decision (project lead, 2026-12-04): nullness lemma, H5 unchanged.** `cutMeasure` is now
`volume` (#14). Whoever fills [RG.12] `regionScale` (TODO-def, #11) also proves that `{λ* = 0}` is
`volume`-null, which makes the junk value harmless. `accuracyWeight` is not changed.

## B14 — `DiracTraceRules` has a model only at `d = 4` — RESOLVED 2026-12-03 (archived: NOTES/archive/blockers-decided.md)

## B15 — O1: non-pinch zeros of the light-front real-target integrand at one loop — DECIDED 2026-12-03: contour deformation (b′), REVISIT

*Found by Agent G, 2026-12-03 (`NOTES/report-agent-G-O1.md` §2, §6). Affects:* `design-lightfront.md`
§4 (O1), [G.35] `disIntegrand`, H4/H5 in light-front form.

Phase C is clean (outcome (i)): every one-loop residue-evaluated denominator is
`α(|l_T − c|² + μ − i0)` with `μ = x_i x_j Δ²/(Δ⁺)² ≥ 0`. But `μ < 0` (a non-pinch ring zero)
occurs exactly when an external invariant `Δ²` of the loop is timelike. H3 allows target legs with
`k² > 0`, so the real-target vertex and target-leg self-energy have such zeros. Across the ring
the integrand behaves like `1/t`, which is not absolutely integrable, so pointwise H4/H5 bounds
cannot hold in `L¹` there. Option (a) of O1 (combine cuts) does not cancel them: they are
target-side intermediate states. Multi-leg blobs add the eikonal pole at `k₂⁺ = 0`. Options:
(b) of O1 (`i0 = η > 0`, H4/H5 uniform in `η`), possibly with a regularity clause in H3; or keep the
light-front `disIntegrand` to phase C until phase T starts. Nothing in phase C is blocked.

**Decision (lead, 2026-12-03): phase C first.** The light-front `disIntegrand`/`disGraphValue`
machinery is built for phase C (on-shell collinear target legs, `r = 0`). The choice between option
(b) (finite `η`, uniform statements) and alternatives is deferred to the start of phase T. (Superseded
by the decision for (b′) below.)

**Vacuity risk for P5.1 (project lead's review of PR #5, 2026-12-03; wording corrected).** H4 and
H5 (`LeadingRegions.InclusiveDIS`, `ApproximatorBounds`) are hypotheses **per target** in P5.1. For
a target `T` whose amplitude is nonzero on timelike legs (`k² > 0`, allowed by H3), the ring zeros
make the real-contour `disIntegrand` behave like `1/t` across a hypersurface of the loop
variables. Target-leg momenta are loop variables (`handbag_loops`), so the hypersurface lies in
the integration domain. Then H5 `integrable` fails, so H4/H5 are **unsatisfiable** for such `T`,
and P5.1 says nothing about them. That includes the H3.1 witness `gaussTarget`, which is nonzero
at `k⁻ > 0`, small `k_T`. Combining cuts does **not** remove these zeros: the cuts that would
contain them put both currents on one side, so they are not DIS cuts.

**Why a finite `i0 = η` with bounds uniform in `η` (option (b) as first stated) does not work.**
Near the ring the integrand is `g/(t − iη)` with `g ≠ 0` generically, and
`∫ |g|/|t − iη| dt ≈ 2|g| log(1/η)`. H5 gives `|remainder| ≤ 2C min((λ*/Q)^a, (m/λ*)^b) E`, so
no envelope can have `∫ w E` bounded uniformly in `η`. The remainder keeps the ring: the ring
sits at `l_T² = |μ| ~ m²`, in the collinear region, where the collinear approximator keeps the
collinear propagators exact, so its coefficient is `O((λ/Q)^a)` but not zero (hand argument).
The **signed** integral has a finite `η → 0` limit (principal value plus `iπδ`); only pointwise
absolute bounds fail.

**Decision (project lead, 2026-12-03): option (b′), contour deformation (Collins's method).
Marked REVISIT.**
- `disIntegrand` [G.35] is the integrand on a **deformed contour**. Near each non-pinch ring
  zero, the internal (non-target) loop's transverse variable is moved into the complex plane on
  the side fixed by the Feynman `i0`. At one loop this is one variable, `u = |l_T − c|²`, with a
  detour around `u = |μ|`. Target-leg momenta stay real, so H3 needs no regularity clause.
- The deformation vanishes at pinch surfaces and shrinks with the ring as `k² → 0⁺`, where the
  ring closes onto the collinear pinch `l_T = c`.
- The deformed integrand, Jacobian included, is a function of the **real** loop variables,
  integrated against `cutMeasure Γ = volume`. So H3, H4, H5, P3 and the main theorems keep their
  form; only the body of the TODO-def `disIntegrand` is affected.
- On the R.15 path, the deformed integral equals the `η → 0` limit of the real-contour integral
  (equivalently, the `i0` value used by `disGraphValue`) by Cauchy's theorem in `u`. Mathlib has
  Cauchy's theorem for rectangles, so a rectangle detour suffices. New lemma, to be added with
  `disIntegrand`.
- Approximators act on the deformed integrand, using the same deformation for `Γ` and every
  `C_R Γ`, so the subtraction identity (P2) is unchanged.

**REVISIT (project lead, 2026-12-03).** Points to look at again:
- whether a deformation exists that keeps the H5 bounds uniform as `k² → 0⁺`;
- multi-leg blobs: the eikonal pole at `k₂⁺ = 0`; together with the `1/|k⁺|` per target leg that
  H3's decay allows since 2026-12-03 (condition 4 option (b), `NOTES/questions.md` Q-H3-decay);
- phase T;
- alternatively, (a): restrict H3 to legs with `k² ≤ 0` (needs a new witness in place of
  `gaussTarget`).

**P5.V and B15 (project lead, 2026-12-04).** The H3.1 witness `gaussQuarkTarget` [H3.1.d3] has
the support of `gaussTarget`, including timelike legs (`k⁻ > 0`, small `k_T`), so the H4/H5 clause
of P5.V `oneLoop_hypotheses_nonvacuous` would depend on (b′) for it. Decision (item 9 of the
2026-12-04 review, see B17): P5.V uses a **spacelike witness** instead, a variant supported on
`k⁻ ≤ 0` (so `k² ≤ 0` for `k⁺ > 0`). Then every one-loop external invariant is spacelike or
lightlike, there is no ring, and P5.V does not depend on (b′). (b′) stays the decision for the
general class of targets in P5.1; the REVISIT points above stand, for phase T.

"Phase C first" remains the plan for building the machinery.

## B17 — `i0` limit of E1 products when the real parts `Bᵢ` have mixed signs (Agent J2, 2026-12-03) — PHASE T

**Status:** parked until **phase T** (project lead, 2026-12-03). Not a statement problem: nothing
is `sorry`, the case is simply not stated.

**Lead's answer (2026-12-03):** not needed in phase C. Agent G's O1 analysis (PR #5) shows that
every complex mass in the phase-C one-loop graphs is `≥ 0`, so the `i0` limit is trivial at one
loop. Mixed signs can arise only in phase T.

**What is proved** (`DISFact/DimReg/FeynmanE1Limit.lean`):
- [P0.FP.E16]: at `r = 0`, for E1 masses (`Im μᵢ < 0` or `μᵢ > 0`), the product formula
  `π^{s/2} Γ((s+a)/2)/Γ(s/2) · Γ(Σb − (s+a)/2)/∏Γ(bᵢ) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{(s+a)/2−Σb}`
  holds at every `s` off the poles of `Γ((s+a)/2)` and `Γ(Σb − (s+a)/2)`. This set does not
  depend on the masses.
- [P0.FP.E18]: the `i0` limit `μᵢ = Bᵢ − iη`, `η → 0⁺` (E1(b)) exists at every such `s` when all
  `Bᵢ > 0` or all `Bᵢ < 0`. The value is the same formula with `(Σ xᵢBᵢ − i0)^w`.

**What is missing:** mixed signs, for example a bubble below and above threshold with
`B₀ < 0 < B₁`. Then `Δ(x) = Σ xᵢBᵢ` vanishes on a hyperplane inside the simplex, and the limit of
`∫ w(x) (Δ(x) − iη)^W dx` is the distribution `(Δ − i0)^W` integrated against the weight. That
distribution is entire in `W` (Gel'fand–Shilov), but
- dominated convergence works only for `Re W > −1`, and even that needs integrability of
  `|Δ|^{Re W}` near a hyperplane in the simplex, which is not yet formalized;
- at the physical point `W` is typically `−1 − ε` (bubble: `W = s/2 − 2`, `s = 2 − 2ε`), so the
  continuation in `W` is needed. Integration by parts along a direction in which `Δ` is linear
  raises `W` by one, but it creates boundary terms on the simplex faces.

**Possible routes:**
1. One-dimensional first (the bubble): deform the `t`-contour of `∫₀¹ … (tB₀ + (1−t)B₁ − iη)^W dt`
   away from the zero `t*`, then take uniform convergence. Mathlib has Cauchy's theorem for
   rectangles, so use a rectangular detour around `t*`.
2. Gel'fand–Shilov: write `(x − i0)^W` via `x_+^W` and `x_-^W` with `e^{−iπW}`, and continue
   `x_±^W` in `W` with the endpoint machinery of P0.E2 (`endpointDR`), splitting the `t`-integral
   at `t*`.

**P5.V (project lead, 2026-12-04).** B17 would lie on the P5.V path for the H3.1 witness
`gaussQuarkTarget`: its timelike legs give mixed-sign masses in the `FiniteFor 2` clause. Decision:
P5.V uses a spacelike witness, a variant of `gaussQuarkTarget` supported on `k⁻ ≤ 0` (`k² ≤ 0`),
so every one-loop mass is `≥ 0` and P0.FP.E18 applies. It needs its own H3 proof (support, decay,
Hölder): a momentum cutoff is outside [H3.2] `mulWeight`. H3 and the statement of P5.V are
unchanged; `gaussQuarkTarget` stays the H3.1 witness. B17 itself stays parked until phase T.


*Phase-T check of the vertex constant (#13 decision 3; Agent M, 2026-12-03,
`NOTES/report-agent-M-phaseT-vertex.md`):* a single scalar `μ_V` fails for real targets. The
`l⁺`-integrated UV coefficient is
`½(1 − ε)γ^μ_∥ + ½(1 − 2ε)γ^μ_⊥ + ε(K⁻/k⁺)n̄^μγ⁺`, which is covariant at `ε = 0` only. Exact phase C
(`K⁺ = 0`) misses a zero mode, so `μ_V² = μ_r² e²` applies only to that integrand. Option (iii′),
a generic finite compensator `−∂_ε ā_ε · b(l_T²)` at `μ = μ_r` ([G.35s.5], proved), was
**adopted by the project lead on 2026-12-04**. The 4-d remainder in H5/R.15 stays as it is (a
`d`-dimensional remainder and a separate finite-renormalization constant were considered and
rejected). The G.35, R.15, [G.35s.d2] and [G.35s.3] docstrings are amended (wording only, PR #22).

## B18 — RG.11 `approx` cannot act on traced scalar integrands; P4.d1 has no `d`-dimensional integrand to act on (Agent I, 2026-12-03) — DECIDED 2026-12-03: S1

*Found by Agent I while starting RG.11, RG.12 and P4.d1 (wave 3). Affects:* [RG.11] `approx`
(its type), [RG.12] `regionScale`, [RG.13]–[RG.15c] (`regionTerm`, `regionBefore`,
`regionRemainder`, `collinearSubtracted`, `maximalTerms`), [P4.d1] `regionTermValue`, the
one-loop subtraction identity claimed in the P4.d1 docstring, and P1 (`WardIdentity.lean`).
No statement has been changed. Nothing is `sorry`ed beyond what was already there.

**1. The type of RG.11 does not hold the information the approximator needs.**
`approx T Γ R x Q : Integrand Γ →ₗ[ℂ] Integrand Γ`, with `Integrand Γ = LoopMomenta Γ → ℂ` the
*projected and traced* integrand ("scalar integrands early", blueprint design choices). The
collinear approximator `T_R` (Q13, `design-lightfront.md` §5) acts on the factorized form
`A_R ⊗ H_R` of the graph *before* the Dirac/color contraction at the `A(R)`–`H(R)` interface:
- `k ↦ k̂ = (k⁺, 0, 0_T)` in `H_R` only; `A_R` (including `T.amp`) keeps the exact `k`;
- the projector `γ⁺γ⁻/4` (resp. `γ⁻γ⁺/4`) is inserted between `A_R` and `H_R`;
- the `A⁺` gluons get `g^{μν} → k^μ n^ν/(k·n)` between `A_R` and `H_R`.

None of this is a function of the scalar `f(ℓ) = Σ_{indices} A_R(ℓ)·H_R(ℓ)`. Minimal example of
the momentum part alone: `f = a·h` with `a = g(k_T), h = 1`, and with `a = 1, h = g(k_T)`, is the
same function, but `T_R` gives `g(k_T)` in the first case and `g(0)` in the second. The spinor and
K-gluon parts need the open indices at the interface, which the trace has summed. Since `approx`
receives `T` and `Γ`, it could compute `T_R` of `disIntegrand` itself from the Feynman rules, but as
a linear map it must act on every integrand. A body of this type would either ignore its
docstring or be a basis-choice hack that agrees with `T_R` only on `disIntegrand`. The recursion of [RG.13]
`C_R Γ = T_R(Γ − Σ_{R'<R} C_{R'} Γ)` makes this worse: `T_R` must act on `C_{R'} Γ`, which is
again only meaningful in factorized form (`A(R) ⊆ A(R')`, so `T_R` re-splits `C_{R'}Γ` along
`R`).

**2. P4.d1 needs a `d`-dimensional integrand and a dim-reg functional on `LoopMomenta Γ`;
neither exists.** The P4.d1 docstring says `regionTermValue` is "`DR` of `C_R Γ` built from the
`d`-dimensional extension of `disIntegrand`", and that `Σ_R regionTermValue + DR[remainder] =
DR[disIntegrand]`. But `disIntegrand` [G.35] is 4-dimensional (`Integrand Γ`, on `ℝ × ℝ²` per
loop), and the dim-reg value in G's plan (wave 3, G item 2) is an *iterated* functional — `l⁻`
by residues or the cut `δ⁺`, `l_T` by `radialDimReg`, `l⁺` with endpoints continued in `ε` (E2)
— with `d`-dimensional Dirac algebra in the numerators (Q-M3), so the integrand itself depends
on `ε`. There is no Lean object for "the `d`-dimensional integrand of `Γ`" nor for "`DR` on
integrands of `Γ`". Also, the MS-bar PDF counterterm "inside the approximator" (Collins
§10.1.4) multiplies the *hard part* of the region term by `Z⁽¹⁾`, which is again a factorized
object (`(Z ⊗ H_R)`), not a function of the scalar integrand.

**3. RG.12 needs a momentum routing.** `regionScale` is a maximum over the propagators with an
end in `A(R)` of `√(|k⁻|P⁺ + k_T²)`, with `k` the line momentum as a function of `ℓ` (`k⁻` the
on-shell or residue value). No routing (line momenta as functions of `ℓ`) is defined yet
(`NOTES/agent-D.md` §4.1 proposes `MomentumRouting Γ`); G.35 needs the same object. The residue
value of `k⁻` on a virtual line also depends on which pole G's residue formula picks (G.35b),
i.e. on G's conventions.

**Options (for the lead).**
- **(S1, recommended) Structured integrands.** Introduce `GraphExpr Γ` (TODO-def, owned with G):
  formal `ℂ`-linear combinations of *factorized* integrand terms (Feynman-rule data per vertex
  and line, before contraction and before the `k⁻` integrals), with a linear evaluation map
  `eval : GraphExpr Γ →ₗ[ℂ] Integrand Γ` (contract, trace, project with `P_i`, do the `k⁻`
  integrals — exactly what G.35 does), and a lift `disExpr` with `eval disExpr = disIntegrand`.
  Change RG.11 to `approx T Γ R x Q : GraphExpr Γ →ₗ[ℂ] GraphExpr Γ` (old → new type), defined
  on factorized terms by the three rules above and extended linearly. RG.13–RG.15b become
  `eval (Subtraction.… approx disExpr …)`; their types (`Integrand Γ`), RG.15c, H4, H5, P3 and
  every statement that uses them keep their form (P3's proof needs `map_sub`/`map_sum` for
  `eval`). The `d`-dimensional value is a second evaluation `evalD : GraphExpr Γ →ₗ[ℂ] (ℂ → ℂ)`
  (`d`-dimensional numerators, G's iterated functional), and G.34 = `evalD disExpr` (+ the
  `ctCurrent`/`ctQuark` graphs). Then P4.d1 = `evalD (C_R)` minus the PDF-counterterm term built
  from the same `GraphExpr`, and the one-loop subtraction identity is linearity of `evalD` plus
  P2.
- **(S2) Chain-indexed approximated integrands.** Drop RG.11 as a linear map. Define, from Feynman
  rules, the integrand `T_{R_k}⋯T_{R_1}Γ` of each strict chain of regions directly
  (`chainIntegrand T Γ l : Integrand Γ`, plus a `d`-dimensional version), and define
  `C_R Γ := Σ_{chains to R} (−1)^{k+1} chainIntegrand` (the form of [P2.4]). Fewer new types, but
  RG.11, RG.13, RG.14 and the P3 instantiation (which uses `approx … .toAddMonoidHom`) change
  form, and the recursion (P2.1) is no longer definitional.
- **(S3) Keep the type, define `approx` only on the span of graph integrands** via a chosen
  complement. Not recommended: the result depends on the choice off `disIntegrand`, and the
  docstring's meaning (projection, K-gluon) is not expressed.

**Coordination.** S1 and S2 both need G's factorized Feynman-rule data (G.35 internals) and a
momentum routing; S1 also needs G.34 to be defined as `evalD` of the same expression. Asked the
orchestrator (2026-12-03) whether G or I owns `GraphExpr`/routing, and for the lead's choice.

*Decision (project lead, 2026-12-03, relayed by the orchestrator): S1 approved.* G owns
`GraphExpr Γ`, `eval`, `evalD` and `MomentumRouting` and lands that API first. Approved changes for
Agent I: [RG.11] type `Integrand Γ →ₗ[ℂ] Integrand Γ` → `GraphExpr Γ →ₗ[ℂ] GraphExpr Γ`;
[RG.13]–[RG.15b] bodies become `eval (… approx … disExpr …)`, with their `Integrand Γ` types,
RG.15c, H4, H5 and P3 statements unchanged; [P4.d1] body = `evalD (C_R Γ)` minus the PDF
counterterm term; the one-loop subtraction identity follows from linearity of `evalD` and P2
([I.1], [I.2]). Agent I writes against the interface agreed with G
(`NOTES/interface-graphexpr.md`) and does not define `GraphExpr`.

*Implemented (Agent I, 2026-12-03, branch `agent-i-approx`, on G's API from PR #14):* [RG.11]
`approx` = linear extension of `approxTerm` (momentum projection on the inflow loops, K-gluons on
sides with a quark, and the TODO-def `partonProj` (now `addPair`, with the Q-I8 sum over choices in `approxTerm`) for the Q-I4/Q-I5 projections, which waits for
G's pair insertion); [RG.12] `regionScale` from the routing, with on-shell `k⁻` (Q-I7);
[RG.13]–[RG.15] through `eval`; RG.15c and P3 re-proved ([I.4]); [P4.d1] = `evalD (C_R)` minus
the TODO-def `regionPdfCt`; the per-graph identity [P4.d1.3] is proved from [I.2] and the TODO
[P4.d1.2] (the PDF counterterms cancel over the regions).

## B19 — real target: final-state singularities lie inside the target-leg integral — DECIDED 2026-12-03: option (A), H3 Hölder clause (PR #18); REVISIT (B)

*Found by Agent M, 2026-12-03 (`NOTES/report-agent-M-B12-constants.md` §2.2). Affects:* G.34, G.35,
H5 `integrable`, R.15 for real targets (phase T).

For a real target, `K = k + q` and the target-leg momentum `k` is integrated as an ordinary
4-dimensional Lebesgue integral against `T.amp`. Born and virtual graphs sit on `δ⁺(K²)`; real
emission has the final-state singularity `(K²)^{−1−ε}` at `K² → 0`, an interior point of the
target-leg domain. Their sum is a plus distribution in the target-leg variable:
- G.34 needs an `ε`-continuation of a target-leg integral, excluded by the 2026-12-02 decision,
  and regularity of `T.amp` at `K² = 0`, which H3 does not give;
- in 4 dimensions (G.35/H5) the sum is not a function; `integrable` fails per graph and also per
  sum of cuts at fixed light-front variables (the cuts have different supports in `k`).
Options: (A) a Hölder-regularity clause in H3 plus a final-state momentum mapping (integrand-level
plus prescription), with H5 stated per sum of cuts — recommended; (B) Collins' uncut forward
amplitude with the final-state contour deformed (as B15 (b′)), `F` as a discontinuity;
(C) defer real targets. Phase C (partonic) is unaffected.

*Decision (project lead, 2026-12-03): option (A)* (`NOTES/questions.md` Q-B19; implemented in
PR #18: `CollinearScaling.holder` with `decayWeight`, `collinearDist`, `InteriorConserving`;
`gaussTarget` re-proved). It supersedes an earlier "moved to phase T". REVISIT (B): Collins's
locally averaged statement (§11.2.1) on the uncut amplitude, for non-smooth targets and `x → 1`.
*Reviewed (project lead, 2026-12-04):* (B) stays parked until phase T, or earlier if a
target that is not smooth or the `x → 1` endpoint becomes a goal. (A) is unchanged.

*One exponent suffices at one loop (Agent M, 2026-12-03):* near `K² → 0` the summed cuts are at
worst `[ln^m(K²)/K²]₊` (soft and collinear coincide: one pole times logs, no higher power). With
`collinearDist` linear in `Δk⁺` and `K²` linear in `Δk⁺`, `holder` gives
`|T(k) − T(k̂)| ≲ (K²)^α`, and `∫₀ t^{α−1}|ln t|^m dt < ∞` for every `α > 0`. The `ε`-continued
target-leg integral (G.34) is analytic for `Re ε < α`, which contains `ε = 0`. The mapping
`k → k̂` (change `k⁺` only, so that `K̂² = 0`) keeps momentum conservation and, for `x` in the
interior, the margin of `InteriorConserving`.

## B20 — Q3 and Q8 double-count `S_ε`: MS-bar counterterms of the form `S_ε` × pole give non-MS-bar finite parts (Agent H, 2026-12-03) — DECIDED 2026-12-03: option (a)

*Found by Agent H while checking `C⁽¹⁾_{2,q}` against the textbook (oracle
`scripts/oracle/real_qg.py`). Affects:* H2 `MSbarScheme.Valid` (`ct_msbar`, `Z_msbar`), Q3, Q8,
[G.34a.4]/[G.34a.5] (the forced value of `ct (ctQuark f 1)`), the textbook checks of G.37/G.38,
`docs/paper-notes/scheme-conversion.md` §1. No statement has been changed.

**The issue.** Q3 puts `S_ε` into the bare coupling, `g₀² = μ^{2ε} S_ε^{−1} Z_α a_s(μ)`. Then every
one-loop graph value carries `(4π)^ε/S_ε = Γ(1 − ε)`, and its poles come out as *pure* poles,
`c/ε + finite` with no `ln 4π − γ_E` (e.g. [G.34a.3]: `A(ε)Γ(ε)` with `A(0) = −C_F`; [G.37.V7]).
Q8 and H2 (`Valid.ct_msbar`, `Valid.Z_msbar`) then require every order-`j` counterterm and
`Z^{(j)}` to be `S_ε^j` × pure pole, i.e. `c (1/ε + ln 4π − γ_E + O(ε))`. Finiteness still holds
(the pole parts match), but the finite parts are shifted by `(ln 4π − γ_E)` × (pole coefficient):
the scheme is MS-bar at a rescaled scale `μ² → μ² · 4π e^{−γ_E}`, not MS-bar. In the textbook
convention one uses *either* `g₀ = μ^ε Z_g g` with counterterms `S_ε` × pole, *or*
`g₀ = μ^ε S_ε^{−1/2} Z_g g` with pure-pole counterterms, not both. The claim in
`scheme-conversion.md` §1 that the two forms are "equivalent" holds for the first pairing, not for
the combination used here.

**Evidence.**
- [G.34a.5] (proved): under H2 and `se_finite`, `ct (ctQuark f 1) = −ξ C_F S_ε/ε` near `0`. The
  renormalized self-energy then has finite part shifted by `ξ C_F (ln 4π − γ_E)` from standard
  MS-bar.
- Oracle `scripts/oracle/real_qg.py`, exact in `ε`, Mellin moments `N = 2, 3`:
  - real `γ*q → qg` plus the virtual graphs (`2F_V`, Lean [G.37.V7]);
  - poles cancel against `f⁽¹⁾ = −P_qq/ε` in both readings.
  - With `Z⁽¹⁾ = S_ε × pole` (Q8 as decided), `C⁽¹⁾_{2,q}(N) − textbook(N) = (ln 4π − γ_E) P_qq(N)`,
    checked to 15 digits.
  - With pure-pole `Z⁽¹⁾`, `C⁽¹⁾_{2,q}` equals the textbook (ESW (4.80), `a_s` normalization) to
    15 digits.

**Options (for the lead).**
- **(a)** Keep Q8 (`S_ε` × pole in H2) and drop `S_ε^{−1/2}` from the bare coupling in Q3:
  `g₀ = μ^ε Z_g g`. The graph-value helper `FR.couplingSqFactor` becomes `μ^{2ε}` (one-line
  change, [H.1]). H2 is unchanged.
- **(b)** Keep Q3 and change H2 to pure poles (`ct k` itself `IsPurePoleNear`, no `S_ε^j`). This
  changes an approved statement (`Valid`).
- **(c)** Keep both and accept a non-MS-bar scheme: then the textbook checks must compare with
  `C_text + (ln 4π − γ_E) P ⊗ C⁽⁰⁾`, and the scheme should not be called MS-bar.

Recommendation: (a). It touches only the TODO-def graph-value normalization (my helper [H.1]), not
an approved statement, and makes the Q8 docstrings literally true. G.34a's statements ([G.34a.4],
[G.34a.5]) stay as they are, and the proofs only need `A(0) = −C_F` (unchanged) and `S_ε → 1`.

*Decision (project lead, 2026-12-03): option (a).* The bare coupling is `g₀ = μ^ε Z_g(a_s(μ), ε) g(μ)`
(Q3 amended); H2 and Q8 are unchanged (counterterms and `Z^{(j)}` are `S_ε^j` × pure pole). Done
(Agent H, PR #12): [H.1] `FR.couplingSqFactor` is `μ^{2ε}` (was `μ^{2ε}/S_ε`); [H.7]
`oneLoop_norm` and [G.37.V7] restated with `(4π)^ε` in place of `Γ(1 − ε)`; [G.34a.3]–[G.34a.5]
statements unchanged. The oracle `scripts/oracle/real_qg.py` now gives `C⁽¹⁾_{2,q}` equal to the
textbook with `Z⁽¹⁾ = S_ε` × pole.

## B21 — exact `K⁺ = 0` kinematics: the transverse vertex asymptote misses a zero mode (pole) — DECIDED 2026-12-04: option (b); condition 1 → option (A), per sum of cuts (lead, 2026-12-04)

*Found by Agent M, 2026-12-04 (`NOTES/report-agent-M-phaseT-vertex.md` §5), while preparing the
lead's end-to-end check (item 4 of the review of #22). Affects:* region terms built with `T_H` from
`disIntegrand`'s subtractions (P4, P4.d1), and any `K⁺ = 0` use of [G.35s.d8].

For the light-front current vertex, the region `0 < l⁺ < K⁺` contributes to the large-`l_T`
coefficient a term that stays finite as `K⁺ → 0` (a zero mode), **only in the transverse
components** `μ ⊥`. In units where the covariant pole is `½`, it is `+1` (region I) against `−½` (region II).
At exactly `K⁺ = 0`, region I is gone and the transverse asymptote's **pole** has the wrong sign.
The `−g_{μν}` projection in phase C sees only transverse components. The compensator fixes finite
parts, not poles, so `DR[T_H s] ≠ −(MS-bar counterterm)` at `K̂⁺ = 0`.
- **Not affected:** `disIntegrand` (real target, `K⁺ > 0`): R.15's scheme lemma, H5, and
  `uvSubtraction` there.
- **Affected:** region-term hard parts, if their UV subtraction is `T_H` of the real-target
  subtraction (pointwise substitution `k → k̂`, `K̂⁺ = 0`).
Options:
- (a) Keep the zero mode explicitly: `T_H` of the subtraction keeps a `δ(l⁺)` term, the
  `K⁺ → 0` limit in the sense of distributions, with the coefficient computed in closed form.
- (b) Define the UV subtraction of region-term hard parts directly in dim reg as the MS-bar
  counterterm, and prove that the subtraction identity P3.2 still closes, with the difference
  `T_H s − ct` controlled.
- (c) Re-derive which pieces of G's phase-C vertex (the `Γ(−ε) x^{−1−ε}` endpoint term) carry the
  missing UV pole, and subtract at the endpoint as well.
*Decision (project lead, 2026-12-04, comment on PR #22): option (b), conditional.* The UV
subtraction of region-term hard parts is the MS-bar counterterm in dim reg, not `T_H s`. Region
terms are evaluated by `evalD`, which is covariant, so the `K̂⁺ = 0` zero mode does not arise there.
`disIntegrand` (`K⁺ > 0`) keeps `s` with the (iii′) compensator. Owners: M (this record and the
check, with I); I (`approxTerm`/`regionTermExpr` carry `ct`, after the check passes); G (`uvSub` for
`disIntegrand` only). **Conditions (check by M with I, reported on #22):**
1. `T_H(Γ − s)`, or whatever the hard-region remainder contains, is integrable in 4D at the
   `l⁺ → 0` endpoint. If this fails, stop and report: the hard region's treatment of `l⁺ → 0` has
   to be revisited.
2. The pole mismatch `DR[T_H s] + ct` cancels between the region terms and the 4D remainder, i.e.
   P3.2 closes with `T_H s − ct` controlled, so that R.15 and P4 keep their `ε → 0` limits.
*Status of the check (Agent M, 2026-12-04, end of session):* open.
- Condition 1: my preliminary "FAIL" (#22, comment 7410103052) assumed the K-gluon `n^β` at the `H`
  end and is **retracted**. With I's convention (#22, 11:32: `l^μ` at the `H` end, `n^ν` at the `A`
  end, `l` exact), the soft limit of `T_H C_cΓ` is `(n·k̂)/((n·l)(k̂·l))`, which with `n ∥ K̂` in
  phase C equals the eikonal `(K̂·k̂)/((K̂·l)(k̂·l))` of `T_HΓ`. So the leading soft `x⁻¹` cancels
  in `T_H(Γ − C_cΓ)`. What remains to check is subleading-soft integrability at `l⁺ → 0`, the
  projector `(γ⁻/2) … (L_R γ⁺/2 L_L)` and the unprojected `A`–`H` lines, done explicitly with
  I's [RG.11.d8].
- Condition 2: P3.2 under (b) closes iff `DR[T_H(s − C_c s)] → 0` (given `DR[s] − ct → 0` at
  `K⁺ > 0` by (iii′)); this needs the explicit `C_c s` from [RG.11.d8].

*Result of the check (B21 agent, 2026-12-04; `scripts/b21_check.py`, pure Python, < 1 s).*
**Condition 1 fails per graph. The failure is a soft endpoint, not a UV effect and not caused by
option (b) or by `s`.** Work on B21 is stopped here, as the decision requires.
- *Setup.* One-loop vertex graph, regions `R_c` (`A = {T, v1}`) and `R_H` (`A = {T}`), I's
  [RG.11.d8] (quark pair `γ⁻/2 ⊗ γ⁺/2`, K-gluon with `l^μ` at the `H` end, `A`–`H` lines exact).
  Hard kinematics as in B21's premise and Collins: `k̂ = (k⁺, 0, 0_T)`, `K̂ = (0, q⁻, 0_T)` on
  shell; `x = l⁺/k⁺`; integrands after the `l⁻` residue, normalized as H's `vertex_lf.py`.
- *Checks that pass.* `T_HΓ` from explicit Dirac traces equals `vertex_lf.py`'s
  `A/(l_T² + Δ) + B/(l_T²(l_T² + Δ))`, `A = x − 1`, `B = −Q²(1 − x)²`, `Δ = x(1 − x)Q²`. With
  Collins's K-gluon sign, `T_H C_cΓ = −((1 − x)/x)/l_T²` reproduces the collinear limit
  `B/(Δ l_T²)` of `T_HΓ` exactly (with the sign implemented in [GE.E10b]/[GE.E23a] it has the
  opposite sign: B23). H's `vertex_lf.py` oracle passes when re-run.
- *The hard part of the remainder.* With the large-`l_T` subtractions `s = A/(l_T² + μ²)` and
  `s_c = B_c/(l_T² + μ²)` (in phase C there are no degree-0 or odd ray terms; the compensator is
  bounded in `x`),
  `h(x) := ∫d²l_T T_H[(Γ − s) − C_c(Γ − s)] = π (1 − x)²/x · log(μ²/(x(1 − x)Q²))`
  (closed form; numerics agree to 7 digits down to `x = 10⁻⁵`). So `x h(x) ~ π log(1/x)`, and
  `∫₀ h dx` diverges like `log²` at `l⁺ → 0`. The `1/x` is the light-like Wilson line's
  `1/(n·l)` in `C_cΓ`, the `log x` the mismatch between `T_HΓ`'s collinear scale
  `x(1 − x)Q²` and the fixed scale of `s_c`. Without `s` the same term is UV divergent; a
  subtraction scale that does not depend on `l⁺` cannot remove it (one at `x(1 − x)Q²` would move
  the same `log(1/x)/x` into its finite renormalization), and B21's pole mismatch (an `l⁺`-integrated
  statement) plays no role.
- *The full per-graph remainder.* The collinear term at a real target leg (`k² < 0`) is
  `C_cΓ = −((1 − x)/x)/((l_T − x k_T)² + x(1 − x)|k²|)` (checked against traces), so
  `∫d²l_T C_c(Γ − s) = −π (1 − x)/x · log(μ²/(x(1 − x)|k²|))`. The `log(1/x)/x` terms cancel
  between `C_c` and the hard part, leaving `x [C_c + hard] → π log(|k²|/Q²)`. `Γ` (real `K⁺ > 0`)
  matches this `1/x` only for `x ≫ K⁺/k⁺` (Sudakov region); below that `Γ` is cut off (M's
  region-I analysis; per graph `Γ` also has the final-state collinear singularity of B19). So
  `r ≈ π log(Q²/|k²|)/x` for `x ≲ K⁺/k⁺ ~ m²/Q²`: not integrable at `l⁺ → 0` (analytic estimate
  from the two closed forms, `Γ` itself not computed numerically).
- *Where it should cancel.* This is the soft (Sudakov) region of the virtual graph. In inclusive
  DIS it cancels against the real-emission cut at `z → 1` (KLN), i.e. only per sum of cuts, with
  the virtual `l⁺ → 0` endpoint matched to the real one by a mapping. That is B12.5 (H5 per sum of
  cuts) and the mapping of B19 (A), which so far moves only the blob, not the hard factors.
- *Condition 2* is moot per graph while `∫ r` does not exist. For the record, with G's
  implementation of (b) (`termEvalD` gives `0` on `uvSub` terms; counterterm graphs carry `ct`),
  P4.d1.3 gives `∑_R regionTermValue = DR[Γ] + DR[Γ_ct] − DR[r̃] − DR[(1 − T_H)Γ_ct]` with
  `r̃ = (1 − T_H)(Γ − C_cΓ)` (no `s`), so R.15 per graph needs
  `lim_ε (DR[r̃] + DR[(1 − T_H)Γ_ct]) = ∫ r` with `r` the 4-d remainder (with `s`). Given
  `DR[r_d] → ∫ r` for a `d`-extension of `r`, this is
  `lim_ε {DR[s] + DR[Γ_ct] − DR[T_H s] − DR[T_HΓ_ct] − DR[(1 − T_H) s_c]} = 0`; the first pair
  `→ 0` by (iii′), the second pair carries B21's transverse pole mismatch at `K̂⁺ = 0`.
- *The implemented 4-d evaluator does not use `K̂⁺ = 0`* (B24): `momProj` keeps `k⁺` and [GE.E14]
  fixes `k⁻` by the exact cut, so `K̂ = (K⁺, q⁻, 0_T)` with `K⁺ > 0`, off shell. B21's zero mode
  then does not arise in the 4-d `T_H s`, but `C_cΓ` acquires a pole `K⁺/(K⁺ − l⁺)` at `l⁺ = K⁺`
  (`scripts/b21_check.py` part 5), another non-integrable point of the per-graph remainder.

*Options for the lead (condition 1).*
- (A) **Per sum of cuts (recommended).** State H5 `integrable` and the remainder per sum of cuts of
  each forward graph (B12.5), and extend the B19 (A) mapping to the hard region terms so that the
  virtual `l⁺ → 0` endpoint and the real-emission `z → 1` endpoint are compared at the same
  light-front point. Then check the cancellation explicitly (H's `real_qg.py` has the real cut).
  Changes H5's statement; consistent with B19 (A) and B12.5.
- (B) Add a soft region term (an eikonal line along the outgoing quark, Collins's Sudakov-form-
  factor treatment, Ch. 10) so that each graph's remainder is integrable. Departs from Collins's
  DIS proof, which has no soft factor; changes the region set and H4/H5.
- (C) Collins's uncut forward amplitude (B19 (B)): virtual and real cuts are never separated, and
  the final-state singularities are avoided by contour deformation. Largest redesign.
- (D) A non-light-like Wilson-line direction for the K-gluons (regulates `1/(n·l)`). Changes the
  PDF definition away from MS-bar collinear PDFs; not recommended.
Independently of the option: B23 (K-gluon sign) and B24 (hard kinematics) must be fixed first,
since both change the remainder.

*Check (e) (region-terms agent, 2026-12-05): fails, see B29 (no collinear region for the real interference cut).*

*Decision (project lead, 2026-12-04, #22 comment 7412617427): option (A).* H5 `integrable`, and the
remainder, are stated per sum of cuts of each forward graph; this settles B12.5, and the change of
H5's statement is approved by this decision. The B19 (A) mapping (`blobMap`) is extended to the hard
region terms so that the virtual `l⁺ → 0` endpoint lines up with the real `z → 1` endpoint; the
cancellation is checked against `scripts/oracle/real_qg.py`. B21 (b) stands (region-term hard parts
use the MS-bar counterterm in dim reg); condition 2 is checked per sum of cuts. Owners: the
region-terms agent (#22/#11): H5 restatement, mapping extension, cancellation check, then Part B;
the graph-values agent (#24): B23 fix and the evaluator side of B24 (a).

## B23 — the K-gluon numerator has the wrong sign in the evaluator — DECIDED 2026-12-04: fix approved (+ sign); graph-values agent (#24)

*Found by the B21 agent, 2026-12-04 (`scripts/b21_check.py` part 2). Affects:* [GE.E10b] (on
`main`), [GE.E23a] (#24, #11), every `C_R Γ` with a K-gluon, hence the remainder, H5 and P4.

Collins (11.5)–(11.6) and Q13: `g^{μν} = K^{μν} + G^{μν}`, `K^{μν} = k^μ n^ν/(k·n)` (`μ` at `H`),
so the K-gluon line is `−i K^{μν}/(k² + i0)` next to the Feynman `−i g^{μν}/(k² + i0)`. The
evaluator has the Feynman term `s · g^{μν}` with `s = −i/(k² + iη)` (`gluonPropNum`, [N.P2]) but the
K-gluon term `s · (−k^μ n^ν/(n·k))`, i.e. `g → −K`. (`K` is even in `k`, so the orientation of `k`
does not matter.) Check: on the one-loop vertex graph, with `+K` the collinear limit of `T_H C_cΓ`
equals that of `T_HΓ` (`−(1 − x)/(x l_T²)`); with `−K` it is its negative, so `C_c` doubles the
collinear singularity instead of removing it. Fix: drop the minus sign in the two K-gluon branches
of [GE.E10b] and [GE.E23a] and in the docstrings of [GE.11], [GE.E10], [GE.E23a] (and in I's
description on #22, comment of 11:32). This changes a merged definition, so it needs the lead's
approval.

*Decision (project lead, 2026-12-04, #22 comment 7412617427): approved.* The K-gluon approximation
is `g^{μν} → +l^μ n^ν/(n·l)` (Collins (11.5)–(11.6), Q13); the graph-values agent fixes the sign in
[GE.E10b] and [GE.E23a] and their docstrings on #24. *Done on #24* (graph-values agent, e432edb):
both branches now `+k^μ n^ν/(n·k)` (old `−`), docstrings of [GE.E10], [GE.E10b], [GE.E23a] cite B23.

## B24 — hard kinematics of `T_H` in the evaluator: the cut final quark is off shell — DECIDED 2026-12-04: option (a)

*Found by the B21 agent, 2026-12-04 (`scripts/b21_check.py` part 5). Affects:* region terms in
`eval` and `evalD`, B21's premise, P4, H5.

[RG.11.d5] projects a target-leg loop to `k̂ = (k⁺, 0, 0_T)`, keeping `k⁺`, and [GE.E14] fixes `k⁻`
from the cut `δ⁺` of the exact route momentum `K = k + q`. The hard factors then see
`K̂ = k̂ + q = (K⁺, q⁻, 0_T)` with `K⁺ = k⁺ + q⁺ > 0`, off shell by `2K⁺q⁻ ≈ K_T² q⁻/K⁻`. Collins's
`T_H` instead puts the hard final state on shell (`δ((k̂ + q)²)`, i.e. `k̂⁺ = xP⁺`, `K̂⁺ = 0`).
Consequences:
- in `C_cΓ` the Ward identity leaves `K̂²(K̸̂ − l̸̂)/(K̂ − l̂)²`, a pole `K⁺/(K⁺ − l⁺)` at `l⁺ = K⁺`
  that is not integrable (after `η → 0`);
- the hard parts depend on the target through `K⁺`, `k_T`, so the region terms are `C ⊗ f` only
  up to power corrections, while P4 asserts an exact limit;
- B21's zero mode concerns `K̂⁺ = 0` and does not arise in the implemented 4-d `T_H s`.
Options: (a) Collins's hard kinematics: `T_H` evaluates `H` at `K̂⁺ = 0` (on shell), with the
mismatch moved into the blob by the B19 (A) mapping (`blobMap`); (b) keep the exact cut and move
the off-shell effects into the remainder, restating P4 up to power corrections. Recommendation:
(a), which is what B21, P4 and H's oracles assume.

*Decision (project lead, 2026-12-04, #22 comment 7412617427): option (a).* Hard parts are evaluated
at Collins's on-shell hard kinematics `K̂⁺ = 0`; the mismatch with the exact momentum moves into the
target blob through the B19 (A) mapping. P4 is unchanged. Owners: the graph-values agent (evaluator
side), the region-terms agent (mapping extension).

## B25 — H5 per sum of cuts (B21 (A)) needs more than "per sum of cuts" — DECIDED 2026-12-04: one routing per forward graph; H4/H5 option (i)

*Found by the region-terms agent, 2026-12-04, starting the restatement ordered by the B21 (A)
decision (#22, comment 7412617427: "H5 `integrable`, and the remainder, are stated per sum of cuts
of each forward graph"). Work on the restatement is stopped, as instructed, because it needs the
two changes below, which go beyond "per sum of cuts". Affects:* H4, H5, P3.e, P3, R.15, P5.1a.

Grouping is easy: the forward graph of a cut graph is `Γ.g`, its cuts are the side assignments
`s` with `⟨Γ.g, s⟩ ∈ disGraphs nf k`, and `LoopMomenta ⟨G, s⟩ = Fin G.loops → LF.Momentum` does not
depend on `s`, so a sum `∑_s f ⟨G, s⟩ ℓ` typechecks. Two things do not follow:
1. **Common loop variables.** The canonical routing [GE.7a]–[GE.7p] builds its spanning tree
   through the uncut lines first ([GE.7b]), so the chords, i.e. the loop coordinates, depend on the
   cut ([GE.E14d]: every cut line is a coordinate). At the same `ℓ`, the virtual and the
   real-emission cut of one forward graph are evaluated at different momenta (different target-leg
   `k`: B19's "different supports in `k`"). `∑_s disIntegrand ⟨G, s⟩ ℓ` is then a sum of
   functions of unrelated variables, and integrability of that sum is not the KLN cancellation. A
   per-sum statement needs one routing per forward graph (cut-independent), or an explicit
   unimodular change of variables per cut, chosen together with the B19 (A)/B24 (a) mapping.
2. **The pointwise bounds cannot be summed with the current H4.** P3.e bounds `|r|` by
   `K · min((λ*/Q)^a, (m/λ*)^b) · E` from the collinear and hard bounds at the *same* `λ*`, and H4
   integrates that weight against `E`, both per cut graph. Per-graph bounds plus per-graph H4
   already imply (given measurability) per-graph integrability of `r`, which B21 showed false, so the bounds must move to
   the sum too. But `collinearScale` and the envelope are per cut graph (regions and loop
   variables differ between cuts), and from `|∑ r_s| ≤ C ∑_s a_s E_s` and `≤ C ∑_s b_s E_s` one
   cannot get `≤ K ∑_s min(a_s, b_s) E_s`. So either
   - (i) H4 and H5 per forward graph: one envelope `E_G` and one collinear scale `λ*_G` per forward
     graph (e.g. `min_s` of the cuts' scales, in common loop variables, item 1); this changes H4's
     data and `collinearScale`; or
   - (ii) keep H4 per cut graph and replace H5's `collinear`/`hard` remainder clauses by one
     combined clause per sum of cuts, `|∑_s r_s| ≤ C ∑_s accuracyWeight(λ*_s) E_s` a.e. (with
     `integrable` for the sums); P3 then follows directly from H4. Smaller change, but H5 loses its
     separate collinear/hard form (Q14).
   Recommendation: (ii) for the one-loop theorem, together with a cut-independent routing per
   forward graph for item 1 (G's routing, with the B19 (A)/B24 (a) mapping on the blob).
*Decision (project lead, 2026-12-04, #11 comment 7418034147).* (1) One routing per forward
graph: all cuts share one cut-independent routing that avoids the target side of every region of
every cut (Q-I6 (1)); the cut deltas carry their Jacobians in these variables, and the B19 (A)/B24
(a) mapping acts on the blob; built in the graph-values code (#24). (2) H4/H5 option (i), per
forward graph: one envelope and one `λ*` per forward graph on the shared loop variables; H5 keeps
separate collinear and hard bounds (Q14) on the sum over cuts, plus `integrable` for the summed
remainder; P3 still combines them; H4's data and `collinearScale` become per forward graph.
Option (ii) rejected (it would make H5 nearly assume P3's conclusion).

## B22 — PDF operator vertices: the signature of `pdfOp` has the wrong fermion flow on one side of the cut — DECIDED 2026-12-04: option (a), done (#24)

*Found by Agent G, 2026-12-04, while writing the PDF chains of GE.15 for H's Born check H.B1.*
*Affects:* [G.6], [G.7] (`VertexKind.signature`), [G.16] (`WellFormed.signature`), [G.21]
(`PDFGraph`), [G.26] (`pdfGraphs`), and therefore [G.36] and every PDF statement in H2 and P4.

**The problem.**
- [G.16] `WellFormed` requires `field (pair h) = (field h).dual`. A half-edge's field is the
  species *leaving* its vertex: the all-outgoing convention, Q-UFO.
- [G.7] gives `pdfOp (.quark f)` the signature `{.quark f, .eikonal}`, and [G.21] puts a
  `pdfOp a` vertex on each side of the cut.
- So both operator vertices emit a quark. Their partners have field `.antiquark f`: both quark
  lines flow *into* the rest of the graph, and fermion number is not conserved along the line.
- In the tree graph, the target's two legs are both `.antiquark f`: `[(.antiquark f, true),
  (.antiquark f, false)]`. That is not the leg pair of Q-G29 / G.29
  (`[(.quark f, true), (.antiquark f, false)]`, the correlator `Φ` of `f_q`).
- So `pdfGraphs nf (.quark f) 0` contains no graph whose value is Collins's `f_q`, and the
  tree-PDF ↔ `f_q` check (H.B1) cannot be stated against [G.26].
- The same holds for `.antiquark f`, mirrored. The gluon is self-dual and is not affected.

**Which side is right.** Fermion flow on the forward amplitude:
- On the **right** of the cut the quark flows from the operator into `T`. The operator's half-edge
  is `.quark f` (the current signature), and `T`'s is `.antiquark f`.
- On the **left** the quark leaves `T` (`T`'s half-edge `.quark f`, Q-G29) and is absorbed by `ψ`
  in the operator. The operator's half-edge must be `.antiquark f`.
- For the antiquark PDF (Q-G8 orientation) it is the reverse.

**Options:**
- (a) Keep one kind `pdfOp a`, and let [G.16] accept either `{a, eik}` or `{a.dual, eik}` for it,
  i.e. `signature` returns the right-side multiset and `WellFormed` has a special case for
  `pdfOp`. Then [G.21] requires the left operator's parton half-edge to have field `a.dual` and the
  right one's `a`. This is the smallest change; `opFactor` needs no change.
- (b) Two kinds, `pdfOpL a` with signature `{a.dual, eik}` and `pdfOpR a` with `{a, eik}`, one of
  each in [G.21]. This is more explicit, but it touches every `match` on `VertexKind`.
- (c) Name the operator's half-edge by the field the operator contains (`ψ` vs `ψ̄`) instead of by
  outgoing species, and exempt `pdfOp` from `dual`. Not recommended: it breaks the uniform
  half-edge convention that the evaluator and Q-UFO rely on.

**G's recommendation: (a).** Until this is decided, G does not write the PDF chains of
[GE.15] or the tree-PDF lemma; the evaluator's operator factor [GE.E13a] works for every option.

*Decision (project lead, 2026-12-04, on #24): option (a).* One `pdfOp a` kind with a side-dependent
orientation. *Done on #24 (graph-values agent):*
- [G.16] `WellFormed.signature`: old `map field = sig`; new `map field = sig ∨ ∃ a, kind v = pdfOp a ∧
  map field = {a.toField.dual, eik}`. [G.16c] adapted; the example graphs' proofs use `.inl rfl`.
- [G.21] `IsPDF`: new field `op_orient` (the left operator's parton half-edge has `a.dual`, the right
  one `a`). [G.5a] `Parton.toField` added. `opFactor` [GE.E13a] unchanged.
- Check: [GE.27b]/[GE.27c] the tree graphs `pdfTree (.quark f)`, `pdfTree (.antiquark f)` are in
  `pdfGraphs nf a 0`, with target legs `[(.quark f, true), (.antiquark f, false)]` [GE.27d] and
  `[(.antiquark f, true), (.quark f, false)]` [GE.27e].

## B26 — the main theorems were false for `i = F2`: missing factor `x` — DECIDED 2026-12-04: option (b), done (archived: NOTES/archive/blockers-decided.md)

## B28 — the `pdfCt` branch of `termEvalD` (GE.15) needs a hard-part-only evaluation and its normalization — OPEN (graph-values agent, 2026-12-05, #34)

*Affects:* [GE.15] (`termEvalD`, still `0` on `pdfCt` terms, TODO-def), [GE.11c] `PdfCt`, and the
region-terms agent's [P4.d1.2] `sum_regionPdfCt_eq_zero` on #11, which needs
`evalD (T_H (K_c t)) = evalD (K_c t)` with real content.

**What the branch has to compute.** The renormalizing approximator's term `K_c t` ([P4.d1.d7])
is `t` (the *unapproximated* graph term, `pairProj = []`, identity substitutions) with
`pdfCt = ⟨A(c), b, Z⟩`. Its value is the hard part `H(c)` contracted with the counterterm
`(Z ⊗ A⁰_b)` in place of `A(c)`:
`termEvalD D t ε = ∫ dξ (Z(ε) ⊗ f⁰_b)(ξ) · Ĥ_t(ξ, ε)`, where
* `f⁰_b(ξ)` is the tree-level collinear factor of parton `b`, i.e. the [G.36] value of the tree PDF
  graph `pdfTree b` with the same target `T` (the "tree-PDF ↔ `f_q`" item; `pdfTree` is only in
  `GraphExprExamples.lean` and exists only for quarks/antiquarks so far);
* `Ĥ_t(ξ, ε)` is `H(c)` alone, with the parton `a` entering it at `k̂ = (ξP⁺, 0, 0_T)` and the
  pair projection `γ⁻/2` (quark) or `g_T/(d−2)` (gluon) on the `A`–`H` attachments, its own loops
  integrated, times the Jacobian `dk⁺ = P⁺ dξ`.

**Why this cannot be filled from what is on main.**
1. The evaluator ([GE.E15]/[GE.E29]) contracts the whole graph by one sum over index assignments.
   There is no hard-part-only evaluation: `A(c)`'s vertex and line factors, the blob `T.amp`, and the
   attachment lines' own propagators would all have to be dropped, and the `A`-side indices of the
   pair projection contracted with the scalar `(Z ⊗ f⁰_b)(ξ)`.
2. At one loop `H(c)` is tree-level `γ* q → q`. Its cut line's `δ⁺((k̂+q)²)` has to be solved in `ξ`,
   not in a minus component (B24 (a) `hardMap` does this for `T_H`, and B27 is still open on the same
   point).
3. Normalization: `f⁰_b` and `Ĥ_t` have to use the same per-loop factors as the bare region term
   `T_c Γ`, so that `evalD (T_c Γ) = ∫ dξ f_A(ξ) Ĥ_t(ξ)` with `f_A` the one-loop PDF-graph value.
   Q-G5 (the overall `(2π)^{−d}` per loop) is still open, so how `P⁺`, `1/ξ` and `(2π)` factors
   split between `Ĥ_t` and `f⁰_b` is a convention.
4. `T_H (K_c t)` changes `vsub`/`lsub` (`momProj` of the target legs), `gnum` and `pairProj`, and for
   gluon targets it is a sum over attachment choices. The invariance needs `Ĥ_t` to read only
   `H(c)`'s data at the projected `k̂`. The `pdfCt` branch then ignores every substitution at `A(c)`
   and its attachments, and `T_H`'s substitution at `H(c)` vertices must act as the identity once
   `k = k̂` (`QAvoids (A c)`, now [GE.7v], keeps `q` out of it).

**Options:**
- (a) Define `Ĥ_t` with a hard-part mode of the evaluator: a `Term` flag, or a separate
  `hardEvalD`, that drops `A(c)`'s factors and puts `γ⁻/2` or `g_T/(d−2)` on the attachments. Solve
  the hard cut `δ` in `ξ` (as in `hardMap`). Take `f⁰_b := evalD D (pdfExpr … (pdfTree b) ξ μ)`
  (move `pdfTree` into the library, and add the gluon tree graph). Use `MSbar.conv` for `Z ⊗ f⁰_b`.
  This is the faithful version, and it is large (several hundred lines plus the normalization
  check against the Born, H.B1).
- (b) Define the branch through the bare region term: `termEvalD D t ε :=` the value of
  `T_{A(c)} t` with the collinear factor `f_A` replaced by `Z ⊗ f⁰_b` at the level of the
  `ξ`-integrand. This still needs `T_c`'s value written as `∫ dξ f_A(ξ) Ĥ(ξ)`, which is (a)'s
  factorization lemma, so it is the same work with a less direct definition.
- (c) Keep the placeholder (`0`) and change [P4.d1.2]'s proof obligation to state the cancellation
  at the level of graph expressions (the `pdfCt` terms of `∑_R (C_R − C_R^ren)` cancel as
  `Finsupp`s after an `A`-only normal form). This changes an approved interface (N5), so it is not
  recommended.

**G's recommendation: (a)**, with these questions first:
- Q1: where do `P⁺` and `1/ξ` go: in `Ĥ_t` (Collins (6.x), `dξ/ξ` with `Ĥ(q, ξP)`) or in `f⁰_b`?
  This depends on Q-G5.
- Q2: is `f⁰_b` the [G.36] value of `pdfTree b` (target-dependent; then the counterterm carries the
  target's tree PDF), or Collins's partonic `δ(1 − ξ)` (a parton target only)? The first matches
  "`A⁰_b`" literally and is what G would implement.
- Q3: should the `pdfCt` hard cut use the B24 (a) `ξ`-solve (`hardPlus`)? It must, for
  `T_H`-invariance, if `T_H` itself uses it.

## B27 — the planned vertex agreement lemma is vacuous against `termEvalD` on main: at on-shell collinear blob kinematics the cut line has `K⁺ = 0` (partonic-values agent, 2026-12-05) — OPEN, graph-values agent (B24 (a))

*Affects:* the vertex agreement lemma planned on #12 (`termEvalD` vertex term ↔
`PartonicV.vertexXIntegrand` [G.37.V2] / [G.37.V7]), and the [G.37] body for virtual graphs.

The plan on #12 evaluates [GE.E29f] `hardPlusIntegrand` of the `vertexCorrLeft` term at blob
variables `b` where the struck quark is on shell and collinear (`k² = 0`, `k_T = 0`). With
`q = (−xP⁺, Q²/(2xP⁺), 0_T)` ([GE.3a], `m = 0`) the cut line `K = k + q` is on shell only if
`K⁺K⁻ = 0`, and `K⁻ = q⁻ ≠ 0`, so `K⁺ = k⁺ − xP⁺ = 0`. There `LF.cutFactor 0 = 0`, so `cutJac = 0`
and `hardIntegrand = 0`, and the handbag's integrand at the same `b` is `0` too. The lemma would
read `0 = 0`. At any `b` with `K⁺ ≠ 0` the struck quark is off shell, and the hard loop is the
off-shell vertex, which is not `vertexXIntegrand`. So no non-vacuous agreement lemma can be stated
against the full-graph `termEvalD` on main: the on-shell form factor lives only in Collins's hard
kinematics `K̂⁺ = 0`, i.e. B24 (a) (`hardMap`, the cut-step rewrite), which is not yet in the
evaluator (the `termEvalD` docstring: "The on-shell hard kinematics of B24 (a) is not yet in").
Options:
- (a) state the lemma against the B24 (a) hard part of the vertex term (hard loop at `k̂ = (−q⁺, 0, 0_T)`,
  `K̂ = (0, q⁻, 0_T)`), once the graph-values agent lands it: the hard loop's `l⁺` integrand at
  `l⁺ = x k̂⁺` is the tree hard factor × `2π · FR.loopFactor ε · C_F · vertexXIntegrand D Q² ε x`;
- (b) state it against the graph-values agent's partonic expression for [G.37] (on-shell parton
  target, no blob integral), once that exists.
Recommendation: (a); it needs no new interface beyond B24 (a). Decided by agent: no lemma is stated
until then (a vacuous one would break the rule against vacuous statements).

## B29 — per sum of cuts, the remainder is still not integrable: the real interference cut has no collinear region (Q-D3 `attach_not_cut`) — OPEN (region-terms agent, 2026-12-05, #11)

*Found by the region-terms agent in task (e) of the B21 (A) decision (`scripts/b21_cuts_check.py`,
numpy, < 2 s). Affects:* H5 `integrable` (per forward graph, B25), P3, R.15, and [RG.5] `IsRegion`
(Q-D3).

**Setup.** The forward graph of the one-loop vertex, `T → a → γ1 → b → γ2 → T` with gluon `a–b`, in
one photon orientation. It uses the shared routing (target loop `k`, gluon loop `l`), the mapped
points of B24 (a) ([GE.E14m], `hardPlus` = target loop, [RG.11.d13]), Feynman gauge, and a model
blob `γ⁻ φ(k)`. Its DIS cuts are:
- V (virtual): cut on `b–γ2`, with regions `R_c = {T, a}` and `R_H = {T}`;
- R (real interference): cut on `γ1–b` and `a–b`, with **only `R_H`**. Region `{T, a}` fails
  `attach_not_cut`, because the gluon `a–b` is a cut `A–H` line. Region `{T, a, b}` leaves `H = {γ1, γ2}`
  disconnected.

**Result.** At fixed `(k⁺, k_T)` and `0 < l⁺ < K⁺`, where both cuts live:
- `l_T² · T_HΓ_R` tends to a nonzero constant as `l_T → 0`. The interference graph's initial-state
  collinear singularity `(k̂ − l)² = −k̂⁺ l_T²/l⁺` is not cancelled by its numerator in Feynman gauge.
- `Γ_R`, `Γ_V` (exact `l⁻` integral), `C_cΓ_V` and `T_H(1 − C_c)Γ_V` all stay bounded there.
- So `r_V + r_R ≈ +T_HΓ_R ~ c/l_T²`, and `∫d²l_T` diverges logarithmically for every `l⁺` in
  `(0, K⁺)`.
- The mirror orientation is the complex conjugate and adds to this rather than cancelling it.

In Collins's treatment this singularity is removed by the collinear region in which the cut gluon
runs from `A` on one side of the cut to `H` on the other side. That is a Wilson-line attachment
across the cut, as in the one-loop PDF graph. Q-D3 excludes exactly this region.
Initial-state collinear singularities do not cancel between real and virtual cuts (KLN), so the sum
over cuts cannot repair it.

The soft endpoint `l⁺ → 0`, the original B21 target, was not checked further, because this failure
comes first.

**Options:**
- (a) Relax Q-D3: `attach_not_cut` applies only to quark/antiquark (physical-parton) attachments. A
  gluon attachment may be a cut line, and it becomes a K-gluon (or the physical gluon of Q-I8) across
  the cut. This changes [RG.5] `IsRegion`, an approved definition. The evaluator then needs the
  K-gluon numerator on a cut gluon line, and `approxTerm` must treat a cut `A–H` gluon. This is
  Collins's region set.
- (b) Use the physical (light-cone) polarization sum on cut gluons. That removes the interference
  graph's collinear singularity, but it mixes gauges between cuts and changes the evaluator's
  convention ([GE.E23a]) and the oracles. Not recommended.

**Recommendation: (a).** Work on (e) and (f) is stopped here, as the task requires.
