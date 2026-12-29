import DISFact.Assembly.Factorize
import DISFact.Assembly.OneLoopCoeff

/-!
# Chapter 9 — Main theorem (P5)

Leading-twist collinear factorization of the inclusive DIS structure functions, order by order
in `g_s/(4π) = √a_s`, conditional on H2–H5 and per-target finiteness (the remaining part of H1;
dim reg itself is constructed, decision of the project lead, 2026-12-02, B11).

Quantifier order: the coefficients `C` are chosen **before** the target (`∃ C, ∀ T`), which is
what universality means.

## Proof map (one-loop milestone [P5.1])

How the argument is wired in Lean (review of 2026-12-06):

* [P5.1] `dis_factorization_oneLoop` (this file) picks `C := oneLoopCoeff ren` ([P5.1.h1]) with
  `CoeffFn.Regular` from [P5.1.h3] (using [P5.1.h2] `coeff_regular_oneLoop` at `j ≤ 1` and
  `CoeffFn.regular_zero` above), and applies
* [P5.1a] `oneLoop_bound_of_R15_P4_P3` (`Assembly/Factorize.lean`), which combines
  * [R.15] `F_eq_remainder_add_regionTerms` (proved): `F` = ∑ ∫ remainder + lim_ε ∑ region terms
    + two power-suppressed UV terms (next section);
  * [R.15a.3.E] `tendsto_sum_notKeep_remainderUVValueD` (proved): the bound on the second UV term;
  * [P4] `tendsto_sum_regionTermValue` (proved at `k = 0, 1`; `sorry` at `k = 2`): the region terms
    tend to `∑ C ⊗ f`. This is the only `sorry` that [P5.1] depends on;
  * [P3] `remainder_bound` (proved from H4, H5): the remainder is power suppressed, through
    [P3.e] and [I.4] `integral_isBigO_of_sub_bounds` (`Subtraction/Remainder.lean`). The abstract
    [P3.A] (`Subtraction/RemainderAbstract.lean`) is a separate version, not on this path (#87).
* [P5.S.1], [P5.S.2] (`Assembly/MatchingSplit.lean`) state the matching part ([P4]) and the
  power-counting part (H4, H5) of [P5.1a] as separate theorems. The main theorems do not use them.
* [P5.S.5] (`Assembly/GraphRemainder.lean`) is [P5.1] with H4 and H5 replaced by [P5.S.d2].
* P2 (the subtraction recursion `C_R Γ = T_R(Γ − ∑_{R'<R} C_{R'} Γ)`, Collins §10.1.4, (10.3) and
  (10.4)) enters only
  through the definitions `subtractionTerm` [P2.d1] and `remainder` [P2.d3]; its theorems
  ([P2.1]–[P2.7]) are checks, not inputs to P3–P5.
* P1 (Ward identities, `Ward/`) and [W.1] are not used by [P4] or anything above it. At `k = 1` [P4]
  proves the Ward step it needs itself: a target gluon on the hard line becomes a gluon on the
  Wilson line ([P4.h8.s3], `Assembly/OrderOneWardMatch.lean`). The all-order K-gluon route is #56.

The all-order theorems [P5.F] and [P5] are still `sorry`: they need the `all-orders` issues
#47–#60 (in particular H4/H5 beyond `k ≤ 2`, #47).

## UV comparison: a step that Collins does not have

`F` is defined in dimensional regularization, with MS-bar counterterm graphs. The remainder bounded
by H4 and H5 is a 4-dimensional integrand, in which each UV-divergent one-loop subgraph is
subtracted under the integral ([G.35]). The proof must show that the two treatments agree. At
`ξ = 1` the poles cancel in the sum over graphs, but a finite rest is left, because the photon
projector depends on `ε`. This rest is power suppressed. It enters [R.15] as two terms:
* `L Q`, from the graphs that satisfy `Keep` [R.15a.3.keep]: at most one quark-like target leg on
  each side of the cut ([R.15a.3]);
* the sum over the graphs that fail `Keep` (four-quark graphs, higher twist), [R.15a.3.E].

Both are proved to be `O((m/Q)^p log^N(Q/m))`. A remainder defined as a renormalized dim-reg object
(#48) might not need this comparison.

## Scope at one loop

* **Quark and antiquark channels only, until #288.** `∑_a` runs over the gluon too, but every gluon
  term of [P5.1] is `0`: `coeff ren 0 i .gluon = 0` ([A.2], `coeff_zero_gluon`), and the order-zero
  gluon PDF is `0` because the evaluator gives gluon operators the value `0` ([P4.g0]). This says
  nothing about the gluon content of the target. The dim-reg value of the photon-gluon fusion graphs
  is also `0` by the scope of the evaluator (`NOTES/blockers/B135.md`, item 3).
* **Targets that H5 excludes at `k = 2`.** The arguments are on paper and by numerics, not in Lean.
  (1) Targets whose `γ⁻` component does not vanish at `k⁻ = 0`: the summed remainder is not
  integrable, so the clause `integrable` fails (B103, B105). (2) Targets with a gluon-pair amplitude
  for which the 4-d remainder of the fusion graphs is not `0`: the dim-reg value is `0`, so the
  clause `dimReg` fails (B135, item 3).

## Differences from the blueprint

Differences from the blueprint's Lean sketch (approved by the project lead, `NOTES/questions.md`
Q16):
* `F` takes the renormalization scale `μr` (index `k` = coefficient of
  `(g_s(μ_r)/4π)^k = a_s(μ_r)^{k/2}`, which depends on `μ_r`; decision Q-D6, 2026-12-02: odd `k`
  allowed); the PDFs are renormalized at a separate factorization scale `μf` and expanded in
  `g_s(μ_r)/(4π)`; the coefficients `C j` stay indexed by powers of `a_s`, so the factorized sum
  at `g_s` power `k` is `∑_{j ≤ k/2} C^{(j)} ⊗ f^{(k−2j)}`;
* `μr` and `μf` are assumed positive (B2);
* the theory data `th : QCDTheory` (number of flavors, quark charges, gauge parameter) is an
  explicit parameter and `Parton` is `Parton th.nf`;
* `C j i a : ℝ → ℝ → CoeffFn` is a function of `μ_r/Q` and `μ_f/Q` valued in distributions on
  `(0, 1]`;
* the conclusion also asserts `CoeffFn.Regular` for every `C j i a rr rf` (approved, Q15).
  Pairing those distributions with the PDFs in `conv` requires endpoint integrability estimates.
* there is no abstract dim-reg functional: graph values use the project's own construction
  `radialDimReg` ([P0], radial continuation of the transverse integral; Wilson's axioms are the
  theorem [P0b], not a hypothesis), with no Wick rotation: `k⁺, k⁻` stay real integrals with
  Feynman `+i0` propagators (decision of the project lead, 2026-12-02, B11). The remaining part of
  H1 is per-target finiteness;
* `T.CollinearScaling` (H3) is bound with `∀`, as in the sketch;
* finiteness after renormalization (the finiteness half of H1) is a per-target hypothesis
  `ren.FiniteFor T K` through order `K`, bound with `∀` next to H3, instead of a clause of H2
  quantified over all targets (decision of the project lead, 2026-12-02, B10). The one-loop
  theorem assumes it through `K = 2`, the all-order theorems for every `K` (decision of the
  project lead, 2026-12-03, Q-H1-order). It is assumed, not proved: its justification is
  all-order renormalizability ('t Hooft–Veltman; BRST; Breitenlohner–Maison), the KLN
  cancellation of IR poles in the sum over cuts, and the renormalization of the PDF operators
  (Collins–Soper); references in [H1.fin] (Q-H1-just);
* likewise H4 (`LeadingRegions.InclusiveDIS ren T`) and H5 (`ApproximatorBounds ren T hLR`) are
  per-target hypotheses bound after `T`; the coefficients `C` are still chosen before `T`
  (decision of the project lead, 2026-12-02).
-/

namespace DISFact

open Filter Asymptotics Set

/-- **[P5.F] Milestone: `dis_factorization` in Feynman gauge.** The statement of
`dis_factorization` with the extra hypothesis `ξ = 1` (`NOTES/questions.md` Q5: Feynman gauge
first, then general covariant gauge). This is the first proof target; the general theorem below
replaces it once the proof is extended to all `ξ`.

**All-orders:** H4/H5 are one-loop (#47); see the `all-orders` issues #47–#60. Feynman gauge (#57).
-/
theorem dis_factorization_feynmanGauge {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) : -- H2
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) -- H3
      (hfin : ∀ K, ren.FiniteFor T K) -- H1 finiteness at every order, per target
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4, per target
      (hPC : ApproximatorBounds ren T hLR), -- H5, per target
    ∀ (k : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr) (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  sorry

/-- **[P5.1] First milestone: one loop, Feynman gauge.** The statement of
`dis_factorization_feynmanGauge` for `g_s` powers `k ≤ 2` only (decision Q-D6, 2026-12-02: the
handbag at `k = 0`, O(g) target-gluon graphs at `k = 1`, one-loop graphs at `k = 2`). At this
order the remainder is a
4-dimensional integrand and the abelian Ward-identity argument suffices, so blockers B1 (all-order
level of H4/H5) and B5 (non-abelian K gluons) do not arise (`NOTES/blockers.md`). -/
theorem dis_factorization_oneLoop {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) : -- H2
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) -- H3
      (hfin : ren.FiniteFor T 2) -- H1 finiteness through one loop, per target
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4, per target
      (hPC : ApproximatorBounds ren T hLR), -- H5, per target
    ∀ (k : ℕ) (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr)
      (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  -- The whole one-loop argument is [P5.1a] (`Assembly/Factorize.lean`): [R.15] and [P4] give the
  -- same ε → 0 limit, and [P3] bounds the remainder. This proof fixes `C := oneLoopCoeff ren`
  -- ([P5.1.h1]) before the target, proves `CoeffFn.Regular` via [P5.1.h3] (`coeff_regular_oneLoop`
  -- [P5.1.h2] for `j ≤ 1` and `CoeffFn.regular_zero` above), and rewrites the `j ≤ k/2 ≤ 1` sum
  -- with [P5.1.h4]. The only unproved input is [P4] at `k = 2`.
  refine ⟨oneLoopCoeff ren, fun j i a rr rf => oneLoopCoeff_regular ren hren j i a rr rf,
    fun T hT hfin hLR hPC k hk i x μr μf hμr hμf => ?_⟩
  simpa only [sum_conv_oneLoopCoeff_eq ren T hk] using
    oneLoop_bound_of_R15_P4_P3 hξ ren hren T hT hfin hLR hPC hk i x hμr hμf

/-- **[P5.V] (TODO) The hypotheses of the one-loop theorem are jointly satisfiable, by a
nontrivial target** (decisions of the project lead, 2026-12-03 and 2026-12-29). For every theory in
Feynman gauge there is one valid MS-bar scheme (H2) such that, for every flavor `f` with nonzero
charge, one target obeys H3, H1 finiteness through `K = 2`, H4 and H5 at once; its tree-level
flavor-`f` quark density is nonzero, and its `g_s⁰` structure function is nonzero at some admissible
point. Without the last two clauses the zero target would satisfy every hypothesis and [P5.1] would
say nothing. Without `th.charge f ≠ 0` the statement is false: with all charges `0` the structure
function vanishes at order `g_s⁰` (B135). The scheme is chosen before the flavor, as in [P5.1].

**Status.** Open: it is not known in Lean whether H4 and H5 can hold together with H1–H3 for a
nontrivial target. First target is the weaker [P5.V.1] (`Assembly/NonVacuity.lean`), with
`GraphRemainderSuppressed` in place of H4 and H5. Plan: `NOTES/plan-nonvacuity.md`.

Intended witnesses:
* the scheme `MSbarScheme.oneLoop c P` ([H2.d6], valid by [H2.v14]) with the one-loop quark
  self-energy poles in `c`, and for `P` the quark block [H2.d7] with gluon entries `0`. The QCD gluon
  row cannot be used while the gluon PDF is evaluated as `0` (B138, #288);
* a spacelike quark-only target: `spacelikeQuarkTarget th.nf f` ([H3.1.d4]) times `1 − k⁺/P⁺` per
  leg, so that the quark density is `∝ (1 − ξ)²`. The factor is needed because the density of
  `spacelikeQuarkTarget` does not vanish at `ξ = 1`, where `pdf_finite` then fails (B135). All legs
  have `k⁺ > 0` and `k⁻ < 0`, so `k² < 0`: the witness avoids the ring zeros of B15 and the
  mixed-sign `i0` limits of B17 (Q-H3-witness amendment, 2026-12-04; Q-TIMELIKE, 2026-12-24).

The witness is special (spin structure `γ⁻` only, colour singlet, no gluon legs): the result would show
that the hypotheses are consistent, not that they hold for realistic targets. -/
theorem oneLoop_hypotheses_nonvacuous (th : QCDTheory) (hξ : th.gaugeParam = 1) :
    ∃ ren : MSbarScheme th radialDimReg, ren.Valid ∧ -- H2
    ∀ f : Fin th.nf, th.charge f ≠ 0 →
    ∃ T : TargetSubgraph th.nf, T.CollinearScaling ∧ -- H3
      ren.FiniteFor T 2 ∧ -- H1 finiteness through one loop
      (∃ hLR : LeadingRegions.InclusiveDIS ren T, -- H4
        Nonempty (ApproximatorBounds ren T hLR)) ∧ -- H5
      (∃ k, T.treeQuarkDensity f k ≠ 0) ∧ -- nontrivial target
      ∃ (i : StructFn) (x Q μr : ℝ), 0 < x ∧ x < 1 ∧ 0 < Q ∧ 0 < μr ∧
        F ren T 0 i x Q μr ≠ 0 := by -- nontrivial conclusion
  sorry

/-- **[P5] Leading-twist factorization of inclusive DIS** (`dis_factorization`). With dimensional
regularization by the radial-continuation construction `radialDimReg` ([P0]) and given a valid
MS-bar scheme (H2), there are
target-independent coefficient functions `C`, each a regular distribution
`c δ(1−z) + [g]₊ + h` (`CoeffFn.Regular`), such that for every target subgraph with collinear
scaling (H3) whose renormalized graph sums are finite (H1 finiteness, `ren.FiniteFor T K` for every
`K`) and
which obeys the leading-region hypothesis (H4) and the approximator bounds (H5), every power `k`
of `g_s/(4π)`, structure function `i`, `x ∈ (0, 1)` and positive renormalization and factorization
scales `μ_r`, `μ_f`, the structure function at `g_s` power `k` (coefficient of
`(g_s(μ_r)/4π)^k = a_s(μ_r)^{k/2}`) minus the factorized sum
`∑_{j ≤ k/2} ∑_a C^{(j)}_{i,a}(μ_r/Q, μ_f/Q) ⊗ f^{(k−2j)}_a(μ_f; μ_r)` at `x`, times `x` for `F₂`
([G.3a] `StructFn.weight`, decision of the project lead, 2026-12-04, B26; `F2` is the physical
`F₂ = x Σ e² (f_q + f_q̄)` at tree level) (with `C^{(j)}` the
coefficient of `a_s^j`; decision Q-D6, 2026-12-02) is `O((m/Q)^p log^N(Q/m))` as `Q → ∞`, for
some `p > 0` and `N`.

**All-orders:** needs every `all-orders` issue (#47–#60), including general ξ (#57) and the K-gluon
route (#56). -/
theorem dis_factorization {th : QCDTheory}
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) : -- H2
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) -- H3
      (hfin : ∀ K, ren.FiniteFor T K) -- H1 finiteness at every order, per target
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4, per target
      (hPC : ApproximatorBounds ren T hLR), -- H5, per target
    ∀ (k : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr) (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  sorry

end DISFact
