import DISFact.Assembly.Factorize

/-!
# Chapter 9 — Main theorem (P5)

Leading-twist collinear factorization of the inclusive DIS structure functions, order by order
in `g_s/(4π) = √a_s`, conditional on H2–H5 and per-target finiteness (the remaining part of H1; dim reg itself is
constructed, decision of the project lead, 2026-12-02, B11).

Quantifier order: the coefficients `C` are chosen **before** the target (`∃ C, ∀ T`), which is
what universality means.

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
* the conclusion also asserts `CoeffFn.Regular` for every `C j i a rr rf` (approved, Q15), so `C`
  is a genuine distribution and `conv` a genuine integral (no junk values);
* there is no abstract dim-reg functional: graph values use the project's own construction
  `radialDimReg` ([P0], radial continuation of the transverse integral; Wilson's axioms are the
  theorem [P0b], not a hypothesis), with no Wick rotation: `k⁺, k⁻` stay real integrals with
  Feynman `+i0` propagators (decision of the project lead, 2026-12-02, B11). The remaining part of
  H1 is per-target finiteness;
* `T.CollinearScaling` (H3) is bound with `∀`, as in the sketch;
* finiteness after renormalization (the finiteness half of H1) is a per-target hypothesis
  `ren.FiniteFor T`, bound with `∀` next to H3, instead of a clause of H2 quantified over all
  targets (decision of the project lead, 2026-12-02, B10);
* likewise H4 (`LeadingRegions.InclusiveDIS ren T`) and H5 (`ApproximatorBounds ren T hLR`) are
  per-target hypotheses bound after `T`; the coefficients `C` are still chosen before `T`
  (decision of the project lead, 2026-12-02).
-/

namespace DISFact

open Filter Asymptotics Set

/-- **[P5.F] Milestone: `dis_factorization` in Feynman gauge.** The statement of
`dis_factorization` with the extra hypothesis `ξ = 1` (`NOTES/questions.md` Q5: Feynman gauge
first, then general covariant gauge). This is the first proof target; the general theorem below
replaces it once the proof is extended to all `ξ`. -/
theorem dis_factorization_feynmanGauge {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) : -- H2
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) -- H3
      (hfin : ren.FiniteFor T) -- H1 finiteness, per target
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4, per target
      (hPC : ApproximatorBounds ren T hLR), -- H5, per target
    ∀ (k : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr) (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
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
      (hfin : ren.FiniteFor T) -- H1 finiteness, per target
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4, per target
      (hPC : ApproximatorBounds ren T hLR), -- H5, per target
    ∀ (k : ℕ) (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr)
      (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  sorry

/-- **[P5] Leading-twist factorization of inclusive DIS** (`dis_factorization`). With dimensional
regularization by the radial-continuation construction `radialDimReg` ([P0]) and given a valid
MS-bar scheme (H2), there are
target-independent coefficient functions `C`, each a regular distribution
`c δ(1−z) + [g]₊ + h` (`CoeffFn.Regular`), such that for every target subgraph with collinear
scaling (H3) whose renormalized graph sums are finite (H1 finiteness, `ren.FiniteFor T`) and
which obeys the leading-region hypothesis (H4) and the approximator bounds (H5), every power `k`
of `g_s/(4π)`, structure function `i`, `x ∈ (0, 1)` and positive renormalization and factorization scales
`μ_r`, `μ_f`, the structure function at `g_s` power `k` (coefficient of
`(g_s(μ_r)/4π)^k = a_s(μ_r)^{k/2}`) minus the factorized sum
`∑_{j ≤ k/2} ∑_a C^{(j)}_{i,a}(μ_r/Q, μ_f/Q) ⊗ f^{(k−2j)}_a(μ_f; μ_r)` at `x` (with `C^{(j)}` the
coefficient of `a_s^j`; decision Q-D6, 2026-12-02) is `O((m/Q)^p log^N(Q/m))` as `Q → ∞`, for
some `p > 0` and `N`. -/
theorem dis_factorization {th : QCDTheory}
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) : -- H2
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) -- H3
      (hfin : ren.FiniteFor T) -- H1 finiteness, per target
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4, per target
      (hPC : ApproximatorBounds ren T hLR), -- H5, per target
    ∀ (k : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr) (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  sorry

end DISFact
