import DISFact.Assembly.Factorize

/-!
# Chapter 9 — Main theorem (P5)

Leading-twist collinear factorization of the inclusive DIS structure functions, order by order
in `α_s`, conditional on H1–H5.

Quantifier order: the coefficients `C` are chosen **before** the target (`∃ C, ∀ T`), which is
what universality means.

Differences from the blueprint's Lean sketch (approved by the project lead, `NOTES/questions.md`
Q16):
* `F` takes the renormalization scale `μr` (order `n` = coefficient of `α_s(μ_r)^n`, which
  depends on `μ_r`); the PDFs are renormalized at a separate factorization scale `μf` and
  expanded in `α_s(μ_r)`;
* `μr` and `μf` are assumed positive (B2);
* the theory data `th : QCDTheory` (number of flavors, quark charges, gauge parameter) is an
  explicit parameter and `Parton` is `Parton th.nf`;
* `C j i a : ℝ → ℝ → CoeffFn` is a function of `μ_r/Q` and `μ_f/Q` valued in distributions on
  `(0, 1]`;
* the conclusion also asserts `CoeffFn.Regular` for every `C j i a rr rf` (approved, Q15), so `C`
  is a genuine distribution and `conv` a genuine integral (no junk values);
* `T.CollinearScaling` (H3) is bound with `∀`, as in the sketch.
-/

namespace DISFact

open Filter Asymptotics Set

/-- **[P5.F] Milestone: `dis_factorization` in Feynman gauge.** The statement of
`dis_factorization` with the extra hypothesis `ξ = 1` (`NOTES/questions.md` Q5: Feynman gauge
first, then general covariant gauge). This is the first proof target; the general theorem below
replaces it once the proof is extended to all `ξ`. -/
theorem dis_factorization_feynmanGauge {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (DR : DimReg) (hDR : DR.WilsonAxioms) -- H1
    (ren : MSbarScheme th DR) (hren : ren.Valid) -- H2
    (hLR : LeadingRegions.InclusiveDIS ren) -- H4
    (hPC : ApproximatorBounds ren hLR) : -- H5
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling), -- H3
    ∀ (n : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr) (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (k : ℕ),
      (fun Q => F ren T n i x Q μr
          - ∑ j ∈ Finset.range (n + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (n - j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ k) := by
  sorry

/-- **[P5.1] First milestone: one loop, Feynman gauge.** The statement of
`dis_factorization_feynmanGauge` for orders `n ≤ 1` only. At this order the remainder is a
4-dimensional integrand and the abelian Ward-identity argument suffices, so blockers B1 (all-order
level of H4/H5) and B5 (non-abelian K gluons) do not arise (`NOTES/blockers.md`). -/
theorem dis_factorization_oneLoop {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (DR : DimReg) (hDR : DR.WilsonAxioms) -- H1
    (ren : MSbarScheme th DR) (hren : ren.Valid) -- H2
    (hLR : LeadingRegions.InclusiveDIS ren) -- H4
    (hPC : ApproximatorBounds ren hLR) : -- H5
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling), -- H3
    ∀ (n : ℕ) (hn : n ≤ 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr)
      (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (k : ℕ),
      (fun Q => F ren T n i x Q μr
          - ∑ j ∈ Finset.range (n + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (n - j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ k) := by
  sorry

/-- **[P5] Leading-twist factorization of inclusive DIS** (`dis_factorization`). Given a dim-reg
functional obeying Wilson's axioms (H1), a valid MS-bar scheme (H2), the leading-region
hypothesis (H4) and the approximator bounds (H5), there are target-independent coefficient
functions `C`, each a regular distribution `c δ(1−z) + [g]₊ + h` (`CoeffFn.Regular`), such that
for every target subgraph with collinear scaling (H3), every order `n`,
structure function `i`, `x ∈ (0, 1)` and positive renormalization and factorization scales
`μ_r`, `μ_f`, the order-`n` structure function (coefficient of `α_s(μ_r)^n`) minus the order-`n`
factorized sum `∑_{j ≤ n} ∑_a C^{(j)}_{i,a}(μ_r/Q, μ_f/Q) ⊗ f^{(n−j)}_a(μ_f; μ_r)` at `x` is
`O((m/Q)^p log^k(Q/m))` as `Q → ∞`, for some `p > 0` and `k`. -/
theorem dis_factorization {th : QCDTheory}
    (DR : DimReg) (hDR : DR.WilsonAxioms) -- H1
    (ren : MSbarScheme th DR) (hren : ren.Valid) -- H2
    (hLR : LeadingRegions.InclusiveDIS ren) -- H4
    (hPC : ApproximatorBounds ren hLR) : -- H5
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧ -- genuine distributions (Q15)
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling), -- H3
    ∀ (n : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (hμr : 0 < μr) (hμf : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (k : ℕ),
      (fun Q => F ren T n i x Q μr
          - ∑ j ∈ Finset.range (n + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (n - j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ k) := by
  sorry

end DISFact
