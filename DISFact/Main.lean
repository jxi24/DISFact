import DISFact.Assembly.Factorize

/-!
# Chapter 9 — Main theorem (P5)

Leading-twist collinear factorization of the inclusive DIS structure functions, order by order
in `α_s`, conditional on H1–H5.

Quantifier order: the coefficients `C` are chosen **before** the target (`∃ C, ∀ T`), which is
what universality means.

Differences from the blueprint's Lean sketch (to be confirmed, see `NOTES/questions.md`):
* `F` takes the renormalization scale `μ` as an argument (the order-`n` coefficient of a
  `μ`-independent series in `α_s(μ)` depends on `μ`);
* the theory data `th : QCDTheory` (number of flavors, quark charges, gauge parameter) is an
  explicit parameter and `Parton` is `Parton th.nf`;
* `C j i a : ℝ → CoeffFn` is a function of `μ/Q` valued in distributions on `(0, 1]`;
* `T.CollinearScaling` (H3) is bound with `∀`, as in the sketch.
-/

namespace DISFact

open Filter Asymptotics Set

/-- **[P5] Leading-twist factorization of inclusive DIS** (`dis_factorization`). Given a dim-reg
functional obeying Wilson's axioms (H1), a valid MS-bar scheme (H2), the leading-region
hypothesis (H4) and the approximator bounds (H5), there are target-independent coefficient
functions `C` such that for every target subgraph with collinear scaling (H3), every order `n`,
structure function `i`, `x ∈ (0, 1)` and scale `μ`, the order-`n` structure function minus the
order-`n` factorized sum `∑_{j ≤ n} ∑_a C^{(j)}_{i,a}(μ/Q) ⊗ f^{(n−j)}_a(μ)` at `x` is
`O((m/Q)^p log^k(Q/m))` as `Q → ∞`, for some `p > 0` and `k`. -/
theorem dis_factorization {th : QCDTheory}
    (DR : DimReg) (hDR : DR.WilsonAxioms) -- H1
    (ren : MSbarScheme th DR) (hren : ren.Valid) -- H2
    (hLR : LeadingRegions.InclusiveDIS ren) -- H4
    (hPC : ApproximatorBounds ren) : -- H5
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → CoeffFn, -- chosen before the target
    ∀ (T : TargetSubgraph th.nf) (hT : T.CollinearScaling), -- H3
    ∀ (n : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μ : ℝ),
    ∃ (p : ℝ) (_ : 0 < p) (k : ℕ),
      (fun Q => F ren T n i x Q μ
          - ∑ j ∈ Finset.range (n + 1), ∑ a : Parton th.nf,
              conv (C j i a (μ / Q)) (pdf ren T (n - j) a μ) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ k) := by
  sorry

end DISFact
