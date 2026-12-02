import DISFact.Renorm.Hypotheses

/-!
# Chapter 4 — Renormalization: renormalized PDFs and structure functions

The order-`n` renormalized PDF `f^{(n)}_{a/h}(ξ; μ_f, μ_r)` and the order-`n` structure function
`F_i^{(n)}(x, Q²; μ_r)` are the `ε → 0` limits of the regulated, renormalized graph sums. Order `n`
always means the coefficient of the `n`-th power of `α_s(μ_r)` at the renormalization scale `μ_r`
(normalization: `NOTES/questions.md` Q3), so both depend on `μ_r` even though the full series for
`F_i` does not. The PDF is renormalized (MS-bar) at the factorization scale `μ_f`.
-/

namespace DISFact

open Filter Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[R.11] Renormalized PDF at order `n`:** `f^{(n)}_{a}(ξ; μ_f, μ_r) = lim_{ε→0}
(Z ⊗ f^{bare})^{(n)}`, renormalized at the factorization scale `μf` and expanded in
`α_s(μ_r)`. -/
noncomputable def pdf (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (n : ℕ)
    (a : Parton th.nf) (μf μr : ℝ) : ℝ → ℂ :=
  fun ξ => limUnder (𝓝[≠] (0 : ℂ)) fun ε => ren.pdfRenEps T n a μf μr ε ξ

/-- **[R.12] Structure function at order `n`:** `F_i^{(n)}(x, Q; μ_r) = lim_{ε→0}` of the sum of
all order-`n` DIS cut graphs with counterterms, the coefficient of `α_s(μ_r)^n`. -/
noncomputable def F (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (n : ℕ) (i : StructFn)
    (x Q μr : ℝ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (ren.disSum T n i x Q μr)

/-- **[R.13] (TODO) Renormalized PDFs have the convolution form `Z ⊗ f`:** under H2 the
regulated renormalized PDF converges to `pdf`. -/
theorem tendsto_pdfRenEps (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (n : ℕ) (a : Parton th.nf)
    {μf μr ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hμf : 0 < μf) (hμr : 0 < μr) :
    Tendsto (fun ε => ren.pdfRenEps T n a μf μr ε ξ) (𝓝[≠] 0)
      (𝓝 (pdf ren T n a μf μr ξ)) := by sorry

/-- **[R.14] (TODO) Order-zero PDF is the bare tree-level PDF.** -/
theorem pdf_zero (ren : MSbarScheme th D) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (a : Parton th.nf) (μf μr ξ : ℝ) :
    pdf ren T 0 a μf μr ξ = limUnder (𝓝[≠] (0 : ℂ)) fun ε => ren.pdfBare T 0 a μr ε ξ := by
  sorry

/-- **[R.15] (TODO) Regulated and four-dimensional pictures agree.** Under H1–H2, the order-`n`
structure function equals the sum over order-`n` DIS cut graphs of the 4-dimensional integral
of the renormalized integrand. (Depends on the TODO-defs [G.34], [G.35]; see `NOTES/blockers.md`
B1.) -/
theorem F_eq_sum_integral (ren : MSbarScheme th D) (hD : D.WilsonAxioms) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (n : ℕ) (i : StructFn) {x Q μr : ℝ}
    (hx₀ : 0 < x) (hx₁ : x < 1) (hQ : 0 < Q) (hμr : 0 < μr) :
    F ren T n i x Q μr =
      ∑ Γ ∈ disGraphs th.nf n, ∫ ℓ, disIntegrand th ren.ct T Γ i x Q μr ℓ := by sorry

end DISFact
