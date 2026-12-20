import DISFact.Renorm.Hypotheses

/-!
# Chapter 4 — Renormalization: renormalized PDFs and structure functions

The renormalized PDF `f^{(k)}_{a/h}(ξ; μ_f, μ_r)` and the structure function
`F_i^{(k)}(x, Q²; μ_r)` are the `ε → 0` limits of the regulated, renormalized graph sums. The index
`k` always means the coefficient of `(g_s/4π)^k = a_s(μ_r)^{k/2}` at the renormalization scale
`μ_r` (decision Q-D6, 2026-12-02; normalization: `NOTES/questions.md` Q3; odd `k` occurs for
targets with an odd number of extra gluon legs), so both depend on `μ_r` even though the full
series for `F_i` does not. The PDF is renormalized (MS-bar) at the factorization scale `μ_f`.
-/

namespace DISFact

open Filter Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[R.11] Renormalized PDF at `g_s` power `k`:** `f^{(k)}_{a}(ξ; μ_f, μ_r) = lim_{ε→0}
(Z ⊗ f^{bare})^{(k)}`, renormalized at the factorization scale `μf` and expanded in
`g_s(μ_r)/(4π)` (coefficient of `(g_s/4π)^k`, decision Q-D6, 2026-12-02). -/
noncomputable def pdf (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (k : ℕ)
    (a : Parton th.nf) (μf μr : ℝ) : ℝ → ℂ :=
  fun ξ => limUnder (𝓝[≠] (0 : ℂ)) fun ε => ren.pdfRenEps T k a μf μr ε ξ

/-- **[R.12] Structure function at `g_s` power `k`:** `F_i^{(k)}(x, Q; μ_r) = lim_{ε→0}` of the
sum of all DIS cut graphs with `gPower = k` and counterterms, the coefficient of
`(g_s/4π)^k = a_s(μ_r)^{k/2}` (decision Q-D6, 2026-12-02). -/
noncomputable def F (ren : MSbarScheme th D) (T : TargetSubgraph th.nf) (k : ℕ) (i : StructFn)
    (x Q μr : ℝ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (ren.disSum T k i x Q μr)

/-- **[R.13] Renormalized PDFs have the convolution form `Z ⊗ f`:** under H2 the
regulated renormalized PDF converges to `pdf`. -/
theorem tendsto_pdfRenEps (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {K : ℕ} (hfin : ren.FiniteFor T K)
    {k : ℕ} (hk : k ≤ K) (a : Parton th.nf)
    {μf μr ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ ≤ 1) (hμf : 0 < μf) (hμr : 0 < μr) :
    Tendsto (fun ε => ren.pdfRenEps T k a μf μr ε ξ) (𝓝[≠] 0)
      (𝓝 (pdf ren T k a μf μr ξ)) :=
  tendsto_nhds_limUnder (hfin.pdf_finite k hk a μf μr ξ hξ₀ hξ₁ hμf hμr)

/-- **[R.14] The `g_s^0` PDF is the bare tree-level PDF** (index `k = 0` counts powers of
`g_s`, decision Q-D6, 2026-12-02). For quarks and antiquarks, [GE.E33ab/ac] identify the
contributing tree labellings in this bare sum, yielding Collins (6.31)/(6.33) by [GE.E33ad/ae]. -/
theorem pdf_zero (ren : MSbarScheme th D) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (a : Parton th.nf) (μf μr ξ : ℝ) :
    pdf ren T 0 a μf μr ξ = limUnder (𝓝[≠] (0 : ℂ)) fun ε => ren.pdfBare T 0 a μr ε ξ := by
  unfold pdf
  apply congrArg (limUnder (𝓝[≠] (0 : ℂ)))
  funext ε
  rw [ren.pdfRenEps_of_lt_two T (by decide : 0 < 2), Finset.sum_eq_single a]
  · simp [hren.Z_zero, conv_deltaOne]
  · intro b _ hba
    simp [hren.Z_zero, Ne.symm hba, conv_zero]
  · simp

end DISFact
