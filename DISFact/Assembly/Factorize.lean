import DISFact.Assembly.Coefficient
import DISFact.Subtraction.Remainder

/-!
# Chapter 8 — PDFs and coefficient functions: assembly (P4)

After the Ward identity (P1), the sum of the subtraction terms `C_R Γ` over all DIS cut graphs
with `gPower = k` and their regions reorganizes into `∑_{j ≤ k/2} ∑_a C^{(j)}_{i,a} ⊗
f^{(k−2j)}_{a}`, with the target-independent coefficients of [A.1] (powers of `a_s`) and the
MS-bar PDFs of [R.11] (powers of `g_s/(4π)`; decision Q-D6, 2026-12-02).
-/

namespace DISFact

open Filter Set Topology MeasureTheory

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.d1] TODO-def. Dim-reg value of a subtraction term.** The value at `d = 4 − 2ε` of
`C_R Γ` integrated with the dim-reg functional `D`, with the approximator including the MS-bar
renormalization of the parton densities at the factorization scale `μf` (Collins (2011)
§10.1.4: "we define the approximator to include such renormalization"). Needs a `d`-dimensional
extension of the integrands of [G.35] (`NOTES/blockers.md` B1). -/
noncomputable def regionTermValue (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) (ε : ℂ) : ℂ :=
  sorry

/-- **[R.15] (TODO) Split of the structure function at one loop.** For `k ≤ 2` (decision Q-D6,
2026-12-02) the structure function at `g_s` power `k` is the integral of the remainders over the
light-front loop variables `(k⁺, k_T)` ([G.31]) against the cut measure `cutMeasure Γ = volume`
([G.31a]; decision Q-D1, 2026-12-02, and `NOTES/design-lightfront.md` §1–§2), with each loop's
`k⁻` integral already done (by residues, [G.35b], or by the cut `δ⁺`, [LF.10]), plus the `ε → 0`
limit of the dim-reg subtraction terms. (The PDF counterterms in the region terms cancel in the sum
over the regions of each graph, and the remainder is an unregulated, `d = 4` integrand; beyond one
loop see `NOTES/blockers.md` B1.) -/
theorem F_eq_remainder_add_regionTerms (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) {x Q μr μf : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (hQ : 0 < Q) (hμr : 0 < μr)
    (hμf : 0 < μf) :
    F ren T k i x Q μr =
      ∑ Γ ∈ disGraphs th.nf k, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ +
        limUnder (𝓝[≠] (0 : ℂ)) fun ε =>
          ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε := by
  sorry

/-- **[P4] (TODO) Assembly into `C ⊗ f`.** For every target obeying H3, for all large `Q`, the
sum over graphs with `gPower = k` of the dim-reg subtraction terms (with MS-bar PDF
renormalization at `μf`) tends, as `ε → 0`, to the `(g_s/4π)^k` term of the product of
coefficients (powers of `a_s`) and PDFs (powers of `g_s/(4π)`), decision Q-D6, 2026-12-02. -/
theorem tendsto_sum_regionTermValue (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 (∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
          conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)) := by sorry

end DISFact
