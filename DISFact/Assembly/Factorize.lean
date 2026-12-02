import DISFact.Assembly.Coefficient
import DISFact.Subtraction.Remainder

/-!
# Chapter 8 — PDFs and coefficient functions: assembly (P4)

After the Ward identity (P1), the sum of the subtraction terms `C_R Γ` over all order-`n` DIS cut
graphs and their regions reorganizes into `∑_j ∑_a C^{(j)}_{i,a} ⊗ f^{(n−j)}_{a}`, with the
target-independent coefficients of [A.1] and the MS-bar PDFs of [R.11].
-/

namespace DISFact

open Filter Set Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.d1] TODO-def. Dim-reg value of a subtraction term.** The value at `d = 4 − 2ε` of
`C_R Γ` integrated with the dim-reg functional `D`, with the approximator including the MS-bar
renormalization of the parton densities at the factorization scale `μf` (Collins (2011)
§10.1.4: "we define the approximator to include such renormalization"). Needs a `d`-dimensional
extension of the integrands of [G.35] (`NOTES/blockers.md` B1). -/
noncomputable def regionTermValue (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) (ε : ℂ) : ℂ :=
  sorry

/-- **[R.15] (TODO) Split of the structure function at one loop.** For `n ≤ 1` the order-`n`
structure function is the 4-dimensional integral of the remainders plus the `ε → 0` limit of the
dim-reg subtraction terms. (The PDF counterterms in the region terms cancel in the sum over the
regions of each graph, and the remainder is a 4-dimensional integrand; beyond one loop see
`NOTES/blockers.md` B1.) -/
theorem F_eq_remainder_add_regionTerms (ren : MSbarScheme th D) (hD : D.WilsonAxioms)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {n : ℕ} (hn : n ≤ 1)
    (i : StructFn) {x Q μr μf : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (hQ : 0 < Q) (hμr : 0 < μr)
    (hμf : 0 < μf) :
    F ren T n i x Q μr =
      ∑ Γ ∈ disGraphs th.nf n, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ +
        limUnder (𝓝[≠] (0 : ℂ)) fun ε =>
          ∑ Γ ∈ disGraphs th.nf n, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε := by
  sorry

/-- **[P4] (TODO) Assembly into `C ⊗ f`.** For every target obeying H3, for all large `Q`, the
order-`n` sum of the dim-reg subtraction terms (with MS-bar PDF renormalization at `μf`) tends,
as `ε → 0`, to the order-`n` term of the Cauchy product of coefficients and PDFs. -/
theorem tendsto_sum_regionTermValue (ren : MSbarScheme th D) (hD : D.WilsonAxioms)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (n : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf n, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 (∑ j ∈ Finset.range (n + 1), ∑ a : Parton th.nf,
          conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (n - j) a μf μr) x)) := by sorry

end DISFact
