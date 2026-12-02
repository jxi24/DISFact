import DISFact.Assembly.Coefficient
import DISFact.Subtraction.Remainder

/-!
# Chapter 8 — PDFs and coefficient functions: assembly (P4)

After the Ward identity (P1), the sum of the subtraction terms `C_R Γ` over all order-`n` DIS cut
graphs and their regions reorganizes into `∑_j ∑_a C^{(j)}_{i,a} ⊗ f^{(n−j)}_{a}`, with the
target-independent coefficients of [A.1] and the MS-bar PDFs of [R.11].
-/

namespace DISFact

open Filter Set

variable {th : QCDTheory} {D : DimReg}

/-- **[P4] (TODO) Assembly into `C ⊗ f`.** For every target obeying H3, the order-`n` sum of the
integrated subtraction terms equals the order-`n` term of the Cauchy product of coefficients and
PDFs, for all large `Q`. -/
theorem sum_regionTerms_eq_conv (ren : MSbarScheme th D) (hD : D.WilsonAxioms)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (n : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      ∑ Γ ∈ disGraphs th.nf n, ∑ R : Region Γ, ∫ ℓ, regionTerm th ren.ct T Γ i x Q μr R ℓ =
        ∑ j ∈ Finset.range (n + 1), ∑ a : Parton th.nf,
          conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (n - j) a μf μr) x := by sorry

end DISFact
