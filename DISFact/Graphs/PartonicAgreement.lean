import DISFact.Graphs.PartonicValues
import DISFact.Graphs.PartonicRealZ
import DISFact.Graphs.GraphExprExamples

/-! # Agreement of labelled partonic graph values with the phase-C library -/

namespace DISFact.PartonicEval

open Set Complex _root_.DISFact.GE

/-- **[G.37.R14.check]** (TODO) The labelled two-particle quark DIS
contributions give physical `F₂`. Multiplication by `z` acts on the test
function in the pairing with [G.37.R14]. -/
theorem realEmission_agreement (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      FR.pair (partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε) φ) =
      (th.charge f : ℂ) ^ 2 *
        FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) (fun z => (z : ℂ) * φ z) := by
  sorry

/-- **[G.37.G9.check]** (TODO) The labelled fusion graphs sum to the gluon
coefficient, weighted by the squared charge of each produced flavour. -/
theorem gluonFusion_agreement (th : QCDTheory) (ct : CounterTerms th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      FR.pair (partonicDISValue th radialDimReg ct .gluon Γ .F2 Q μ ε) φ) =
      (∑ f : Fin th.nf, (th.charge f : ℂ) ^ 2) *
        FR.pair (PartonicR.gluonC2Coeff μ (Q ^ 2) ε) (fun z => (z : ℂ) * φ z) := by
  sorry

/-- **[G.37.V6.check]** (TODO) Each vertex interference gives a one-sided form
factor times the Born endpoint, with the labelling weight of the corrected
graph. The right-side boundary prescription conjugates the form factor
analytically in `ε`. -/
theorem vertex_agreement (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (left : Bool) (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ)
    (hGauge : th.gaugeParam = 1) (hε : ε ≠ 0) (hNorm : ‖ε‖ < 1 / 2) :
    let base := vertexCorrLeft f
    let Γ : CutGraph th.nf :=
      if left then base else
        ⟨{ base.g with field := fun h => (base.g.field h).dual },
          fun v => v == 0 || !base.side v⟩
    let F := fun e => PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) e
    partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      partonicTreeDelta Γ
        ((th.charge f : ℂ) ^ 2 * (if left then F ε else star (F (star ε)))) := by
  sorry

end DISFact.PartonicEval
