import DISFact.Assembly.PartonicKernel
import DISFact.Assembly.BornSubtraction

namespace DISFact

variable {th : QCDTheory}

/-- **[G.38.E8]** The diagonal radial PDF acts by the combined
external and operator residue times the labelled tree weight. -/
theorem conv_partonicPDFSum_two_diagonal (ren : MSbarScheme th radialDimReg)
    (a : Parton th.nf) (μ : ℝ) (ε : ℂ) (φ : ℝ → ℂ) :
    conv (partonicPDFSum ren 2 a a μ ε) φ =
      fun y => ((2 * PartonicEval.externalFieldFactor ren.ct a ε + pdfFieldCt ren.ct a ε) *
        partonicPDFTreeWeight a) * φ y := by
  rw [partonicPDFSum_two_eq_born, partonicPDFSum_tree_eq_delta]
  funext y
  simp [conv]

/-- **[A.1d]** At coupling power four all intermediate species sums collapse.
The remaining diagonal order-two PDF can still include the B44 gluon channel. -/
theorem partonicPDFRenConv_four_diagonal (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (a b : Parton th.nf) (μf μr : ℝ) (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    let ψ := fun y => partonicPDFTreeWeight a * φ y
    partonicPDFRenConv ren 4 a b μf μr ε φ x =
      (conv (partonicPDFSum ren 4 a b μr ε) φ x +
       ren.couplingPow 1 1 ε (μf / μr) *
         conv (ren.Z 1 b a ε) (conv (partonicPDFSum ren 2 a a μr ε) φ) x +
       ren.couplingPow 2 2 ε (μf / μr) * conv (ren.Z 2 b a ε) ψ x) +
       ren.couplingPow 1 2 ε (μf / μr) * conv (ren.Z 1 b a ε) ψ x := by
  rw [partonicPDFRenConv_four_split ren μr μf hren]
  dsimp only
  rw [partonicKernel_two, partonicKernel_tree, partonicKernel_tree]

/-- **[A.1d]** At order four the diagonal order-two PDF contributes
only the combined residue inside the test function, for all targets. -/
theorem partonicPDFRenConv_four_residue (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (a b : Parton th.nf)
    (μf μr : ℝ) (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    let ψ := fun y => partonicPDFTreeWeight a * φ y
    let χ := fun y => ((2 * PartonicEval.externalFieldFactor ren.ct a ε + pdfFieldCt ren.ct a ε) *
      partonicPDFTreeWeight a) * φ y
    let r := ((μf / μr : ℝ) : ℂ) ^ (-2 * ε : ℂ)
    partonicPDFRenConv ren 4 a b μf μr ε φ x =
      (conv (partonicPDFSum ren 4 a b μr ε) φ x +
       r * conv (ren.Z 1 b a ε) χ x +
       r ^ 2 * conv (ren.Z 2 b a ε) ψ x) +
       PowerSeries.coeff 1 (ren.couplingZa ε) * r * (1 - r) *
         conv (ren.Z 1 b a ε) ψ x := by
  rw [partonicPDFRenConv_four_diagonal ren hren, conv_partonicPDFSum_two_diagonal ren a,
    ren.couplingPow_one_one, ren.couplingPow_diag, ren.couplingPow_one_two]
  rfl

end DISFact
