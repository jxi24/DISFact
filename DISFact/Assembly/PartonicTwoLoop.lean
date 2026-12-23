import DISFact.Assembly.PartonicKernel
import DISFact.Assembly.BornSubtraction

namespace DISFact

variable {th : QCDTheory}

/-- **[G.38.E8]** On a fermionic target, the diagonal one-loop bare PDF
acts by the external residue times the labelled tree weight. -/
theorem conv_partonicPDFSum_two_fermion (ren : MSbarScheme th radialDimReg)
    (a : Parton th.nf) (ha : a ≠ .gluon) (μ : ℝ) (ε : ℂ) (φ : ℝ → ℂ) :
    conv (partonicPDFSum ren 2 a a μ ε) φ =
      fun y => (2 * PartonicEval.externalFieldFactor ren.ct a ε *
        partonicPDFTreeWeight a) * φ y := by
  rw [partonicPDFSum_two_eq_treeResidue ren a a μ ε (Or.inl ha),
    partonicPDFSum_tree_eq_delta]
  funext y
  simp [PartonicEval.treeResidue, conv]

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

/-- **[A.1d]** On a fermionic target the only bare graph sum remaining
above tree level is the order-four sum. The external residue stays inside
the test function, with no assumption that convolution distributes over it. -/
theorem partonicPDFRenConv_four_fermion (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (a b : Parton th.nf) (ha : a ≠ .gluon)
    (μf μr : ℝ) (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    let ψ := fun y => partonicPDFTreeWeight a * φ y
    let χ := fun y => (2 * PartonicEval.externalFieldFactor ren.ct a ε *
      partonicPDFTreeWeight a) * φ y
    let r := ((μf / μr : ℝ) : ℂ) ^ (-2 * ε : ℂ)
    partonicPDFRenConv ren 4 a b μf μr ε φ x =
      (conv (partonicPDFSum ren 4 a b μr ε) φ x +
       r * conv (ren.Z 1 b a ε) χ x +
       r ^ 2 * conv (ren.Z 2 b a ε) ψ x) +
       PowerSeries.coeff 1 (ren.couplingZa ε) * r * (1 - r) *
         conv (ren.Z 1 b a ε) ψ x := by
  rw [partonicPDFRenConv_four_diagonal ren hren, conv_partonicPDFSum_two_fermion ren a ha,
    ren.couplingPow_one_one, ren.couplingPow_diag, ren.couplingPow_one_two]
  rfl

end DISFact
