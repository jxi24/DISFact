import DISFact.Assembly.Coefficient
import DISFact.Graphs.PartonicPDFScaleless

namespace DISFact

variable {th : QCDTheory}

/-- **[A.1c]** The order-zero bare PDF vanishes between distinct species,
including distinct flavors, before any sum over partons. -/
theorem partonicPDFSum_zero_of_ne {D : DimReg} (ren : MSbarScheme th D)
    (a b : Parton th.nf) (μ : ℝ) (ε : ℂ) (hab : a ≠ b) :
    partonicPDFSum ren 0 a b μ ε = 0 := by
  have hval : ∀ Γ ∈ pdfGraphs th.nf b 0, partonicPDFValue th D ren.ct a b Γ μ ε = 0 := by
    intro Γ hΓ
    have hk : Γ.g.gPower = 0 := by
      simp only [pdfGraphs, Set.Finite.mem_toFinset] at hΓ
      exact hΓ.2
    simp [partonicPDFValue, hk, hab]
  unfold partonicPDFSum coeffGraphSum
  simp only [show ¬((0 : ℕ) = 2) by decide, ↓reduceIte]
  change (⟨_, _, _⟩ : CoeffFn) = ⟨0, 0, 0⟩
  congr 1
  · exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl

/-- **[G.38.E8]** The order-two radial PDF has only the Born delta
weighted by the two external residues and the B120 operator counterterm.
For gluon in gluon this uses the one-loop scope convention of #279. -/
theorem partonicPDFSum_two_eq_born (ren : MSbarScheme th radialDimReg)
    (a b : Parton th.nf) (μ : ℝ) (ε : ℂ) :
    partonicPDFSum ren 2 a b μ ε =
      ⟨(2 * PartonicEval.externalFieldFactor ren.ct a ε + pdfFieldCt ren.ct b ε) *
        (partonicPDFSum ren 0 a b μ ε).delta, 0, 0⟩ := by
  have hval : ∀ Γ ∈ pdfGraphs th.nf b 2,
      partonicPDFValue th radialDimReg ren.ct a b Γ μ ε = 0 := by
    intro Γ hΓ
    simp only [pdfGraphs, Set.Finite.mem_toFinset] at hΓ
    by_cases hchannel : a ≠ .gluon ∨ b ≠ .gluon
    · exact PartonicEval.partonicPDFValue_scaleless th ren.ct a b Γ μ ε hΓ.2 hchannel
    push Not at hchannel
    simp [partonicPDFValue, hΓ.2, hchannel.1, hchannel.2]
  have hd : (∑ Γ ∈ pdfGraphs th.nf b 2,
      (partonicPDFValue th radialDimReg ren.ct a b Γ μ ε).delta) = 0 :=
    Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl
  simp only [partonicPDFSum, show ¬((0 : ℕ) = 2) by decide, ↓reduceIte,
    partonicPDFOrderTwo, PartonicEval.sumWithResidue, PartonicEval.treeResidue,
    coeffGraphSum, hd, zero_add, Finset.mul_sum, add_mul]
  congr 1
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl

/-- **[A.1c]** At order two all off-diagonal bare PDF sums vanish in radial
dimensional regularization, since their Born residue also vanishes. -/
theorem partonicPDFSum_two_of_ne (ren : MSbarScheme th radialDimReg)
    (a b : Parton th.nf) (μ : ℝ) (ε : ℂ) (hab : a ≠ b) :
    partonicPDFSum ren 2 a b μ ε = 0 := by
  rw [partonicPDFSum_two_eq_born, partonicPDFSum_zero_of_ne ren a b μ ε hab]
  change (⟨_ * (0 : ℂ), 0, 0⟩ : CoeffFn) = ⟨0, 0, 0⟩
  rw [mul_zero]

/-- **[G.38.E8]** For a quark or antiquark, the bare operator field
counterterm cancels both external half-residues at the same scale. -/
theorem partonicPDFSum_two_fermion (ren : MSbarScheme th radialDimReg)
    (a : Parton th.nf) (ha : a ≠ .gluon) (μ : ℝ) (ε : ℂ) :
    partonicPDFSum ren 2 a a μ ε = 0 := by
  rw [partonicPDFSum_two_eq_born]
  have cancel : 2 * PartonicEval.externalFieldFactor ren.ct a ε + pdfFieldCt ren.ct a ε = 0 := by
    cases a <;> simp [PartonicEval.externalFieldFactor, pdfFieldCt] at ha ⊢ <;> ring
  rw [cancel, zero_mul]
  rfl

end DISFact
