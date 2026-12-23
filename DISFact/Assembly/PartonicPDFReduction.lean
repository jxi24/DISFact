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

/-- **[G.38.E8]** In the channels covered by [G.38.E23], the order-two
graph sum leaves exactly the external residue of the tree sum. The
gluon-on-gluon channel awaits the operator extension in B44. -/
theorem partonicPDFSum_two_eq_treeResidue (ren : MSbarScheme th radialDimReg)
    (a b : Parton th.nf) (μ : ℝ) (ε : ℂ) (hchannel : a ≠ .gluon ∨ b ≠ .gluon) :
    partonicPDFSum ren 2 a b μ ε =
      PartonicEval.treeResidue ren.ct a ε (partonicPDFSum ren 0 a b μ ε) := by
  have hval : ∀ Γ ∈ pdfGraphs th.nf b 2,
      partonicPDFValue th radialDimReg ren.ct a b Γ μ ε = 0 := by
    intro Γ hΓ
    simp only [pdfGraphs, Set.Finite.mem_toFinset] at hΓ
    exact PartonicEval.partonicPDFValue_scaleless th ren.ct a b Γ μ ε hΓ.2 hchannel
  have hd : (∑ Γ ∈ pdfGraphs th.nf b 2,
      (partonicPDFValue th radialDimReg ren.ct a b Γ μ ε).delta) = 0 :=
    Finset.sum_eq_zero fun Γ hΓ => by rw [hval Γ hΓ]; rfl
  simp only [partonicPDFSum, show ¬((0 : ℕ) = 2) by decide, ↓reduceIte,
    partonicPDFOrderTwo, PartonicEval.sumWithResidue, PartonicEval.treeResidue,
    coeffGraphSum, hd, zero_add, Finset.mul_sum]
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
  have hc : a ≠ .gluon ∨ b ≠ .gluon := by
    by_cases ha : a = .gluon
    · exact Or.inr fun hb => hab (ha.trans hb.symm)
    · exact Or.inl ha
  rw [partonicPDFSum_two_eq_treeResidue ren a b μ ε hc,
    partonicPDFSum_zero_of_ne ren a b μ ε hab]
  change (⟨_ * (0 : ℂ), 0, 0⟩ : CoeffFn) = ⟨0, 0, 0⟩
  rw [mul_zero]

end DISFact
