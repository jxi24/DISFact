import DISFact.Assembly.PartonicPDFReduction

namespace DISFact

variable {th : QCDTheory} {D : DimReg}

/-- **[A.1c]** Sum of the labelled tree PDF endpoint weights for the matching
external parton, evaluated at unit incoming plus momentum. -/
noncomputable def partonicPDFTreeWeight {nf : ℕ} (a : Parton nf) : ℂ :=
  ∑ Γ ∈ pdfGraphs nf a 0, (PartonicEval.pdfTree a a Γ 1).delta

/-- **[A.1c]** The diagonal tree PDF is a pure endpoint distribution
independent of the scale and regulator. -/
theorem partonicPDFSum_tree_eq_delta (ren : MSbarScheme th D) (a : Parton th.nf)
    (μ : ℝ) (ε : ℂ) :
    partonicPDFSum ren 0 a a μ ε = ⟨partonicPDFTreeWeight a, 0, 0⟩ := by
  classical
  have htree (Γ : CutGraph th.nf) (hΓ : Γ ∈ pdfGraphs th.nf a 0) :
      PartonicEval.pdfTree a a Γ 1 = partonicPDFValue th D ren.ct a a Γ μ ε := by
    simp only [pdfGraphs, Set.Finite.mem_toFinset] at hΓ
    exact PartonicEval.pdfTree_eq th D ren.ct a a Γ 1 μ ε (by norm_num) hΓ.2
  have hp (Γ : CutGraph th.nf) : (PartonicEval.pdfTree a a Γ 1).plus = 0 ∧
      (PartonicEval.pdfTree a a Γ 1).reg = 0 := by
    unfold PartonicEval.pdfTree
    split <;> exact ⟨rfl, rfl⟩
  unfold partonicPDFSum coeffGraphSum partonicPDFTreeWeight
  simp only [show ¬((0 : ℕ) = 2) by decide, ↓reduceIte]
  congr 1
  · exact Finset.sum_congr rfl fun Γ hΓ => congrArg CoeffFn.delta (htree Γ hΓ).symm
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [← htree Γ hΓ, (hp Γ).1]; rfl
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [← htree Γ hΓ, (hp Γ).2]; rfl

/-- **[A.1d]** An intermediate parton sum reduces to the external species
whenever the bare PDF vanishes off the diagonal at this order. -/
theorem partonicKernel_of_diagonal (ren : MSbarScheme th D) (a b : Parton th.nf)
    (j k : ℕ) (μ : ℝ) (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ)
    (h : ∀ c, a ≠ c → partonicPDFSum ren k a c μ ε = 0) :
    (∑ c, conv (ren.Z j b c ε) (conv (partonicPDFSum ren k a c μ ε) φ) x) =
      conv (ren.Z j b a ε) (conv (partonicPDFSum ren k a a μ ε) φ) x := by
  refine Finset.sum_eq_single_of_mem a (Finset.mem_univ a) ?_
  intro c _ hc
  rw [h c (Ne.symm hc)]
  have hz : conv 0 φ = fun _ => 0 := funext (conv_zero φ)
  rw [hz]
  simp [conv]

/-- **[A.1d]** The tree PDF insertion keeps its labelled weight inside
the test function, with no linearity or integrability assumption on the kernel. -/
theorem partonicKernel_tree (ren : MSbarScheme th D) (a b : Parton th.nf)
    (j : ℕ) (μ : ℝ) (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    (∑ c, conv (ren.Z j b c ε) (conv (partonicPDFSum ren 0 a c μ ε) φ) x) =
      conv (ren.Z j b a ε) (fun y => partonicPDFTreeWeight a * φ y) x := by
  have ht : conv (partonicPDFSum ren 0 a a μ ε) φ =
      fun y => partonicPDFTreeWeight a * φ y := by
    funext y
    rw [partonicPDFSum_tree_eq_delta]
    simp [conv]
  rw [partonicKernel_of_diagonal ren a b j 0 μ ε φ x
    (fun c hc => partonicPDFSum_zero_of_ne ren a c μ ε hc), ht]

/-- **[A.1d]** With radial dimensional regularization, only the matching
bare order-two PDF enters the kernel insertion. -/
theorem partonicKernel_two (ren : MSbarScheme th radialDimReg) (a b : Parton th.nf)
    (j : ℕ) (μ : ℝ) (ε : ℂ) (φ : ℝ → ℂ) (x : ℝ) :
    (∑ c, conv (ren.Z j b c ε) (conv (partonicPDFSum ren 2 a c μ ε) φ) x) =
      conv (ren.Z j b a ε) (conv (partonicPDFSum ren 2 a a μ ε) φ) x :=
  partonicKernel_of_diagonal ren a b j 2 μ ε φ x
    (fun c hc => partonicPDFSum_two_of_ne ren a c μ ε hc)

end DISFact
