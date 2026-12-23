import DISFact.Assembly.CoefficientInduction

namespace DISFact

open Filter Topology

/-- **[A.1f]** Cancel two possibly divergent subtraction terms before taking
the regulator limit. Only the three finite remainders need to converge. -/
theorem tendsto_sub_of_split_singular {F B L s t : ℂ → ℂ} {f b l : ℂ}
    (hF : Tendsto (fun ε => F ε - (s ε + t ε)) (𝓝[≠] 0) (𝓝 f))
    (hB : Tendsto (fun ε => B ε - s ε) (𝓝[≠] 0) (𝓝 b))
    (hL : Tendsto (fun ε => L ε - t ε) (𝓝[≠] 0) (𝓝 l)) :
    Tendsto (fun ε => F ε - (B ε + L ε)) (𝓝[≠] 0) (𝓝 (f - (b + l))) := by
  have heq : (fun ε => F ε - (B ε + L ε)) =
      (fun ε => (F ε - (s ε + t ε)) - ((B ε - s ε) + (L ε - t ε))) := by
    funext ε
    ring
  rw [heq]
  exact hF.sub (hB.add hL)

/-- **[A.1]** If the order-four DIS singular part splits between the Born
and one-loop PDF subtractions and the remaining finite parts represent a regular
coefficient, both that representative and the recursive choice realize the limit.
The split may depend on the test function and evaluation point. -/
theorem coeff_two_limits_of_split_singular {th : QCDTheory} {D : DimReg}
    (ren : MSbarScheme th D) (i : StructFn) (rr rf : ℝ) (a : Parton th.nf)
    (C : CoeffFn) (hC : C.Regular)
    (hsplit : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (s t : ℂ → ℂ) (f b l : ℂ),
        Tendsto (fun ε => conv (partonicDISSum ren 4 a i 1 rr ε) φ x - (s ε + t ε))
          (𝓝[≠] 0) (𝓝 f) ∧
        Tendsto (fun ε => (∑ c, conv (coeff ren 0 i c rr rf)
          (partonicPDFRenConv ren 4 a c rf rr ε φ) x) - s ε) (𝓝[≠] 0) (𝓝 b) ∧
        Tendsto (fun ε => (∑ c, conv (coeff ren 1 i c rr rf)
          (partonicPDFRenConv ren 2 a c rf rr ε φ) x) - t ε) (𝓝[≠] 0) (𝓝 l) ∧
        f - (b + l) = conv C φ x) :
    IsCoeffLimit (coeffEpsPairing ren 2 i a rr rf (fun m c => oneLoopCoeff ren m i c rr rf)) C ∧
    IsCoeffLimit (coeffEpsPairing ren 2 i a rr rf (fun m c => oneLoopCoeff ren m i c rr rf))
      (coeff ren 2 i a rr rf) := by
  suffices h : IsCoeffLimit
      (coeffEpsPairing ren 2 i a rr rf (fun m c => oneLoopCoeff ren m i c rr rf)) C from
    ⟨h, coeff_two_isLimit ren i rr rf a ⟨C, h⟩⟩
  rw [coeffEpsPairing_two_oneLoopCoeff]
  refine ⟨hC, ?_⟩
  intro φ hφ x hx
  obtain ⟨s, t, f, b, l, hF, hB, hL, hlim⟩ := hsplit φ hφ x hx
  rw [← hlim]
  simp only [coeffEpsPairing_two]
  exact tendsto_sub_of_split_singular hF hB hL

/-- **[A.1f]** At any fixed order, cancel a finite family of singular parts
against the DIS term before taking the limit. The empty sum covers tree level. -/
theorem tendsto_sub_range_of_split_singular {j : ℕ} {F : ℂ → ℂ}
    {B s : ℕ → ℂ → ℂ} {f : ℂ} {b : ℕ → ℂ}
    (hF : Tendsto (fun ε => F ε - ∑ m ∈ Finset.range j, s m ε) (𝓝[≠] 0) (𝓝 f))
    (hB : ∀ m < j, Tendsto (fun ε => B m ε - s m ε) (𝓝[≠] 0) (𝓝 (b m))) :
    Tendsto (fun ε => F ε - ∑ m ∈ Finset.range j, B m ε)
      (𝓝[≠] 0) (𝓝 (f - ∑ m ∈ Finset.range j, b m)) := by
  have hsum : Tendsto (fun ε => ∑ m ∈ Finset.range j, (B m ε - s m ε))
      (𝓝[≠] 0) (𝓝 (∑ m ∈ Finset.range j, b m)) := by
    apply tendsto_finsetSum
    exact fun m hm => hB m (Finset.mem_range.mp hm)
  simpa only [Finset.sum_sub_distrib, sub_sub_sub_cancel_right] using hF.sub hsum

/-- **[A.1]** A finite-part computation at order j supplies the recursive
coefficient limit, assuming the singular terms cancel for every smooth test.
The index m groups all partons contributing at a given lower hard order. -/
theorem coeff_limit_of_split_singular {th : QCDTheory} {D : DimReg}
    (ren : MSbarScheme th D) (j : ℕ) (i : StructFn) (rr rf : ℝ) (a : Parton th.nf)
    (C : CoeffFn) (hC : C.Regular)
    (hsplit : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (s : ℕ → ℂ → ℂ) (f : ℂ) (b : ℕ → ℂ),
        Tendsto (fun ε => conv (partonicDISSum ren (2 * j) a i 1 rr ε) φ x -
          ∑ m ∈ Finset.range j, s m ε) (𝓝[≠] 0) (𝓝 f) ∧
        (∀ m < j, Tendsto (fun ε => (∑ c, conv (coeff ren m i c rr rf)
          (partonicPDFRenConv ren (2 * (j - m)) a c rf rr ε φ) x) - s m ε)
          (𝓝[≠] 0) (𝓝 (b m))) ∧
        f - (∑ m ∈ Finset.range j, b m) = conv C φ x) :
    IsCoeffLimit (coeffEpsPairing ren j i a rr rf (fun m c => coeff ren m i c rr rf))
      (coeff ren j i a rr rf) := by
  rw [coeff_eq_chooseCoeff ren i rr rf j a]
  refine chooseCoeff_spec_of_exists ⟨C, hC, ?_⟩
  intro φ hφ x hx
  obtain ⟨s, f, b, hF, hB, hlim⟩ := hsplit φ hφ x hx
  rw [← hlim]
  exact tendsto_sub_range_of_split_singular
    (B := fun m ε => ∑ c, conv (coeff ren m i c rr rf)
      (partonicPDFRenConv ren (2 * (j - m)) a c rf rr ε φ) x) hF hB

end DISFact
