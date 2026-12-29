import DISFact.Graphs.LightFrontMinus
import DISFact.Assembly.HardKernelReal

/-!
# [P5.V.1.X5] The `l⁻` integral of three light-front denominators with a quadratic numerator

The numerator of the exact vertex has degree 2 in `l⁻`, one more than what converges. The value [LF.27a] is then the residue
sum without arc term. It depends on the direction of the loop only through the leading coefficient of the numerator.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Polynomial LF

/-- **[P5.V.1.X5.d7]** The residue at pole `j` of `(A₀ + A₁ M + A₂ M²) / ∏ (M - pᵢ)`. -/
noncomputable def threeRes (p : Fin 3 → ℂ) (A₀ A₁ A₂ : ℂ) (j : Fin 3) : ℂ :=
  (A₀ + A₁ * p j + A₂ * p j ^ 2) / ∏ i ∈ Finset.univ.erase j, (p j - p i)

/-- **[P5.V.1.X5.h6]** The three residues sum to the leading coefficient. -/
theorem sum_threeRes {p : Fin 3 → ℂ} (hp : Function.Injective p) (A₀ A₁ A₂ : ℂ) :
    threeRes p A₀ A₁ A₂ 0 + threeRes p A₀ A₁ A₂ 1 + threeRes p A₀ A₁ A₂ 2 = A₂ := by
  have h01 : p 0 - p 1 ≠ 0 := sub_ne_zero.2 (hp.ne (by decide))
  have h02 : p 0 - p 2 ≠ 0 := sub_ne_zero.2 (hp.ne (by decide))
  have h12 : p 1 - p 2 ≠ 0 := sub_ne_zero.2 (hp.ne (by decide))
  have h10 : p 1 - p 0 ≠ 0 := sub_ne_zero.2 (hp.ne (by decide))
  have h20 : p 2 - p 0 ≠ 0 := sub_ne_zero.2 (hp.ne (by decide))
  have h21 : p 2 - p 1 ≠ 0 := sub_ne_zero.2 (hp.ne (by decide))
  have e0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  unfold threeRes
  rw [e0, e1, e2, Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  have n1 : p 1 - p 0 = -(p 0 - p 1) := by ring
  have n2 : p 2 - p 0 = -(p 0 - p 2) := by ring
  have n3 : p 2 - p 1 = -(p 1 - p 2) := by ring
  rw [n1, n2, n3]
  field_simp
  ring

/-- **[P5.V.1.X5.h7]** Light-front poles with different `x` differ. -/
theorem lfPole_injective {n : ℕ} {x : Fin n → ℝ} (r E : Fin n → ℝ) {η : ℝ} (hη : 0 < η) (hx : ∀ j, x j ≠ 0)
    (hinj : Function.Injective x) : Function.Injective fun j => lfPole (x j) (r j) (E j) η := by
  intro i j h
  have h1 := congrArg Complex.im h
  simp only [lfPole_im] at h1
  refine hinj ?_
  have hi := hx i
  have hj := hx j
  field_simp at h1
  linarith

/-- **[P5.V.1.X5.c1] The `l⁻` integral at finite `η`**, three denominators, numerator of degree 2, loop variable `M = s m + c`
with `s = ±1`: `2πi` times the residues in the upper half-plane for `s = 1`, `-2πi` times those in the lower one for `s = -1`. -/
theorem minusValue_three {ι : Type*} [Fintype ι] [Unique ι] {s : ℤ} (hs : s = 1 ∨ s = -1) (c : ℝ) (x r E : Fin 3 → ℝ)
    {η : ℝ} (hη : 0 < η) (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) (A₀ A₁ A₂ : ℂ) :
    minusValue (fun _ => true) (fun m : ι → ℝ =>
      (A₀ + A₁ * ((s * m default + c : ℝ) : ℂ) + A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * (x j : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - E j + η * I)) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        (if s = 1 then ∑ j ∈ Finset.univ.filter (fun j => x j < 0), threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ j
          else -∑ j ∈ Finset.univ.filter (fun j => 0 < x j), threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ j)) := by
  have hss : (s : ℝ) * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hssC : (s : ℂ) * s = 1 := by exact_mod_cast hss
  have hs0 : (s : ℝ) ≠ 0 := fun h => by rw [h] at hss; simp at hss
  let P : ℂ[X] := C A₀ + C A₁ * (C (s : ℂ) * X + C (c : ℂ)) + C A₂ * (C (s : ℂ) * X + C (c : ℂ)) ^ 2
  have hP : ∀ z : ℂ, P.eval z = A₀ + A₁ * (s * z + c) + A₂ * (s * z + c) ^ 2 := fun z => by simp [P]
  have hd : P.natDegree + 1 ≤ 3 := by
    have : P.natDegree ≤ 2 := by simp only [P]; compute_degree
    omega
  have hx' : ∀ j, (s : ℝ) * x j ≠ 0 := fun j => mul_ne_zero hs0 (hx j)
  have hi' : Function.Injective fun j => (s : ℝ) * x j := fun i j h => hinj (mul_left_cancel₀ hs0 h)
  have h := minusValue_lfLoop (ι := ι) (fun j => (s : ℝ) * x j) (fun j => s * (r j + c)) E η hη hx'
    (lfPole_injective _ E hη hx' hi') P hd
  have hp : ∀ j, lfPole ((s : ℝ) * x j) (s * (r j + c)) (E j) η = s * (lfPole (x j) (r j) (E j) η - c) := fun j => by
    have hxj : (x j : ℂ) ≠ 0 := by exact_mod_cast hx j
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
    unfold lfPole
    push_cast
    field_simp
    linear_combination (η * I - E j : ℂ) * hssC
  have hres : ∀ j, residue (fun j => lfPole ((s : ℝ) * x j) (s * (r j + c)) (E j) η) P j =
      threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ j := fun j => by
    unfold residue threeRes
    simp only [hp, hP]
    have e1 : (s : ℂ) * (s * (lfPole (x j) (r j) (E j) η - c)) + c = lfPole (x j) (r j) (E j) η := by
      linear_combination (lfPole (x j) (r j) (E j) η - c) * hssC
    rw [e1]
    congr 1
    have e2 : ∀ i, (s : ℂ) * (lfPole (x j) (r j) (E j) η - c) - s * (lfPole (x i) (r i) (E i) η - c) =
      s * (lfPole (x j) (r j) (E j) η - lfPole (x i) (r i) (E i) η) := fun i => by ring
    simp only [e2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
    rw [show 3 - 1 = 2 from rfl, sq, hssC, one_mul]
  have hprod : ∏ j, (2 * (((s : ℝ) * x j : ℝ) : ℂ)) = s * ∏ j, (2 * (x j : ℂ)) := by
    simp only [Fin.prod_univ_three]
    push_cast
    linear_combination (8 * (s : ℂ) * x 0 * x 1 * x 2) * hssC
  refine Eq.trans (congrArg (minusValue _) (funext fun m => ?_)) (h.trans ?_)
  · rw [hP]
    congr 1
    · push_cast; ring
    · refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      linear_combination (-(2 * (x j : ℂ) * (r j + c))) * hssC
  · simp only [hres]
    rw [hprod]
    rcases hs with rfl | rfl
    · simp
    · have : ∀ j, ((-1 : ℤ) : ℝ) * x j < 0 ↔ 0 < x j := fun j => by push_cast; constructor <;> intro h <;> linarith
      simp only [this]
      rw [ite_eq_right (by decide)]
      push_cast
      rw [mul_inv]
      norm_num

/-- **[P5.V.1.X5.c2] Region `0 < l⁺ < K⁺`:** only the first denominator has its pole in the lower half-plane. The value is minus
the residue there, plus a multiple of the leading coefficient that does not depend on the poles. -/
theorem minusValue_three_low {ι : Type*} [Fintype ι] [Unique ι] {s : ℤ} (hs : s = 1 ∨ s = -1) (c : ℝ) (x r E : Fin 3 → ℝ)
    {η : ℝ} (hη : 0 < η) (h0 : 0 < x 0) (h1 : x 1 < 0) (h2 : x 2 < 0) (h12 : x 1 ≠ x 2) (A₀ A₁ A₂ : ℂ) :
    minusValue (fun _ => true) (fun m : ι → ℝ =>
      (A₀ + A₁ * ((s * m default + c : ℝ) : ℂ) + A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * (x j : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - E j + η * I)) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        ((if s = 1 then A₂ else 0) - threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ 0)) := by
  have hx : ∀ j, x j ≠ 0 := fun j => by fin_cases j; exacts [h0.ne', h1.ne, h2.ne]
  have hinj : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact h12 h | exact h12 h.symm | linarith
  rw [minusValue_three hs c x r E hη hx hinj]
  have f1 : Finset.univ.filter (fun j => x j < 0) = {1, 2} := by
    ext j; fin_cases j <;> simp [h0.le, h1, h2]
  have f2 : Finset.univ.filter (fun j => 0 < x j) = {0} := by
    ext j; fin_cases j <;> simp [h0, h1.le, h2.le]
  rw [f1, f2, Finset.sum_pair (by decide), Finset.sum_singleton]
  have hsum := sum_threeRes (lfPole_injective r E hη hx hinj) A₀ A₁ A₂
  congr 2
  split_ifs
  · linear_combination hsum
  · ring

/-- **[P5.V.1.X5.c3] Region `K⁺ < l⁺ < k⁺`:** only the second denominator has its pole in the upper half-plane. -/
theorem minusValue_three_high {ι : Type*} [Fintype ι] [Unique ι] {s : ℤ} (hs : s = 1 ∨ s = -1) (c : ℝ) (x r E : Fin 3 → ℝ)
    {η : ℝ} (hη : 0 < η) (h0 : 0 < x 0) (h1 : x 1 < 0) (h2 : 0 < x 2) (h02 : x 0 ≠ x 2) (A₀ A₁ A₂ : ℂ) :
    minusValue (fun _ => true) (fun m : ι → ℝ =>
      (A₀ + A₁ * ((s * m default + c : ℝ) : ℂ) + A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * (x j : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - E j + η * I)) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        (threeRes (fun j => lfPole (x j) (r j) (E j) η) A₀ A₁ A₂ 1 - (if s = 1 then 0 else A₂))) := by
  have hx : ∀ j, x j ≠ 0 := fun j => by fin_cases j; exacts [h0.ne', h1.ne, h2.ne']
  have hinj : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> first | exact h02 h | exact h02 h.symm | linarith
  rw [minusValue_three hs c x r E hη hx hinj]
  have f1 : Finset.univ.filter (fun j => x j < 0) = {1} := by
    ext j; fin_cases j <;> simp [h0.le, h1, h2.le]
  have f2 : Finset.univ.filter (fun j => 0 < x j) = {0, 2} := by
    ext j; fin_cases j <;> simp [h0, h1.le, h2]
  rw [f1, f2, Finset.sum_pair (by decide), Finset.sum_singleton]
  have hsum := sum_threeRes (lfPole_injective r E hη hx hinj) A₀ A₁ A₂
  congr 2
  split_ifs
  · ring
  · linear_combination -hsum

/-- **[P5.V.1.X5.c4] Support:** outside `0 < l⁺ < k⁺` all poles are on one side, and the value is a multiple of the leading
coefficient only. -/
theorem minusValue_three_outside {ι : Type*} [Fintype ι] [Unique ι] {s : ℤ} (hs : s = 1 ∨ s = -1) (c : ℝ) (x r E : Fin 3 → ℝ)
    {η : ℝ} (hη : 0 < η) (hx : (∀ j, 0 < x j) ∨ ∀ j, x j < 0) (hinj : Function.Injective x) (A₀ A₁ A₂ : ℂ) :
    ∃ n : ℂ, (n = 0 ∨ n = 1 ∨ n = -1) ∧ minusValue (fun _ => true) (fun m : ι → ℝ =>
      (A₀ + A₁ * ((s * m default + c : ℝ) : ℂ) + A₂ * ((s * m default + c : ℝ) : ℂ) ^ 2) /
        ∏ j, (2 * (x j : ℂ) * (((s * m default + c : ℝ) : ℂ) + r j) - E j + η * I)) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I * (n * A₂)) := by
  have hx0 : ∀ j, x j ≠ 0 := fun j => hx.elim (fun h => (h j).ne') fun h => (h j).ne
  have hsum := sum_threeRes (lfPole_injective r E hη hx0 hinj) A₀ A₁ A₂
  simp only [minusValue_three hs c x r E hη hx0 hinj]
  rcases hx with h | h
  · have f1 : Finset.univ.filter (fun j => x j < 0) = ∅ := Finset.filter_eq_empty_iff.2 fun j _ => (h j).le.not_gt
    have f2 : Finset.univ.filter (fun j => 0 < x j) = Finset.univ := Finset.filter_true_of_mem fun j _ => h j
    rw [f1, f2, Fin.sum_univ_three, hsum]
    by_cases e : s = 1
    · exact ⟨0, .inl rfl, by simp [e]⟩
    · exact ⟨-1, .inr (.inr rfl), by simp [e]⟩
  · have f1 : Finset.univ.filter (fun j => x j < 0) = Finset.univ := Finset.filter_true_of_mem fun j _ => h j
    have f2 : Finset.univ.filter (fun j => 0 < x j) = ∅ := Finset.filter_eq_empty_iff.2 fun j _ => (h j).le.not_gt
    rw [f1, f2, Fin.sum_univ_three, hsum]
    by_cases e : s = 1
    · exact ⟨1, .inr (.inl rfl), by simp [e]⟩
    · exact ⟨0, .inl rfl, by simp [e]⟩

end DISFact.NonVac
