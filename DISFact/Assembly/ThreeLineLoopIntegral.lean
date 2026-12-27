import DISFact.Assembly.ThreeLineLoop

/-!
# [R.15a.3.E.h2y35] N1e: the `l⁻` integral of the closed form

`yₙ = l⁻ + Mₙ` with pairwise distinct `Mₙ`. `A₀(l⁻)` [R.15a.3.E.h2y31f] vanishes outside
`(−max M, −min M)` and is affine on each of the two intervals between the points `−Mₙ`. Its integral is
`iπ [−½(m₀₁ + m₁₀) + ½(m₂₂ + m₃₃)]`: no outer transverse or plus momentum is left.
-/

namespace DISFact.LF

open Finset MeasureTheory

/-- **[R.15a.3.E.h2y35a]** The value of the `l⁻` integral, as a coefficient matrix. -/
noncomputable def tgtMat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(1 / 2), 0, 0; -(1 / 2), 0, 0, 0; 0, 0, 1 / 2, 0; 0, 0, 0, 1 / 2]

set_option maxRecDepth 8000 in
/-- **[R.15a.3.E.h2y35b]** The bracket is affine in `l⁻`. -/
theorem brMat_affine (M r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k j l : Fin 3) (μ ν : Fin 4) (s : ℝ) :
    brMat (fun n => s + M n) r ρ k j l μ ν = brMat (fun n => 0 + M n) r ρ k j l μ ν +
      (brMat (fun n => 1 + M n) r ρ k j l μ ν - brMat (fun n => 0 + M n) r ρ k j l μ ν) * s := by
  fin_cases μ <;> fin_cases ν <;> simp [brMat, add_sub_add_left_eq_sub] <;> ring

/-- **[R.15a.3.E.h2y35b]** -/
theorem continuous_brMat (M r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k j l : Fin 3) (μ ν : Fin 4) :
    Continuous fun s : ℝ => brMat (fun n => s + M n) r ρ k j l μ ν := by
  rw [funext (brMat_affine M r ρ k j l μ ν)]
  fun_prop

/-- **[R.15a.3.E.h2y35b]** The integral of an affine function by the midpoint. -/
theorem integral_brMat (M r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (k j l : Fin 3) (μ ν : Fin 4) (a b : ℝ) :
    ∫ s in a..b, brMat (fun n => s + M n) r ρ k j l μ ν =
      (b - a) * brMat (fun n => (a + b) / 2 + M n) r ρ k j l μ ν := by
  rw [brMat_affine M r ρ k j l μ ν ((a + b) / 2)]
  rw [intervalIntegral.integral_congr fun s _ => brMat_affine M r ρ k j l μ ν s,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

set_option maxRecDepth 8000 in
/-- **[R.15a.3.E.h2y35c] The coefficients:** the two intervals together, for `t`, `m`, `b` the lines with the
largest, middle and smallest `Mₙ`. -/
theorem brMat_midpoints {M : Fin 3 → ℝ} (r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) {t m b : Fin 3}
    (h1 : M m - M t ≠ 0) (h2 : M b - M t ≠ 0) (h3 : M m - M b ≠ 0) (μ ν : Fin 4) :
    1 / ((M m - M t) * (M b - M t)) * ((-M m - -M t) * brMat (fun n => (-M t + -M m) / 2 + M n) r ρ t m b μ ν) +
      -1 / ((M t - M b) * (M m - M b)) *
        ((-M b - -M m) * brMat (fun n => (-M m + -M b) / 2 + M n) r ρ b t m μ ν) = tgtMat μ ν := by
  have h4 : M t - M b ≠ 0 := fun h => h2 (by linarith)
  fin_cases μ <;> fin_cases ν <;> simp [brMat, tgtMat, add_sub_add_left_eq_sub] <;>
    rw [← neg_sub (M t) (M b)] at * <;> field_simp <;> ring

/-- **[R.15a.3.E.h2y35d]** The top line is alone exactly for `−M_t < l⁻ < −M_m`. -/
theorem lone_top {s t m b : ℝ} (h1 : b < m) (h2 : m < t) :
    ((s + m) * (s + t) < 0 ∧ (s + b) * (s + t) < 0) ↔ s ∈ Set.Ioo (-t) (-m) := by
  constructor
  · rintro ⟨h, -⟩
    rcases mul_neg_iff.1 h with h | h
    · linarith [h.1, h.2]
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · rintro ⟨h, h'⟩
    exact ⟨mul_neg_of_neg_of_pos (by linarith) (by linarith), mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩

/-- **[R.15a.3.E.h2y35d]** The bottom line is alone exactly for `−M_m < l⁻ < −M_b`. -/
theorem lone_bot {s t m b : ℝ} (h1 : b < m) (h2 : m < t) :
    ((s + m) * (s + b) < 0 ∧ (s + t) * (s + b) < 0) ↔ s ∈ Set.Ioo (-m) (-b) := by
  constructor
  · rintro ⟨h, -⟩
    rcases mul_neg_iff.1 h with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · linarith [h.1, h.2]
  · rintro ⟨h, h'⟩
    exact ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith), mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩

/-- **[R.15a.3.E.h2y35d]** The middle line is never alone. -/
theorem not_lone_mid {s t m b : ℝ} (h1 : b < m) (h2 : m < t) :
    ¬ ((s + t) * (s + m) < 0 ∧ (s + b) * (s + m) < 0) := by
  rintro ⟨h, h'⟩
  rcases mul_neg_iff.1 h with h | h <;> rcases mul_neg_iff.1 h' with h' | h' <;>
    linarith [h.1, h.2, h'.1, h'.2]

open Classical in
/-- **[R.15a.3.E.h2y35e]** The term of the line `k` in [R.15a.3.E.h2y31f], with the two other lines named. -/
noncomputable def loneTerm (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) (k j l : Fin 3) : ℂ :=
  if y j * y k < 0 ∧ y l * y k < 0 then Real.pi * Complex.I *
    (((if y k < 0 then -1 else 1) / ((y j - y k) * (y l - y k)) : ℝ) *
      ∑ μ, ∑ ν, (brMat y r ρ k j l μ ν : ℂ) * m μ ν) else 0

/-- **[R.15a.3.E.h2y35e]** -/
theorem loneTerm_comm (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) (k j l : Fin 3) :
    loneTerm y r ρ m k j l = loneTerm y r ρ m k l j := by
  simp only [loneTerm, brMat_comm y r ρ k j l, and_comm (a := y j * y k < 0), mul_comm (y j - y k)]

/-- **[R.15a.3.E.h2y35e]** -/
theorem loopA0_eq_loneTerm (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) :
    loopA0 y r ρ m = ∑ k, loneTerm y r ρ m k (k + 1) (k + 2) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [loneTerm, loneBracket_eq, Lone, lonePref]

/-- **[R.15a.3.E.h2y35e]** With the lines ordered in any way. -/
theorem loopA0_eq_three (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) {t c b : Fin 3}
    (h1 : t ≠ c) (h2 : t ≠ b) (h3 : c ≠ b) :
    loopA0 y r ρ m = loneTerm y r ρ m t c b + loneTerm y r ρ m c t b + loneTerm y r ρ m b c t := by
  have h : (univ : Finset (Fin 3)) = {t, c, b} := by revert t c b; decide
  have key : ∀ k j l : Fin 3, k ≠ j → k ≠ l → j ≠ l →
      loneTerm y r ρ m k (k + 1) (k + 2) = loneTerm y r ρ m k j l := by
    intro k j l e1 e2 e3
    have : (j = k + 1 ∧ l = k + 2) ∨ (j = k + 2 ∧ l = k + 1) := by revert k j l; decide
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact loneTerm_comm _ _ _ _ _ _ _
  rw [loopA0_eq_loneTerm, h, Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
    Finset.sum_singleton, key t c b h1 h2 h3, key c t b h1.symm h3 h2, key b c t h3.symm h2.symm h1.symm]
  ring

/-- **[R.15a.3.E.h2y35f]** On one interval: `A₀` is a continuous function times an indicator. -/
theorem integral_interval (M r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) (k j l : Fin 3)
    (c a b : ℝ) (hab : a ≤ b) {f : ℝ → ℂ} (hf : f = (Set.Ioo a b).indicator fun s =>
      Real.pi * Complex.I * ((c : ℂ) * ∑ μ, ∑ ν, (brMat (fun n => s + M n) r ρ k j l μ ν : ℂ) * m μ ν)) :
    Integrable f ∧ ∫ s, f s = Real.pi * Complex.I * ∑ μ, ∑ ν,
      ((c * ((b - a) * brMat (fun n => (a + b) / 2 + M n) r ρ k j l μ ν) : ℝ) : ℂ) * m μ ν := by
  have hc : ∀ μ ν, Continuous fun s : ℝ => (brMat (fun n => s + M n) r ρ k j l μ ν : ℂ) * m μ ν := fun μ ν =>
    (Complex.continuous_ofReal.comp (continuous_brMat M r ρ k j l μ ν)).mul continuous_const
  have hC : Continuous fun s : ℝ => Real.pi * Complex.I * ((c : ℂ) *
      ∑ μ, ∑ ν, (brMat (fun n => s + M n) r ρ k j l μ ν : ℂ) * m μ ν) :=
    continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => hc μ ν))
  subst hf
  refine ⟨((hC.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo, ?_⟩
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun μ _ =>
      (continuous_finsetSum _ fun ν _ => hc μ ν).intervalIntegrable _ _, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [intervalIntegral.integral_finsetSum fun ν _ => (hc μ ν).intervalIntegrable _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_brMat]
  push_cast; ring

/-- **[R.15a.3.E.h2y35g]** N1e for lines ordered as `M_b < M_c < M_t`. -/
theorem integral_loopA0_of_lt {M : Fin 3 → ℝ} (r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ)
    {t c b : Fin 3} (h1 : M b < M c) (h2 : M c < M t) :
    Integrable (fun s : ℝ => loopA0 (fun n => s + M n) r ρ m) ∧
      ∫ s : ℝ, loopA0 (fun n => s + M n) r ρ m =
        Real.pi * Complex.I * ∑ μ, ∑ ν, (tgtMat μ ν : ℂ) * m μ ν := by
  have n1 : t ≠ c := fun h => by rw [h] at h2; exact lt_irrefl _ h2
  have n2 : c ≠ b := fun h => by rw [h] at h1; exact lt_irrefl _ h1
  have n3 : t ≠ b := fun h => by rw [h] at h2; exact lt_asymm h1 h2
  obtain ⟨i1, e1⟩ := integral_interval M r ρ m t c b (1 / ((M c - M t) * (M b - M t))) (-M t) (-M c)
    (by linarith) (f := fun s => loneTerm (fun n => s + M n) r ρ m t c b) (by
      funext s
      by_cases h : s ∈ Set.Ioo (-M t) (-M c)
      · have hy : ¬ s + M t < 0 := by linarith [h.1]
        rw [Set.indicator_of_mem h]
        simp only [loneTerm, (lone_top h1 h2).2 h, and_self, ite_true, hy, ite_false, add_sub_add_left_eq_sub]
      · rw [Set.indicator_of_notMem h]
        exact if_neg fun h' => h ((lone_top h1 h2).1 h'))
  obtain ⟨i2, e2⟩ := integral_interval M r ρ m b c t (-1 / ((M t - M b) * (M c - M b))) (-M c) (-M b)
    (by linarith) (f := fun s => loneTerm (fun n => s + M n) r ρ m b c t) (by
      funext s
      by_cases h : s ∈ Set.Ioo (-M c) (-M b)
      · have hy : s + M b < 0 := by linarith [h.2]
        rw [Set.indicator_of_mem h]
        simp only [loneTerm, (lone_bot h1 h2).2 h, and_self, ite_true, hy, add_sub_add_left_eq_sub,
          mul_comm (M t - M b)]
      · rw [Set.indicator_of_notMem h]
        exact if_neg fun h' => h ((lone_bot h1 h2).1 h'))
  have hs : (fun s : ℝ => loopA0 (fun n => s + M n) r ρ m) = fun s =>
      loneTerm (fun n => s + M n) r ρ m t c b + loneTerm (fun n => s + M n) r ρ m b c t := by
    funext s
    have h0 : loneTerm (fun n => s + M n) r ρ m c t b = 0 := if_neg (not_lone_mid h1 h2)
    rw [loopA0_eq_three _ r ρ m n1 n3 n2, h0, add_zero]
  rw [hs]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, e1, e2, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← add_mul, ← Complex.ofReal_add, brMat_comm _ r ρ b c t,
    brMat_midpoints r ρ (sub_ne_zero.2 h2.ne) (sub_ne_zero.2 (h1.trans h2).ne) (sub_ne_zero.2 h1.ne')]

/-- **[R.15a.3.E.h2y35h] N1e:** for pairwise distinct `Mₙ`, `l⁻ ↦ A₀(l⁻)` is integrable and its integral is
`iπ [−½(m₀₁ + m₁₀) + ½(m₂₂ + m₃₃)]`, for every numerator `m`. -/
theorem integral_loopA0 {M : Fin 3 → ℝ} (hM : Function.Injective M) (r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ)
    (m : Fin 4 → Fin 4 → ℂ) :
    Integrable (fun s : ℝ => loopA0 (fun n => s + M n) r ρ m) ∧
      ∫ s : ℝ, loopA0 (fun n => s + M n) r ρ m =
        Real.pi * Complex.I * (-(m 0 1 + m 1 0) / 2 + (m 2 2 + m 3 3) / 2) := by
  have ht : ∑ μ, ∑ ν, (tgtMat μ ν : ℂ) * m μ ν = -(m 0 1 + m 1 0) / 2 + (m 2 2 + m 3 3) / 2 := by
    simp [tgtMat, Fin.sum_univ_four]; ring
  rw [← ht]
  have a : M 0 ≠ M 1 := hM.ne (by decide)
  have b : M 0 ≠ M 2 := hM.ne (by decide)
  have c : M 1 ≠ M 2 := hM.ne (by decide)
  rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b <;>
    rcases lt_or_gt_of_ne c with c | c
  · exact integral_loopA0_of_lt r ρ m a c
  · exact integral_loopA0_of_lt r ρ m b c
  · exact absurd (a.trans c) (lt_asymm b)
  · exact integral_loopA0_of_lt r ρ m b a
  · exact integral_loopA0_of_lt r ρ m a b
  · exact absurd (b.trans c) (lt_asymm a)
  · exact integral_loopA0_of_lt r ρ m c b
  · exact integral_loopA0_of_lt r ρ m c a

/-! ### With an integrable weight in the plus components -/

/-- **[R.15a.3.E.h2y36a]** The closed form is affine in `r`. -/
theorem loopA0_affine (y r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) :
    loopA0 y r ρ m = loopA0 y 0 ρ m +
      ∑ n, (r n : ℂ) * (loopA0 y (Pi.single n 1) ρ m - loopA0 y 0 ρ m) := by
  let L : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k r => r 0 + r 1 - 2 * r k -
    y (k + 1) * (r (k + 1) - r k) / (y (k + 1) - y k) - y (k + 2) * (r (k + 2) - r k) / (y (k + 2) - y k)
  have h1 : ∀ k r, loneBracket y r ρ m k = loneBracket y 0 ρ m k + (L k r : ℂ) * m 0 0 := by
    intro k r
    simp only [loneBracket, L, Pi.zero_apply]
    push_cast
    ring
  have h2 : ∀ k, L k r = ∑ n, r n * L k (Pi.single n 1) := by
    intro k
    fin_cases k <;> simp [L, Fin.sum_univ_three, Pi.single_apply] <;> ring
  have hb : ∀ k, loneBracket y r ρ m k = loneBracket y 0 ρ m k +
      ∑ n, (r n : ℂ) * (loneBracket y (Pi.single n 1) ρ m k - loneBracket y 0 ρ m k) := by
    intro k
    rw [h1 k r, h2, Complex.ofReal_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [h1 k (Pi.single n 1)]
    push_cast
    ring
  have alg : ∀ (P p B₀ : ℂ) (B x : Fin 3 → ℂ), P * (p * (B₀ + ∑ n, x n * (B n - B₀))) =
      P * (p * B₀) + ∑ n, x n * (P * (p * B n) - P * (p * B₀)) := fun P p B₀ B x => by
    simp only [Fin.sum_univ_three]; ring
  simp only [loopA0, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Lone y k
  · simp only [h, ite_true]
    rw [hb k]
    exact alg _ _ _ _ _
  · simp only [h, ite_false, sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- **[R.15a.3.E.h2y36b] N1e under the blob:** for `w` integrable, `|rₙ| ≤ R` where `w ≠ 0`, and pairwise distinct
`Mₙ`, the `l⁻` integral of `∫ w(a) A₀(l⁻, r(a))` is `iπ [−½(m₀₁ + m₁₀) + ½(m₂₂ + m₃₃)] ∫ w`. -/
theorem integral_weighted_loopA0 {α : Type*} [MeasurableSpace α] {μ : Measure α} {w : α → ℂ}
    (hw : Integrable w μ) {r : α → Fin 3 → ℝ} (hr : Measurable r) {R : ℝ} (hwr : ∀ a, w a ≠ 0 → r a ∈ rBox R)
    {M : Fin 3 → ℝ} (hM : Function.Injective M) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) :
    Integrable (fun s : ℝ => ∫ a, w a * loopA0 (fun n => s + M n) (r a) ρ m ∂μ) ∧
    ∫ s : ℝ, ∫ a, w a * loopA0 (fun n => s + M n) (r a) ρ m ∂μ =
      Real.pi * Complex.I * (-(m 0 1 + m 1 0) / 2 + (m 2 2 + m 3 3) / 2) * ∫ a, w a ∂μ := by
  have hwn : ∀ n, Integrable (fun a => w a * (r a n : ℂ)) μ := fun n => by
    refine (hw.norm.mul_const R).mono' (hw.aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp ((measurable_pi_apply n).comp hr)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun a => ?_)
    by_cases h0 : w a = 0
    · simp [h0]
    · rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hwr a h0 n) (norm_nonneg _)
  have e : ∀ s : ℝ, ∫ a, w a * loopA0 (fun n => s + M n) (r a) ρ m ∂μ =
      (∫ a, w a ∂μ) * loopA0 (fun n => s + M n) 0 ρ m + ∑ n, (∫ a, w a * (r a n : ℂ) ∂μ) *
        (loopA0 (fun n => s + M n) (Pi.single n 1) ρ m - loopA0 (fun n => s + M n) 0 ρ m) := by
    intro s
    have h1 : (fun a => w a * loopA0 (fun n => s + M n) (r a) ρ m) = fun a =>
        w a * loopA0 (fun n => s + M n) 0 ρ m + ∑ n, w a * (r a n : ℂ) *
          (loopA0 (fun n => s + M n) (Pi.single n 1) ρ m - loopA0 (fun n => s + M n) 0 ρ m) := by
      funext a
      rw [loopA0_affine, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [h1, integral_add (hw.mul_const _) (integrable_finsetSum _ fun n _ => (hwn n).mul_const _),
      integral_mul_const, integral_finsetSum _ fun n _ => (hwn n).mul_const _]
    simp only [integral_mul_const]
  have i0 := integral_loopA0 hM 0 ρ m
  have i1 := fun n : Fin 3 => integral_loopA0 hM (Pi.single n 1) ρ m
  have hd : ∀ n, Integrable (fun s : ℝ => (∫ a, w a * (r a n : ℂ) ∂μ) *
      (loopA0 (fun n => s + M n) (Pi.single n 1) ρ m - loopA0 (fun n => s + M n) 0 ρ m)) := fun n =>
    ((i1 n).1.sub i0.1).const_mul _
  rw [funext e]
  refine ⟨(i0.1.const_mul _).add (integrable_finsetSum _ fun n _ => hd n), ?_⟩
  rw [integral_add (i0.1.const_mul _) (integrable_finsetSum _ fun n _ => hd n),
    integral_const_mul, integral_finsetSum _ fun n _ => hd n]
  simp only [integral_const_mul]
  rw [Finset.sum_eq_zero fun n _ => by rw [integral_sub (i1 n).1 i0.1, (i1 n).2, i0.2, sub_self, mul_zero],
    i0.2]
  ring

end DISFact.LF
