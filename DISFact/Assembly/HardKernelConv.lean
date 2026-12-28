import DISFact.Assembly.HardKernelF1

/-!
# [P4.h14.g] Linearity of the convolution [R.7] on smooth densities at fixed `ε`

For regular coefficient functions and a smooth density the three integrals of `conv` converge separately, so `conv` is
linear in the coefficient function, and it only sees `plus` and `reg` on `(0, 1)`.
-/

namespace DISFact

open MeasureTheory Set

/-- **[P4.h14.g3]** `conv` only depends on the plus and the regular part on `(0, 1)`. -/
theorem conv_congr_Ioo {C C' : CoeffFn} {φ : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hd : C.delta = C'.delta)
    (hp : ∀ z ∈ Ioo (0 : ℝ) 1, C.plus z = C'.plus z) (hr : ∀ z ∈ Ioo (0 : ℝ) 1, C.reg z = C'.reg z) :
    conv C φ x = conv C' φ x := by
  have e1 : (∫ z in x..1, C.plus z * (φ (x / z) / z - φ x)) = ∫ z in x..1, C'.plus z * (φ (x / z) / z - φ x) := by
    refine intervalIntegral.integral_congr_uIoo fun z hz => ?_
    rw [uIoo_of_le hx.2.le] at hz
    simp only [hp z ⟨hx.1.trans hz.1, hz.2⟩]
  have e2 : (∫ z in (0 : ℝ)..x, C.plus z) = ∫ z in (0 : ℝ)..x, C'.plus z := by
    refine intervalIntegral.integral_congr_uIoo fun z hz => ?_
    rw [uIoo_of_le hx.1.le] at hz
    exact hp z ⟨hz.1, hz.2.trans hx.2⟩
  have e3 : (∫ z in x..1, C.reg z * φ (x / z) / z) = ∫ z in x..1, C'.reg z * φ (x / z) / z := by
    refine intervalIntegral.integral_congr_uIoo fun z hz => ?_
    rw [uIoo_of_le hx.2.le] at hz
    simp only [hr z ⟨hx.1.trans hz.1, hz.2⟩]
  unfold conv
  rw [hd, e1, e2, e3]

/-- **[P4.h14.g4]** The integrals of [R.7] converge for a regular coefficient function and a smooth density. -/
theorem CoeffFn.Regular.integrable_conv {C : CoeffFn} (hC : C.Regular) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun z => C.plus z * (φ (x / z) / z - φ x)) volume x 1 ∧
      IntervalIntegrable C.plus volume 0 x ∧
      IntervalIntegrable (fun z => C.reg z * φ (x / z) / z) volume x 1 := by
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuous.continuousOn (s := Icc x 1))
  obtain ⟨K, hK⟩ := (hφ.contDiffOn (s := Icc x 1)).exists_lipschitzOnWith (by simp) (convex_Icc x 1) isCompact_Icc
  have hH : ∀ y ∈ Icc x 1, ‖φ y - φ x‖ ≤ (K : ℝ) * (y - x) ^ (1 : ℝ) := by
    intro y hy
    have h := hK.norm_sub_le hy (left_mem_Icc.2 hx.2.le)
    rwa [Real.norm_of_nonneg (sub_nonneg.2 hy.1), ← Real.rpow_one (y - x)] at h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le, intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le]
  refine ⟨?_, ?_, hC.integrableOn_reg_mul hx hφ.continuous.continuousOn hF⟩
  · have hw := (hC.integrableOn_weighted hx).1
    have hm : AEStronglyMeasurable (fun z : ℝ => ((1 - z : ℝ) : ℂ)⁻¹ * (φ (x / z) / z - φ x))
        (volume.restrict (Ioc x 1)) := by
      have h1 : Measurable fun z : ℝ => ((1 - z : ℝ) : ℂ)⁻¹ := by fun_prop
      have h2 : Measurable fun z : ℝ => φ (x / z) / z - φ x := by
        have := hφ.continuous.measurable
        fun_prop
      exact (h1.mul h2).aestronglyMeasurable
    refine (Integrable.bdd_mul (c := ((K : ℝ) + F) / x) hw hm ?_).congr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have h := norm_plusTest_le hx.1 one_pos le_rfl K.coe_nonneg hF hH ⟨hz.1.le, hz.2⟩
      rw [Real.rpow_one] at h
      have hc : 0 ≤ ((K : ℝ) + F) / x := div_nonneg
        (add_nonneg K.coe_nonneg ((norm_nonneg _).trans (hF x ⟨le_rfl, hx.2.le⟩))) hx.1.le
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hz.2)]
      rcases eq_or_lt_of_le hz.2 with rfl | h1
      · simpa using hc
      · rw [inv_mul_le_iff₀ (sub_pos.2 h1), mul_comm]
        exact h
    · have hne : ∀ᵐ z ∂(volume.restrict (Ioc x 1)), z ≠ 1 :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      filter_upwards [hne] with z hz
      have h1 : ((1 - z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 (Ne.symm hz)
      field_simp
  · have h := hC.plus_int (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rwa [sub_sub_cancel] at h

/-- **[P4.h14.g5]** `conv` is linear in the coefficient function, on smooth densities. -/
theorem conv_lin {A B : CoeffFn} (hA : A.Regular) (hB : B.Regular) (a b : ℂ) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    conv ⟨a * A.delta + b * B.delta, fun z => a * A.plus z + b * B.plus z, fun z => a * A.reg z + b * B.reg z⟩ φ x =
      a * conv A φ x + b * conv B φ x := by
  obtain ⟨a1, a2, a3⟩ := hA.integrable_conv hφ hx
  obtain ⟨b1, b2, b3⟩ := hB.integrable_conv hφ hx
  have e1 : (∫ z in x..1, (a * A.plus z + b * B.plus z) * (φ (x / z) / z - φ x)) =
      a * (∫ z in x..1, A.plus z * (φ (x / z) / z - φ x)) + b * ∫ z in x..1, B.plus z * (φ (x / z) / z - φ x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (a1.const_mul a) (b1.const_mul b)]
    exact intervalIntegral.integral_congr fun z _ => by ring
  have e2 : (∫ z in (0 : ℝ)..x, a * A.plus z + b * B.plus z) =
      a * (∫ z in (0 : ℝ)..x, A.plus z) + b * ∫ z in (0 : ℝ)..x, B.plus z := by
    rw [intervalIntegral.integral_add (a2.const_mul a) (b2.const_mul b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have e3 : (∫ z in x..1, (a * A.reg z + b * B.reg z) * φ (x / z) / z) =
      a * (∫ z in x..1, A.reg z * φ (x / z) / z) + b * ∫ z in x..1, B.reg z * φ (x / z) / z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (a3.const_mul a) (b3.const_mul b)]
    exact intervalIntegral.integral_congr fun z _ => by ring
  unfold conv
  dsimp only
  rw [e1, e2, e3]
  ring

/-- **[P4.h14.g6]** `conv` commutes with a constant factor of the coefficient function. -/
theorem conv_smul_coeff (a : ℂ) (C : CoeffFn) (φ : ℝ → ℂ) (x : ℝ) :
    conv ⟨a * C.delta, fun z => a * C.plus z, fun z => a * C.reg z⟩ φ x = a * conv C φ x := by
  unfold conv
  dsimp only
  simp only [mul_assoc, mul_div_assoc, intervalIntegral.integral_const_mul]
  ring

/-- **[P4.h14.g7]** `[H.P2]` is regular. -/
theorem FR.expectedZ1qq_regular (ε : ℂ) : (FR.expectedZ1qq ε).Regular := by
  have hc : ∀ z : ℝ, z ≠ 1 → ((1 - z : ℝ) : ℂ) * (FR.expectedZ1qq ε).plus z =
      -msbarFactor ε / ε * (2 * FR.CF * (1 + (z : ℂ) ^ 2)) := by
    intro z hz
    have h1 : (1 - z : ℂ) ≠ 0 := by
      rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast sub_ne_zero.2 (Ne.symm hz)
    simp only [FR.expectedZ1qq, FR.P0qq]
    push_cast
    field_simp
  refine ⟨fun δ hδ => ?_, ?_, fun δ _ => ?_⟩
  · refine (ContinuousOn.integrableOn_Icc (a := 0) ?_).mono_set Ioc_subset_Icc_self
    intro z hz
    have h1 : (1 - z : ℂ) ≠ 0 := by
      rw [show (1 - z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (by linarith [hz.2, hδ.1] : (0 : ℝ) < 1 - z).ne'
    simp only [FR.expectedZ1qq, FR.P0qq]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact h1))
  · have h : IntegrableOn (fun z : ℝ => -msbarFactor ε / ε * (2 * FR.CF * (1 + (z : ℂ) ^ 2))) (Ioc 0 1) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    refine h.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ z : ℝ, z ≠ 1 by simp [ae_iff, measure_singleton])] with z hz
    exact (hc z hz).symm
  · have h : (FR.expectedZ1qq ε).reg = fun _ => 0 := by
      funext z; simp [FR.expectedZ1qq, FR.P0qq]
    rw [h]
    exact integrableOn_zero

end DISFact
