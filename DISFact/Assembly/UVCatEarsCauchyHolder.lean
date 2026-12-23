import Mathlib

/-!
# [R.15a.3.E.h2y15] Cauchy integrals of Hölder functions (N1c-η, rungs e3 and e5 at `ξ = 1`)

After the `l⁻` residue, the `k⁻` integral at N1 has only simple poles at `ξ = 1` (B103):
`∫ S(k⁻)/(k⁻ − a + iη) dk⁻` with `S` Hölder of exponent `α ≤ 1` and integrable. This file proves,
for `f(w) = S(a + w)`: a bound uniform in `η > 0`, the `η → 0⁺` limit, and Hölder dependence on `a`
with exponent `α/2`, uniformly in `η`.
-/

namespace DISFact.CauchyHolder

open Complex Filter Topology MeasureTheory

/-- **[R.15a.3.E.h2y15a] Cauchy integral** `∫ f(w)/(w + iη) dw`. -/
noncomputable def cauchyInt (f : ℝ → ℂ) (η : ℝ) : ℂ := ∫ w : ℝ, ((w : ℂ) + η * I)⁻¹ * f w

/-- **[R.15a.3.E.h2y15b]** `w + iη ≠ 0` for `η ≠ 0`. -/
theorem kernel_ne_zero {η : ℝ} (hη : η ≠ 0) (w : ℝ) : (w : ℂ) + η * I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  exact hη this

/-- **[R.15a.3.E.h2y15c]** `‖(w + iη)⁻¹‖ ≤ |w|⁻¹` (also at `w = 0`, `η = 0`), for `w ≠ 0`. -/
theorem norm_kernel_le {w : ℝ} (hw : w ≠ 0) (η : ℝ) : ‖((w : ℂ) + η * I)⁻¹‖ ≤ |w|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 hw) ?_
  have h := Complex.abs_re_le_norm ((w : ℂ) + η * I)
  simpa using h

/-- **[R.15a.3.E.h2y15d]** `‖(w + iη)⁻¹‖ ≤ |η|⁻¹` for `η ≠ 0`. -/
theorem norm_kernel_le_eta {η : ℝ} (hη : η ≠ 0) (w : ℝ) : ‖((w : ℂ) + η * I)⁻¹‖ ≤ |η|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 hη) ?_
  have h := Complex.abs_im_le_norm ((w : ℂ) + η * I)
  simpa using h

/-- **[R.15a.3.E.h2y15e]** The kernel is continuous for `η ≠ 0`. -/
theorem continuous_kernel {η : ℝ} (hη : η ≠ 0) : Continuous fun w : ℝ => ((w : ℂ) + η * I)⁻¹ :=
  (by fun_prop : Continuous fun w : ℝ => (w : ℂ) + η * I).inv₀ (kernel_ne_zero hη)

/-- **[R.15a.3.E.h2y15f]** `(w + iη)⁻¹ f(w)` is integrable for integrable `f` and `η ≠ 0`. -/
theorem integrable_kernel_mul {f : ℝ → ℂ} (hf : Integrable f) {η : ℝ} (hη : η ≠ 0) :
    Integrable fun w : ℝ => ((w : ℂ) + η * I)⁻¹ * f w :=
  hf.bdd_mul (continuous_kernel hη).aestronglyMeasurable
    (Eventually.of_forall (norm_kernel_le_eta hη))

/-- **[R.15a.3.E.h2y15g]** `∫_{−1}^{1} dw/(w + iη) = −2i arctan(1/η)` for `η > 0`. -/
theorem integral_kernel {η : ℝ} (hη : 0 < η) :
    ∫ w in (-1 : ℝ)..1, ((w : ℂ) + η * I)⁻¹ = -(2 * Real.arctan η⁻¹ : ℝ) * I := by
  have hd : ∀ w ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun w : ℝ => ((Real.log (w ^ 2 + η ^ 2) / 2 : ℝ) : ℂ) - ((Real.arctan (w / η) : ℝ) : ℂ) * I)
      ((w : ℂ) + η * I)⁻¹ w := by
    intro w _
    have hp : w ^ 2 + η ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun w : ℝ => Real.log (w ^ 2 + η ^ 2) / 2) (w / (w ^ 2 + η ^ 2)) w := by
      have h := ((((hasDerivAt_id' w).pow 2).add_const (η ^ 2)).log hp).div_const 2
      refine h.congr_deriv ?_
      field_simp
      norm_num
      exact mul_div_cancel_right₀ _ hp
    have h2 : HasDerivAt (fun w : ℝ => Real.arctan (w / η)) (η / (w ^ 2 + η ^ 2)) w := by
      have h := ((hasDerivAt_id' w).div_const η).arctan
      refine h.congr_deriv ?_
      field_simp
      ring
    refine (h1.ofReal_comp.sub (h2.ofReal_comp.mul_const I)).congr_deriv ?_
    have hk := kernel_ne_zero hη.ne' w
    have hpc : (w : ℂ) ^ 2 + (η : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hp
    push_cast
    refine eq_inv_of_mul_eq_one_left ?_
    field_simp
    linear_combination (-(η : ℂ) ^ 2) * I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_kernel hη.ne').intervalIntegrable _ _)]
  have h3 : Real.arctan (-1 / η) = -Real.arctan η⁻¹ := by
    rw [← Real.arctan_neg]
    congr 1
    ring
  rw [h3, one_div]
  push_cast
  ring_nf

/-- **[R.15a.3.E.h2y15h]** `|w|^{γ−1}` is integrable on `(−1, 1]` for `γ > 0`. -/
theorem integrableOn_abs_rpow {γ : ℝ} (hγ : 0 < γ) :
    IntegrableOn (fun w : ℝ => |w| ^ (γ - 1)) (Set.Ioc (-1) 1) := by
  have h : IntervalIntegrable (fun w : ℝ => w ^ (γ - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun w : ℝ => |w| ^ (γ - 1)) volume 0 1 :=
    h.congr fun w hw => by
      rw [Set.uIoc_of_le zero_le_one] at hw
      simp only [abs_of_pos hw.1]
  have h2 : IntervalIntegrable (fun w : ℝ => |w| ^ (γ - 1)) volume (-1) 0 := by
    have h := (h1.comp_sub_left 0).symm
    simpa using h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 (h2.trans h1)

/-- **[R.15a.3.E.h2y15i] The constant** `c_γ = ∫_{−1}^{1} |w|^{γ−1} dw`. -/
noncomputable def holderConst (γ : ℝ) : ℝ := ∫ w in Set.Ioc (-1 : ℝ) 1, |w| ^ (γ - 1)

/-- **[R.15a.3.E.h2y15j]** `c_γ ≥ 0`. -/
theorem holderConst_nonneg (γ : ℝ) : 0 ≤ holderConst γ :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

/-- **[R.15a.3.E.h2y15k]** The subtracted integrand is bounded by `K |w|^{γ−1}`. -/
theorem norm_kernel_mul_sub_le {f : ℝ → ℂ} {K γ : ℝ} {w : ℝ} (hw : w ≠ 0)
    (h : ‖f w - f 0‖ ≤ K * |w| ^ γ) (η : ℝ) :
    ‖((w : ℂ) + η * I)⁻¹ * (f w - f 0)‖ ≤ K * |w| ^ (γ - 1) := by
  have h0 := abs_pos.2 hw
  rw [norm_mul, Real.rpow_sub_one h0.ne']
  calc _ ≤ |w|⁻¹ * (K * |w| ^ γ) :=
        mul_le_mul (norm_kernel_le hw η) h (norm_nonneg _) (inv_nonneg.2 h0.le)
    _ = _ := by ring

/-- **[R.15a.3.E.h2y15l]** Almost every `w` is nonzero, on any restriction. -/
theorem ae_ne_zero (s : Set ℝ) : ∀ᵐ w ∂(volume.restrict s), w ≠ (0 : ℝ) :=
  ae_restrict_of_ae (Measure.ae_ne volume 0)

/-- **[R.15a.3.E.h2y15m] Decomposition:** subtract `f(0)` on `(−1, 1]`. -/
theorem cauchyInt_eq {f : ℝ → ℂ} (hf : Integrable f) {η : ℝ} (hη : 0 < η) :
    cauchyInt f η = (∫ w in Set.Ioc (-1 : ℝ) 1, ((w : ℂ) + η * I)⁻¹ * (f w - f 0)) +
      -(2 * Real.arctan η⁻¹ : ℝ) * I * f 0 +
      ∫ w in (Set.Ioc (-1 : ℝ) 1)ᶜ, ((w : ℂ) + η * I)⁻¹ * f w := by
  have hi := integrable_kernel_mul hf hη.ne'
  have hk : IntegrableOn (fun w : ℝ => ((w : ℂ) + η * I)⁻¹) (Set.Ioc (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1
      ((continuous_kernel hη.ne').intervalIntegrable _ _)
  have hJ := integral_kernel hη
  rw [intervalIntegral.integral_of_le (by norm_num)] at hJ
  have e : ∫ w in Set.Ioc (-1 : ℝ) 1, ((w : ℂ) + η * I)⁻¹ * (f w - f 0) =
      (∫ w in Set.Ioc (-1 : ℝ) 1, ((w : ℂ) + η * I)⁻¹ * f w) -
        -(2 * Real.arctan η⁻¹ : ℝ) * I * f 0 := by
    simp only [mul_sub]
    rw [integral_sub hi.integrableOn (hk.mul_const _), integral_mul_const, hJ]
  rw [e, sub_add_cancel, cauchyInt, integral_add_compl measurableSet_Ioc hi]

/-- **[R.15a.3.E.h2y15n] Bound uniform in `η > 0`:** `‖∫ f/(w + iη)‖ ≤ K c_γ + π ‖f 0‖ + ∫‖f‖` if
`‖f w − f 0‖ ≤ K |w|^γ` for `|w| ≤ 1`. -/
theorem norm_cauchyInt_le {f : ℝ → ℂ} (hf : Integrable f) {K γ : ℝ} (hγ : 0 < γ)
    (h : ∀ w : ℝ, |w| ≤ 1 → ‖f w - f 0‖ ≤ K * |w| ^ γ) {η : ℝ} (hη : 0 < η) :
    ‖cauchyInt f η‖ ≤ K * holderConst γ + Real.pi * ‖f 0‖ + ∫ w, ‖f w‖ := by
  rw [cauchyInt_eq hf hη]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [holderConst, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_abs_rpow hγ).const_mul K) ?_
    filter_upwards [ae_ne_zero _, ae_restrict_mem measurableSet_Ioc] with w hw hm
    exact norm_kernel_mul_sub_le hw (h w (abs_le.2 ⟨hm.1.le, hm.2⟩)) η
  · rw [norm_mul, norm_mul, norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg zero_le_two (Real.arctan_nonneg.2 (inv_nonneg.2 hη.le)))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith [Real.arctan_lt_pi_div_two η⁻¹]
  · refine (norm_integral_le_of_norm_le hf.norm.integrableOn ?_).trans
      (setIntegral_le_integral hf.norm (Eventually.of_forall fun _ => norm_nonneg _))
    filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with w hm
    have h1 : 1 ≤ |w| := by
      by_contra hlt
      have := abs_lt.1 (not_le.1 hlt)
      exact hm ⟨this.1, this.2.le⟩
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_kernel_le (by
      rintro rfl; simp at h1; linarith) η).trans (inv_le_one_of_one_le₀ h1))

/-- **[R.15a.3.E.h2y15o] The value at `η → 0⁺`:** principal value (subtracted form) minus `iπ f(0)`. -/
noncomputable def cauchyLim (f : ℝ → ℂ) : ℂ :=
  (∫ w in Set.Ioc (-1 : ℝ) 1, (w : ℂ)⁻¹ * (f w - f 0)) + -(Real.pi : ℂ) * I * f 0 +
    ∫ w in (Set.Ioc (-1 : ℝ) 1)ᶜ, (w : ℂ)⁻¹ * f w

/-- **[R.15a.3.E.h2y15p]** The kernel tends to `w⁻¹` for `w ≠ 0`. -/
theorem tendsto_kernel {w : ℝ} (hw : w ≠ 0) :
    Tendsto (fun η : ℝ => ((w : ℂ) + η * I)⁻¹) (𝓝[>] 0) (𝓝 (w : ℂ)⁻¹) := by
  have h : Tendsto (fun η : ℝ => (w : ℂ) + η * I) (𝓝 0) (𝓝 ((w : ℂ) + (0 : ℝ) * I)) :=
    (by fun_prop : Continuous fun η : ℝ => (w : ℂ) + η * I).tendsto 0
  rw [ofReal_zero, zero_mul, add_zero] at h
  exact (h.mono_left nhdsWithin_le_nhds).inv₀ (by exact_mod_cast hw)

/-- **[R.15a.3.E.h2y15q] The `η → 0⁺` limit exists** (Plemelj) for integrable `f`, Hölder at `0`. -/
theorem tendsto_cauchyInt {f : ℝ → ℂ} (hf : Integrable f) {K γ : ℝ} (hγ : 0 < γ)
    (h : ∀ w : ℝ, |w| ≤ 1 → ‖f w - f 0‖ ≤ K * |w| ^ γ) :
    Tendsto (cauchyInt f) (𝓝[>] 0) (𝓝 (cauchyLim f)) := by
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  refine Tendsto.congr' (hpos.mono fun η hη => (cauchyInt_eq hf hη).symm) ?_
  refine (Tendsto.add ?_ ?_).add ?_
  · refine tendsto_integral_filter_of_dominated_convergence (fun w => K * |w| ^ (γ - 1))
      (hpos.mono fun η hη => ((continuous_kernel hη.ne').aestronglyMeasurable.mul
        (hf.aestronglyMeasurable.sub aestronglyMeasurable_const)).restrict)
      (Eventually.of_forall fun η => ?_) ((integrableOn_abs_rpow hγ).const_mul K) ?_
    · filter_upwards [ae_ne_zero _, ae_restrict_mem measurableSet_Ioc] with w hw hm
      exact norm_kernel_mul_sub_le hw (h w (abs_le.2 ⟨hm.1.le, hm.2⟩)) η
    · filter_upwards [ae_ne_zero _] with w hw
      exact (tendsto_kernel hw).mul_const _
  · have h1 : Tendsto (fun η : ℝ => 2 * Real.arctan η⁻¹) (𝓝[>] 0) (𝓝 Real.pi) := by
      have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        tendsto_inv_nhdsGT_zero).const_mul (2 : ℝ)
      rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h2
    exact (((continuous_ofReal.tendsto _).comp h1).neg.mul_const I).mul_const (f 0)
  · refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖f w‖)
      (hpos.mono fun η hη => ((continuous_kernel hη.ne').aestronglyMeasurable.mul
        hf.aestronglyMeasurable).restrict)
      (Eventually.of_forall fun η => ?_) hf.norm.integrableOn ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with w hm
      have h1 : 1 ≤ |w| := by
        by_contra hlt
        have := abs_lt.1 (not_le.1 hlt)
        exact hm ⟨this.1, this.2.le⟩
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((norm_kernel_le (by
        rintro rfl; simp at h1; linarith) η).trans (inv_le_one_of_one_le₀ h1))
    · filter_upwards [ae_ne_zero _] with w hw
      exact (tendsto_kernel hw).mul_const _

/-- **[R.15a.3.E.h2y15r]** `b ≤ K x²` and `b ≤ K y²` give `b ≤ K x y` (`K, x, y ≥ 0`). -/
theorem le_mul_of_le_sq {b K x y : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : b ≤ K * x ^ 2) (h2 : b ≤ K * y ^ 2) : b ≤ K * (y * x) := by
  rcases le_total x y with h | h
  · exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK)
  · exact h2.trans (mul_le_mul_of_nonneg_left (by nlinarith) hK)

/-- **[R.15a.3.E.h2y15s]** `|x|^α = (|x|^{α/2})²`. -/
theorem abs_rpow_eq_sq (x α : ℝ) : |x| ^ α = (|x| ^ (α / 2)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  push_cast
  ring

/-- **[R.15a.3.E.h2y15t] Hölder dependence on the pole, uniform in `η`:** if `S` is integrable,
`‖S w − S w'‖ ≤ K |w − w'|^α`, and its translates satisfy the same bound in `L¹`, then
`a ↦ ∫ S(a + w)/(w + iη) dw` is Hölder of exponent `α/2` for `|a − a'| ≤ 1`, with a constant
independent of `η > 0`. -/
theorem norm_cauchyInt_shift_sub_le {S : ℝ → ℂ} (hS : Integrable S) {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (h : ∀ w w', ‖S w - S w'‖ ≤ K * |w - w'| ^ α) {a a' : ℝ} (haa : |a - a'| ≤ 1)
    (h1 : ∫ w, ‖S (a + w) - S (a' + w)‖ ≤ K * |a - a'| ^ α) {η : ℝ} (hη : 0 < η) :
    ‖cauchyInt (fun w => S (a + w)) η - cauchyInt (fun w => S (a' + w)) η‖ ≤
      K * (2 * holderConst (α / 2) + Real.pi + 1) * |a - a'| ^ (α / 2) := by
  have i1 : Integrable fun w => S (a + w) := hS.comp_add_left a
  have i2 : Integrable fun w => S (a' + w) := hS.comp_add_left a'
  have e : cauchyInt (fun w => S (a + w)) η - cauchyInt (fun w => S (a' + w)) η =
      cauchyInt (fun w => S (a + w) - S (a' + w)) η := by
    simp only [cauchyInt, mul_sub]
    exact (integral_sub (integrable_kernel_mul i1 hη.ne') (integrable_kernel_mul i2 hη.ne')).symm
  set δ := |a - a'| ^ (α / 2) with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (abs_nonneg _) _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one (abs_nonneg _) haa (by linarith)
  have hsq : |a - a'| ^ α = δ ^ 2 := abs_rpow_eq_sq _ _
  have hle : K * |a - a'| ^ α ≤ K * δ := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hK
  have hd : ∀ w, ‖S (a + w) - S (a' + w)‖ ≤ K * δ ^ 2 := fun w => by
    have := h (a + w) (a' + w)
    rwa [add_sub_add_right_eq_sub, hsq] at this
  have ht : ∀ c w : ℝ, ‖S (c + w) - S (c + 0)‖ ≤ K * (|w| ^ (α / 2)) ^ 2 := fun c w => by
    have := h (c + w) (c + 0)
    rwa [add_sub_add_left_eq_sub, sub_zero, abs_rpow_eq_sq] at this
  have hb : ∀ w : ℝ, |w| ≤ 1 → ‖(S (a + w) - S (a' + w)) - (S (a + 0) - S (a' + 0))‖ ≤
      2 * K * δ * |w| ^ (α / 2) := fun w _ => by
    have b1 := (norm_sub_le (S (a + w) - S (a' + w)) (S (a + 0) - S (a' + 0))).trans
      (add_le_add (hd w) (hd 0))
    have b2 : ‖(S (a + w) - S (a' + w)) - (S (a + 0) - S (a' + 0))‖ ≤
        2 * K * (|w| ^ (α / 2)) ^ 2 := by
      rw [sub_sub_sub_comm]
      exact ((norm_sub_le _ _).trans (add_le_add (ht a w) (ht a' w))).trans_eq (by ring)
    have := le_mul_of_le_sq (by linarith : 0 ≤ 2 * K) (Real.rpow_nonneg (abs_nonneg w) (α / 2)) hδ0
      b2 (b1.trans_eq (by ring))
    exact this.trans_eq (by ring)
  rw [e]
  refine (norm_cauchyInt_le (i1.sub i2) (by linarith) hb hη).trans ?_
  have b0 : Real.pi * ‖S (a + 0) - S (a' + 0)‖ ≤ Real.pi * (K * δ) :=
    mul_le_mul_of_nonneg_left ((hd 0).trans (hsq ▸ hle)) Real.pi_pos.le
  have b1 := h1.trans hle
  calc _ ≤ 2 * K * δ * holderConst (α / 2) + Real.pi * (K * δ) + K * δ :=
        add_le_add (add_le_add le_rfl b0) b1
    _ = _ := by ring

/-- **[R.15a.3.E.h2y15u] The conjugate kernel:** `∫ f/(w − iη) = conj ∫ f̄/(w + iη)`; carries
h2y15n, h2y15q, h2y15t to poles on the other side. -/
theorem cauchyInt_neg (f : ℝ → ℂ) (η : ℝ) :
    cauchyInt f (-η) = (starRingEnd ℂ) (cauchyInt (fun w => (starRingEnd ℂ) (f w)) η) := by
  rw [cauchyInt, cauchyInt, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp

end DISFact.CauchyHolder
