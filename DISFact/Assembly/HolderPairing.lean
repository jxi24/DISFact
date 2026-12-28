import DISFact.Assembly.HardKernelLimit
import DISFact.Assembly.CoefficientInduction

/-!
# [P4.h14.f] `coeff` against a Hölder density

The limit predicate [A.1f] fixes a coefficient function by its convolutions with smooth `φ`. The tree PDF is only
Hölder. Two regular coefficient functions with the same smooth convolutions at one `x` have the same `plus + reg`
almost everywhere on `(x, 1)` and the same convolution with the constant `1`. This is enough for the same convolution
with a Hölder `f`, if `plus` of one of them is integrable against `f(x/z)/z − f(x)`.
-/

namespace DISFact

open Filter Topology MeasureTheory Set

/-- **[P4.h14.f1]** For `η` smooth with support in `(x, 1)`, `y ↦ (x/y)(1 − x/y) η(x/y)` is smooth on `ℝ`. -/
theorem contDiff_reciprocal_test {x : ℝ} (hx : 0 < x) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hs : tsupport η ⊆ Ioo x 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => x / y * (1 - x / y) * η (x / y)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y < x
  · have h0 : (fun y : ℝ => x / y * (1 - x / y) * η (x / y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with t ht
      have ht' : t < x := ht
      have hz : η (x / t) = 0 := by
        by_contra h
        have hm := hs (subset_tsupport η h)
        have ht0 : 0 < t := by
          by_contra hn
          have h1 := div_nonpos_of_nonneg_of_nonpos hx.le (not_lt.1 hn)
          linarith [hm.1]
        have h2 := (div_lt_one ht0).1 hm.2
        linarith
      rw [hz, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq h0
  · have hy0 : y ≠ 0 := (hx.trans_le (not_lt.1 hy)).ne'
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => x / t) y := contDiffAt_const.div contDiffAt_id hy0
    exact (h1.mul (contDiffAt_const.sub h1)).mul (hη.contDiffAt.comp y h1)

/-- **[P4.h14.f2]** The weighted sum of the plus and the regular part of a regular coefficient function is
integrable on `(x, 1]`. -/
theorem CoeffFn.Regular.integrableOn_weighted {C : CoeffFn} (hC : C.Regular) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun z : ℝ => ((1 - z : ℝ) : ℂ) * C.plus z) (Ioc x 1) ∧
      IntegrableOn (fun z : ℝ => ((1 - z : ℝ) : ℂ) * C.reg z) (Ioc x 1) := by
  refine ⟨hC.plus_weighted.mono_set (Ioc_subset_Ioc_left hx.1.le), ?_⟩
  have h : IntegrableOn (fun z : ℝ => ((1 - z : ℝ) : ℂ) * C.reg z) (Icc x 1) :=
    (hC.reg_int x hx).continuousOn_mul (by fun_prop) isCompact_Icc
  exact h.mono_set Ioc_subset_Icc_self

/-- **[P4.h14.f3]** The convolution with the test function [P4.h14.f1]. -/
theorem conv_reciprocal_test {C : CoeffFn} (hC : C.Regular) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {η : ℝ → ℝ}
    (hη : Continuous η) :
    conv C (fun y : ℝ => ((x / y * (1 - x / y) * η (x / y) : ℝ) : ℂ)) x =
      ∫ z in Ioc x 1, (η z : ℂ) * (((1 - z : ℝ) : ℂ) * C.plus z + ((1 - z : ℝ) : ℂ) * C.reg z) := by
  obtain ⟨i1, i2⟩ := hC.integrableOn_weighted hx
  have hηc : ContinuousOn (fun z : ℝ => (η z : ℂ)) (Icc x 1) := by fun_prop
  have j : ∀ {g : ℝ → ℂ}, IntegrableOn g (Ioc x 1) → IntegrableOn (fun z => (η z : ℂ) * g z) (Ioc x 1) := by
    intro g hg
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hg ⊢
    exact hg.continuousOn_mul hηc isCompact_Icc
  have hφ : ((x / x * (1 - x / x) * η (x / x) : ℝ) : ℂ) = 0 := by
    rw [div_self hx.1.ne', sub_self, mul_zero, zero_mul, Complex.ofReal_zero]
  have hdiv : ∀ z ∈ Ioc x 1, ((x / (x / z) * (1 - x / (x / z)) * η (x / (x / z)) : ℝ) : ℂ) =
      z * ((1 - z : ℝ) : ℂ) * η z := by
    intro z hz
    rw [div_div_cancel₀ hx.1.ne']
    push_cast
    ring
  have hz0 : ∀ z ∈ Ioc x 1, (z : ℂ) ≠ 0 := fun z hz => by exact_mod_cast (hx.1.trans hz.1).ne'
  have e1 : (∫ z in Ioc x 1, C.plus z *
      (((x / (x / z) * (1 - x / (x / z)) * η (x / (x / z)) : ℝ) : ℂ) / z - 0)) =
      ∫ z in Ioc x 1, (η z : ℂ) * (((1 - z : ℝ) : ℂ) * C.plus z) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    have := hz0 z hz
    simp only [hdiv z hz, sub_zero]
    field_simp
  have e2 : (∫ z in Ioc x 1, C.reg z *
      ((x / (x / z) * (1 - x / (x / z)) * η (x / (x / z)) : ℝ) : ℂ) / z) =
      ∫ z in Ioc x 1, (η z : ℂ) * (((1 - z : ℝ) : ℂ) * C.reg z) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    have := hz0 z hz
    simp only [hdiv z hz]
    field_simp
  simp only [conv, hφ, mul_zero, zero_mul, zero_add]
  rw [intervalIntegral.integral_of_le hx.2.le, intervalIntegral.integral_of_le hx.2.le, e1, e2, sub_zero,
    ← integral_add (j i1) (j i2)]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
  ring

/-- **[P4.h14.f4] The smooth convolutions at one `x` fix `plus + reg` on `(x, 1)`**, almost everywhere. -/
theorem ae_plus_add_reg_eq {C C' : CoeffFn} (hC : C.Regular) (hC' : C'.Regular) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → conv C φ x = conv C' φ x) :
    ∀ᵐ z : ℝ, z ∈ Ioo x 1 → C.plus z + C.reg z = C'.plus z + C'.reg z := by
  let E : CoeffFn → ℝ → ℂ := fun C z => ((1 - z : ℝ) : ℂ) * C.plus z + ((1 - z : ℝ) : ℂ) * C.reg z
  have hE : ∀ {C : CoeffFn}, C.Regular → IntegrableOn (E C) (Ioc x 1) := fun hC =>
    (hC.integrableOn_weighted hx).1.add (hC.integrableOn_weighted hx).2
  have hD : IntegrableOn (fun z => E C z - E C' z) (Ioc x 1) := (hE hC).sub (hE hC')
  have h := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (U := Ioo x 1)
    (hD.mono_set Ioo_subset_Ioc_self).locallyIntegrableOn (fun η hη _ hsupp => by
      have hc := hs _ (Complex.ofRealCLM.contDiff.comp (contDiff_reciprocal_test hx.1 hη hsupp))
      have hc' : conv C (fun y : ℝ => ((x / y * (1 - x / y) * η (x / y) : ℝ) : ℂ)) x =
          conv C' (fun y : ℝ => ((x / y * (1 - x / y) * η (x / y) : ℝ) : ℂ)) x := hc
      rw [conv_reciprocal_test hC hx hη.continuous, conv_reciprocal_test hC' hx hη.continuous] at hc'
      have hηc : ContinuousOn (fun z : ℝ => (η z : ℂ)) (Icc x 1) :=
        (Complex.continuous_ofReal.comp hη.continuous).continuousOn
      have j : ∀ {g : ℝ → ℂ}, IntegrableOn g (Ioc x 1) →
          IntegrableOn (fun z => (η z : ℂ) * g z) (Ioc x 1) := by
        intro g hg
        rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hg ⊢
        exact hg.continuousOn_mul hηc isCompact_Icc
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc x 1) (fun z hz => by
        have h0 : η z = 0 := by
          by_contra h
          exact hz (Ioo_subset_Ioc_self (hsupp (subset_tsupport η h)))
        rw [h0, zero_smul])]
      have hsub := integral_sub (j (hE hC)) (j (hE hC'))
      rw [show (∫ z in Ioc x 1, (η z : ℂ) * E C z) = ∫ z in Ioc x 1, (η z : ℂ) * E C' z from hc',
        sub_self] at hsub
      rw [← hsub]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
      simp only [Complex.real_smul]
      ring)
  filter_upwards [h] with z hz hzm
  have h1 : ((1 - z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hzm.2).ne'
  have h2 := hz hzm
  refine mul_left_cancel₀ h1 ?_
  simp only [E] at h2
  linear_combination h2

/-- **[P4.h14.f5] Difference of two convolutions** at `x` if `plus + reg` agree on `(x, 1)`: it is `f(x)` times a
number that does not depend on `f`. -/
theorem conv_sub_conv_eq {C C' : CoeffFn} {f : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hae : ∀ᵐ z : ℝ, z ∈ Ioo x 1 → C.plus z + C.reg z = C'.plus z + C'.reg z)
    (hP' : IntervalIntegrable (fun z => C'.plus z * (f (x / z) / z - f x)) volume x 1)
    (hR : IntervalIntegrable C.reg volume x 1) (hR' : IntervalIntegrable C'.reg volume x 1)
    (hRf : IntervalIntegrable (fun z => C.reg z * f (x / z) / z) volume x 1)
    (hRf' : IntervalIntegrable (fun z => C'.reg z * f (x / z) / z) volume x 1) :
    conv C f x - conv C' f x = f x * (C.delta - C'.delta -
      ((∫ z in (0 : ℝ)..x, C.plus z) - ∫ z in (0 : ℝ)..x, C'.plus z) +
        ((∫ z in x..1, C.reg z) - ∫ z in x..1, C'.reg z)) := by
  have hne : ∀ᵐ z : ℝ, z ≠ 1 := by simp [ae_iff, measure_singleton]
  have e : (∫ z in x..1, C.plus z * (f (x / z) / z - f x)) =
      ∫ z in x..1, (C'.plus z * (f (x / z) / z - f x) +
        (C'.reg z * f (x / z) / z - C.reg z * f (x / z) / z) - (C'.reg z - C.reg z) * f x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae, hne] with z hz h1 hzm
    rw [uIoc_of_le hx.2.le] at hzm
    have h := hz ⟨hzm.1, lt_of_le_of_ne hzm.2 h1⟩
    linear_combination (f (x / z) / z - f x) * h
  have i1 : IntervalIntegrable (fun z => C'.reg z * f (x / z) / z - C.reg z * f (x / z) / z) volume x 1 :=
    hRf'.sub hRf
  have i2 : IntervalIntegrable (fun z => C'.plus z * (f (x / z) / z - f x) +
      (C'.reg z * f (x / z) / z - C.reg z * f (x / z) / z)) volume x 1 := hP'.add i1
  have i3 : IntervalIntegrable (fun z => (C'.reg z - C.reg z) * f x) volume x 1 :=
    (hR'.sub hR).mul_const _
  rw [intervalIntegral.integral_sub i2 i3, intervalIntegral.integral_add hP' i1,
    intervalIntegral.integral_sub hRf' hRf, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub hR' hR] at e
  unfold conv
  rw [e]
  ring

/-- **[P4.h14.f5a]** The rescaled density `f(x/z)/z` is measurable on `(x, 1]`. -/
theorem aestronglyMeasurable_rescale {f : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hfc : ContinuousOn f (Ioo x 1)) :
    AEStronglyMeasurable (fun z : ℝ => f (x / z) / (z : ℂ)) (volume.restrict (Ioc x 1)) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
  have hz0 : ∀ z ∈ Ioo x 1, 0 < z := fun z hz => hx.1.trans hz.1
  have h1 : ContinuousOn (fun z : ℝ => x / z) (Ioo x 1) :=
    continuousOn_const.div continuousOn_id fun z hz => (hz0 z hz).ne'
  have h2 : MapsTo (fun z : ℝ => x / z) (Ioo x 1) (Ioo x 1) := by
    intro z hz
    have h0 := hz0 z hz
    refine ⟨?_, (div_lt_one h0).2 hz.1⟩
    rw [lt_div_iff₀ h0]
    nlinarith [hz.2, hx.1]
  have h3 : ContinuousOn (fun z : ℝ => (z : ℂ)) (Ioo x 1) := Complex.continuous_ofReal.continuousOn
  exact (hfc.comp h1 h2).div h3 fun z hz => Complex.ofReal_ne_zero.2 (hz0 z hz).ne'

/-- **[P4.h14.f5b]** The regular part against a bounded density is integrable on `(x, 1]`. -/
theorem CoeffFn.Regular.integrableOn_reg_mul {C : CoeffFn} (hC : C.Regular) {f : ℝ → ℂ} {x F : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hfc : ContinuousOn f (Ioo x 1)) (hF : ∀ y ∈ Icc x 1, ‖f y‖ ≤ F) :
    IntegrableOn (fun z => C.reg z * f (x / z) / z) (Ioc x 1) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF x ⟨le_rfl, hx.2.le⟩)
  have hreg : IntegrableOn C.reg (Ioc x 1) := (hC.reg_int x hx).mono_set Ioc_subset_Icc_self
  refine Integrable.mono' (hreg.norm.mul_const (F / x)) ?_ ?_
  · refine (hreg.aestronglyMeasurable.mul (aestronglyMeasurable_rescale hx hfc)).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, mul_div_assoc]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz0 : 0 < z := hx.1.trans hz.1
    have hy : x / z ∈ Icc x 1 :=
      ⟨by rw [le_div_iff₀ hz0]; nlinarith [hz.2, hx.1], (div_le_one hz0).2 hz.1.le⟩
    rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div₀ hF0 (hF _ hy) hx.1 hz.1.le

/-- **[P4.h14.f5c]** The plus part against the constant density `1` is integrable on `(x, 1]`. -/
theorem CoeffFn.Regular.integrableOn_plus_one {C : CoeffFn} (hC : C.Regular) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : IntegrableOn (fun z : ℝ => C.plus z * ((1 : ℂ) / z - 1)) (Ioc x 1) := by
  have hw := (hC.integrableOn_weighted hx).1
  rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hw ⊢
  have hz0 : ∀ z ∈ Icc x 1, (z : ℂ) ≠ 0 := fun z hz => Complex.ofReal_ne_zero.2 (hx.1.trans_le hz.1).ne'
  have h3 : ContinuousOn (fun z : ℝ => (z : ℂ)) (Icc x 1) := Complex.continuous_ofReal.continuousOn
  have hc : ContinuousOn (fun z : ℝ => (1 : ℂ) / z) (Icc x 1) := continuousOn_const.div h3 hz0
  refine (hw.continuousOn_mul hc isCompact_Icc).congr_fun (fun z hz => ?_) measurableSet_Icc
  have := hz0 z hz
  push_cast
  field_simp

/-- **[P4.h14.f5d]** The four integrability conditions of [P4.h14.f5] for a density `f` at `x`. -/
def PairingIntegrable (C C' : CoeffFn) (f : ℝ → ℂ) (x : ℝ) : Prop :=
  IntegrableOn (fun z => C'.plus z * (f (x / z) / z - f x)) (Ioc x 1) ∧
    IntegrableOn (fun z => C.reg z * f (x / z) / z) (Ioc x 1) ∧
    IntegrableOn (fun z => C'.reg z * f (x / z) / z) (Ioc x 1)

/-- **[P4.h14.f5e]** [P4.h14.f5] with the number `k` abstracted. -/
theorem exists_conv_sub_conv_eq {C C' : CoeffFn} (hC : C.Regular) (hC' : C'.Regular) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hae : ∀ᵐ z : ℝ, z ∈ Ioo x 1 → C.plus z + C.reg z = C'.plus z + C'.reg z) :
    ∃ k : ℂ, ∀ f : ℝ → ℂ, PairingIntegrable C C' f x → conv C f x - conv C' f x = f x * k := by
  have hr : IntervalIntegrable C.reg volume x 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).2
      ((hC.reg_int x hx).mono_set Ioc_subset_Icc_self)
  have hr' : IntervalIntegrable C'.reg volume x 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).2
      ((hC'.reg_int x hx).mono_set Ioc_subset_Icc_self)
  refine ⟨_, fun f hf => conv_sub_conv_eq hx hae ?_ hr hr' ?_ ?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).2 hf.1
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).2 hf.2.1
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le).2 hf.2.2

/-- **[P4.h14.f5f]** The plus part against a constant density. -/
theorem CoeffFn.Regular.integrableOn_plus_const {C : CoeffFn} (hC : C.Regular) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (c : ℂ) :
    IntegrableOn (fun z : ℝ => C.plus z * (c / z - c)) (Ioc x 1) := by
  have h := Integrable.mul_const (hC.integrableOn_plus_one hx) c
  have e : (fun z : ℝ => C.plus z * (c / z - c)) = fun z : ℝ => C.plus z * ((1 : ℂ) / z - 1) * c := by
    funext z
    ring
  rw [e]
  exact h

/-- **[P4.h14.f5g]** The regular part against a constant density. -/
theorem CoeffFn.Regular.integrableOn_reg_const {C : CoeffFn} (hC : C.Regular) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (c : ℂ) : IntegrableOn (fun z : ℝ => C.reg z * c / z) (Ioc x 1) := by
  have h3 : ContinuousOn (fun z : ℝ => (z : ℂ)) (Icc x 1) := Complex.continuous_ofReal.continuousOn
  have h4 : ContinuousOn (fun z : ℝ => c / (z : ℂ)) (Icc x 1) :=
    continuousOn_const.div h3 fun z hz => Complex.ofReal_ne_zero.2 (hx.1.trans_le hz.1).ne'
  have h := (hC.reg_int x hx).continuousOn_mul h4 isCompact_Icc
  have e : (fun z : ℝ => C.reg z * c / z) = fun z : ℝ => c / (z : ℂ) * C.reg z := by
    funext z
    ring
  rw [e]
  exact h.mono_set Ioc_subset_Icc_self

/-- **[P4.h14.f5h]** Constant densities satisfy [P4.h14.f5d]. -/
theorem pairingIntegrable_const {C C' : CoeffFn} (hC : C.Regular) (hC' : C'.Regular) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (c : ℂ) : PairingIntegrable C C' (fun _ => c) x :=
  And.intro (hC'.integrableOn_plus_const hx c)
    (And.intro (hC.integrableOn_reg_const hx c) (hC'.integrableOn_reg_const hx c))

/-- **[P4.h14.f6] Two regular coefficient functions with the same smooth convolutions at `x`** have the same
convolution with every `f` that is bounded on `[x, 1]` and continuous on `(x, 1)`, if the plus integral of one
of them converges absolutely. -/
theorem conv_eq_of_smooth {C C' : CoeffFn} (hC : C.Regular) (hC' : C'.Regular) {f : ℝ → ℂ} {x F : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hs : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → conv C φ x = conv C' φ x)
    (hfc : ContinuousOn f (Ioo x 1)) (hF : ∀ y ∈ Icc x 1, ‖f y‖ ≤ F)
    (hP' : IntegrableOn (fun z => C'.plus z * (f (x / z) / z - f x)) (Ioc x 1)) :
    conv C f x = conv C' f x := by
  obtain ⟨k, hk⟩ := exists_conv_sub_conv_eq hC hC' hx (ae_plus_add_reg_eq hC hC' hx hs)
  have h1 : conv C (fun _ => (1 : ℂ)) x - conv C' (fun _ => (1 : ℂ)) x = 1 * k :=
    hk (fun _ => (1 : ℂ)) (pairingIntegrable_const hC hC' hx 1)
  have h0 : conv C (fun _ => (1 : ℂ)) x = conv C' (fun _ => (1 : ℂ)) x :=
    hs (fun _ => (1 : ℂ)) contDiff_const
  have hk0 : k = 0 := by rw [h0, sub_self, one_mul] at h1; exact h1.symm
  have h2 : conv C f x - conv C' f x = f x * k :=
    hk f ⟨hP', hC.integrableOn_reg_mul hx hfc hF, hC'.integrableOn_reg_mul hx hfc hF⟩
  rw [hk0, mul_zero] at h2
  exact sub_eq_zero.1 h2

/-- **[P4.h14.f7] The same for a Hölder density:** `f` is bounded on `[x, 1]`, Hölder at `x` with exponent `α`
and continuous on `(x, 1)`, and the plus part of `C'` has a majorant `bp` with `(1 − z)^α bp(z)` integrable on
`(x, 1]`, as in [P4.h14.a2]. -/
theorem conv_eq_of_smooth_of_holder {C C' : CoeffFn} (hC : C.Regular) (hC' : C'.Regular) {f : ℝ → ℂ}
    {x α L F : ℝ} {bp : ℝ → ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → conv C φ x = conv C' φ x)
    (hα : 0 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hfc : ContinuousOn f (Ioo x 1))
    (hF : ∀ y ∈ Icc x 1, ‖f y‖ ≤ F) (hH : ∀ y ∈ Icc x 1, ‖f y - f x‖ ≤ L * (y - x) ^ α)
    (hpb : ∀ z ∈ Ioo (0 : ℝ) 1, ‖C'.plus z‖ ≤ bp z)
    (hbp1 : IntegrableOn (fun z => bp z * (1 - z) ^ α) (Ioc x 1)) :
    conv C f x = conv C' f x := by
  refine conv_eq_of_smooth hC hC' hx hs hfc hF ?_
  have hne : ∀ᵐ z : ℝ ∂volume.restrict (Ioc x 1), z ≠ 1 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hpm : AEStronglyMeasurable C'.plus (volume.restrict (Ioc x 1)) := by
    have hm : Measurable fun z : ℝ => ((1 - z : ℝ) : ℂ)⁻¹ := by fun_prop
    refine (hm.aestronglyMeasurable.mul (hC'.integrableOn_weighted hx).1.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with z hz hz1
    have h1 : ((1 - z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 (Ne.symm hz1)
    simp only [Pi.mul_apply]
    exact inv_mul_cancel_left₀ h1 _
  have hdiv : AEStronglyMeasurable (fun z : ℝ => f (x / z) / (z : ℂ) - f x) (volume.restrict (Ioc x 1)) :=
    (aestronglyMeasurable_rescale hx hfc).sub aestronglyMeasurable_const
  refine Integrable.mono' (hbp1.const_mul ((L + F) / x)) (hpm.mul hdiv) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with z hz hz1
  have hzI : z ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hz.1, lt_of_le_of_ne hz.2 hz1⟩
  have hb0 : 0 ≤ bp z := (norm_nonneg _).trans (hpb z hzI)
  rw [norm_mul]
  calc _ ≤ bp z * ((L + F) / x * (1 - z) ^ α) :=
        mul_le_mul (hpb z hzI) (norm_plusTest_le hx.1 hα hα1 hL hF hH ⟨hz.1.le, hz.2⟩) (norm_nonneg _) hb0
    _ = _ := by ring

/-- **[P4.h14.f] The chosen coefficient against a Hölder density.** If `C'` satisfies the limit predicate [A.1f]
of the `ε`-pairing `pair`, then the coefficient chosen in [A.1h] and `C'` have the same convolution with every `f`
as in [P4.h14.f7], although [A.1f] tests smooth functions only. -/
theorem conv_chooseCoeff_eq {pair : ℂ → (ℝ → ℂ) → ℝ → ℂ} {C' : CoeffFn} (h : IsCoeffLimit pair C')
    {f : ℝ → ℂ} {x α L F : ℝ} {bp : ℝ → ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hα : 0 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L)
    (hfc : ContinuousOn f (Ioo x 1)) (hF : ∀ y ∈ Icc x 1, ‖f y‖ ≤ F)
    (hH : ∀ y ∈ Icc x 1, ‖f y - f x‖ ≤ L * (y - x) ^ α)
    (hpb : ∀ z ∈ Ioo (0 : ℝ) 1, ‖C'.plus z‖ ≤ bp z)
    (hbp1 : IntegrableOn (fun z => bp z * (1 - z) ^ α) (Ioc x 1)) :
    conv (chooseCoeff (IsCoeffLimit pair)) f x = conv C' f x := by
  have hc := chooseCoeff_spec_of_exists ⟨C', h⟩
  exact conv_eq_of_smooth_of_holder hc.1 h.1 hx
    (fun φ hφ => tendsto_nhds_unique (hc.2 φ hφ x hx) (h.2 φ hφ x hx)) hα hα1 hL hfc hF hH hpb hbp1

end DISFact
