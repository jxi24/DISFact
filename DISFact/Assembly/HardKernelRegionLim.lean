import DISFact.Assembly.HardKernelRealPair
import DISFact.Assembly.HardKernelLimit
import DISFact.Assembly.TreePdfHolder
import DISFact.DimReg.LimitCont

/-!
# The continued limit of a real-emission kernel against a Hölder function (P4.h13.reg.d)

The kernels of the real cuts have the plus part `z^ε (1−z)^{−1−ε}` × quadratic polynomial (`IsPoly`) and the
endpoint-regulated `δ` part. For `Re ε < 0` their convolution with `f` is an absolutely convergent integral. If `f` is
Hölder at `x` with exponent `α`, the convolution is analytic in `0 < ‖ε‖ < α` and meromorphic at `0`. So it is the
continued limit [P0.d41] of every family that tends to that integral for `Re ε < 0`.
-/

namespace DISFact.RegionLim

open Complex Set MeasureTheory Filter Topology _root_.DISFact.HardKernelReal

/-- **[P4.h13.reg.d1]** What the convolution at `x` needs of `f`: continuous on `(x, 1)`, bounded on `[x, 1]`,
Hölder at `x` with exponent `α ∈ (0, 1]`. These are the hypotheses of [P4.h14.a2]. -/
structure HolderAt (f : ℝ → ℂ) (x α F L : ℝ) : Prop where
  /-- the point -/
  mem : x ∈ Ioo (0 : ℝ) 1
  /-- the exponent is positive -/
  pos : 0 < α
  /-- the exponent is at most one -/
  le_one : α ≤ 1
  /-- the constant -/
  L_nonneg : 0 ≤ L
  /-- continuity -/
  cont : ContinuousOn f (Ioo x 1)
  /-- the bound -/
  bdd : ∀ y ∈ Icc x 1, ‖f y‖ ≤ F
  /-- the difference bound -/
  holder : ∀ y ∈ Icc x 1, ‖f y - f x‖ ≤ L * (y - x) ^ α

/-- **[P4.h13.reg.d2]** The basis profile `z^{p−1+ε} (1−z)^{−1−ε}`. -/
noncomputable abbrev prof (p ε : ℂ) (z : ℝ) : ℂ := DR.betaGen p 1 0 (-1) ε z

/-- **[P4.h13.reg.d2a]** For `‖ε‖ < 1`, `Re p ≥ 1` the profile is in the domain of the endpoint family. -/
theorem mem_domain {p ε : ℂ} (hp : 1 ≤ p.re) (h1 : ‖ε‖ < 1) : ε ∈ DR.betaGenDomain p 1 0 (-1) := by
  have h2 := abs_lt.1 ((abs_re_le_norm ε).trans_lt h1)
  constructor <;> simp [DR.affExp] <;> linarith [h2.1, h2.2]

/-- **[P4.h13.reg.d2b]** Bound of the profile, uniform for `‖ε‖ ≤ r`. -/
theorem norm_prof_le {p ε : ℂ} {r z : ℝ} (hp : 1 ≤ p.re) (hε : ‖ε‖ ≤ r) (hz : z ∈ Ioo (0 : ℝ) 1) :
    ‖prof p ε z‖ ≤ z ^ (-r) * (1 - z) ^ (-r - 1) := by
  have h2 := abs_le.1 ((abs_re_le_norm ε).trans hε)
  have h1z : 0 < 1 - z := sub_pos.2 hz.2
  rw [prof, DR.betaGen, norm_mul, show (1 : ℂ) - z = ((1 - z : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hz.1, norm_cpow_eq_rpow_re_of_pos h1z]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2.le ?_)
    (Real.rpow_le_rpow_of_exponent_ge h1z (by linarith [hz.1]) ?_) (Real.rpow_nonneg h1z.le _)
    (Real.rpow_nonneg hz.1.le _)
  · simp [DR.affExp]; linarith [h2.1]
  · simp [DR.affExp]; linarith [h2.2]

section Analytic

variable {f : ℝ → ℂ} {x α F L : ℝ} (H : HolderAt f x α F L)

include H

/-- **[P4.h13.reg.d3a]** The subtracted test function is measurable on `(x, 1)`. -/
theorem HolderAt.aesm : AEStronglyMeasurable (fun z : ℝ => f (x / z) / (z : ℂ) - f x)
    (volume.restrict (Ioo x 1)) := by
  have hx := H.mem
  have h0 : ∀ z ∈ Ioo x 1, z ≠ 0 := fun z hz => (hx.1.trans hz.1).ne'
  refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo).sub aestronglyMeasurable_const
  refine (H.cont.comp (continuousOn_const.div continuousOn_id h0) fun z hz => ?_).div
    Complex.continuous_ofReal.continuousOn fun z hz => by exact_mod_cast h0 z hz
  have hz0 : 0 < z := hx.1.trans hz.1
  have h1 : x < x / z := by rw [lt_div_iff₀ hz0]; nlinarith [hz.2, hx.1]
  exact ⟨h1, (div_lt_one hz0).2 hz.1⟩

/-- **[P4.h13.reg.d3b]** Majorant of the subtracted integrand, uniform for `‖ε‖ ≤ r`. -/
theorem HolderAt.norm_le {p ε : ℂ} {r z : ℝ} (hp : 1 ≤ p.re) (hr : 0 ≤ r) (hε : ‖ε‖ ≤ r) (hz : z ∈ Ioo x 1) :
    ‖prof p ε z * (f (x / z) / z - f x)‖ ≤ x ^ (-r) * ((L + F) / x) * (1 - z) ^ (α - r - 1) := by
  have hx := H.mem
  have hz0 : 0 < z := hx.1.trans hz.1
  have h1z : 0 < 1 - z := sub_pos.2 hz.2
  have h1 := norm_prof_le hp hε ⟨hz0, hz.2⟩
  have h2 := norm_plusTest_le hx.1 H.pos H.le_one H.L_nonneg H.bdd H.holder ⟨hz.1.le, hz.2.le⟩
  have h3 : z ^ (-r) ≤ x ^ (-r) := Real.rpow_le_rpow_of_nonpos hx.1 hz.1.le (by linarith)
  have h4 : (1 - z) ^ (α - r - 1) = (1 - z) ^ (-r - 1) * (1 - z) ^ α := by
    rw [← Real.rpow_add h1z]; ring_nf
  rw [norm_mul, h4]
  calc _ ≤ (x ^ (-r) * (1 - z) ^ (-r - 1)) * ((L + F) / x * (1 - z) ^ α) :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg h1z.le _))) h2 (norm_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg h1z.le _))
    _ = _ := by ring

omit H in
/-- **[P4.h13.reg.d3c]** The majorant is integrable for `r < α`. -/
theorem integrableOn_majorant {x : ℝ} (hx : x < 1) {r α : ℝ} (hr : r < α) (c : ℝ) :
    IntegrableOn (fun z : ℝ => c * (1 - z) ^ (α - r - 1)) (Ioo x 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - x) (b := 0) (r := α - r - 1)
    (by linarith)).comp_sub_left 1
  rw [sub_sub_cancel, sub_zero, intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le] at h
  exact h.const_mul c

omit H in
/-- **[P4.h13.reg.d3d]** The profile is measurable on subsets of `(0, 1)`. -/
theorem aesm_prof {p ε : ℂ} (hp : 1 ≤ p.re) (h1 : ‖ε‖ < 1) {S : Set ℝ} (hS : MeasurableSet S)
    (hS1 : S ⊆ Ioo (0 : ℝ) 1) : AEStronglyMeasurable (prof p ε) (volume.restrict S) :=
  (((DR.betaGenFamily p 1 0 (-1)).cont ε (mem_domain hp h1)).mono hS1).aestronglyMeasurable hS

/-- **[P4.h13.reg.d3e]** The subtracted integrand is integrable for `‖ε‖ < α`. -/
theorem HolderAt.intervalIntegrable {p ε : ℂ} (hp : 1 ≤ p.re) (hε : ‖ε‖ < α) :
    IntervalIntegrable (fun z : ℝ => prof p ε z * (f (x / z) / z - f x)) volume x 1 := by
  have hx := H.mem
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le]
  refine (integrableOn_majorant hx.2 hε (x ^ (-‖ε‖) * ((L + F) / x))).mono'
    ((aesm_prof hp (hε.trans_le H.le_one) measurableSet_Ioo (Ioo_subset_Ioo_left hx.1.le)).mul H.aesm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact H.norm_le hp (norm_nonneg _) le_rfl hz

/-- **[P4.h13.reg.d4]** The subtracted integral is analytic in `ε` for `‖ε‖ < α`. -/
theorem HolderAt.analyticAt_sub {p ε₀ : ℂ} (hp : 1 ≤ p.re) (hε : ‖ε₀‖ < α) :
    AnalyticAt ℂ (fun ε => ∫ z in x..1, prof p ε z * (f (x / z) / z - f x)) ε₀ := by
  have hx := H.mem
  obtain ⟨r, hr0, hr1⟩ := exists_between hε
  have hr : 0 ≤ r := (norm_nonneg _).trans hr0.le
  have hsub : Ioo x 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hx.1.le
  have hball : ∀ ε ∈ Metric.ball (0 : ℂ) r, ‖ε‖ < 1 := fun ε h =>
    ((mem_ball_zero_iff.1 h).trans hr1).trans_le H.le_one
  simp only [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo]
  refine DR.analyticAt_setIntegral_of_holo measurableSet_Ioo (V := Metric.ball (0 : ℂ) r) Metric.isOpen_ball
    (integrableOn_majorant hx.2 hr1 (x ^ (-r) * ((L + F) / x))) (fun ε h =>
      (aesm_prof hp (hball ε h) measurableSet_Ioo hsub).mul H.aesm) (fun z hz => ?_)
    (fun z hz ε h => H.norm_le hp hr (mem_ball_zero_iff.1 h).le hz) (mem_ball_zero_iff.2 hr0)
  exact (((DR.betaGenFamily p 1 0 (-1)).holo z (hsub hz)).mono fun ε h =>
    mem_domain hp (hball ε h)).mul_const _

omit H in
/-- **[P4.h13.reg.d5]** The integral of the profile over `(0, x)` is analytic in `ε` for `‖ε‖ < 1`. -/
theorem analyticAt_low {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {p ε₀ : ℂ} (hp : 1 ≤ p.re) (hε : ‖ε₀‖ < 1) :
    AnalyticAt ℂ (fun ε => ∫ z in (0 : ℝ)..x, prof p ε z) ε₀ := by
  obtain ⟨r, hr0, hr1⟩ := exists_between hε
  have hr : 0 ≤ r := (norm_nonneg _).trans hr0.le
  have hsub : Ioc 0 x ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hz.1, hz.2.trans_lt hx.2⟩
  have hball : ∀ ε ∈ Metric.ball (0 : ℂ) r, ‖ε‖ < 1 := fun ε h => (mem_ball_zero_iff.1 h).trans hr1
  simp only [intervalIntegral.integral_of_le hx.1.le]
  refine DR.analyticAt_setIntegral_of_holo measurableSet_Ioc (V := Metric.ball (0 : ℂ) r) Metric.isOpen_ball
    (bound := fun z => z ^ (-r) * (1 - x) ^ (-r - 1)) ?_ (fun ε h =>
      aesm_prof hp (hball ε h) measurableSet_Ioc hsub) (fun z hz => ?_)
    (fun z hz ε h => ?_) (mem_ball_zero_iff.2 hr0)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mul_const _
  · exact ((DR.betaGenFamily p 1 0 (-1)).holo z (hsub hz)).mono fun ε h => mem_domain hp (hball ε h)
  · refine (norm_prof_le hp (mem_ball_zero_iff.1 h).le (hsub hz)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hz.1.le _))
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.2 hx.2) (by linarith [hz.2]) (by linarith)

omit H in
/-- **[P4.h13.reg.d6]** The regulated `δ` part of a profile: analytic for `0 < ‖ε‖ < 1`, meromorphic at `0`. -/
theorem delta_prof {p : ℂ} (hp : 1 ≤ p.re) :
    MeromorphicAt (fun ε => DR.endpointRegAny (prof p ε) 1) 0 ∧
      ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < 1 → AnalyticAt ℂ (fun ε => DR.endpointRegAny (prof p ε) 1) ε := by
  refine ⟨(DR.betaGenFamily p 1 0 (-1)).meromorphicOn_endpointDR 0 (mem_domain hp (by simp)), fun ε h0 h1 =>
    (DR.betaGenFamily p 1 0 (-1)).analyticAt_endpointDR (mem_domain hp h1)
      (DR.not_mem_betaGenFamily_poles (fun h => ?_) (by simpa [DR.affExp] using h0))⟩
  have h2 := abs_lt.1 ((abs_re_le_norm ε).trans_lt h1)
  have h3 := congrArg Complex.re h
  simp [DR.affExp] at h3
  linarith [h2.1]

/-- **[P4.h13.reg.d7]** The convolution of the basis kernel of a profile with `f`. -/
noncomputable def profConv (f : ℝ → ℂ) (x : ℝ) (p ε : ℂ) : ℂ :=
  conv ⟨DR.endpointRegAny (prof p ε) 1, prof p ε, 0⟩ f x

omit H in
/-- **[P4.h13.reg.d7a]** [P4.h13.reg.d7] without the regular part. -/
theorem profConv_eq (f : ℝ → ℂ) (x : ℝ) (p ε : ℂ) :
    profConv f x p ε = DR.endpointRegAny (prof p ε) 1 * f x +
      (∫ z in x..1, prof p ε z * (f (x / z) / z - f x)) - f x * ∫ z in (0 : ℝ)..x, prof p ε z := by
  simp [profConv, conv]

/-- **[P4.h13.reg.d7b]** [P4.h13.reg.d7] is analytic for `0 < ‖ε‖ < α` and meromorphic at `0`. -/
theorem HolderAt.profConv_analytic {p : ℂ} (hp : 1 ≤ p.re) :
    MeromorphicAt (profConv f x p) 0 ∧ ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < α → AnalyticAt ℂ (profConv f x p) ε := by
  have he : profConv f x p = fun ε => DR.endpointRegAny (prof p ε) 1 * f x +
      (∫ z in x..1, prof p ε z * (f (x / z) / z - f x)) - f x * ∫ z in (0 : ℝ)..x, prof p ε z :=
    funext fun ε => profConv_eq f x p ε
  obtain ⟨hm, ha⟩ := delta_prof hp
  rw [he]
  refine ⟨((hm.fun_mul (MeromorphicAt.const _ _)).fun_add (H.analyticAt_sub hp (by simpa using H.pos)).meromorphicAt).fun_sub
    ((MeromorphicAt.const _ _).fun_mul (analyticAt_low H.mem hp (by simp)).meromorphicAt), fun ε h0 h1 => ?_⟩
  have h1' := h1.trans_le H.le_one
  exact (((ha ε h0 h1').fun_mul analyticAt_const).fun_add (H.analyticAt_sub hp h1)).fun_sub
    (analyticAt_const.fun_mul (analyticAt_low H.mem hp h1'))

/-! ### Kernels of polynomial type -/

/-- **[P4.h13.reg.d8]** The convolution of a kernel of polynomial type is the combination of the basis ones. -/
theorem HolderAt.conv_eq_sum {ε : ℂ} (hε : ‖ε‖ < α) {C : CoeffFn} {k0 k1 k2 : ℂ}
    (hk : ∀ z ∈ Ioo (0 : ℝ) 1, C.plus z = k0 * prof 1 ε z + (k1 * prof 2 ε z + k2 * prof 3 ε z))
    (hd : C.delta = DR.endpointRegAny C.plus 1) (hr : C.reg = 0) :
    conv C f x = k0 * profConv f x 1 ε + (k1 * profConv f x 2 ε + k2 * profConv f x 3 ε) := by
  have hx := H.mem
  have h1 := hε.trans_le H.le_one
  have p1 : 1 ≤ (1 : ℂ).re := by simp
  have p2 : 1 ≤ (2 : ℂ).re := by norm_num
  have p3 : 1 ≤ (3 : ℂ).re := by norm_num
  have hdelta : C.delta = k0 * DR.endpointRegAny (prof 1 ε) 1 +
      (k1 * DR.endpointRegAny (prof 2 ε) 1 + k2 * DR.endpointRegAny (prof 3 ε) 1) := by
    have D1 := DR.betaGenData 1 1 0 (-1) (mem_domain p1 h1)
    have D2 := DR.betaGenData 2 1 0 (-1) (mem_domain p2 h1)
    have D3 := DR.betaGenData 3 1 0 (-1) (mem_domain p3 h1)
    rw [hd, DR.endpointRegAny_congr (h := fun z => k0 * prof 1 ε z + (k1 * prof 2 ε z + k2 * prof 3 ε z)) hk,
      DR.endpointRegAny_add (D1.smul k0) ((D2.smul k1).add (D3.smul k2)),
      DR.endpointRegAny_add (D2.smul k1) (D3.smul k2), DR.endpointRegAny_smul D1, DR.endpointRegAny_smul D2,
      DR.endpointRegAny_smul D3]
  have hhi : ∫ z in x..1, C.plus z * (f (x / z) / z - f x) =
      k0 * (∫ z in x..1, prof 1 ε z * (f (x / z) / z - f x)) +
        (k1 * (∫ z in x..1, prof 2 ε z * (f (x / z) / z - f x)) +
          k2 * ∫ z in x..1, prof 3 ε z * (f (x / z) / z - f x)) := by
    have i1 := (H.intervalIntegrable p1 hε).const_mul k0
    have i2 := (H.intervalIntegrable p2 hε).const_mul k1
    have i3 := (H.intervalIntegrable p3 hε).const_mul k2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i2 i3,
      ← intervalIntegral.integral_add i1 (i2.add i3)]
    refine intervalIntegral.integral_congr_uIoo fun z hz => ?_
    rw [uIoo_of_le hx.2.le] at hz
    simp only [hk z ⟨hx.1.trans hz.1, hz.2⟩]
    ring
  have hlo : ∫ z in (0 : ℝ)..x, C.plus z = k0 * (∫ z in (0 : ℝ)..x, prof 1 ε z) +
      (k1 * (∫ z in (0 : ℝ)..x, prof 2 ε z) + k2 * ∫ z in (0 : ℝ)..x, prof 3 ε z) := by
    have hi : ∀ p : ℂ, 1 ≤ p.re → IntervalIntegrable (prof p ε) volume 0 x := fun p hp =>
      DR.betaGen_intervalIntegrable_left (by
        have h2 := abs_lt.1 ((abs_re_le_norm ε).trans_lt h1)
        simp [DR.affExp]; linarith [h2.1]) hx.1.le hx.2
    have i1 := (hi 1 p1).const_mul k0
    have i2 := (hi 2 p2).const_mul k1
    have i3 := (hi 3 p3).const_mul k2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i2 i3,
      ← intervalIntegral.integral_add i1 (i2.add i3)]
    refine intervalIntegral.integral_congr_uIoo fun z hz => ?_
    rw [uIoo_of_le hx.1.le] at hz
    exact hk z ⟨hz.1, hz.2.trans hx.2⟩
  simp only [profConv_eq]
  rw [conv, hdelta, hhi, hlo, hr]
  simp only [Pi.zero_apply, zero_mul, zero_div, intervalIntegral.integral_zero]
  ring

/-- **[P4.h13.reg.d9]** For `Re ε < 0` the convolution is the convergent integral `∫_x^1 dz/z K(z) f(x/z)`. -/
theorem HolderAt.conv_eq_integral {ε : ℂ} (hε : ‖ε‖ < α) (hneg : ε.re < 0) {C : CoeffFn} (hp : IsPoly ε C.plus)
    (hd : C.delta = DR.endpointRegAny C.plus 1) (hr : C.reg = 0) :
    IntervalIntegrable (fun z : ℝ => C.plus z * (f (x / z) / z)) volume x 1 ∧
      conv C f x = ∫ z in x..1, C.plus z * (f (x / z) / z) := by
  have hx := H.mem
  obtain ⟨hi, hdi, -⟩ := pair_of_isPoly (hε.trans_le H.le_one) hneg hp hd hr
  obtain ⟨k0, k1, k2, hk⟩ := hp
  have hx01 : x ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2.le⟩
  have hlo : IntervalIntegrable C.plus volume 0 x := hi.mono_set (uIcc_subset_uIcc_left hx01)
  have hhi : IntervalIntegrable C.plus volume x 1 := hi.mono_set (uIcc_subset_uIcc_right hx01)
  have hs : IntervalIntegrable (fun z : ℝ => C.plus z * (f (x / z) / z - f x)) volume x 1 := by
    have i := ((H.intervalIntegrable (p := 1) (by simp) hε).const_mul k0).add
      (((H.intervalIntegrable (p := 2) (by norm_num) hε).const_mul k1).add
        ((H.intervalIntegrable (p := 3) (by norm_num) hε).const_mul k2))
    refine i.congr_uIoo fun z hz => ?_
    rw [uIoo_of_le hx.2.le] at hz
    simp only [hk z ⟨hx.1.trans hz.1, hz.2⟩]
    ring
  have he : (fun z : ℝ => C.plus z * (f (x / z) / z)) =
      fun z => C.plus z * (f (x / z) / z - f x) + C.plus z * f x := funext fun z => by ring
  refine ⟨by rw [he]; exact hs.add (hhi.mul_const _), ?_⟩
  rw [he, intervalIntegral.integral_add hs (hhi.mul_const _), intervalIntegral.integral_mul_const, conv, hr, hdi,
    ← intervalIntegral.integral_add_adjacent_intervals hlo hhi]
  simp only [Pi.zero_apply, zero_mul, zero_div, intervalIntegral.integral_zero]
  ring

end Analytic

/-- **[P4.h13.reg.d10] A family of kernels of polynomial type** on `0 < ‖ε‖ < r`: each has the plus part
[P4.h13.w1], the endpoint-regulated `δ` part and no regular part, and its plus part at each `z` is analytic in
`ε` there and meromorphic at `0`. -/
structure PolyFamily (K : ℂ → CoeffFn) (r : ℝ) : Prop where
  /-- the plus part -/
  poly : ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → IsPoly ε (K ε).plus
  /-- the `δ` part -/
  delta : ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → (K ε).delta = DR.endpointRegAny (K ε).plus 1
  /-- the regular part -/
  reg : ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → (K ε).reg = 0
  /-- analytic off `0` -/
  holo : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → AnalyticAt ℂ (fun ε => (K ε).plus z) ε
  /-- meromorphic at `0` -/
  mero : ∀ z ∈ Ioo (0 : ℝ) 1, MeromorphicAt (fun ε => (K ε).plus z) 0

/-- **[P4.h13.reg.d11a]** The value of the plus part times `(1−z)^{1+ε} z^{−ε}`: the polynomial. -/
noncomputable def polyVal (K : ℂ → CoeffFn) (z : ℝ) (ε : ℂ) : ℂ :=
  (K ε).plus z * (((1 - z : ℝ) : ℂ) ^ ε * (z : ℂ) ^ (-ε) * (1 - z))

/-- **[P4.h13.reg.d11b]** The polynomial from the plus part. -/
theorem polyVal_eq {K : ℂ → CoeffFn} {ε k0 k1 k2 : ℂ} {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1)
    (h : (K ε).plus z = k0 * prof 1 ε z + (k1 * prof 2 ε z + k2 * prof 3 ε z)) :
    polyVal K z ε = k0 + k1 * z + k2 * z ^ 2 := by
  obtain ⟨z0, z1, -⟩ := ne_of_Ioo hz
  have z1' : ((1 - z : ℝ) : ℂ) ≠ 0 := by push_cast; exact z1
  have a1 : ((1 - z : ℝ) : ℂ) ^ ε ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl z1')
  have a2 : (z : ℂ) ^ (-ε) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl z0)
  rw [polyVal, h, poly_eq hz, cpow_neg ((1 - z : ℝ) : ℂ)]
  field_simp

/-- **[P4.h13.reg.d11]** The coefficients of the polynomial are analytic for `0 < ‖ε‖ < r` and meromorphic at `0`:
they are linear combinations of the plus part at `z = ¼, ½, ¾`. -/
theorem PolyFamily.exists_coeff {K : ℂ → CoeffFn} {r : ℝ} (hK : PolyFamily K r) :
    ∃ k : Fin 3 → ℂ → ℂ, (∀ j, MeromorphicAt (k j) 0) ∧
      (∀ j, ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → AnalyticAt ℂ (k j) ε) ∧
      ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → ∀ z ∈ Ioo (0 : ℝ) 1,
        (K ε).plus z = k 0 ε * prof 1 ε z + (k 1 ε * prof 2 ε z + k 2 ε * prof 3 ε z) := by
  have hw : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ ε : ℂ,
      AnalyticAt ℂ (fun ε : ℂ => ((1 - z : ℝ) : ℂ) ^ ε * (z : ℂ) ^ (-ε) * (1 - z)) ε := fun z hz ε =>
    ((analyticAt_const.cpow analyticAt_id (ofReal_mem_slitPlane.2 (sub_pos.2 hz.2))).fun_mul
      (analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 hz.1))).fun_mul analyticAt_const
  have hm : ∀ z ∈ Ioo (0 : ℝ) 1, MeromorphicAt (polyVal K z) 0 := fun z hz =>
    (hK.mero z hz).fun_mul (hw z hz 0).meromorphicAt
  have ha : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → AnalyticAt ℂ (polyVal K z) ε :=
    fun z hz ε h0 h1 => (hK.holo z hz ε h0 h1).fun_mul (hw z hz ε)
  have m1 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have m2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have m3 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let c : Fin 3 → Fin 3 → ℂ := ![![3, -3, 1], ![-10, 16, -6], ![8, -16, 8]]
  refine ⟨fun j ε => c j 0 * polyVal K (1 / 4) ε + (c j 1 * polyVal K (1 / 2) ε + c j 2 * polyVal K (3 / 4) ε),
    fun j => ?_, fun j ε h0 h1 => ?_, fun ε h0 h1 z hz => ?_⟩
  · exact ((MeromorphicAt.const _ _).fun_mul (hm _ m1)).fun_add
      (((MeromorphicAt.const _ _).fun_mul (hm _ m2)).fun_add ((MeromorphicAt.const _ _).fun_mul (hm _ m3)))
  · exact (analyticAt_const.fun_mul (ha _ m1 ε h0 h1)).fun_add
      ((analyticAt_const.fun_mul (ha _ m2 ε h0 h1)).fun_add (analyticAt_const.fun_mul (ha _ m3 ε h0 h1)))
  · obtain ⟨k0, k1, k2, hk⟩ := hK.poly ε h0 h1
    beta_reduce
    rw [polyVal_eq m1 (hk _ m1), polyVal_eq m2 (hk _ m2), polyVal_eq m3 (hk _ m3), hk z hz]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring

/-- **[P4.h13.reg.d12] The convolution of a family with a Hölder function** is analytic for `0 < ‖ε‖ < r ≤ α` and
meromorphic at `0`. -/
theorem HolderAt.conv_analytic {f : ℝ → ℂ} {x α F L r : ℝ} (H : HolderAt f x α F L) {K : ℂ → CoeffFn}
    (hK : PolyFamily K r) (hr0 : 0 < r) (hr : r ≤ α) :
    MeromorphicAt (fun ε => conv (K ε) f x) 0 ∧
      ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → AnalyticAt ℂ (fun ε => conv (K ε) f x) ε := by
  obtain ⟨k, hm, ha, hk⟩ := hK.exists_coeff
  have he : ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → conv (K ε) f x =
      k 0 ε * profConv f x 1 ε + (k 1 ε * profConv f x 2 ε + k 2 ε * profConv f x 3 ε) := fun ε h0 h1 =>
    H.conv_eq_sum (h1.trans_le hr) (hk ε h0 h1) (hK.delta ε h0 h1) (hK.reg ε h0 h1)
  obtain ⟨m1, a1⟩ := H.profConv_analytic (p := 1) (by simp)
  obtain ⟨m2, a2⟩ := H.profConv_analytic (p := 2) (by norm_num)
  obtain ⟨m3, a3⟩ := H.profConv_analytic (p := 3) (by norm_num)
  have hb : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hr0
  constructor
  · refine (((hm 0).fun_mul m1).fun_add (((hm 1).fun_mul m2).fun_add ((hm 2).fun_mul m3))).congr ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with ε h0 h1
    exact (he ε h0 (mem_ball_zero_iff.1 h1)).symm
  · intro ε h0 h1
    have h1' := h1.trans_le hr
    refine (((ha 0 ε h0 h1).fun_mul (a1 ε h0 h1')).fun_add (((ha 1 ε h0 h1).fun_mul (a2 ε h0 h1')).fun_add
      ((ha 2 ε h0 h1).fun_mul (a3 ε h0 h1')))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds h0, Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)] with ε' h0' h2
    exact (he ε' h0' (mem_ball_zero_iff.1 h2)).symm

/-- **[P4.h13.reg.d] The continued limit is the convolution.** Let `v η ε` tend, for `Re ε < 0` and `‖ε‖ < r ≤ α`, to
the convergent integral `∫_x^1 dz/z K_ε(z) f(x/z)`. Then the convolution, in normal form at `0`, is the continuation
[P0.d40] on the ball of radius `r`, and the continued limit is `(K_ε ⊗ f)(x)` for `0 < ‖ε‖ < r`. -/
theorem HolderAt.isLimCont_conv {f : ℝ → ℂ} {x α F L r : ℝ} (H : HolderAt f x α F L) {K : ℂ → CoeffFn}
    (hK : PolyFamily K r) (hr0 : 0 < r) (hr : r ≤ α) {v : ℝ → ℂ → ℂ}
    (hv : ∀ ε : ℂ, ‖ε‖ < r → ε.re < 0 → Tendsto (fun η => v η ε) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ z in x..1, (K ε).plus z * (f (x / z) / z)))) :
    DR.IsLimCont v (toMeromorphicNFAt (fun ε => conv (K ε) f x) 0) r ∧
      ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < r → DR.limCont v ε = conv (K ε) f x := by
  obtain ⟨hm, ha⟩ := H.conv_analytic hK hr0 hr
  set G : ℂ → ℂ := fun ε => conv (K ε) f x
  have hoff : ∀ ε : ℂ, ε ≠ 0 → toMeromorphicNFAt G 0 ε = G ε := fun ε h0 =>
    (hm.eqOn_compl_singleton_toMeromorphicNFAt h0).symm
  have hlim : DR.IsLimCont v (toMeromorphicNFAt G 0) r := by
    refine ⟨fun ε hε => ?_, fun ε hε hneg => ?_⟩
    · by_cases h0 : ε = 0
      · rw [h0]; exact meromorphicNFAt_toMeromorphicNFAt
      · refine ((ha ε h0 (mem_ball_zero_iff.1 hε)).congr ?_).meromorphicNFAt
        filter_upwards [isOpen_ne.mem_nhds h0] with ε' h0' using (hoff ε' h0').symm
    · have h0 : ε ≠ 0 := by rintro rfl; simp at hneg
      have h1 := mem_ball_zero_iff.1 hε
      rw [hoff ε h0]
      simp only [G]
      rw [(H.conv_eq_integral (h1.trans_le hr) hneg (hK.poly ε h0 h1) (hK.delta ε h0 h1) (hK.reg ε h0 h1)).2]
      exact hv ε h1 hneg
  exact ⟨hlim, fun ε h0 h1 => (DR.limCont_eq hlim h1).trans (hoff ε h0)⟩

/-! ### The tree PDF -/

/-- **[P4.h13.reg.d13] The tree PDFs satisfy [P4.h13.reg.d1]** under H3, with one exponent for all flavours, both
flows and all `x ∈ (0, 1)`. No renormalization scheme enters ([P4.h14.b] has the same for `pdf`). -/
theorem exists_treePdf_holderAt' {nf : ℕ} (T : TargetSubgraph nf) (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ (f : Fin nf) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      (∃ F L : ℝ, HolderAt (collinsTreePdf T (T.treeQuarkDensity f)) x α F L) ∧
        ∃ F L : ℝ, HolderAt (collinsTreePdf T (T.treeAntiquarkDensity f)) x α F L := by
  obtain ⟨α, hα, hα1, hamp⟩ := exists_holderDensity_amp hT
  refine ⟨α, hα, hα1, fun f x hx => ?_⟩
  have hq : HolderDensity T α (T.treeQuarkDensity f) :=
    HolderDensity.sum _ fun c _ => HolderDensity.sum _ fun i _ => HolderDensity.sum _ fun j _ =>
      (hamp _ _ _ _).const_mul _
  have ha : HolderDensity T α (T.treeAntiquarkDensity f) :=
    HolderDensity.sum _ fun c _ => HolderDensity.sum _ fun i _ => HolderDensity.sum _ fun j _ =>
      (hamp _ _ _ _).const_mul _
  obtain ⟨F, L, h1, h2, h3, h4⟩ := exists_holderAt_of_interior hα (fun δ hδ => hq.collinsTreePdf_bounds hδ) hx
  obtain ⟨F', L', h1', h2', h3', h4'⟩ := exists_holderAt_of_interior hα (fun δ hδ => ha.collinsTreePdf_bounds hδ) hx
  exact ⟨⟨F, L, hx, hα, hα1, h1, h4, h2, h3⟩, F', L', hx, hα, hα1, h1', h4', h2', h3'⟩

end DISFact.RegionLim
