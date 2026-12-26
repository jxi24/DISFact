import DISFact.DimReg.SplitTranslated
import DISFact.DimReg.SplitHardLoop

/-!
# [P4.h11.c3.e1], [P4.h11.c3.e2] Mixtures of complex-mass propagators: the radial continuation

For weights `a(ω)` and complex masses `μ(ω)` with `|Im μ(ω)| ≥ η > 0` and all moments
`∫ |a| |μ|^N` finite, the mixture `ρ ↦ ∫ a(ω)/(M + ρ² + μ(ω)) dω` is radially admissible for every
real `M`, and its radial continuation is the `ω`-integral of the closed form. No lower bound of
`Re μ` is needed, and `Im μ` may have either sign: `M + ρ² + μ(ω)` never meets the real axis.
Lemma E ([P4.h11.c3.e3]) in `SplitMixtureFull.lean` uses this at each parallel point.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {a μ : Ω → ℂ} {η : ℝ}

/-- **[P4.h11.c3.e1.d1] Mixture data:** measurable weights `a` and complex masses `μ`, `μ` at
distance at least `η > 0` from the real axis, and all moments of `a` in `|μ|` finite. -/
structure MixedMass (ν : Measure Ω) (a μ : Ω → ℂ) (η : ℝ) : Prop where
  /-- the distance to the real axis is positive -/
  eta_pos : 0 < η
  /-- the weight is measurable -/
  meas_weight : AEStronglyMeasurable a ν
  /-- the mass is measurable -/
  meas_mass : Measurable μ
  /-- the mass stays away from the real axis -/
  le_abs_im : ∀ ω, η ≤ |(μ ω).im|
  /-- all moments are finite -/
  moment : ∀ N : ℕ, Integrable (fun ω => ‖a ω‖ * ‖μ ω‖ ^ N) ν

/-- **[P4.h11.c3.e1.d2] Radial profile of the mixture** `∫ a(ω)/(M + ρ² + μ(ω)) dω`. -/
noncomputable def mixProfile (ν : Measure Ω) (a μ : Ω → ℂ) (M ρ : ℝ) : ℂ :=
  ∫ ω, a ω / (((M + ρ ^ 2 : ℝ) : ℂ) + μ ω) ∂ν

/-- **[P4.h11.c3.e1.d3] Mixture of powers** `∫ a(ω) (M + μ(ω))^w dω` (principal branch). -/
noncomputable def mixPower (ν : Measure Ω) (a μ : Ω → ℂ) (w : ℂ) (M : ℝ) : ℂ :=
  ∫ ω, a ω * ((M : ℂ) + μ ω) ^ w ∂ν

namespace MixedMass

/-- **[P4.h11.c3.e1.h1]** `|X + μ(ω)| ≥ η` for real `X`. -/
theorem le_norm (h : MixedMass ν a μ η) (X : ℝ) (ω : Ω) : η ≤ ‖(X : ℂ) + μ ω‖ :=
  (h.le_abs_im ω).trans (by simpa using abs_im_le_norm ((X : ℂ) + μ ω))

/-- **[P4.h11.c3.e1.h2]** `X + μ(ω) ≠ 0` for real `X`. -/
theorem add_ne_zero (h : MixedMass ν a μ η) (X : ℝ) (ω : Ω) : (X : ℂ) + μ ω ≠ 0 :=
  norm_pos_iff.mp (h.eta_pos.trans_le (h.le_norm X ω))

/-- **[P4.h11.c3.e1.h3]** The masses lie in the slit plane. -/
theorem mem_slitPlane (h : MixedMass ν a μ η) (ω : Ω) : μ ω ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inr (abs_pos.mp (h.eta_pos.trans_le (h.le_abs_im ω))))

/-- **[P4.h11.c3.e1.h4]** Moments of `c + d |μ|`. -/
theorem moment_affine (h : MixedMass ν a μ η) (c d : ℝ) (N : ℕ) :
    Integrable (fun ω => ‖a ω‖ * (c + d * ‖μ ω‖) ^ N) ν := by
  have e : (fun ω => ‖a ω‖ * (c + d * ‖μ ω‖) ^ N) = fun ω => ∑ k ∈ Finset.range (N + 1),
      (c ^ k * d ^ (N - k) * (N.choose k : ℝ)) * (‖a ω‖ * ‖μ ω‖ ^ (N - k)) := by
    funext ω
    rw [add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  rw [e]
  exact integrable_finsetSum _ fun k _ => (h.moment (N - k)).const_mul _

/-- **[P4.h11.c3.e1.h5]** The weight is integrable. -/
theorem integrable_norm_weight (h : MixedMass ν a μ η) : Integrable (fun ω => ‖a ω‖) ν := by
  simpa using h.moment 0

/-- **[P4.h11.c3.e1.h6]** Adding a real constant to the masses keeps the mixture data. -/
theorem shift (h : MixedMass ν a μ η) (M : ℝ) : MixedMass ν a (fun ω => (M : ℂ) + μ ω) η where
  eta_pos := h.eta_pos
  meas_weight := h.meas_weight
  meas_mass := measurable_const.add h.meas_mass
  le_abs_im ω := by simpa using h.le_abs_im ω
  moment N := by
    refine (h.moment_affine |M| 1 N).mono' (h.meas_weight.norm.mul
      ((measurable_const.add h.meas_mass).norm.pow_const N).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    simpa using norm_add_le (M : ℂ) (μ ω)

/-- **[P4.h11.c3.e1.h7]** The weighted power is measurable in `ω`. -/
theorem aestronglyMeasurable_mul_cpow (h : MixedMass ν a μ η) (w : ℂ) (M : ℝ) :
    AEStronglyMeasurable (fun ω => a ω * ((M : ℂ) + μ ω) ^ w) ν :=
  h.meas_weight.mul ((measurable_const.add h.meas_mass).pow_const w).aestronglyMeasurable

end MixedMass

/-- **[P4.h11.c3.e1.h8]** Polynomial bound of `z^w` for `|z| ≥ η`, uniform for `w` near `w₀`. -/
theorem exists_bound_cpow_of_le_norm {η : ℝ} (hη : 0 < η) (w₀ : ℂ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ w ∈ Metric.ball w₀ 1, ∀ z : ℂ, η ≤ ‖z‖ →
      ‖z ^ w‖ ≤ C * ‖z‖ ^ N := by
  have hcont : Continuous fun w : ℂ => η ^ w.re * Real.exp (Real.pi * |w.im|) :=
    (continuous_const.rpow continuous_re fun _ => Or.inl hη.ne').mul (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_closedBall w₀ 1).exists_bound_of_continuousOn hcont.continuousOn
  set N := ⌈|w₀.re| + 1⌉₊
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC w₀ (Metric.mem_closedBall_self zero_le_one))
  refine ⟨C / η ^ N, N, by positivity, fun w hw z hz => ?_⟩
  have h1 := norm_cpow_neg_le z (-w)
  simp only [neg_neg, neg_re, neg_im, abs_neg] at h1
  have h2 := hC w (Metric.ball_subset_closedBall hw)
  rw [Real.norm_of_nonneg (by positivity)] at h2
  have hz0 : 0 < ‖z‖ := hη.trans_le hz
  have hre : w.re ≤ N := by
    have h3 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by rw [← sub_re]; exact abs_re_le_norm _
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h4 := le_abs_self (w.re - w₀.re)
    have h5 := le_abs_self w₀.re
    have h6 : |w₀.re| + 1 ≤ N := Nat.le_ceil _
    linarith
  have h3 : ‖z‖ ^ w.re ≤ η ^ w.re * (‖z‖ / η) ^ N := by
    have e : ‖z‖ ^ w.re = η ^ w.re * (‖z‖ / η) ^ w.re := by
      rw [← Real.mul_rpow hη.le (by positivity), mul_div_cancel₀ _ hη.ne']
    rw [e, ← Real.rpow_natCast]
    gcongr
    exact (one_le_div hη).mpr hz
  calc ‖z ^ w‖ ≤ ‖z‖ ^ w.re * Real.exp (Real.pi * |w.im|) := h1
    _ ≤ (η ^ w.re * (‖z‖ / η) ^ N) * Real.exp (Real.pi * |w.im|) := by gcongr
    _ = (η ^ w.re * Real.exp (Real.pi * |w.im|)) * (‖z‖ / η) ^ N := by ring
    _ ≤ C * (‖z‖ / η) ^ N := by gcongr
    _ = _ := by rw [div_pow]; ring

namespace MixedMass

/-- **[P4.h11.c3.e1.h9]** An integrable bound of `a (M + μ)^w`, uniform for `|M| ≤ X₁` and `w` near
`w₀`. -/
theorem exists_dominating (h : MixedMass ν a μ η) (w₀ : ℂ) (X₁ : ℝ) :
    ∃ g : Ω → ℝ, Integrable g ν ∧ ∀ w ∈ Metric.ball w₀ 1, ∀ M : ℝ, |M| ≤ X₁ → ∀ ω,
      ‖a ω * ((M : ℂ) + μ ω) ^ w‖ ≤ g ω := by
  obtain ⟨C, N, hC, hb⟩ := exists_bound_cpow_of_le_norm h.eta_pos w₀
  refine ⟨_, (h.moment_affine X₁ 1 N).const_mul C, fun w hw M hM ω => ?_⟩
  rw [norm_mul]
  have h1 : ‖(M : ℂ) + μ ω‖ ≤ X₁ + 1 * ‖μ ω‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs]; linarith
  calc ‖a ω‖ * ‖((M : ℂ) + μ ω) ^ w‖ ≤ ‖a ω‖ * (C * ‖(M : ℂ) + μ ω‖ ^ N) := by
        gcongr; exact hb w hw _ (h.le_norm M ω)
    _ ≤ ‖a ω‖ * (C * (X₁ + 1 * ‖μ ω‖) ^ N) := by gcongr
    _ = _ := by ring

/-- **[P4.h11.c3.e1.h10]** `a (M + μ)^w` is integrable. -/
theorem integrable_mul_cpow (h : MixedMass ν a μ η) (w : ℂ) (M : ℝ) :
    Integrable (fun ω => a ω * ((M : ℂ) + μ ω) ^ w) ν := by
  obtain ⟨g, hg, hb⟩ := h.exists_dominating w |M|
  exact hg.mono' (h.aestronglyMeasurable_mul_cpow w M)
    (Eventually.of_forall (hb w (Metric.mem_ball_self one_pos) M le_rfl))

/-- **[P4.h11.c3.e1.h11]** The mixture of powers is entire in the exponent. -/
theorem differentiable_mixPower (h : MixedMass ν a μ η) (M : ℝ) :
    Differentiable ℂ fun w => mixPower ν a μ w M := by
  intro w₀
  obtain ⟨g, hg, hb⟩ := h.exists_dominating w₀ |M|
  exact differentiableAt_integral_of_holo one_pos hg
    (fun w _ => h.aestronglyMeasurable_mul_cpow w M)
    (Eventually.of_forall fun ω => ((differentiable_id.const_cpow
      (Or.inl (h.add_ne_zero M ω))).const_mul (a ω)).differentiableOn)
    (Eventually.of_forall fun ω w hw => hb w hw M le_rfl ω)

/-- **[P4.h11.c3.e1.h11a]** The mixture of powers along an analytic exponent is analytic. -/
theorem analyticAt_mixPower_comp (h : MixedMass ν a μ η) (M : ℝ) {w : ℂ → ℂ} {s : ℂ}
    (hw : AnalyticAt ℂ w s) : AnalyticAt ℂ (fun s => mixPower ν a μ (w s) M) s :=
  AnalyticAt.comp (g := fun w => mixPower ν a μ w M) ((h.differentiable_mixPower M).analyticAt _) hw

/-- **[P4.h11.c3.e1.h12]** The mixture of powers is continuous in `M`. -/
theorem continuous_mixPower (h : MixedMass ν a μ η) (w : ℂ) : Continuous (mixPower ν a μ w) := by
  refine continuous_iff_continuousAt.mpr fun M₀ => ?_
  obtain ⟨g, hg, hb⟩ := h.exists_dominating w (|M₀| + 1)
  refine continuousAt_of_dominated (bound := g)
    (Eventually.of_forall fun M => h.aestronglyMeasurable_mul_cpow w M) ?_ hg
    (Eventually.of_forall fun ω => ?_)
  · filter_upwards [Metric.ball_mem_nhds M₀ one_pos] with M hM
    refine Eventually.of_forall (hb w (Metric.mem_ball_self one_pos) M ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hM
    have := abs_sub_abs_le_abs_sub M M₀
    linarith
  · have hs : (M₀ : ℂ) + μ ω ∈ slitPlane := (h.shift M₀).mem_slitPlane ω
    have hc : ContinuousAt (fun M : ℝ => (M : ℂ) + μ ω) M₀ := by fun_prop
    exact continuousAt_const.mul (hc.cpow continuousAt_const hs)

end MixedMass

/-- **[P4.h11.c3.e1.h13]** The profile is the mixture of powers with exponent `−1`. -/
theorem mixProfile_eq_mixPower (ν : Measure Ω) (a μ : Ω → ℂ) (M ρ : ℝ) :
    mixProfile ν a μ M ρ = mixPower ν a μ (-1) (M + ρ ^ 2) := by
  simp only [mixProfile, mixPower, cpow_neg_one, div_eq_mul_inv]

/-- **[P4.h11.c3.e1.h14]** The constant `M` can be absorbed in the masses. -/
theorem mixProfile_eq_shift (ν : Measure Ω) (a μ : Ω → ℂ) (M : ℝ) :
    mixProfile ν a μ M = mixProfile ν a (fun ω => (M : ℂ) + μ ω) 0 := by
  funext ρ
  simp only [mixProfile]
  congr 1; funext ω; push_cast; ring_nf

/-! ### Exact expansions -/

/-- **[P4.h11.c3.e1.h15]** Geometric expansion of `1/(x + m)` in `x/m` with its exact remainder. -/
theorem geom_remainder {x m : ℂ} (hm : m ≠ 0) (hxm : x + m ≠ 0) (N : ℕ) :
    1 / (x + m) - ∑ j ∈ Finset.range N, (-1) ^ j * (m ^ (j + 1))⁻¹ * x ^ j =
      (-1) ^ N * x ^ N * (m ^ N)⁻¹ / (x + m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    field_simp
    ring

/-- **[P4.h11.c3.e1.d4]** IR terms of the mixture: `(−1)^j ∫ a μ^{−j−1}` at `ρ^{2j}`. -/
noncomputable def mixIRTerms (ν : Measure Ω) (a μ : Ω → ℂ) (N : ℕ) : List (ℂ × ℂ) :=
  (List.range N).map fun j =>
    (∫ ω, a ω * ((-1) ^ j * (μ ω ^ (j + 1))⁻¹) ∂ν, ((2 * j : ℕ) : ℂ))

/-- **[P4.h11.c3.e1.d5]** UV terms of the mixture: `(−1)^j ∫ a μ^j` at `ρ^{−2j−2}`. -/
noncomputable def mixUVTerms (ν : Measure Ω) (a μ : Ω → ℂ) (N : ℕ) : List (ℂ × ℂ) :=
  (List.range N).map fun j =>
    (∫ ω, a ω * ((-1) ^ j * μ ω ^ j) ∂ν, -((2 * (j + 1) : ℕ) : ℂ))

namespace MixedMass

/-- **[P4.h11.c3.e1.h17]** `|μ(ω)| ≥ η`. -/
theorem le_norm_mass (h : MixedMass ν a μ η) (ω : Ω) : η ≤ ‖μ ω‖ := by
  simpa using h.le_norm 0 ω

/-- **[P4.h11.c3.e1.h18]** Negative moments of the masses are finite. -/
theorem integrable_inv_pow (h : MixedMass ν a μ η) (j k : ℕ) :
    Integrable (fun ω => a ω * ((-1) ^ j * (μ ω ^ k)⁻¹)) ν := by
  refine (h.integrable_norm_weight.mul_const ((η ^ k)⁻¹)).mono' (h.meas_weight.mul
    (((h.meas_mass.pow_const k).inv).const_mul _).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  have := h.eta_pos
  have := h.le_norm_mass ω
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv]
  gcongr

/-- **[P4.h11.c3.e1.h19]** Positive moments of the masses are finite. -/
theorem integrable_pow (h : MixedMass ν a μ η) (j k : ℕ) :
    Integrable (fun ω => a ω * ((-1) ^ j * μ ω ^ k)) ν := by
  refine (h.moment k).mono' (h.meas_weight.mul
    ((h.meas_mass.pow_const k).const_mul _).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact le_rfl

/-- **[P4.h11.c3.e1.h20]** The mixture at `M = 0` minus a finite sum of integrals is the integral
of the remainder. -/
theorem mixProfile_sub_sum (h : MixedMass ν a μ η) (ρ : ℝ) (N : ℕ) (T : ℕ → Ω → ℂ) (x : ℕ → ℂ)
    (hT : ∀ j, Integrable (fun ω => a ω * T j ω) ν) :
    mixProfile ν a μ 0 ρ - ∑ j ∈ Finset.range N, (∫ ω, a ω * T j ω ∂ν) * x j =
      ∫ ω, a ω * (1 / ((ρ : ℂ) ^ 2 + μ ω) - ∑ j ∈ Finset.range N, T j ω * x j) ∂ν := by
  have h1 : Integrable (fun ω => a ω * (1 / ((ρ : ℂ) ^ 2 + μ ω))) ν := by
    refine (h.integrable_mul_cpow (-1) (ρ ^ 2)).congr (Eventually.of_forall fun ω => ?_)
    simp [cpow_neg_one]
  have e : ∀ j, (∫ ω, a ω * T j ω ∂ν) * x j = ∫ ω, a ω * T j ω * x j ∂ν := fun j =>
    (integral_mul_const _ _).symm
  simp only [e]
  rw [← integral_finsetSum _ fun j _ => (hT j).mul_const (x j)]
  have e2 : mixProfile ν a μ 0 ρ = ∫ ω, a ω * (1 / ((ρ : ℂ) ^ 2 + μ ω)) ∂ν := by
    simp only [mixProfile]
    congr 1; funext ω; push_cast; ring_nf
  rw [e2, ← integral_sub h1 (integrable_finsetSum _ fun j _ => (hT j).mul_const (x j))]
  congr 1; funext ω
  rw [mul_sub, Finset.mul_sum]
  simp only [mul_assoc]

/-- **[P4.h11.c3.e1.h21]** IR remainder of the mixture. -/
theorem ir_bound (h : MixedMass ν a μ η) (N : ℕ) :
    (fun ρ => mixProfile ν a μ 0 ρ - powerSum (mixIRTerms ν a μ N) ρ) =O[𝓝[>] 0]
      fun ρ => ρ ^ ((2 * N : ℕ) : ℝ) := by
  have hη := h.eta_pos
  refine IsBigO.of_bound (∫ ω, ‖a ω‖ * ((η ^ N)⁻¹ * η⁻¹) ∂ν) (Eventually.of_forall fun ρ => ?_)
  rw [mixIRTerms, powerSum_range]
  simp only [cpow_natCast]
  rw [h.mixProfile_sub_sum ρ N _ _ fun j => h.integrable_inv_pow j (j + 1), Real.rpow_natCast,
    norm_pow, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.integrable_norm_weight.mul_const _).mul_const _)
    (Eventually.of_forall fun ω => ?_)
  have h0 : μ ω ≠ 0 := norm_pos_iff.mp (hη.trans_le (h.le_norm_mass ω))
  have h1 := h.add_ne_zero (ρ ^ 2) ω
  have h2 := h.le_norm (ρ ^ 2) ω
  rw [ofReal_pow] at h1 h2
  have h3 := h.le_norm_mass ω
  simp only [pow_mul (ρ : ℂ) 2]
  rw [geom_remainder h0 h1]
  calc ‖a ω * ((-1) ^ N * ((ρ : ℂ) ^ 2) ^ N * (μ ω ^ N)⁻¹ / ((ρ : ℂ) ^ 2 + μ ω))‖
      = ‖a ω‖ * ((‖μ ω‖ ^ N)⁻¹ * ‖(ρ : ℂ) ^ 2 + μ ω‖⁻¹) * ‖ρ‖ ^ (2 * N) := by
        simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv,
          norm_real]
        ring
    _ ≤ _ := by gcongr

/-- **[P4.h11.c3.e1.h22]** UV remainder of the mixture. -/
theorem uv_bound (h : MixedMass ν a μ η) (N : ℕ) :
    (fun ρ => mixProfile ν a μ 0 ρ - powerSum (mixUVTerms ν a μ N) ρ) =O[atTop]
      fun ρ => ρ ^ (-((2 * N : ℕ) : ℝ)) := by
  have hη := h.eta_pos
  refine IsBigO.of_bound (∫ ω, ‖a ω‖ * ‖μ ω‖ ^ N * η⁻¹ ∂ν) ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [mixUVTerms, powerSum_range]
  simp only [cpow_neg, cpow_natCast]
  rw [h.mixProfile_sub_sum ρ N _ _ fun j => h.integrable_pow j j, Real.rpow_neg hρ.le,
    Real.rpow_natCast, norm_inv, norm_pow, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((h.moment N).mul_const _).mul_const _)
    (Eventually.of_forall fun ω => ?_)
  have h0 : (ρ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.mpr hρ.ne')
  have h1 := h.add_ne_zero (ρ ^ 2) ω
  have h2 := h.le_norm (ρ ^ 2) ω
  rw [ofReal_pow] at h1 h2
  have e : 1 / ((ρ : ℂ) ^ 2 + μ ω) - ∑ j ∈ Finset.range N,
      (-1) ^ j * μ ω ^ j * ((ρ : ℂ) ^ (2 * (j + 1)))⁻¹ =
      (-1) ^ N * μ ω ^ N * (((ρ : ℂ) ^ 2) ^ N)⁻¹ / (μ ω + (ρ : ℂ) ^ 2) := by
    rw [← geom_remainder h0 (by rwa [add_comm]) N, add_comm (μ ω)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_mul]; ring
  rw [e, add_comm (μ ω)]
  calc ‖a ω * ((-1) ^ N * μ ω ^ N * (((ρ : ℂ) ^ 2) ^ N)⁻¹ / ((ρ : ℂ) ^ 2 + μ ω))‖
      = ‖a ω‖ * ‖μ ω‖ ^ N * ‖(ρ : ℂ) ^ 2 + μ ω‖⁻¹ * (‖ρ‖ ^ (2 * N))⁻¹ := by
        simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv,
          norm_real]
        ring
    _ ≤ _ := by gcongr

/-- **[P4.h11.c3.e1.h23]** Admissibility data at `M = 0`, with poles in `propagatorPoles 0 1`. -/
theorem exists_radialAdmissible_zero (h : MixedMass ν a μ η) :
    ∃ A : RadialAdmissible (mixProfile ν a μ 0), A.poles ⊆ propagatorPoles 0 1 := by
  have hle : ∀ N : ℕ, (N : ℝ) ≤ ((2 * N : ℕ) : ℝ) := fun N => by exact_mod_cast (by omega)
  refine ⟨{ cont := ?_
            ir := fun N => ⟨mixIRTerms ν a μ N, _, h.ir_bound N⟩
            ir_order := hle
            uv := fun N => ⟨mixUVTerms ν a μ N, _, h.uv_bound N⟩
            uv_order := hle }, ?_⟩
  · have e : mixProfile ν a μ 0 = fun ρ => mixPower ν a μ (-1) (0 + ρ ^ 2) :=
      funext (mixProfile_eq_mixPower ν a μ 0)
    rw [e]
    exact ((h.continuous_mixPower (-1)).comp (by fun_prop)).continuousOn
  · rintro s ⟨α, ⟨N, t, ht, rfl⟩, hs⟩
    rw [List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      left
      rw [show (s + 0) / 2 = -(j : ℂ) by
        push_cast at hs; linear_combination hs / 2]
      exact Gamma_neg_nat_eq_zero j
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
      right
      rw [show 1 - (s + 0) / 2 = -(j : ℂ) by
        push_cast at hs; linear_combination -hs / 2]
      exact Gamma_neg_nat_eq_zero j

/-- **[P4.h11.c3.e1] The mixture is radially admissible:** for every real `M` (either sign) the
profile `ρ ↦ ∫ a(ω)/(M + ρ² + μ(ω)) dω` has IR and UV power expansions of every order, and its
candidate poles are those of a single propagator. -/
theorem exists_radialAdmissible (h : MixedMass ν a μ η) (M : ℝ) :
    ∃ A : RadialAdmissible (mixProfile ν a μ M), A.poles ⊆ propagatorPoles 0 1 := by
  rw [mixProfile_eq_shift]
  exact (h.shift M).exists_radialAdmissible_zero

/-! ### Fubini on the domain of convergence -/

/-- **[P4.h11.c3.e2.h1]** `1 + X ≤ L(ω) |X + μ(ω)|` with `L` affine in `|μ|`. -/
theorem one_add_le (h : MixedMass ν a μ η) {X : ℝ} (ω : Ω) :
    1 + X ≤ ((1 + 1 / η) + 1 / η * ‖μ ω‖) * ‖(X : ℂ) + μ ω‖ := by
  have hη := h.eta_pos
  have h1 := h.le_norm X ω
  have h2 : X ≤ ‖(X : ℂ) + μ ω‖ + ‖μ ω‖ := by
    have h3 := norm_sub_le ((X : ℂ) + μ ω) (μ ω)
    rw [add_sub_cancel_right, norm_real] at h3
    exact (Real.le_norm_self X).trans h3
  have h4 : 1 + ‖μ ω‖ ≤ (1 + ‖μ ω‖) / η * ‖(X : ℂ) + μ ω‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    gcongr
  calc 1 + X ≤ ‖(X : ℂ) + μ ω‖ + (1 + ‖μ ω‖) / η * ‖(X : ℂ) + μ ω‖ := by linarith
    _ = _ := by ring

/-- **[P4.h11.c3.e2.h2]** Decay in `X ≥ 0` with a polynomial weight in `|μ|`. -/
theorem norm_cpow_le_decay (h : MixedMass ν a μ η) {c : ℂ} (hc : 0 ≤ c.re) {X : ℝ} (hX : 0 ≤ X)
    (ω : Ω) : ‖((X : ℂ) + μ ω) ^ (-c)‖ ≤ (1 + X) ^ (-c.re) *
      (((1 + 1 / η) + 1 / η * ‖μ ω‖) ^ ⌈c.re⌉₊ * Real.exp (Real.pi * |c.im|)) := by
  have hη := h.eta_pos
  set L := (1 + 1 / η) + 1 / η * ‖μ ω‖ with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ 1 / η + 1 / η * ‖μ ω‖ := by positivity
    linarith
  have hL0 : 0 < L := by linarith
  have h1 : (1 + X) / L ≤ ‖(X : ℂ) + μ ω‖ := by
    rw [div_le_iff₀ hL0, mul_comm]; exact h.one_add_le ω
  have h2 : ‖(X : ℂ) + μ ω‖ ^ (-c.re) ≤ ((1 + X) / L) ^ (-c.re) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  have h3 : ((1 + X) / L) ^ (-c.re) = (1 + X) ^ (-c.re) * L ^ c.re := by
    rw [Real.div_rpow (by positivity) hL0.le, Real.rpow_neg hL0.le, div_inv_eq_mul]
  have h4 : L ^ c.re ≤ L ^ ⌈c.re⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
  calc _ ≤ ‖(X : ℂ) + μ ω‖ ^ (-c.re) * Real.exp (Real.pi * |c.im|) := norm_cpow_neg_le _ _
    _ ≤ ((1 + X) ^ (-c.re) * L ^ ⌈c.re⌉₊) * Real.exp (Real.pi * |c.im|) := by
        gcongr
        exact h2.trans (h3.le.trans (by gcongr))
    _ = _ := by ring

/-- **[P4.h11.c3.e2.h3]** Joint integrability of `k(v) a(ω) (X(v) + μ(ω))^{−c}` from that of
`|k| (1 + X)^{−Re c}`. -/
theorem integrable_prod [SFinite ν] {V : Type*} [MeasurableSpace V] {m : Measure V} [SFinite m]
    (h : MixedMass ν a μ η) {X : V → ℝ} (hX : Measurable X) (hX0 : ∀ v, 0 ≤ X v) {k : V → ℂ}
    (hk : AEStronglyMeasurable k m) {c : ℂ} (hc : 0 ≤ c.re)
    (hint : Integrable (fun v => ‖k v‖ * (1 + X v) ^ (-c.re)) m) :
    Integrable (fun z : V × Ω => k z.1 * (a z.2 * ((X z.1 : ℂ) + μ z.2) ^ (-c))) (m.prod ν) := by
  have hg := (h.moment_affine (1 + 1 / η) (1 / η) ⌈c.re⌉₊).mul_const (Real.exp (Real.pi * |c.im|))
  have hmeas : Measurable fun z : V × Ω => ((X z.1 : ℂ) + μ z.2) ^ (-c) :=
    ((measurable_ofReal.comp (hX.comp measurable_fst)).add
      (h.meas_mass.comp measurable_snd)).pow_const (-c)
  refine (hint.mul_prod hg).mono' (hk.comp_fst.mul
    (h.meas_weight.comp_snd.mul hmeas.aestronglyMeasurable)) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_mul]
  calc _ ≤ ‖k z.1‖ * (‖a z.2‖ * ((1 + X z.1) ^ (-c.re) *
      (((1 + 1 / η) + 1 / η * ‖μ z.2‖) ^ ⌈c.re⌉₊ * Real.exp (Real.pi * |c.im|)))) := by
        gcongr
        exact h.norm_cpow_le_decay hc (hX0 _) _
    _ = _ := by ring

/-- **[P4.h11.c3.e2.h4] Fubini for the mixture** where the outer integral converges absolutely. -/
theorem integral_mixPower [SFinite ν] {V : Type*} [MeasurableSpace V] {m : Measure V} [SFinite m]
    (h : MixedMass ν a μ η) {X : V → ℝ} (hX : Measurable X) (hX0 : ∀ v, 0 ≤ X v) {k : V → ℂ}
    (hk : AEStronglyMeasurable k m) {c : ℂ} (hc : 0 ≤ c.re)
    (hint : Integrable (fun v => ‖k v‖ * (1 + X v) ^ (-c.re)) m) :
    Integrable (fun v => k v * mixPower ν a μ (-c) (X v)) m ∧
      ∫ v, k v * mixPower ν a μ (-c) (X v) ∂m =
        ∫ ω, a ω * ∫ v, k v * ((X v : ℂ) + μ ω) ^ (-c) ∂m ∂ν := by
  have hp := h.integrable_prod hX hX0 hk hc hint
  have e : ∀ v, k v * mixPower ν a μ (-c) (X v) =
      ∫ ω, k v * (a ω * ((X v : ℂ) + μ ω) ^ (-c)) ∂ν := fun v => (integral_const_mul _ _).symm
  simp only [e]
  refine ⟨hp.integral_prod_left, ?_⟩
  rw [integral_integral_swap hp]
  congr 1; funext ω
  rw [← integral_const_mul]
  congr 1; funext v; ring

/-! ### The radial continuation of the mixture -/

/-- **[P4.h11.c3.e2.h5]** On the strip `0 < Re s < 2` the radial integral of the mixture converges
and equals the mixture of the closed forms. -/
theorem radialIntegral_mixProfile [SFinite ν] (h : MixedMass ν a μ η) {s : ℂ} (h₁ : 0 < s.re)
    (h₂ : s.re < 2) :
    IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (s - 1) * mixProfile ν a μ 0 ρ) (Ioi 0) ∧
      radialIntegral s (mixProfile ν a μ 0) =
        Gamma (s / 2) * Gamma (1 - s / 2) / 2 * mixPower ν a μ (s / 2 - 1) 0 := by
  have hint : IntegrableOn (fun ρ : ℝ => ‖(ρ : ℂ) ^ (s - 1)‖ * (1 + ρ ^ 2) ^ (-(1 : ℂ).re))
      (Ioi 0) := by
    refine (integrableOn_radial_majorant h₁ (c := 1) (by linarith)).congr_fun
      (fun ρ (hρ : 0 < ρ) => ?_) measurableSet_Ioi
    simp only [norm_cpow_eq_rpow_re_of_pos hρ, sub_re, one_re, add_comm]
  have hk : AEStronglyMeasurable (fun ρ : ℝ => (ρ : ℂ) ^ (s - 1)) (volume.restrict (Ioi 0)) :=
    (measurable_ofReal.pow_const (s - 1)).aestronglyMeasurable
  obtain ⟨h3, h4⟩ := h.integral_mixPower (m := volume.restrict (Ioi 0)) (X := fun ρ => ρ ^ 2)
    (by fun_prop) (fun ρ => sq_nonneg ρ) hk (c := 1) (by simp) hint
  have e : ∀ ρ : ℝ, mixPower ν a μ (-1) (ρ ^ 2) = mixProfile ν a μ 0 ρ := fun ρ => by
    rw [mixProfile_eq_mixPower, zero_add]
  simp only [e] at h3 h4
  refine ⟨h3, ?_⟩
  rw [radialIntegral, h4, mixPower, ← integral_const_mul]
  congr 1; funext ω
  simp only [ofReal_pow]
  rw [radialIntegralC_eq (h.mem_slitPlane ω) h₁ (by simpa using h₂), propagatorClosedFormC,
    Gamma_one, ofReal_zero, zero_add]
  ring

/-- **[P4.h11.c3.e2] The radial continuation commutes with the mixture:** off the pole set of a
single propagator,
`Ω_s · [radial continuation of ∫ a/(M + ρ² + μ)](s) = π^{s/2} Γ(1 − s/2) ∫ a (M + μ)^{s/2−1}`. -/
theorem sphereArea_mul_radialDRAny_mixProfile [SFinite ν] (h : MixedMass ν a μ η) (M : ℝ) {s : ℂ}
    (hs : s ∉ propagatorPoles 0 1) :
    sphereArea s * radialDRAny (mixProfile ν a μ M) s =
      (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * mixPower ν a μ (s / 2 - 1) M := by
  have eM : mixPower ν a μ (s / 2 - 1) M =
      mixPower ν a (fun ω => (M : ℂ) + μ ω) (s / 2 - 1) 0 := by simp [mixPower]
  rw [mixProfile_eq_shift, eM]
  replace h := h.shift M
  generalize (fun ω => (M : ℂ) + μ ω) = μ' at h ⊢
  obtain ⟨A, hA⟩ := h.exists_radialAdmissible_zero
  obtain ⟨hopen, hconn⟩ := isPreconnected_compl_propagatorPoles 0 1
  rw [radialDRAny_eq A]
  have hL : AnalyticOnNhd ℂ (fun s => sphereArea s * radialDR A 1 s) (propagatorPoles 0 1)ᶜ :=
    fun z hz => (analyticAt_sphereArea z).mul (analyticAt_radialDR A one_pos
      fun h => hz (closure_minimal hA (isClosed_propagatorPoles 0 1) h))
  have hR : AnalyticOnNhd ℂ (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) *
      mixPower ν a μ' (s / 2 - 1) 0) (propagatorPoles 0 1)ᶜ := fun z hz => by
    simp only [propagatorPoles, mem_compl_iff, mem_ofPred_eq, not_or, add_zero] at hz
    have h1 : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) z :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
    have h2 : AnalyticAt ℂ (fun s : ℂ => Gamma (1 - s / 2)) z :=
      analyticAt_Gamma_comp (by fun_prop) hz.2
    exact (h1.mul h2).mul (h.analyticAt_mixPower_comp 0 (by fun_prop))
  have hU : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 2} := by
    rw [show {s : ℂ | 0 < s.re ∧ s.re < 2} = {s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 2} from rfl]
    exact (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)
  have h1U : (1 : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s.re < 2} := by constructor <;> norm_num
  have h1P : (1 : ℂ) ∉ propagatorPoles 0 1 := by
    simp only [propagatorPoles, mem_ofPred_eq, not_or]
    exact ⟨Gamma_ne_zero_of_re_pos (by norm_num), Gamma_ne_zero_of_re_pos (by norm_num)⟩
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR hconn h1P ?_ hs
  filter_upwards [hU.mem_nhds h1U] with s ⟨h₁, h₂⟩
  obtain ⟨hi, hv⟩ := h.radialIntegral_mixProfile h₁ h₂
  have hG : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using h₁)
  rw [radialDR_eq_radialIntegral A one_pos hi, hv, sphereArea]
  field_simp

end MixedMass

end DISFact.DR
