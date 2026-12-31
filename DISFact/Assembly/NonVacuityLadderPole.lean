import DISFact.Assembly.NonVacuityLadderRegion

/-!
# [P5.V.1.L4] The poles of the two region terms of the ladder cancel

`T_{T}` has the collinear pole `-1/ε` and `T_{T,x,y}` the UV pole `1/ε`, with the same integral over the target leg. The sum has a
limit at `ε = 0`, for every `Q > 0`, with an explicit logarithm `ln (ŝ/M)`, `M = z (1-z) |k²|`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.OrderTwo NonVacuityPdf

/-- **[P5.V.1.L4.h1] The derivative at `0` of a dominated holomorphic integral** is the integral of the derivatives. -/
theorem hasDerivAt_integral_of_dominatedHolo {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : ℂ → X → ℂ} {B : X → ℝ}
    {r : ℝ} (h : DR.DominatedHolo μ F B r) {F' : X → ℂ} (hm : AEStronglyMeasurable F' μ)
    (hd : ∀ᵐ y ∂μ, HasDerivAt (fun ε => F ε y) (F' y) 0) :
    Integrable F' μ ∧ HasDerivAt (fun ε => ∫ y, F ε y ∂μ) (∫ y, F' y ∂μ) 0 := by
  have hr := h.pos
  have hr2 : 0 < r / 2 := by linarith
  have hsub : ∀ z ∈ Metric.ball (0 : ℂ) (r / 2), Metric.closedBall z (r / 2) ⊆ Metric.ball 0 r := fun z hz w hw => by
    rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hw
    linarith [dist_triangle w z 0]
  have hae : F' =ᵐ[μ] fun y => deriv (fun ε => F ε y) 0 := hd.mono fun y hy => hy.deriv.symm
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (x₀ := (0 : ℂ))
    (F' := fun ε y => deriv (fun ε => F ε y) ε) (bound := fun y => B y / (r / 2)) (Metric.ball_mem_nhds 0 hr2)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) h.meas) (h.integrable (Metric.mem_ball_self hr)) (hm.congr hae)
    (h.bound.mp (h.holo.mono fun y h1 h2 z hz => by
      refine norm_deriv_le_of_forall_mem_sphere_norm_le hr2 ?_ fun w hw => h2 w (hsub z hz (Metric.sphere_subset_closedBall hw))
      exact h1.diffContOnCl_ball (hsub z hz)))
    (h.bound_integrable.div_const _)
    (h.holo.mono fun y h1 z hz => ((h1 z (Metric.ball_subset_ball (by linarith) hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz))).hasDerivAt)
  refine ⟨key.1.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  exact key.2

/-- **[P5.V.1.L4.d1]** The derivative at `ε = 0` of the integrand [P5.V.1.P3.d4] of the PDF ladder. -/
noncomputable def ladF' (x : ℝ) (y : ℝ × LF.Momentum) : ℂ :=
  (Ioo x 1).indicator (fun p => (((1 - p) ^ 2 / p * (wG y.2 * ((x / p) ^ 2 * ‖y.2.2‖ ^ 2 / wV x (x / p) y.2) -
    (1 - x / p) * (wG y.2 * (1 + Real.log (1 - x / p) + Real.log (wV x (x / p) y.2)))) : ℝ) : ℂ)) y.1

/-- **[P5.V.1.L4.d2]** The derivative of the integrand of [P5.V.1.L3.d1], with the sign changed. -/
noncomputable def ladS' (x Q p : ℝ) : ℂ :=
  (((1 - p) ^ 2 / p * (1 - x / p) * Real.log (Q ^ 2 * (p - x) / x) : ℝ) : ℂ)

/-- **[P5.V.1.L4.d3]** The integrand of the finite part of the two region terms. -/
noncomputable def ladL (x Q : ℝ) (y : ℝ × LF.Momentum) : ℂ :=
  ladF' x y + (Ioo x 1).indicator (ladS' x Q) y.1 * (wG y.2 : ℂ)

/-- **[P5.V.1.L4.h2a]** Derivative of a power with real base. -/
theorem hasDerivAt_cpow_neg {t : ℝ} (ht : 0 < t) (c : ℂ) :
    HasDerivAt (fun ε : ℂ => ((t : ℝ) : ℂ) ^ (c - ε)) (-(((t : ℝ) : ℂ) ^ c * (Real.log t : ℂ))) 0 := by
  have h := (((hasDerivAt_id (0 : ℂ)).const_sub c).const_cpow (c := (t : ℂ)) (.inl (by exact_mod_cast ht.ne')))
  refine h.congr_deriv ?_
  simp only [id, sub_zero, ofReal_log ht.le]
  ring

/-- **[P5.V.1.L4.h2]** The derivative of the ladder integrand. -/
theorem hasDerivAt_ladF {x : ℝ} (hx : 0 < x) (y : ℝ × LF.Momentum) :
    HasDerivAt (fun ε => ladF x ε y) (ladF' x y) 0 := by
  unfold ladF ladF'
  by_cases hp : y.1 ∈ Ioo x 1
  swap
  · simp only [indicator_of_notMem hp]; exact hasDerivAt_const _ _
  simp only [indicator_of_mem hp]
  by_cases hG : wG y.2 = 0
  · simp only [wP, wQ, hG, ofReal_zero, zero_mul, mul_zero, add_zero, sub_zero]
    exact hasDerivAt_const _ _
  have hp0 := hx.trans hp.1
  have hz : 0 < x / y.1 := div_pos hx hp0
  have hz1 : 0 < 1 - x / y.1 := sub_pos.2 ((div_lt_one hp0).2 hp.1)
  have hk := wG_neg hG
  have hV : 0 < wV x (x / y.1) y.2 := by
    unfold wV
    have h1 : 0 ≤ x / y.1 * ‖y.2.2‖ ^ 2 := by positivity
    nlinarith [mul_pos hx (neg_pos.2 hk)]
  have hVC : ((wV x (x / y.1) y.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  have e1 := hasDerivAt_cpow_neg hz1 0
  have e2 := hasDerivAt_cpow_neg hV 0
  have e3 := hasDerivAt_cpow_neg hV (-1)
  have hid := hasDerivAt_id (0 : ℂ)
  have hP := e2.const_mul (wG y.2 : ℂ)
  have hQ := (e3.const_mul (((x / y.1) ^ 2 * ‖y.2.2‖ ^ 2 : ℝ) : ℂ)).const_mul (wG y.2 : ℂ)
  have h := e1.mul (((hid.mul hQ).add (((hid.const_sub 1).mul_const ((1 - x / y.1 : ℝ) : ℂ)).mul hP)).const_mul
    (((1 - y.1) ^ 2 / y.1 : ℝ) : ℂ))
  have h' := h.congr_deriv (g' := (((1 - y.1) ^ 2 / y.1 * (wG y.2 * ((x / y.1) ^ 2 * ‖y.2.2‖ ^ 2 / wV x (x / y.1) y.2) -
      (1 - x / y.1) * (wG y.2 * (1 + Real.log (1 - x / y.1) + Real.log (wV x (x / y.1) y.2)))) : ℝ) : ℂ)) (by
    simp only [Pi.add_apply, Pi.mul_apply, id, sub_zero, cpow_zero, zero_mul, zero_add, cpow_neg_one]
    generalize wV x (x / y.1) y.2 = V at *
    generalize Real.log (1 - x / y.1) = l1
    generalize Real.log V = l2
    generalize x / y.1 = z
    push_cast
    simp only [div_eq_mul_inv]
    ring)
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
  simp only [wP, wQ, id, zero_sub, Pi.mul_apply, Pi.add_apply]

/-- **[P5.V.1.L4.h3]** The PDF ladder integral has the derivative `∫ ladF'`. -/
theorem hasDerivAt_ladL {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Integrable (ladF' x) ∧ HasDerivAt (fun ε => ∫ y, ladF x ε y) (∫ y, ladF' x y) 0 := by
  refine hasDerivAt_integral_of_dominatedHolo (dominated_ladF hx hx1) ?_ (.of_forall fun y => hasDerivAt_ladF hx y)
  have hc : Continuous wG := by
    have : Continuous spacelikeCutoff := by unfold spacelikeCutoff; fun_prop
    unfold wG; fun_prop
  have hV : Measurable fun y : ℝ × LF.Momentum => wV x (x / y.1) y.2 := by unfold wV; fun_prop
  have hG : Measurable fun y : ℝ × LF.Momentum => wG y.2 := hc.measurable.comp measurable_snd
  have h : Measurable fun y : ℝ × LF.Momentum => (((1 - y.1) ^ 2 / y.1 * (wG y.2 * ((x / y.1) ^ 2 * ‖y.2.2‖ ^ 2 /
      wV x (x / y.1) y.2) - (1 - x / y.1) * (wG y.2 * (1 + Real.log (1 - x / y.1) + Real.log (wV x (x / y.1) y.2)))) : ℝ) : ℂ) :=
    measurable_ofReal.comp (by fun_prop)
  exact (h.indicator (measurableSet_Ioo.preimage measurable_fst)).aestronglyMeasurable

/-- **[P5.V.1.L4.h4]** The collinear integral has the derivative `-∫ ladS'`. -/
theorem hasDerivAt_ladA {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    IntegrableOn (ladS' x Q) (Ioo x 1) ∧ HasDerivAt (ladA x Q) (-∫ p in Ioo x 1, ladS' x Q p) 0 := by
  obtain ⟨B, hB⟩ := analyticAt_ladInt hx hx1 hQ (w := fun p => (1 - p) ^ 2 / p * (1 - x / p)) (by fun_prop)
    fun p hp => (abs_ladWeight_le hx hp).1
  have h := hasDerivAt_integral_of_dominatedHolo hB (F' := fun p => -ladS' x Q p) (by
      have : Measurable (ladS' x Q) := by unfold ladS'; exact measurable_ofReal.comp (by fun_prop)
      exact this.neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun p hp => by
      have hs : 0 < Q ^ 2 * (p - x) / x := div_pos (mul_pos (by positivity) (sub_pos.2 hp.1)) hx
      have e := (hasDerivAt_cpow_neg hs 0).const_mul (((1 - p) ^ 2 / p * (1 - x / p) : ℝ) : ℂ)
      simp only [zero_sub] at e
      refine e.congr_deriv ?_
      rw [cpow_zero, ladS']
      push_cast
      ring))
  rw [integral_neg] at h
  refine ⟨?_, h.2⟩
  have h3 := h.1.neg
  simp only [Pi.neg_def, neg_neg] at h3
  exact h3

/-- **[P5.V.1.L4.h5]** At `ε = 0` the two integrals agree, up to the constant of the density. -/
theorem ladF_zero_eq (x Q : ℝ) : ∫ y, ladF x 0 y = wF * ladA x Q 0 := by
  have h1 : ∀ y, ladF x 0 y = (Ioo x 1).indicator (fun p => (((1 - p) ^ 2 / p * (1 - x / p) : ℝ) : ℂ)) y.1 * (wG y.2 : ℂ) := by
    intro y
    unfold ladF
    by_cases hp : y.1 ∈ Ioo x 1
    · simp only [indicator_of_mem hp, wP, neg_zero, cpow_zero, zero_mul, zero_add, sub_zero]; push_cast; ring
    · simp only [indicator_of_notMem hp, zero_mul]
  simp only [h1]
  refine (integral_pm ((Ioo x 1).indicator fun p => (((1 - p) ^ 2 / p * (1 - x / p) : ℝ) : ℂ)) fun k => (wG k : ℂ)).trans ?_
  rw [integral_indicator measurableSet_Ioo, mul_comm, wF, ladA]
  simp only [neg_zero, cpow_zero, mul_one]

/-- **[P5.V.1.L4.a] The poles of the two region terms cancel.** For every `Q > 0` the sum of `T_{T}` and `T_{T,x,y}`, without
the coupling factor, has the limit `N (c ∫ ladL + c' wF ladB)` at `ε = 0`. -/
theorem ladder_region_limit (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    Integrable (ladL x Q) ∧ Tendsto (fun ε => ladT e i x Q ε + ladU e i x ε) (𝓝[≠] 0)
      (𝓝 (ladN e 0 * (regCoef i x * (∫ y, ladL x Q y) + regCoefB i x 0 * (wF * ladB x Q 0)))) := by
  obtain ⟨i1, d1⟩ := hasDerivAt_ladL hx hx1
  obtain ⟨i2, d2⟩ := hasDerivAt_ladA hx hx1 hQ
  have hwG : Integrable fun k : LF.Momentum => (wG k : ℂ) := by
    have := (dominated_wP_one one_pos le_rfl).integrable (Metric.mem_ball_self one_pos)
    exact this.congr (.of_forall fun k => wP_zero 1 1 k)
  have i3 := integrable_pm ((integrable_indicator_iff measurableSet_Ioo).2 i2) hwG
  have hL : ∫ y, ladL x Q y = (∫ y, ladF' x y) + wF * ∫ p in Ioo x 1, ladS' x Q p := by
    unfold ladL
    have h1 := integral_pm ((Ioo x 1).indicator (ladS' x Q)) fun k => (wG k : ℂ)
    rw [integral_indicator measurableSet_Ioo] at h1
    rw [integral_add i1 i3, wF]
    refine congrArg₂ (· + ·) rfl (h1.trans (mul_comm _ _))
  refine ⟨i1.add i3, ?_⟩
  obtain ⟨-, -, g2, g3, g4⟩ := gamma_mero
  obtain ⟨-, aB⟩ := analyticAt_ladAB hx hx1 hQ
  -- the derivatives of the Gamma factors
  obtain ⟨γ, hγ⟩ : ∃ γ, HasDerivAt Gamma γ 1 := ⟨_, (differentiableAt_Gamma 1 fun m h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).hasDerivAt⟩
  have hid := hasDerivAt_id (0 : ℂ)
  have k1 : HasDerivAt (fun ε : ℂ => Gamma (1 + ε)) γ 0 := by
    have := HasDerivAt.comp (0 : ℂ) (h₂ := Gamma) (h := fun ε : ℂ => 1 + ε) (h₂' := γ) (by simpa using hγ) (hid.const_add 1)
    exact this.congr_deriv (by ring)
  have k2 : HasDerivAt (fun ε : ℂ => Gamma (1 - ε)) (-γ) 0 := by
    have := HasDerivAt.comp (0 : ℂ) (h₂ := Gamma) (h := fun ε : ℂ => 1 - ε) (h₂' := γ) (by simpa using hγ) (hid.const_sub 1)
    exact this.congr_deriv (by ring)
  have k3 : HasDerivAt (fun ε : ℂ => Gamma (1 - 2 * ε)) (-(2 * γ)) 0 := by
    have := HasDerivAt.comp (0 : ℂ) (h₂ := Gamma) (h := fun ε : ℂ => 1 - 2 * ε) (h₂' := γ) (by simpa using hγ)
      ((hid.const_mul 2).const_sub 1)
    refine (this.congr_deriv ?_)
    ring
  have k4 := k2.div k3 (by simp)
  have hΦ := (k1.mul d1).sub ((k4.mul d2).const_mul wF)
  set Φ : ℂ → ℂ := fun ε => Gamma (1 + ε) * (∫ y, ladF x ε y) - wF * (Gamma (1 - ε) / Gamma (1 - 2 * ε) * ladA x Q ε) with hΦd
  have hz := ladF_zero_eq x Q
  have hΦ' : HasDerivAt Φ (∫ y, ladL x Q y) 0 := by
    refine hΦ.congr_deriv ?_
    rw [hL, hz]
    simp only [add_zero, sub_zero, mul_zero, Gamma_one, Pi.div_apply]
    ring
  have hΦ0 : Φ 0 = 0 := by simp [hΦd, hz]
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hΦ'
  simp only [zero_add, hΦ0, sub_zero, smul_eq_mul] at hs
  have hN : AnalyticAt ℂ (ladN e) 0 := analyticAt_const.mul analyticAt_wN
  have hB : ContinuousAt (regCoefB i x) 0 := by
    cases i
    · exact continuousAt_const
    · unfold regCoefB; fun_prop
  have c1 := hN.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have c2 : Tendsto (fun ε : ℂ => 1 - ε) (𝓝[≠] 0) (𝓝 (1 - 0)) :=
    (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  have c3 := (hB.mul ((g4.mul g3).mul aB).continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h := c1.mul (((c2.mul hs).const_mul (regCoef i x)).add (c3.const_mul wF))
  refine (h.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : ε ≠ 0 := hε
    have g5 : Gamma (1 + ε) = ε * Gamma ε := by rw [add_comm]; exact Gamma_add_one _ hε0
    have g6 : Gamma (1 - ε) = -ε * Gamma (-ε) := by
      rw [show (1 - ε : ℂ) = -ε + 1 by ring]; exact Gamma_add_one _ (neg_ne_zero.2 hε0)
    have g7 : ε⁻¹ * Φ ε = Gamma ε * (∫ y, ladF x ε y) + wF * (Gamma (-ε) / Gamma (1 - 2 * ε) * ladA x Q ε) := by
      rw [hΦd]
      simp only
      rw [g5, g6]
      field_simp
      ring
    simp only [Pi.mul_apply, ladT, ladU, g7, div_eq_mul_inv]
    ring
  · simp only [Pi.mul_apply, sub_zero, mul_zero, Gamma_one, one_mul]
    have : Gamma (2 : ℂ) = 1 := by rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
    rw [this]
    ring

end DISFact.NonVac
