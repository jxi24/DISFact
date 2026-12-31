import DISFact.Assembly.HardKernelVertexEtaPow
import DISFact.Assembly.NonVacuityVertexVirtRes

/-!
# [P5.V.1.X5] The Feynman parameter integral of the exact vertex: `η → 0` and the jet pole

`x₁ = y`, `x₂ = (1 - y) v`, `x₀ = (1 - y)(1 - v)`: the bracket [P5.V.1.X5.d18] is `y (1-y) M(v)` with
`M(v) = v Q² + (1 - v) κ`. For `κ > 0`, `Q² > 0` the `y` integral is a Beta function with the jet pole, and the `v`
integral is entire in `ε`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

/-- **[P5.V.1.X5.d19]** The mass function of the inner Feynman parameter. -/
def virtM (κ Q2 v : ℝ) : ℝ := v * Q2 + (1 - v) * κ

/-- **[P5.V.1.X5.g1]** The Feynman bracket factorizes. -/
theorem virtDelta_eq (κ Q2 y v : ℝ) : virtDelta κ Q2 y ((1 - y) * v) = y * (1 - y) * virtM κ Q2 v := by
  unfold virtDelta virtM; ring

/-- **[P5.V.1.X5.g2]** The mass function lies above `min κ Q²` on `[0, 1]`. -/
theorem virtM_ge (κ Q2 : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : min κ Q2 ≤ virtM κ Q2 v := by
  unfold virtM
  nlinarith [min_le_left κ Q2, min_le_right κ Q2, hv.1, hv.2, mul_le_mul_of_nonneg_left (min_le_right κ Q2) hv.1,
    mul_le_mul_of_nonneg_left (min_le_left κ Q2) (sub_nonneg.2 hv.2)]

/-- **[P5.V.1.X5.g3] Bound of a power at finite `η`,** uniform in `η`: exponent with negative real part. -/
theorem norm_cpow_sub_eta_le {Δ : ℝ} (hΔ : 0 < Δ) (η : ℝ) {s : ℂ} (hs : s.re ≤ 0) :
    ‖((Δ : ℂ) - η * I) ^ s‖ ≤ Real.exp (Real.pi * |s.im|) * Δ ^ s.re := by
  refine (norm_cpow_le_exp _ s).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine Real.rpow_le_rpow_of_nonpos hΔ ?_ hs
  have h := Complex.abs_re_le_norm ((Δ : ℂ) - η * I)
  simpa [abs_of_pos hΔ] using h

/-- **[P5.V.1.X5.g4] Factorization of the parameter integral at `η = 0`:** for the numerator monomial `y^a (1-y)^b g(v)`
(Jacobian `1 - y` included) the integral over `y` is `B(a + 1 + s, b + 1 + s)`. With `s = -1 - ε` and `a = 0` this is the jet
pole `Γ(-ε)`. -/
theorem param_factor {κ Q2 : ℝ} (hκ : 0 < κ) (hQ : 0 < Q2) (s : ℂ) (a b : ℕ) (g : ℝ → ℂ) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1, (y : ℂ) ^ a * (1 - y : ℂ) ^ b * g v *
        ((virtDelta κ Q2 y ((1 - y) * v) : ℝ) : ℂ) ^ s =
      betaIntegral (a + 1 + s) (b + 1 + s) * ∫ v in Ioo (0 : ℝ) 1, g v * ((virtM κ Q2 v : ℝ) : ℂ) ^ s := by
  have h1 : ∀ y ∈ Ioo (0 : ℝ) 1, ∫ v in Ioo (0 : ℝ) 1, (y : ℂ) ^ a * (1 - y : ℂ) ^ b * g v *
        ((virtDelta κ Q2 y ((1 - y) * v) : ℝ) : ℂ) ^ s =
      ((y : ℂ) ^ ((a + 1 + s : ℂ) - 1) * (1 - y : ℂ) ^ ((b + 1 + s : ℂ) - 1)) *
        ∫ v in Ioo (0 : ℝ) 1, g v * ((virtM κ Q2 v : ℝ) : ℂ) ^ s := by
    intro y hy
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hy1 : 0 < 1 - y := sub_pos.2 hy.2
    have hM : 0 < virtM κ Q2 v := (lt_min hκ hQ).trans_le (virtM_ge κ Q2 ⟨hv.1.le, hv.2.le⟩)
    have e1 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
    have e2 : (1 - y : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
    rw [virtDelta_eq, ofReal_mul, mul_cpow_ofReal_nonneg (mul_pos hy.1 hy1).le hM.le, ofReal_mul,
      mul_cpow_ofReal_nonneg hy.1.le hy1.le, show (a + 1 + s : ℂ) - 1 = s + a by ring,
      show (b + 1 + s : ℂ) - 1 = s + b by ring, cpow_add _ _ e1, cpow_add _ _ e2, cpow_natCast, cpow_natCast]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h1, integral_mul_const, betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- **[P5.V.1.X5.g5] The `v` integral is entire in the exponent.** -/
theorem analyticAt_paramInner {κ Q2 : ℝ} (hκ : 0 < κ) (hQ : 0 < Q2) {g : ℝ → ℂ} (hg : Continuous g) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => ∫ v in Ioo (0 : ℝ) 1, g v * ((virtM κ Q2 v : ℝ) : ℂ) ^ s) s₀ := by
  have hm : 0 < min κ Q2 := lt_min hκ hQ
  have hMc : Continuous (virtM κ Q2) := by unfold virtM; fun_prop
  have hD : Differentiable ℂ (fun s : ℂ => ∫ v in Ioo (0 : ℝ) 1, g v * ((virtM κ Q2 v : ℝ) : ℂ) ^ s) := by
    intro z₀
    have hcont : ContinuousOn (fun p : ℂ × ℝ => ‖g p.2 * ((virtM κ Q2 p.2 : ℝ) : ℂ) ^ p.1‖)
        (Metric.closedBall z₀ 1 ×ˢ Icc (0 : ℝ) 1) := by
      refine ContinuousOn.norm ((hg.comp continuous_snd).continuousOn.mul (ContinuousOn.cpow
        (continuous_ofReal.comp (hMc.comp continuous_snd)).continuousOn continuous_fst.continuousOn fun p hp => ?_))
      exact ofReal_mem_slitPlane.2 (hm.trans_le (virtM_ge κ Q2 hp.2))
    obtain ⟨B, hB⟩ := (((isCompact_closedBall z₀ 1).prod isCompact_Icc).image_of_continuousOn hcont).bddAbove
    refine DR.differentiableAt_setIntegral_of_holo measurableSet_Ioo (R := 1) (bound := fun _ => B) one_pos
      (integrableOn_const (by simp) (by simp)) ?_ ?_ ?_
    · intro z _
      refine (ContinuousOn.aestronglyMeasurable (fun v hv => ?_) measurableSet_Ioo)
      exact (hg.continuousAt.mul ((continuous_ofReal.comp hMc).continuousAt.cpow continuousAt_const
        (ofReal_mem_slitPlane.2 (hm.trans_le (virtM_ge κ Q2 ⟨hv.1.le, hv.2.le⟩))))).continuousWithinAt
    · intro v hv z _
      have hM : ((virtM κ Q2 v : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hm.trans_le (virtM_ge κ Q2 ⟨hv.1.le, hv.2.le⟩)).ne'
      exact ((differentiableAt_id.const_cpow (.inl hM)).const_mul _).differentiableWithinAt
    · intro v hv z hz
      exact hB ⟨(z, v), ⟨Metric.ball_subset_closedBall hz, hv.1.le, hv.2.le⟩, rfl⟩
  exact hD.analyticAt s₀

/-- **[P5.V.1.X5.g6] Bound of the `v` integral** for the integral over the target leg: with `|g| ≤ G` and `Re s ≤ 0` it is at
most `G (min κ Q²)^{Re s}`. -/
theorem norm_paramInner_le {κ Q2 : ℝ} (hκ : 0 < κ) (hQ : 0 < Q2) {g : ℝ → ℂ} {G : ℝ} (hg : ∀ v ∈ Ioo (0 : ℝ) 1, ‖g v‖ ≤ G)
    {s : ℂ} (hs : s.re ≤ 0) :
    ‖∫ v in Ioo (0 : ℝ) 1, g v * ((virtM κ Q2 v : ℝ) : ℂ) ^ s‖ ≤ G * (min κ Q2) ^ s.re := by
  have hm : 0 < min κ Q2 := lt_min hκ hQ
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1)
    (f := fun v => g v * ((virtM κ Q2 v : ℝ) : ℂ) ^ s) (C := G * (min κ Q2) ^ s.re) (by simp) fun v hv => by
      have hM := virtM_ge κ Q2 ⟨hv.1.le, hv.2.le⟩
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hm.trans_le hM)]
      exact mul_le_mul (hg v hv) (Real.rpow_le_rpow_of_nonpos hm hM hs) (Real.rpow_nonneg (hm.trans_le hM).le _)
        ((norm_nonneg _).trans (hg v hv))
  simpa using h

/-- **[P5.V.1.X5.g7] The limit `η → 0`** of the parameter integral at `-1 < Re s < 0`, with a dominated bound that does not
depend on `η`. For `s = -1 - ε` this is `-1 < Re ε < 0`. -/
theorem tendsto_param_eta {κ Q2 : ℝ} (hκ : 0 < κ) (hQ : 0 < Q2) {s : ℂ} (h0 : s.re ≤ 0) (h1 : -1 < s.re)
    {G : ℝ × ℝ → ℂ} (hG : Continuous G) :
    Tendsto (fun η : ℝ => ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G p *
        (((virtDelta κ Q2 p.1 ((1 - p.1) * p.2) : ℝ) : ℂ) - η * I) ^ s) (𝓝[>] 0)
      (𝓝 (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, G p *
        ((virtDelta κ Q2 p.1 ((1 - p.1) * p.2) : ℝ) : ℂ) ^ s)) := by
  have hm : 0 < min κ Q2 := lt_min hκ hQ
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).bddAbove_image
    hG.norm.continuousOn
  have hpos : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 0 < virtDelta κ Q2 p.1 ((1 - p.1) * p.2) := fun p hp => by
    rw [virtDelta_eq]
    exact mul_pos (mul_pos hp.1.1 (sub_pos.2 hp.1.2)) (hm.trans_le (virtM_ge κ Q2 ⟨hp.2.1.le, hp.2.2.le⟩))
  have hint : IntegrableOn (fun y : ℝ => (y * (1 - y) * 1) ^ ((s.re + 1) - 1)) (Ioo 0 1) :=
    integrableOn_rpow_endpoint (by linarith) one_pos
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ => B * (Real.exp (Real.pi * |s.im|) * ((min κ Q2) ^ s.re * ((p.1 * (1 - p.1) * 1) ^ ((s.re + 1) - 1) * 1))))
    (Eventually.of_forall fun η => ?_) (Eventually.of_forall fun η => ?_) ?_ ?_
  · refine Measurable.aestronglyMeasurable (hG.measurable.mul ?_)
    unfold virtDelta
    fun_prop
  · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun p hp => ?_)
    have hd := hpos p hp
    have hyy : 0 < p.1 * (1 - p.1) := mul_pos hp.1.1 (sub_pos.2 hp.1.2)
    have hM := virtM_ge κ Q2 ⟨hp.2.1.le, hp.2.2.le⟩
    have hGp : ‖G p‖ ≤ B := hB ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩, rfl⟩
    rw [norm_mul]
    refine mul_le_mul hGp ((norm_cpow_sub_eta_le hd η h0).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
      (norm_nonneg _) ((norm_nonneg _).trans hGp)
    rw [virtDelta_eq, Real.mul_rpow hyy.le (hm.trans_le hM).le, mul_one, mul_one, add_sub_cancel_right, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm hM h0) (Real.rpow_nonneg hyy.le _)
  · have hp : Integrable (fun p : ℝ × ℝ => (p.1 * (1 - p.1) * 1) ^ ((s.re + 1) - 1) * (1 : ℝ))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      Integrable.mul_prod hint (integrable_const 1)
    rw [Measure.prod_restrict] at hp
    exact ((hp.const_mul _).const_mul _).const_mul _
  · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun p hp => ?_)
    refine tendsto_const_nhds.mul ?_
    have hc : ContinuousAt (fun η : ℝ => (((virtDelta κ Q2 p.1 ((1 - p.1) * p.2) : ℝ) : ℂ) - η * I) ^ s) 0 := by
      refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
      simpa using ofReal_mem_slitPlane.2 (hpos p hp)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this

end DISFact.NonVac
