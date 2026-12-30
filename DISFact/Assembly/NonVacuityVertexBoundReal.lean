import DISFact.Assembly.NonVacuityVertexBoundMet
import DISFact.Assembly.NonVacuityVertexBoundRed

/-!
# [P5.V.1.X9] The exact real vertex cut at `Re ε < 0`: one integral, and one angle for the metric mode
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L x qm : ℝ} {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X9.28]** At `Re ε < 0` the pole and the rest of the real cut are one integral without subtraction. -/
theorem real_unsub (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (hn : Continuous n) {ε : ℂ} (hε : ε.re < 0)
    (hε' : |ε.re| < 1 / 8) : Integrable (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2) polMu ∧
      ∫ v, polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 ∂polMu =
        -((qm : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G n x qm ε + realRest G n x qm ε := by
  obtain ⟨C, hC, hb⟩ := polA_bound (x := x) (qm := qm) hG hL hx hq hn
  obtain ⟨-, m2, m3⟩ := measurable_polA (x := x) (qm := qm) hG hn
  obtain ⟨w1, w2, w3⟩ := measurable_polW (x := x) (qm := qm) ε
  let B : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℝ := fun v => C * (outDom x qm (9 / 8) v.1 * (ladBy v.2.1 *
    ((Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 * ladBy (v.2.2.2 / Real.pi))))
  have hB : Integrable B polMu := integrable_polB hq C (integrable_sigma hq 1 (by linarith))
  have hW : ∀ v : LF.Momentum × (ℝ × (ℝ × ℝ)), v.2.1 ∈ Ioo (0 : ℝ) 1 → 0 < v.2.2.1 → v.2.2.2 ∈ Ioo (0 : ℝ) Real.pi → ∀ z : ℂ,
      (0 < v.1.1 - x → ‖z‖ ≤ C) → (0 < v.1.1 - x → ¬ (v.1.1 < 1 ∧ polU x qm v.1 0 < 0) → z = 0) → ‖polW x qm ε v * z‖ ≤ B v := by
    intro v hy hσ hθ z hz hz0
    have hθ' : v.2.2.2 / Real.pi ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
    have c4 : ‖polS qm ε v.2.2.1‖ = (Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 := by
      unfold polS
      by_cases h : v.2.2.1 ∈ Ioo (0 : ℝ) qm
      · rw [indicator_of_mem h, indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos h.1, one_mul]; simp
      · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
    have b1 := ladBy_nonneg hy
    have b2 := ladBy_nonneg hθ'
    have b3 := outDom_nonneg (x := x) (qm := qm) (9 / 8) v.1
    have b0 : 0 ≤ (Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 := c4 ▸ norm_nonneg _
    have h0 : 0 ≤ B v := by simp only [B]; positivity
    by_cases hX : 0 < v.1.1 - x
    swap
    · unfold polW polX; rw [ite_eq_right hX, zero_mul, zero_mul, norm_zero]; exact h0
    by_cases h : v.1.1 < 1 ∧ polU x qm v.1 0 < 0
    swap
    · rw [hz0 hX h, mul_zero, norm_zero]; exact h0
    unfold polW
    rw [norm_mul, norm_mul, norm_mul, norm_mul, c4, mul_comm]
    exact mul_le_mul (hz hX) (mul_le_mul (polX_bound hε'.le hX h.1 hx h.2) (mul_le_mul (norm_ypow_le (hε'.le.trans (by norm_num)) hy)
      (mul_le_mul_of_nonneg_left (sin_pow_bound.2 ε hε'.le _ hθ) b0) (by positivity) b1) (by positivity) b3) (by positivity) hC
  have hA0 : ∀ v : LF.Momentum × (ℝ × (ℝ × ℝ)), v.2.1 ∈ Ioo (0 : ℝ) 1 → 0 < v.2.2.1 → 0 < v.1.1 - x → ∀ σ θ, 0 ≤ σ →
      ‖polA G n x qm v.1 v.2.1 σ θ‖ ≤ C := fun v hy _ hX σ θ hσ => by
    have := hb v.1 v.2.1 σ θ 0 hX hy hσ
    rwa [ofReal_zero, zero_mul, add_zero] at this
  have i1 : Integrable (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2) polMu := by
    refine hB.mono' (w3.mul m3).aestronglyMeasurable ?_
    filter_upwards [polMu_ae] with v hv
    exact hW v hv.1 hv.2.1 hv.2.2 _ (fun hX => hA0 v hv.1 hv.2.1 hX _ _ hv.2.1.le) (fun hX h => polA_zero hG hX h hv.2.1.le _ _)
  have i2 : Integrable (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 0 0) polMu := by
    refine hB.mono' (w3.mul (m3.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (v.1, (v.2.1, ((0 : ℝ), (0 : ℝ)))))
      (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards [polMu_ae] with v hv
    exact hW v hv.1 hv.2.1 hv.2.2 _ (fun hX => hA0 v hv.1 hv.2.1 hX _ _ le_rfl) (fun hX h => polA_zero hG hX h le_rfl _ _)
  refine ⟨i1, ?_⟩
  · rw [← integral_pole hq hε, realRest, ← integral_add i2]
    · exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    · exact (i1.sub i2).congr (Eventually.of_forall fun v => by simp only [Pi.sub_apply]; ring)

/-- **[P5.V.1.X9.h15]** Order of integration `σ`, `y`, `θ`. -/
theorem integral_swap3 {μ ν ρ : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite ρ] {H : ℝ × (ℝ × ℝ) → ℂ} (hH : Integrable H (μ.prod (ν.prod ρ))) :
    ∫ z, H z ∂(μ.prod (ν.prod ρ)) = ∫ σ, ∫ y, ∫ θ, H (y, (σ, θ)) ∂ρ ∂μ ∂ν := by
  have hm := measurePreserving_prodAssoc μ ν ρ
  have h1 : Integrable (fun z : (ℝ × ℝ) × ℝ => H (MeasurableEquiv.prodAssoc z)) ((μ.prod ν).prod ρ) :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 hH
  rw [← hm.integral_comp' H, integral_prod _ h1, integral_prod_symm _ h1.integral_prod_left]
  rfl

/-- **[P5.V.1.X9.h17]** The integral over `(y, θ)` of the metric mode at fixed `(k, σ)`. -/
theorem real_metric_pt (hG : StruckDens G M L) (hx : 0 < x) (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 0) (p : LF.Momentum) {σ : ℝ}
    (hσ0 : 0 < σ) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x qm ε (p, (y, (σ, θ))) * polA G (realNum Pp Pm x qm A 0 ε) x qm p y σ θ =
      (4 : ℂ) ^ ε * sinInt ε * (polX x ε p * polS qm ε σ * G p.1 (polU x qm p σ) p.2 *
        ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
          metG x qm A ε (p.1 - x) (polU x qm p σ + qm) (2 * (p.1 - x) * σ) (1 - 2 * y)) := by
  by_cases hX : 0 < p.1 - x
  swap
  · have h0 : polX x ε p = 0 := by unfold polX; rw [ite_eq_right hX]
    simp only [polW, h0, zero_mul, mul_zero, integral_zero]
  by_cases hu : polU x qm p σ < 0
  swap
  · have h0 : G p.1 (polU x qm p σ) p.2 = 0 := hG.minus _ _ _ (not_lt.1 hu)
    simp only [polA, h0, zero_mul, mul_zero, integral_zero]
  have h4 : ∀ y ∈ Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) = (4 : ℂ) ^ ε * ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) := fun y hy => by
    have h5 : (4 : ℂ) ≠ 0 := by norm_num
    have hc : (4 : ℂ) ^ ε * (4 : ℂ) ^ (-ε) = 1 := by rw [← cpow_add _ _ h5, add_neg_cancel, cpow_zero]
    rw [ofReal_mul 4, mul_cpow_ofReal_nonneg (by norm_num) (mul_pos hy.1 (sub_pos.2 hy.2)).le, ← mul_assoc,
      show ((4 : ℝ) : ℂ) = 4 by norm_num, hc, one_mul]
  have hm := vmet_angle (q := qm) Pp Pm A (ε := ε) (by linarith) hx hX hσ0 hu
  have e2 : ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x qm ε (p, (y, (σ, θ))) *
      polA G (realNum Pp Pm x qm A 0 ε) x qm p y σ θ = polX x ε p * polS qm ε σ * G p.1 (polU x qm p σ) p.2 * (4 : ℂ) ^ ε *
        ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) *
          ((realS x qm (polPt x p y σ θ) : ℂ)⁻¹ * realNum Pp Pm x qm A 0 ε (polPt x p y σ θ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    beta_reduce
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [polW, polA]
    rw [h4 y hy]
    ring
  refine e2.trans ?_
  rw [hm]
  ring

/-- **[P5.V.1.X9.29] The metric mode of the real cut at `Re ε < 0` with one angle:** integrals over `k`, `σ = K²/(2K⁺)` and `y`, with the
integrand [P5.V.1.X9.d19]. -/
theorem real_metric (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 0)
    (hε' : |ε.re| < 1 / 8) :
    -((qm : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum Pp Pm x qm A 0 ε) x qm ε + realRest G (realNum Pp Pm x qm A 0 ε) x qm ε =
      (4 : ℂ) ^ ε * sinInt ε * ∫ p : LF.Momentum, ∫ σ in Ioi (0 : ℝ), polX x ε p * polS qm ε σ * G p.1 (polU x qm p σ) p.2 *
        ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
          metG x qm A ε (p.1 - x) (polU x qm p σ + qm) (2 * (p.1 - x) * σ) (1 - 2 * y) := by
  obtain ⟨i1, e1⟩ := real_unsub hG hL hx hq (contDiff_realNum (Pp := Pp) (Pm := Pm) (x := x) (qm := qm) A 0 ε).continuous hε hε'
  rw [← e1]
  unfold polMu at i1 ⊢
  rw [integral_prod _ i1, ← integral_const_mul]
  refine integral_congr_ae (i1.prod_right_ae.mono fun p hp => ?_)
  beta_reduce
  rw [integral_swap3 hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
  have hσ0 : 0 < σ := hσ
  beta_reduce
  exact real_metric_pt hG hx Pp Pm A hε p hσ0

end DISFact.NonVac
