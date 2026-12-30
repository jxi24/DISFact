import DISFact.Assembly.GenericVertexRealQNear

/-!
# [P5.G.r.5] The metric mode of the real vertex cut at large `Q` for a general target density

The exact metric mode at `Re ε = -δ` is one integral over `(k⁻, k_T)` and `K⁺` also for a density with support `k² < 0` ([P5.G.r.5.6]). Its distance
to the limit is `(2q⁻)^δ (q⁻)^{-p}` with `p > 0` independent of `δ` ([P5.G.r.5.8]).
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M a x qm : ℝ} {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

/-! ### One integral -/

/-- **[P5.G.r.5.1]** At `Re ε < 0` the pole and the rest of the real cut are one integral without subtraction (analogue of [P5.V.1.X9.28]). -/
theorem real_unsub_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) {ε : ℂ} (hε : ε.re < 0)
    (hε' : ‖ε‖ < genExp α M / 8) : Integrable (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2) polMu ∧
      ∫ v, polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 ∂polMu =
        -((qm : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G n x qm ε + realRest G n x qm ε := by
  obtain ⟨b0, b1⟩ := genExp_mem hG
  have hr : |ε.re| ≤ 1 / 8 := (abs_re_le_norm ε).trans (by linarith)
  obtain ⟨C, hC, hb⟩ := polA_bound_gen (x := x) (qm := qm) hG hx hq hn.continuous
  have m3 := measurable_polA_gen (x := x) (qm := qm) hG hn.continuous
  obtain ⟨B, hB⟩ := realRest_holo_gen hG hx hq hn
  have i3 := hB.integrable (ε := ε) (mem_ball_zero_iff.2 hε')
  obtain ⟨C', hC'⟩ := lintegral_genJ hx hq b0
  obtain ⟨j0, jm⟩ := genJ_reg x qm (genExp α M)
  let Z : ℝ × (ℝ × ℝ) → ℝ := fun z => ladBy z.1 * ((Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) z.2.1 * ladBy (z.2.2 / Real.pi))
  have hZ : Integrable Z ((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) Real.pi)))) :=
    integrable_ladBy.mul_prod ((integrable_sigma hq 1 (by linarith)).mul_prod sin_pow_bound.1)
  have hI : Integrable (fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm (genExp α M) 0 v.1 * Z v.2) polMu :=
    integrable_slice (F := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => genJ x qm (genExp α M) 0 v.1) (g := Z) (C := C')
      (jm.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (v.1, (0 : ℝ))) (by fun_prop)) (fun v => j0 0 v.1) hZ fun z _ => hC' 0 le_rfl hq.le
  have i2 : Integrable (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 0 0) polMu := by
    refine (hI.const_mul C).mono' ((measurable_polW ε).2.2.mul (m3.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) =>
      (v.1, (v.2.1, ((0 : ℝ), (0 : ℝ))))) (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards [polMu_ae] with v hv
    obtain ⟨hy, hσ, hθ⟩ := hv
    have hθ' : v.2.2.2 / Real.pi ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
    have c4 : ‖polS qm ε v.2.2.1‖ = (Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 := by
      unfold polS
      by_cases h : v.2.2.1 ∈ Ioo (0 : ℝ) qm
      · rw [indicator_of_mem h, indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos h.1, one_mul]; simp
      · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
    have y0 := ladBy_nonneg hy
    have t0 := ladBy_nonneg hθ'
    have s0 : 0 ≤ (Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 := c4 ▸ norm_nonneg _
    have h0 : 0 ≤ C * (genJ x qm (genExp α M) 0 v.1 * Z v.2) := mul_nonneg hC (mul_nonneg (j0 _ _) (by simp only [Z]; positivity))
    by_cases hX : 0 < v.1.1 - x
    swap
    · unfold polW polX; rw [ite_eq_right hX, zero_mul, zero_mul, norm_zero]; exact h0
    by_cases h1 : v.1.1 < 1
    swap
    · rw [polA_zero_gen hG hx hX (fun h => h1 h.1), mul_zero, norm_zero]; exact h0
    have w0 : 0 < 1 - v.1.1 := by linarith
    have p2 := genPow_nonneg (genExp α M) (genV x qm v.1 0)
    unfold polW
    rw [norm_mul, norm_mul, norm_mul, norm_mul, c4]
    calc _ ≤ (v.1.1 - x) ^ (-(9 / 8) : ℝ) * (ladBy v.2.1 * ((Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 *
          ladBy (v.2.2.2 / Real.pi))) * (C * ((1 - v.1.1) ^ (-(1 / 4) : ℝ) * genPow (genExp α M) (genV x qm v.1 0))) :=
          mul_le_mul (mul_le_mul (polX_bound_gen hr hX h1 hx) (mul_le_mul (norm_ypow_le (hr.trans (by norm_num)) hy)
            (mul_le_mul_of_nonneg_left (sin_pow_bound.2 ε hr _ hθ) s0) (by positivity) y0) (by positivity) (by positivity))
            (hb v.1 v.2.1 0 0 hX h1 hy le_rfl) (norm_nonneg _) (by positivity)
      _ = _ := by unfold genJ; rw [ite_eq_left ⟨hX, h1⟩]; simp only [Z]; ring
  have e : (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2) = fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 0 0 +
      polW x qm ε v * (polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 - polA G n x qm v.1 v.2.1 0 0) := by funext v; ring
  rw [e]
  refine ⟨i2.add i3, ?_⟩
  rw [integral_add i2 i3, integral_pole hq hε]
  rfl

/-- **[P5.G.r.5.2]** `S²` is negative for every direction, if `k² < 0` (analogue of [P5.V.1.X9.h14] with `k² < 0` in place of `k⁻ < 0`). -/
theorem vmet_neg_gen {x q K M s t : ℝ} (hx : 0 < x) (hK : 0 < K) (hq : 0 < q) (hs : 0 ≤ s) (hsM : s ≤ 2 * K * M)
    (hV : s < 2 * K * q + 2 * x * q - 2 * x * M) (ht : t ∈ Icc (-1 : ℝ) 1) :
    metR x q K M s < metC x q K M ∧ metR x q K M s * t - metC x q K M ≤ metR x q K M s - metC x q K M := by
  have h0 : 0 ≤ (x * M - q * K) ^ 2 + 2 * x * q * s := by positivity
  have hr : 0 ≤ metR x q K M s := Real.sqrt_nonneg _
  have hc : 0 < metC x q K M := by unfold metC; nlinarith [mul_pos hx hq, mul_pos hK hq]
  have hk := vmet_kin h0
  have hp : 0 < (2 * K * q + 2 * x * q - 2 * x * M - s) * (2 * x * q) := mul_pos (by linarith) (by positivity)
  refine ⟨lt_of_pow_lt_pow_left₀ 2 hc.le (by linarith), ?_⟩
  nlinarith [ht.2]

set_option maxHeartbeats 800000 in
/-- **[P5.G.r.5.3]** One angle in place of `(y, θ)` (analogue of [P5.V.1.X9.27] with `k² < 0`). -/
theorem vmet_angle_gen {x q : ℝ} (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 1 / 2) (hx : 0 < x) {p : LF.Momentum} (hK : 0 < p.1 - x) {σ : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) (hV : 0 < ‖p.2‖ ^ 2 - 2 * p.1 * polU x q p σ) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) *
        ((realS x q (polPt x p y σ θ) : ℂ)⁻¹ * realNum Pp Pm x q A 0 ε (polPt x p y σ θ)) =
      sinInt ε * ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
        metG x q A ε (p.1 - x) (polU x q p σ + q) (2 * (p.1 - x) * σ) (1 - 2 * y) := by
  obtain ⟨K, hKe⟩ : ∃ K, K = p.1 - x := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = polU x q p σ + q := ⟨_, rfl⟩
  obtain ⟨s, hse⟩ : ∃ s, s = 2 * (p.1 - x) * σ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hse]; positivity
  have hK0 : 0 < K := hKe ▸ hK
  have hMs : M = (s + ‖p.2‖ ^ 2) / (2 * K) := by rw [hMe, hse, hKe]; unfold polU; rw [sub_add_cancel]
  have hM : 0 < M := by rw [hMs]; positivity
  have hKM : 2 * K * M = s + ‖p.2‖ ^ 2 := by rw [hMs]; field_simp
  have hsV : s < 2 * K * q + 2 * x * q - 2 * x * M := by
    have e : ‖p.2‖ ^ 2 - 2 * p.1 * polU x q p σ = 2 * K * q + 2 * x * q - 2 * x * M - s := by
      rw [show polU x q p σ = M - q by rw [hMe]; ring, show p.1 = x + K by rw [hKe]; ring]; linear_combination -hKM
    rw [e] at hV; linarith
  have hR : 0 < metR x q K M s := Real.sqrt_pos.2 (by positivity)
  have hR' := hR
  rw [hKe, hMe, hse] at hR'
  obtain ⟨c, hc⟩ : ∃ c, c = (-(K * q) + x * (‖p.2‖ ^ 2 - s) / (2 * K)) / metR x q K M s := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x * ‖p.2‖ * Real.sqrt s / K / metR x q K M s := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ((‖p.2‖ ^ 2 - s) * d - 2 * ‖p.2‖ * Real.sqrt s * c) / (4 * K) := ⟨_, rfl⟩
  have key : ∀ y θ : ℝ, c ^ 2 + d ^ 2 = 1 ∧ realS x q (polPt x p y σ θ) =
      metR x q K M s * (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) - metC x q K M ∧
      (polPt x p y σ θ).2.1 = M / 2 + metL x q K M s * (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) +
        l * (d * (1 - 2 * y) + c * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) := fun y θ => by
    have h := vmet_point hK (y := y) hσ.le θ hR'
    dsimp only at h
    rw [← hKe] at h
    rw [show 2 * K * σ = s by rw [hse, hKe], ← hMe, ← hc, ← hd, ← hl] at h
    exact h
  have hne : ∀ t ∈ Icc (-1 : ℝ) 1, metR x q K M s * t - metC x q K M ≠ 0 := fun t ht => by
    obtain ⟨n1, n2⟩ := vmet_neg_gen hx hK0 hq hs.le (by linarith [sq_nonneg ‖p.2‖]) hsV ht
    exact (by linarith : metR x q K M s * t - metC x q K M < 0).ne
  let g₁ : ℝ → ℂ := fun t => A * (1 - ε) * ((ε * (s / 2 : ℝ) - (2 + ε) * (s / 2 - K * q + x * M : ℝ)) * (l : ℂ)) *
    ((metR x q K M s * t - metC x q K M : ℝ) : ℂ)⁻¹
  have hinv : ContinuousOn (fun t : ℝ => ((metR x q K M s * t - metC x q K M : ℝ) : ℂ)⁻¹) (Icc (-1) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht => ofReal_ne_zero.2 (hne t ht)
  have c0 : ContinuousOn (metG x q A ε K M s) (Icc (-1) 1) := by
    unfold metG
    exact (by fun_prop : Continuous fun t : ℝ => A * (1 - ε) * (ε * ((s / 2 * (M / 2 + metL x q K M s * t - q) +
      M * (metR x q K M s * t - metC x q K M + 2 * x * q) / 2 : ℝ) : ℂ) - (2 + ε) * (((s / 2 - K * q + x * M) *
        (M / 2 + metL x q K M s * t) : ℝ) : ℂ))).continuousOn.mul hinv
  have c1 : ContinuousOn g₁ (Icc (-1) 1) := continuousOn_const.mul hinv
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn c0
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  have m0 : Measurable (metG x q A ε K M s) := by unfold metG; fun_prop
  have m1 : Measurable g₁ := by simp only [g₁]; fun_prop
  have h := integral_one_angle hε (key 0 0).1 m0 m1 (C := max C0 C1) (fun a ha => (hC0 a ha).trans (le_max_left _ _))
    fun a ha => (hC1 a ha).trans (le_max_right _ _)
  rw [← hKe, ← hMe, show 2 * K * σ = s by rw [hse, hKe], ← h]
  refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun θ => ?_))
  beta_reduce
  congr 1
  have hn := vmet_num (x := x) (q := q) Pp Pm A ε p y σ θ
  dsimp only at hn
  rw [← hKe] at hn
  rw [show 2 * K * σ = s by rw [hse, hKe], ← hMe, (key y θ).2.1, (key y θ).2.2] at hn
  rw [hn, (key y θ).2.1]
  simp only [metG, g₁]
  push_cast
  ring

/-- **[P5.G.r.5.4]** The integral over `(y, θ)` of the metric mode at fixed `(k, σ)` (analogue of [P5.V.1.X9.h17]). -/
theorem real_metric_pt_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 0) (p : LF.Momentum) {σ : ℝ}
    (hσ0 : 0 < σ) :
    ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x qm ε (p, (y, (σ, θ))) * polA G (realNum Pp Pm x qm A 0 ε) x qm p y σ θ =
      (4 : ℂ) ^ ε * sinInt ε * (polX x ε p * polS qm ε σ * G p.1 (polU x qm p σ) p.2 *
        ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
          metG x qm A ε (p.1 - x) (polU x qm p σ + qm) (2 * (p.1 - x) * σ) (1 - 2 * y)) := by
  by_cases hX : 0 < p.1 - x
  swap
  · have h0 : polX x ε p = 0 := by unfold polX; rw [ite_eq_right hX]
    simp only [polW, h0, zero_mul, mul_zero, integral_zero]
  by_cases h0 : G p.1 (polU x qm p σ) p.2 = 0
  · simp only [polA, h0, zero_mul, mul_zero, integral_zero]
  have h4 : ∀ y ∈ Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) = (4 : ℂ) ^ ε * ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) := fun y hy => by
    have h5 : (4 : ℂ) ≠ 0 := by norm_num
    have hc : (4 : ℂ) ^ ε * (4 : ℂ) ^ (-ε) = 1 := by rw [← cpow_add _ _ h5, add_neg_cancel, cpow_zero]
    rw [ofReal_mul 4, mul_cpow_ofReal_nonneg (by norm_num) (mul_pos hy.1 (sub_pos.2 hy.2)).le, ← mul_assoc,
      show ((4 : ℝ) : ℂ) = 4 by norm_num, hc, one_mul]
  have hV : 0 < ‖p.2‖ ^ 2 - 2 * p.1 * polU x qm p σ := by
    by_contra hc; exact h0 (hG.space _ _ _ (by linarith) (by linarith))
  have hm := vmet_angle_gen (q := qm) Pp Pm A (ε := ε) (by linarith) hx hX hσ0 hq hV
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

/-- **[P5.G.r.5.5]** The metric mode with one angle (analogue of [P5.V.1.X9.29]). -/
theorem real_metric_gen (hG : GenDens G α M) (hx : 0 < x) (hq : 0 < qm) (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 0)
    (hε' : ‖ε‖ < genExp α M / 8) :
    -((qm : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum Pp Pm x qm A 0 ε) x qm ε + realRest G (realNum Pp Pm x qm A 0 ε) x qm ε =
      (4 : ℂ) ^ ε * sinInt ε * ∫ p : LF.Momentum, ∫ σ in Ioi (0 : ℝ), polX x ε p * polS qm ε σ * G p.1 (polU x qm p σ) p.2 *
        ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
          metG x qm A ε (p.1 - x) (polU x qm p σ + qm) (2 * (p.1 - x) * σ) (1 - 2 * y) := by
  obtain ⟨i1, e1⟩ := real_unsub_gen hG hx hq (contDiff_realNum (Pp := Pp) (Pm := Pm) (x := x) (qm := qm) A 0 ε) hε hε'
  rw [← e1]
  unfold polMu at i1 ⊢
  rw [integral_prod _ i1, ← integral_const_mul]
  refine integral_congr_ae (i1.prod_right_ae.mono fun p hp => ?_)
  beta_reduce
  rw [integral_swap3 hp, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
  have hσ0 : 0 < σ := hσ
  beta_reduce
  exact real_metric_pt_gen hG hx hq Pp Pm A hε p hσ0

/-- **[P5.G.r.5.h1]** The integrand in the new variables (analogue of [P5.V.1.X9.h18]). -/
theorem genI_eq (hG : GenDens G α M) {x q : ℝ} (hx : 0 < x) (A ε : ℂ) (p : LF.Momentum) (σ : ℝ) (hσ : 0 < σ) :
    polX x ε p * polS q ε σ * G p.1 (polU x q p σ) p.2 * ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
      metG x q A ε (p.1 - x) (polU x q p σ + q) (2 * (p.1 - x) * σ) (1 - 2 * y) = genI G x q A ε (polU x q p σ, p.2) (p.1 - x) := by
  unfold genI
  by_cases hK : 0 < p.1 - x
  swap
  · unfold polX; rw [ite_eq_right hK, ite_eq_right hK]; simp
  have hs : 2 * (p.1 - x) * (polU x q p σ + q) - ‖p.2‖ ^ 2 = 2 * (p.1 - x) * σ := by unfold polU; field_simp; ring
  rw [ite_eq_left hK, add_sub_cancel]
  dsimp only
  rw [hs]
  by_cases h0 : G p.1 (polU x q p σ) p.2 = 0
  · rw [h0]; simp
  have hV : 0 < ‖p.2‖ ^ 2 - 2 * p.1 * polU x q p σ := by
    by_contra hc; exact h0 (hG.space _ _ _ (by linarith) (by linarith))
  have hσq : σ < q := by
    have h1 : 2 * (p.1 - x) * polU x q p σ = 2 * (p.1 - x) * σ + ‖p.2‖ ^ 2 - 2 * (p.1 - x) * q := by linarith
    have h2 := sq_nonneg ‖p.2‖
    by_contra hc
    have h3 : 0 ≤ (p.1 - x) * (σ - q) := mul_nonneg hK.le (by linarith)
    have h4 : 0 ≤ (p.1 - x) * polU x q p σ := by linarith
    have h5 : 0 ≤ polU x q p σ := nonneg_of_mul_nonneg_right h4 hK
    nlinarith [mul_nonneg hx.le h5]
  have hS : metS ε (2 * (p.1 - x) * σ) = polX x ε p * polS q ε σ := by
    unfold metS polX polS
    rw [ite_eq_left (by positivity), ite_eq_left hK, indicator_of_mem (show σ ∈ Ioo (0 : ℝ) q from ⟨hσ, hσq⟩), ofReal_mul (2 * (p.1 - x)),
      mul_cpow_ofReal_nonneg (by positivity) hσ.le]
  rw [hS]
  unfold metY
  push_cast
  ring

/-- **[P5.G.r.5.6] The metric mode of the real cut at `Re ε < 0` for a general density in the variables `z = (k⁻, k_T)` and `K⁺`.** -/
theorem real_metric_var_gen (hG : GenDens G α M) {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 0)
    (hε' : ‖ε‖ < genExp α M / 8) :
    Integrable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (4 : ℂ) ^ ε * sinInt ε * genI G x q A ε w.1 w.2) ∧
    -((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes (G) (realNum Pp Pm x q A 0 ε) x q ε +
        realRest (G) (realNum Pp Pm x q A 0 ε) x q ε =
      (4 : ℂ) ^ ε * sinInt ε * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), ∫ K : ℝ, genI G x q A ε z K := by
  obtain ⟨i1, -⟩ := real_unsub_gen hG hx hq (contDiff_realNum (Pp := Pp) (Pm := Pm) (x := x) (qm := q) A 0 ε) hε hε'
  obtain ⟨c, hc⟩ : ∃ c, c = (4 : ℂ) ^ ε * sinInt ε := ⟨_, rfl⟩
  let J : LF.Momentum × ℝ → ℂ := fun w => c * genI G x q A ε (polU x q w.1 w.2, w.1.2) (w.1.1 - x)
  have hJ0 : ∀ w : LF.Momentum × ℝ, ¬ 0 < w.2 → J w = 0 := fun w hw => by
    simp only [J]
    unfold genI
    split_ifs with hK
    · have hs : 2 * (w.1.1 - x) * (polU x q w.1 w.2 + q) - ‖w.1.2‖ ^ 2 = 2 * (w.1.1 - x) * w.2 := by unfold polU; field_simp; ring
      have h2 : ¬ 0 < 2 * (w.1.1 - x) * w.2 := fun h => hw ((mul_pos_iff_of_pos_left (by positivity)).1 h)
      dsimp only
      rw [hs, metS, ite_eq_right h2]; simp
    · simp
  have hJ1 : ∀ w : LF.Momentum × ℝ, 0 < w.2 → ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x q ε (w.1, (y, (w.2, θ))) *
      polA (G) (realNum Pp Pm x q A 0 ε) x q w.1 y w.2 θ = J w := fun w hw => by
    rw [real_metric_pt_gen hG hx hq Pp Pm A hε w.1 hw, genI_eq hG hx A ε w.1 w.2 hw, ← hc]
  have hJi : Integrable J := by
    have h := integrable_partial i1
    have hm : (volume : Measure LF.Momentum).prod ((volume : Measure ℝ).restrict (Ioi 0)) =
        (volume : Measure (LF.Momentum × ℝ)).restrict (univ ×ˢ Ioi 0) := by
      rw [Measure.volume_eq_prod LF.Momentum ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
    have hS : MeasurableSet ((univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
    rw [hm] at h
    have h2 : IntegrableOn J ((univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ)) :=
      h.congr ((ae_restrict_mem hS).mono fun w hw => hJ1 w hw.2)
    refine ((integrable_indicator_iff hS).2 h2).congr (Eventually.of_forall fun w => ?_)
    by_cases hw : 0 < w.2
    · rw [indicator_of_mem (show w ∈ (univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hw⟩)]
    · rw [indicator_of_notMem (fun h : w ∈ (univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ) => hw h.2), hJ0 w hw]
  -- the change of variables
  let e : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ → LF.Momentum × ℝ := fun w => ((x + w.2, w.1.2), w.1.1 + (q - ‖w.1.2‖ ^ 2 / (2 * w.2)))
  have he : MeasurePreserving e := by
    have h1 : MeasurePreserving (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((w.2, w.1.2), w.1.1)) := by
      have a1 := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure ℝ)
      have a2 : MeasurePreserving (fun z : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => (z.2.swap, z.1))
          ((volume : Measure ℝ).prod ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)))
          (((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod (volume : Measure ℝ)) :=
        (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap
      exact a2.comp a1
    have h2 : MeasurePreserving (fun w : LF.Momentum × ℝ => (((x + w.1.1, w.1.2) : LF.Momentum), w.2 + (q - ‖w.1.2‖ ^ 2 / (2 * w.1.1)))) := by
      have b1 : MeasurePreserving (fun k : LF.Momentum => ((x + k.1, k.2) : LF.Momentum)) :=
        (measurePreserving_add_left volume x).prod (MeasurePreserving.id volume)
      exact b1.skew_product (g := fun (k : LF.Momentum) (u : ℝ) => u + (q - ‖k.2‖ ^ 2 / (2 * k.1))) (by fun_prop)
        (Eventually.of_forall fun k => (measurePreserving_add_right volume _).map_eq)
    exact h2.comp h1
  have hJe : ∀ w, J (e w) = c * genI G x q A ε w.1 w.2 := fun w => by
    simp only [J, e, add_sub_cancel_left]
    by_cases hK : 0 < w.2
    · have hu : polU x q (x + w.2, w.1.2) (w.1.1 + (q - ‖w.1.2‖ ^ 2 / (2 * w.2))) = w.1.1 := by
        unfold polU; simp only [add_sub_cancel_left]; field_simp; ring
      rw [hu]
    · unfold genI; rw [ite_eq_right hK, ite_eq_right hK]
  have hI : Integrable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => c * genI G x q A ε w.1 w.2) :=
    (he.integrable_comp_of_integrable hJi).congr (Eventually.of_forall hJe)
  rw [← hc]
  refine ⟨hI, ?_⟩
  have e1 : ∫ w, J w = ∫ w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ, c * genI G x q A ε w.1 w.2 := by
    have h := integral_map (μ := volume) he.measurable.aemeasurable (f := J) (by rw [he.map_eq]; exact hJi.1)
    rw [he.map_eq] at h
    rw [h]
    exact integral_congr_ae (Eventually.of_forall hJe)
  have r1 : c * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), ∫ K : ℝ, genI G x q A ε z K =
      ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), ∫ K : ℝ, c * genI G x q A ε z K := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => (integral_const_mul _ _).symm)
  rw [real_metric_gen hG hx hq Pp Pm A hε hε', ← hc, r1, ← integral_const_mul]
  rw [Measure.volume_eq_prod LF.Momentum ℝ] at hJi e1
  rw [Measure.volume_eq_prod (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ] at hI
  rw [integral_prod _ hJi, integral_prod _ hI] at e1
  refine Eq.trans ?_ e1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  beta_reduce
  by_cases hσ : 0 < σ
  · rw [indicator_of_mem (show σ ∈ Ioi (0 : ℝ) from hσ), genI_eq hG hx A ε p σ hσ]
  · rw [indicator_of_notMem (show σ ∉ Ioi (0 : ℝ) from hσ), hJ0 (p, σ) hσ]

/-! ### The integral over `(k⁻, k_T)` -/

/-- **[P5.G.r.5.h3]** The power of the weight is integrable for `s > 2`. -/
theorem integrable_zW0 {s : ℝ} (hs : 2 < s) : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => zW z ^ (-s) := by
  unfold zW; exact integrable_one_add_abs_add_sq_rpow hs

/-- **[P5.G.r.5.h2]** The dominating function is integrable for `s > 2`. -/
theorem integrable_zW {s δ : ℝ} (hs : 2 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)) := by
  have h1 : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => zW z ^ (-s) := integrable_zW0 hs
  have h2 : Integrable fun v : EuclideanSpace ℝ (Fin 2) => Real.exp (-1 * ‖v‖ ^ 2) * (‖v‖ ^ 2) ^ (δ - 1) := by
    have h := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (f := fun r : ℝ => Real.exp (-1 * r ^ 2) * (r ^ 2) ^ (δ - 1))).2 ?_
    · exact h
    · refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := 2 * δ - 1) (by linarith)).congr_fun (fun r hr => ?_) measurableSet_Ioi
      have r0 : (0 : ℝ) < r := hr
      beta_reduce
      have e : r ^ (2 * δ - 1) = r * (r ^ 2) ^ (δ - 1) := by
        rw [← Real.rpow_two, ← Real.rpow_mul r0.le, show 2 * δ - 1 = 1 + 2 * (δ - 1) by ring, Real.rpow_add r0, Real.rpow_one]
      rw [e]
      simp
      ring
  have h3 : Integrable fun u : ℝ => (1 + ‖u‖) ^ (-s) := integrable_one_add_norm (by rw [Module.finrank_self, Nat.cast_one]; linarith)
  have h4 : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (1 + ‖z.1‖) ^ (-s) * (Real.exp (-1 * ‖z.2‖ ^ 2) * (‖z.2‖ ^ 2) ^ (δ - 1)) := by
    rw [Measure.volume_eq_prod]; exact h3.mul_prod h2
  refine ((h1.const_mul 2).add (h4.const_mul (Real.exp 1))).mono' (Measurable.aestronglyMeasurable (by unfold zW; fun_prop))
    (Eventually.of_forall fun z => ?_)
  obtain ⟨w1, -, -⟩ := zW_ge z
  have w0 : 0 < zW z := by linarith
  have ws := Real.rpow_nonneg w0.le (-s)
  have T0 := sq_nonneg ‖z.2‖
  have Tp := Real.rpow_nonneg T0 (δ - 1)
  have u0 : 0 ≤ (1 + ‖z.1‖) ^ (-s) := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rcases le_total 1 (‖z.2‖ ^ 2) with h | h
  · have : (‖z.2‖ ^ 2) ^ (δ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
    have : 0 ≤ Real.exp 1 * ((1 + ‖z.1‖) ^ (-s) * (Real.exp (-1 * ‖z.2‖ ^ 2) * (‖z.2‖ ^ 2) ^ (δ - 1))) := by positivity
    nlinarith
  · have a1 : zW z ^ (-s) ≤ (1 + ‖z.1‖) ^ (-s) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
      unfold zW; rw [Real.norm_eq_abs]; linarith
    have a2 : 1 ≤ Real.exp 1 * Real.exp (-1 * ‖z.2‖ ^ 2) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have a3 : zW z ^ (-s) * (‖z.2‖ ^ 2) ^ (δ - 1) ≤ (1 + ‖z.1‖) ^ (-s) * (‖z.2‖ ^ 2) ^ (δ - 1) := mul_le_mul_of_nonneg_right a1 Tp
    have a4 : (1 + ‖z.1‖) ^ (-s) * (‖z.2‖ ^ 2) ^ (δ - 1) * 1 ≤ (1 + ‖z.1‖) ^ (-s) * (‖z.2‖ ^ 2) ^ (δ - 1) * (Real.exp 1 * Real.exp (-1 * ‖z.2‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left a2 (by positivity)
    nlinarith

/-- **[P5.G.r.5.d1] The limit of the metric mode** for a general density: an integral over `(k⁻, k_T)` and the plus fraction `x < ξ < 1` with weight
`(ξ - x)^{-1-ε}`. -/
noncomputable def genLim (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x h : ℝ) (ε : ℂ) : ℂ :=
  ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), endS ε (genPhi G x h ε z) x

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.5.7]** The limit integrand is integrable over `(k⁻, k_T)`. -/
theorem integrable_endS (hG : GenDens G α M) {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ,
    ∀ (h : ℝ) (ε : ℂ), 0 < h → h ≤ 1 → ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
      Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => endS ε (genPhi G x h ε z) x) ∧ ‖genLim G x h ε‖ ≤ C := by
  obtain ⟨s, hs2, hd⟩ := hG.dec
  obtain ⟨Cd, hCd, hdec⟩ := hd x hx
  obtain ⟨Cp, hCp, k2⟩ := genPhi_bound hG hx hx1 hδ hδ1 hCd hdec
  have h1 : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Cp / δ * zW z ^ (-s) := (integrable_zW0 hs2).const_mul _
  refine ⟨∫ z : ℝ × EuclideanSpace ℝ (Fin 2), Cp / δ * zW z ^ (-s), fun h ε h0 hh1 hε hεδ => ?_⟩
  have hb : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), ‖endS ε (genPhi G x h ε z) x‖ ≤ Cp / δ * zW z ^ (-s) := fun z =>
    ((endS_split (r := (1 - x) / 2) hεδ hδ (measurable_genPhi hG x h ε z) (fun ξ hξ => k2 h ε z ξ h0 hh1 hε hεδ (by linarith [hξ.1]))
      (by linarith) hx.le (by linarith)).2.1).trans (le_of_eq (by ring))
  have m0 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((w.2 - x : ℝ) : ℂ) ^ (-ε - 1) * genPhi G x h ε w.1 w.2 := by
    have m1 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => G w.2 w.1.1 w.1.2 :=
      hG.meas.comp (f := fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (w.2, w.1.1, w.1.2)) (by fun_prop)
    have m2 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => genA x w.1 w.2 := by unfold genA; fun_prop
    have m3 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((h * genA x w.1 w.2 : ℝ) : ℂ) ^ (-ε) :=
      (measurable_ofReal.comp (m2.const_mul h)).pow_const _
    have m4 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (w.2 : ℂ) := measurable_ofReal.comp measurable_snd
    have m5 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((w.2 - x : ℝ) : ℂ) ^ (-ε - 1) :=
      (measurable_ofReal.comp (measurable_snd.sub_const x)).pow_const _
    unfold genPhi sB0
    exact m5.mul (m1.mul (m4.inv.mul (((measurable_const.sub (m4.const_mul _)).mul_const _).sub
      ((measurable_const.add (m3.const_mul _)).const_mul _))))
  have m : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => endS ε (genPhi G x h ε z) x) volume :=
    (m0.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo x 1))).aestronglyMeasurable
  exact ⟨h1.mono' m (Eventually.of_forall hb), norm_integral_le_of_norm_le h1 (Eventually.of_forall hb)⟩

set_option maxHeartbeats 800000 in
/-- **[P5.G.r.5.8] The metric mode of the real vertex cut for a general target density is its limit up to `(2q⁻)^δ (q⁻)^{-p}`.** The power `p > 0`
does not depend on `δ`. Hypotheses on the density: [P5.G.a.d1] and Hölder continuity in `k⁺` at interior points [P5.G.r.1.d2]. -/
theorem metric_near_gen (hG : GenDens G α M) (hP : GenPlus G a) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (Pp Pm : ℝ) : ∃ p > (0 : ℝ),
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ (x' q : ℝ) (A ε : ℂ), |x' - x| ≤ q⁻¹ → x / 2 ≤ x' → x' ≤ 1 → 1 ≤ q →
      ‖ε‖ < genExp α M / 8 → ε.re = -δ →
      ‖(-((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum Pp Pm x' q A 0 ε) x' q ε + realRest G (realNum Pp Pm x' q A 0 ε) x' q ε) -
        (4 : ℂ) ^ ε * sinInt ε * (metC0 A ε q * genLim G x q⁻¹ ε)‖ ≤ ‖sinInt ε‖ * (‖A‖ * C * (2 * q) ^ δ * q⁻¹ ^ p) := by
  obtain ⟨p, hp, s, hs, hN⟩ := genI_near hG hP hx hx1
  refine ⟨p, hp, fun δ hδ hδ1 => ?_⟩
  obtain ⟨C, hC, h1⟩ := hN δ hδ hδ1
  obtain ⟨_, h2⟩ := integrable_endS hG hx hx1 hδ hδ1
  have idom := integrable_zW hs hδ (by linarith)
  have d0 : 0 ≤ ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)) := integral_nonneg fun z => by
    have : 0 ≤ zW z := by linarith [(zW_ge z).1]
    positivity
  refine ⟨C * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)), by positivity,
    fun x' q A ε hxx hx' hx1' hq hε hεδ => ?_⟩
  have q0 : 0 < q := by linarith
  have hε4 : ‖ε‖ ≤ 1 / 4 := by linarith [(genExp_mem hG).2]
  have hr : -(1 / 4) ≤ ε.re ∧ ε.re ≤ 1 / 4 := abs_le.1 ((abs_re_le_norm ε).trans hε4)
  have hneg : ε.re < 0 := by linarith
  obtain ⟨m1, m2⟩ := real_metric_var_gen hG (x := x') (by linarith) q0 Pp Pm A hneg hε
  have hs0 : (4 : ℂ) ^ ε * sinInt ε ≠ 0 := by
    refine mul_ne_zero (by simp [cpow_eq_zero_iff]) fun h => ?_
    have h3 := sinInt_val hε4
    rw [h, zero_mul] at h3
    have g : Gamma (1 / 2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have g' : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    exact mul_ne_zero g' g h3.symm
  have m3 : Integrable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => genI G x' q A ε w.1 w.2 := by
    refine (m1.const_mul ((4 : ℂ) ^ ε * sinInt ε)⁻¹).congr (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [inv_mul_cancel_left₀ hs0]
  rw [Measure.volume_eq_prod (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ] at m3
  obtain ⟨l1, -⟩ := h2 q⁻¹ ε (inv_pos.2 q0) (inv_le_one_of_one_le₀ hq) hε4 hεδ
  have hae : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin 2), 0 < ‖z.2‖ ^ 2 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.quasiMeasurePreserving_snd.ae (p := fun v : EuclideanSpace ℝ (Fin 2) => v ≠ 0) (Measure.ae_ne volume 0)).mono fun z hz => ?_
    have := norm_pos_iff.2 hz
    positivity
  have key : ‖(∫ z, ∫ K, genI G x' q A ε z K) - metC0 A ε q * genLim G x q⁻¹ ε‖ ≤ ‖A‖ * (2 * q) ^ δ * q⁻¹ ^ p *
      (C * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1))) := by
    unfold genLim
    rw [← integral_const_mul, ← integral_sub m3.integral_prod_left (l1.const_mul _), ← integral_const_mul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((idom.const_mul _).const_mul _) ?_
    filter_upwards [hae, m3.prod_right_ae] with z hz hz'
    exact h1 x' q A ε z hxx hx' hx1' hq hε4 hεδ hz hz'
  rw [m2, ← mul_sub, norm_mul, norm_mul]
  have e4 : ‖(4 : ℂ) ^ ε‖ ≤ 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hneg.le
  calc _ ≤ 1 * ‖sinInt ε‖ * _ := mul_le_mul (mul_le_mul_of_nonneg_right e4 (norm_nonneg _)) key (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DISFact.NonVac
