import DISFact.Assembly.NonVacuityVertexBoundRealBulk

/-!
# [P5.V.1.X11] The limit of the metric mode is the sum of the two region terms

The hard part of [P5.V.1.X11.d10] gives `vtxT`, the endpoint part gives `vtxUR`, for `Re ε < 0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE NonVacuityPdf _root_.DISFact.RegionReal

/-- **[P5.V.1.X11.13]** The angular integral `Θ(ε) = √π Γ(1/2-ε)/Γ(1-ε)`. -/
theorem sinInt_val {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) : sinInt ε * Gamma (1 - ε) = (Real.sqrt Real.pi : ℂ) * Gamma (1 / 2 - ε) := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε)
  have hq : 0 < (1 / 2 - ε).re := by simp; linarith
  have him : (fun θ : ℝ => (1 - Real.cos θ) / 2) '' Ioo 0 Real.pi = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 : Real.cos θ < 1 := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
        rwa [Real.cos_zero] at this
      have h2 : -1 < Real.cos θ := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
        rwa [Real.cos_pi] at this
      constructor <;> dsimp only <;> linarith
    · intro hy
      refine ⟨Real.arccos (1 - 2 * y), ⟨Real.arccos_pos.2 (by linarith [hy.1]), ?_⟩, ?_⟩
      · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h => ?_
        rw [Real.arccos_eq_pi] at h; linarith [hy.2]
      · dsimp only
        rw [Real.cos_arccos (by linarith [hy.2]) (by linarith [hy.1])]; ring
  have hinj : InjOn (fun θ : ℝ => (1 - Real.cos θ) / 2) (Ioo 0 Real.pi) := fun a ha b hb h =>
    Real.injOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ (by dsimp only at h; linarith)
  have hd : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivWithinAt (fun θ : ℝ => (1 - Real.cos θ) / 2) (Real.sin θ / 2) (Ioo 0 Real.pi) θ :=
    fun θ _ => (((Real.hasDerivAt_cos θ).const_sub 1).div_const 2).hasDerivWithinAt.congr_deriv (by ring)
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε - 1 / 2)
  have h2 : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, |Real.sin θ / 2| • (((1 - Real.cos θ) / 2 * (1 - (1 - Real.cos θ) / 2) : ℝ) : ℂ) ^ (-ε - 1 / 2) =
      (4 : ℂ) ^ ε * ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε) := fun θ hθ => by
    have hs := Real.sin_pos_of_mem_Ioo hθ
    have e1 : (1 - Real.cos θ) / 2 * (1 - (1 - Real.cos θ) / 2) = (Real.sin θ / 2) * (Real.sin θ / 2) := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have h0 : ((Real.sin θ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < Real.sin θ / 2).ne'
    rw [e1, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← cpow_add _ _ h0, abs_of_pos (by positivity), real_smul,
      show (-ε - 1 / 2 + (-ε - 1 / 2) : ℂ) = -2 * ε - 1 by ring, cpow_sub _ _ h0, cpow_one, mul_div_cancel₀ _ h0,
      show Real.sin θ / 2 = 2⁻¹ * Real.sin θ by ring, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) hs.le]
    congr 1
    rw [show ((2⁻¹ : ℝ) : ℂ) = ((2 : ℝ) : ℂ)⁻¹ by push_cast; rfl, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg zero_le_two]; exact Real.pi_pos.ne),
      ← cpow_neg, show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by push_cast; norm_num, mul_cpow_ofReal_nonneg zero_le_two zero_le_two,
      ← cpow_add _ _ (by norm_num)]
    congr 1; ring
  rw [him, setIntegral_congr_fun measurableSet_Ioo h2, integral_const_mul] at h1
  have h3 : ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε - 1 / 2) = betaIntegral (1 / 2 - ε) (1 / 2 - ε) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    beta_reduce
    rw [ypow_split hy, show (1 / 2 - ε - 1 : ℂ) = -ε - 1 / 2 by ring]; push_cast; rfl
  rw [h3] at h1
  have h4 := Gamma_mul_Gamma_eq_betaIntegral hq hq
  have h5 := Complex.Gamma_mul_Gamma_add_half (1 / 2 - ε)
  rw [show (1 / 2 - ε + 1 / 2 : ℂ) = 1 - ε by ring, show 2 * (1 / 2 - ε) = 1 - 2 * ε by ring, show 1 - (1 - 2 * ε) = 2 * ε by ring] at h5
  rw [show (1 / 2 - ε + (1 / 2 - ε) : ℂ) = 1 - 2 * ε by ring, h1] at h4
  have g1 : Gamma (1 / 2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos hq
  have g2 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g3 : (4 : ℂ) ^ ε ≠ 0 := by simp [cpow_eq_zero_iff]
  have e4 : (2 : ℂ) ^ (2 * ε) = (4 : ℂ) ^ ε := by
    rw [show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by push_cast; norm_num, mul_cpow_ofReal_nonneg zero_le_two zero_le_two,
      ← cpow_add _ _ (by norm_num), two_mul]; norm_num
  rw [e4] at h5
  have key : Gamma (1 / 2 - ε) * Gamma (1 - 2 * ε) * (4 : ℂ) ^ ε * (sinInt ε * Gamma (1 - ε)) =
      Gamma (1 / 2 - ε) * Gamma (1 - 2 * ε) * (4 : ℂ) ^ ε * ((Real.sqrt Real.pi : ℂ) * Gamma (1 / 2 - ε)) := by
    unfold sinInt
    linear_combination (-(Gamma (1 / 2 - ε) * Gamma (1 - ε))) * h4 + Gamma (1 / 2 - ε) ^ 2 * h5
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero g1 g2) g3) key

/-- **[P5.V.1.X11.14]** The constants of the exact real cut and of the region terms. -/
theorem real_norm (e : ℝ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) : genNorm (virtC e) ε * sinInt ε = ladN e ε * (2 / Gamma (1 - ε)) := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε)
  have g1 : Gamma (1 / 2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g2 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : sinInt ε = (Real.sqrt Real.pi : ℂ) * Gamma (1 / 2 - ε) / Gamma (1 - ε) := by rw [eq_div_iff g2]; exact sinInt_val hε
  have h2 : (Real.pi : ℂ) ^ ((1 - 2 * ε) / 2) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 - ε) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le, ← cpow_add _ _ hpi]; congr 1; push_cast; ring
  unfold genNorm DISFact.DR.sphereArea ladN wN virtC wL
  rw [h1, ← h2, show (1 - 2 * ε) / 2 = 1 / 2 - ε by ring]
  obtain ⟨g, hg⟩ : ∃ g, g = Gamma (1 / 2 - ε) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = Gamma (1 - ε) := ⟨_, rfl⟩
  rw [← hg] at g1 ⊢
  rw [← hg'] at g2 ⊢
  have f1 : (Nat.factorial 5 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 5
  have f2 : (Nat.factorial 12 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 12
  field_simp
  ring

/-- **[P5.V.1.X11.d17]** The hard part of the limit, as an integral over `k = p - x`. -/
noncomputable def limH (x : ℝ) (ε : ℂ) : ℂ := ∫ k in Ioo (0 : ℝ) 1, (gk (x + k) : ℂ) * (k : ℂ) ^ (-ε - 1) * (((x + k : ℝ) : ℂ)⁻¹ *
  ((2 * (1 + ε) * x - 2 * ε * (x + k : ℝ)) * betaIntegral (1 - ε) (1 - ε) - 2 * x * betaIntegral (-ε) (1 - ε)))

/-- **[P5.V.1.X11.d18]** The endpoint scale divided by `h`. -/
noncomputable def limA (x : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (k : ℝ) : ℝ := x * (‖z.2‖ ^ 2 - 2 * (x + k) * z.1) / (2 * (x + k) ^ 2)

/-- **[P5.V.1.X11.d19]** The endpoint part of the limit. -/
noncomputable def limU (x : ℝ) (ε : ℂ) : ℂ := ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), ∫ k in Ioo (0 : ℝ) 1,
  (bW z : ℂ) * ((gk (x + k) : ℂ) * (k : ℂ) ^ (-ε - 1) * (((x + k : ℝ) : ℂ)⁻¹ * (limA x z k : ℂ) ^ (-ε)))

/-- **[P5.V.1.X11.15] The hard part is the region term `T_{T}`** of the real cut. -/
theorem limH_eq (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ ≤ 1 / 4) :
    ladN e ε * (2 / Gamma (1 - ε)) * (-(regCoef i x) / 4) * (((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * ((∫ z, (bW z : ℂ)) * limH x ε)) = vtxT e i x Q ε := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε1)
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε
  have h12 : (1 - 2 * ε : ℂ) ≠ 0 := fun h => by
    have : ε = 1 / 2 := by linear_combination -h / 2
    rw [this] at hε1; norm_num at hε1
  have hq : 0 < (1 - ε).re := by simp; linarith
  have hp : 0 < (-ε).re := by simpa using hε
  obtain ⟨B, hB⟩ : ∃ B, B = betaIntegral (1 - ε) (1 - ε) := ⟨_, rfl⟩
  have b1 : Gamma (1 - ε) ^ 2 = (1 - 2 * ε) * Gamma (1 - 2 * ε) * B := by
    have h := Gamma_mul_Gamma_eq_betaIntegral hq hq
    rw [show (1 - ε + (1 - ε) : ℂ) = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ h12, ← hB] at h
    rw [pow_two, h]
  have g1 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos hq
  have g2 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have b2 : betaIntegral (-ε) (1 - ε) = -(1 - 2 * ε) * B / ε := by
    have h := Gamma_mul_Gamma_eq_betaIntegral hp hq
    rw [show (-ε + (1 - ε) : ℂ) = 1 - 2 * ε by ring] at h
    have h3 : Gamma (1 - ε) = -ε * Gamma (-ε) := by rw [show 1 - ε = -ε + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 hε0)]
    have h4 : Gamma (1 - 2 * ε) * (ε * betaIntegral (-ε) (1 - ε)) = Gamma (1 - 2 * ε) * (-(1 - 2 * ε) * B) := by
      rw [mul_left_comm, ← h]
      have h5 : ε * Gamma (-ε) = -Gamma (1 - ε) := by rw [h3]; ring
      linear_combination Gamma (1 - ε) * h5 - b1
    have h6 := mul_left_cancel₀ g2 h4
    rw [eq_div_iff hε0]; linear_combination h6
  have key : ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * limH x ε = 12 * B / ε * vtxI x Q ε := by
    rw [← vtxI_eq hx hx1 hQ hε (by linarith)]
    unfold limH
    rw [← integral_const_mul, ← integral_const_mul, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_add_left_eq_self (μ := volume) ((Ioo x 1).indicator _) x]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    beta_reduce
    by_cases h : k ∈ Ioo (0 : ℝ) 1 ∧ x + k < 1
    swap
    · have h1 : x + k ∉ Ioo x 1 := fun h' => h ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩, h'.2⟩
      rw [indicator_of_notMem h1]
      by_cases h2 : k ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem h2]
        have h3 : gk (x + k) = 0 := by
          have : 1 ≤ x + k := not_lt.1 fun h' => h ⟨h2, h'⟩
          unfold gk
          split_ifs with h4
          · rw [le_antisymm h4.2 this]; norm_num
          · rfl
        rw [h3]; simp
      · rw [indicator_of_notMem h2]
    · obtain ⟨hk, hk1⟩ := h
      have hp0 : 0 < x + k := by linarith [hk.1]
      have kC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.1.ne'
      have pC : ((x + k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [indicator_of_mem hk, indicator_of_mem (show x + k ∈ Ioo x 1 from ⟨by linarith [hk.1], hk1⟩)]
      have e1 : gk (x + k) = 6 * (1 - (x + k)) ^ 2 := by unfold gk; rw [ite_eq_left ⟨hp0, hk1.le⟩]
      have e2 : ((Q ^ 2 * (x + k - x) / x : ℝ) : ℂ) ^ (-ε) = ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * (k : ℂ) ^ (-ε) := by
        rw [show Q ^ 2 * (x + k - x) / x = Q ^ 2 / x * k by ring, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) hk.1.le]
      have e3 : ((x / (x + k) / (1 - x / (x + k)) : ℝ) : ℂ) = x / k := by
        have : x / (x + k) / (1 - x / (x + k)) = x / k := by
          rw [show 1 - x / (x + k) = k / (x + k) by field_simp; ring]; have := hk.1.ne'; field_simp
        rw [this]; push_cast; rfl
      rw [e1, e2, e3, cpow_sub _ _ kC, cpow_one, ← hB, b2]
      push_cast at pC ⊢
      field_simp
      ring
  have hw : wF = 6 * ∫ z, (bW z : ℂ) := by
    unfold wF
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    have : NonVacuityPdf.wG z = 6 * bW z := by
      unfold NonVacuityPdf.wG bW edgeProf
      rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
    exact_mod_cast this
  rw [show ∀ a b c d : ℂ, a * (b * (c * d)) = a * c * (b * d) from fun a b c d => by ring, key]
  unfold vtxT
  rw [hw]
  field_simp
  linear_combination ((∫ z, (bW z : ℂ)) * 24 * ladN e ε * regCoef i x * vtxI x Q ε) * b1

/-- **[P5.V.1.X11.16] The endpoint part is the region term `T_{T,x}`** of the real cut. -/
theorem limU_eq (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ ≤ 1 / 4) :
    ladN e ε * (2 / Gamma (1 - ε)) * (-(regCoef i x) / 4) * (-(2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε)) * limU x ε) = vtxUR e i x ε := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε1)
  have g1 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  obtain ⟨i1, i2⟩ := integral_realF (X := x) hx hx1 hε (by linarith)
  have key : ∫ y, realF x ε y = x * (2 : ℂ) ^ (-ε) * limU x ε := by
    rw [Measure.volume_eq_prod] at i1 ⊢
    rw [integral_prod_symm _ i1]
    unfold limU
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo, ← integral_add_left_eq_self (μ := volume) _ x]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    beta_reduce
    unfold realF
    dsimp only
    have hw : NonVacuityPdf.wG z = 6 * bW z := by
      unfold NonVacuityPdf.wG bW edgeProf
      rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
    by_cases h : k ∈ Ioo (0 : ℝ) 1 ∧ x + k < 1
    swap
    · have h1 : x + k ∉ Ioo x 1 := fun h' => h ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩, h'.2⟩
      rw [indicator_of_notMem h1]
      by_cases h2 : k ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem h2]
        have h3 : gk (x + k) = 0 := by
          have : 1 ≤ x + k := not_lt.1 fun h' => h ⟨h2, h'⟩
          unfold gk
          split_ifs with h4
          · rw [le_antisymm h4.2 this]; norm_num
          · rfl
        rw [h3]; simp
      · rw [indicator_of_notMem h2]
    · obtain ⟨hk, hk1⟩ := h
      have hp0 : 0 < x + k := by linarith [hk.1]
      have kC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.1.ne'
      have pC : ((x + k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
      rw [indicator_of_mem hk, indicator_of_mem (show x + k ∈ Ioo x 1 from ⟨by linarith [hk.1], hk1⟩)]
      unfold wW wP
      rw [hw]
      by_cases hu : z.1 < 0
      swap
      · have hb : bW z = 0 := by
          unfold bW edgeProf spacelikeCutoff
          rw [max_eq_left (by linarith [not_lt.1 hu]), min_eq_right zero_le_one]; simp
        rw [hb]; simp
      have ha : 0 < limA x z k := by
        have : 0 < ‖z.2‖ ^ 2 - 2 * (x + k) * z.1 := by nlinarith [mul_pos hp0 (neg_pos.2 hu), sq_nonneg ‖z.2‖]
        unfold limA; positivity
      have e1 : gk (x + k) = 6 * (1 - (x + k)) ^ 2 := by unfold gk; rw [ite_eq_left ⟨hp0, hk1.le⟩]
      have e2 : wV x (x / (x + k)) z = 2 * ((x + k) * limA x z k) := by unfold wV limA; field_simp
      have e3 : 1 - x / (x + k) = k * (x + k)⁻¹ := by field_simp; ring
      rw [e1, e2, e3, ofReal_mul 2, mul_cpow_ofReal_nonneg zero_le_two (by positivity), ofReal_mul (x + k), mul_cpow_ofReal_nonneg hp0.le ha.le,
        ofReal_mul k, mul_cpow_ofReal_nonneg hk.1.le (by positivity), ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hp0.le]; exact Real.pi_pos.ne),
        ← cpow_neg, show (-1 - ε : ℂ) = -ε - 1 by ring, show (-(-ε - 1) : ℂ) = ε + 1 by ring, cpow_add _ _ pC, cpow_one, cpow_neg ((x + k : ℝ) : ℂ) ε]
      have hc : ((x + k : ℝ) : ℂ) ^ ε ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h => pC h.1
      obtain ⟨c, hcc⟩ : ∃ c, c = ((x + k : ℝ) : ℂ) ^ ε := ⟨_, rfl⟩
      rw [← hcc] at hc ⊢
      obtain ⟨P, hP⟩ : ∃ P, P = x + k := ⟨_, rfl⟩
      rw [← hP] at pC ⊢
      push_cast
      field_simp
  unfold vtxUR
  rw [← i2, key]
  field_simp
  ring

end DISFact.NonVac
