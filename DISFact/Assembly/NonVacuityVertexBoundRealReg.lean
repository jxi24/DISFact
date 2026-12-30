import DISFact.Assembly.NonVacuityVertexBoundRealGrow

/-!
# [P5.V.1.X11] Growth of the real vertex cut minus its region terms

For `δ ≤ |ε| ≤ r` the family [P5.V.1.X9.d11] is at most a power of `Q`. This is the first half of [P5.V.1.X9.d9].
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE NonVacuityPdf

/-- **[P5.V.1.X11.7]** `Q` scales out of the region term `T_{T}` of the real cut. -/
theorem vtxI_scale {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (ε : ℂ) :
    vtxI x Q ε = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * vtxI x 1 ε := by
  have hs : ∀ u : ℝ, 0 ≤ u → ((Q ^ 2 * u / x : ℝ) : ℂ) ^ (-ε) = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * ((1 ^ 2 * u / x : ℝ) : ℂ) ^ (-ε) := fun u hu => by
    rw [show Q ^ 2 * u / x = Q ^ 2 * (1 ^ 2 * u / x) by ring, ofReal_mul (Q ^ 2),
      mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  have h1 : vtxW1 x Q ε = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * vtxW1 x 1 ε := by
    unfold vtxW1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    beta_reduce
    rw [hs _ (sub_pos.2 hp.1).le]; ring
  have h2 : vtxW2 x Q ε = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * vtxW2 x 1 ε := by
    unfold vtxW2
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    beta_reduce
    rw [hs _ (sub_pos.2 hp.1).le]; ring
  unfold vtxI
  rw [h1, h2, hs _ (sub_pos.2 hx1).le]
  ring

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.8]** The region terms of the real cut are at most `C δ^{-2} Q` for `δ ≤ |ε| ≤ r`. -/
theorem region_grow (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ δ > (0 : ℝ), ∀ Q, 1 ≤ Q → ∀ ε : ℂ, δ ≤ ‖ε‖ → ‖ε‖ ≤ r → ‖vtxT e i x Q ε + vtxUR e i x ε‖ ≤ C / δ ^ 2 * Q := by
  let F1 : ℂ → ℂ := fun ε => ladN e ε * wF * (regCoef i x * (-(Gamma (1 - ε) * (Gamma (1 - 2 * ε))⁻¹) * (1 - 2 * ε)⁻¹) *
    ((1 - ε) * (-(((1 - x) ^ 2 : ℝ) : ℂ) * ((1 ^ 2 * (1 - x) / x : ℝ) : ℂ) ^ (-ε) - ε * vtxW1 x 1 ε) - ε ^ 3 * vtxW2 x 1 ε))
  let F2 : ℂ → ℂ := fun ε => ladN e ε * (regCoef i x * (Gamma (ε + 1) * (ε * (∫ y, subF x ε y) -
    ((1 - x : ℝ) : ℂ) ^ (-ε) * (((1 - x) ^ 2 : ℝ) * wI x ε))))
  have hN : ContinuousAt (ladN e) 0 := (analyticAt_const.mul analyticAt_wN : AnalyticAt ℂ (ladN e) 0).continuousAt
  have hx' : 0 < 1 - x := sub_pos.2 hx1
  have gG : ∀ {h : ℂ → ℂ}, ContinuousAt h 0 → h 0 = 1 → ContinuousAt (fun ε => Gamma (h ε)) 0 := fun {h} h1 h2 =>
    ContinuousAt.comp_of_eq analyticAt_Gamma_one.continuousAt h1 h2
  obtain ⟨⟨a1, a2⟩, -⟩ := vtxW_facts hx hx1 one_pos
  have pw : ∀ {a : ℝ}, 0 < a → ContinuousAt (fun ε : ℂ => (a : ℂ) ^ (-ε)) 0 := fun {a} ha =>
    (differentiable_id.neg.const_cpow (.inl (by exact_mod_cast ha.ne'))).continuous.continuousAt
  have c1 : ContinuousAt F1 0 := by
    have g1 : ContinuousAt (fun ε : ℂ => Gamma (1 - ε)) 0 := gG (by fun_prop) (by simp)
    have g2 : ContinuousAt (fun ε : ℂ => (Gamma (1 - 2 * ε))⁻¹) 0 := (gG (by fun_prop) (by simp)).inv₀ (by simp)
    have g3 : ContinuousAt (fun ε : ℂ => (1 - 2 * ε)⁻¹) 0 := ContinuousAt.inv₀ (by fun_prop) (by simp)
    have g4 := pw (a := 1 ^ 2 * (1 - x) / x) (by positivity)
    have g5 := a1.continuousAt
    have g6 := a2.continuousAt
    have i0 : ContinuousAt (fun ε : ℂ => ε) 0 := continuousAt_id
    have i1 : ContinuousAt (fun ε : ℂ => 1 - ε) 0 := continuousAt_const.sub i0
    have t1 := (continuousAt_const (y := regCoef i x)).mul ((g1.mul g2).neg.mul g3)
    have t2 := (i1.mul (((continuousAt_const (y := -(((1 - x) ^ 2 : ℝ) : ℂ))).mul g4).sub (i0.mul g5))).sub ((i0.pow 3).mul g6)
    exact (hN.mul continuousAt_const).mul (t1.mul t2)
  have c2 : ContinuousAt F2 0 := by
    have g1 : ContinuousAt (fun ε : ℂ => Gamma (ε + 1)) 0 := gG (by fun_prop) (by simp)
    have g2 : ContinuousAt (fun ε : ℂ => ∫ y, subF x ε y) 0 := (dominated_subF hx hx1).analyticAt.continuousAt
    have g3 : ContinuousAt (wI x) 0 := (dominated_wP_one hx hx1.le).analyticAt.continuousAt
    have g4 := pw hx'
    have i0 : ContinuousAt (fun ε : ℂ => ε) 0 := continuousAt_id
    have t1 := (i0.mul g2).sub (g4.mul ((continuousAt_const (y := (((1 - x) ^ 2 : ℝ) : ℂ))).mul g3))
    exact hN.mul ((continuousAt_const (y := regCoef i x)).mul (g1.mul t1))
  obtain ⟨r1, hr1, C1, hC1, h1⟩ := bdd_near c1
  obtain ⟨r2, hr2, C2, hC2, h2⟩ := bdd_near c2
  refine ⟨min (min r1 r2) (1 / 4), by positivity, C1 + C2, by positivity, fun δ hδ Q hQ ε hε hεr => ?_⟩
  have e1 : ‖ε‖ ≤ r1 := hεr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ‖ε‖ ≤ r2 := hεr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ‖ε‖ ≤ 1 / 4 := hεr.trans (min_le_right _ _)
  have hQ0 : 0 < Q := by linarith
  have hε0 : ε ≠ 0 := norm_pos_iff.1 (hδ.trans_le hε)
  have h12 : (1 - 2 * ε : ℂ) ≠ 0 := fun h => by
    have : ε = 1 / 2 := by linear_combination -h / 2
    rw [this] at e3; norm_num at e3
  have k1 : vtxT e i x Q ε = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * F1 ε / ε ^ 2 := by
    simp only [F1]
    unfold vtxT
    rw [vtxI_scale hx hx1 hQ0]
    unfold vtxI
    field_simp
  have k2 : vtxUR e i x ε = F2 ε / ε ^ 2 := by
    simp only [F2]
    unfold vtxUR
    rw [Gamma_add_one _ hε0]
    field_simp
    ring
  have hp : ‖((Q ^ 2 : ℝ) : ℂ) ^ (-ε)‖ ≤ Q := by
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.rpow_two, ← Real.rpow_mul hQ0.le]
    refine (Real.rpow_le_rpow_of_exponent_le hQ ?_).trans_eq (Real.rpow_one _)
    have := (abs_le.1 (abs_re_le_norm ε)).1
    rw [neg_re]; linarith
  have hd : (‖ε‖ ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le hε 2)
  rw [k1, k2, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, norm_mul, norm_inv, norm_pow]
  calc _ ≤ (Q * C1 + C2) * (δ ^ 2)⁻¹ := by
        refine mul_le_mul ((norm_add_le _ _).trans (add_le_add ?_ (h2 ε e2))) hd (by positivity) (by positivity)
        rw [norm_mul]; exact mul_le_mul hp (h1 ε e1) (norm_nonneg _) hQ0.le
    _ ≤ (Q * C1 + Q * C2) * (δ ^ 2)⁻¹ := by gcongr; exact le_mul_of_one_le_left hC2 hQ
    _ = _ := by ring

/-- **[P5.V.1.X11.9] Growth of the real cut minus its region terms:** for `δ ≤ |ε| ≤ r` at most `C_δ Q^M`, with one `M`. -/
theorem vtxDR_grow (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ M : ℝ,
    ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ ε : ℂ, δ ≤ ‖ε‖ → ‖ε‖ ≤ r → ‖vtxDR nf f e i x Q ε‖ ≤ C * Q ^ M := by
  obtain ⟨r1, hr1, C1, k, hC1, h1⟩ := real_grow nf f e i hx hx1
  obtain ⟨r2, hr2, C2, hC2, h2⟩ := region_grow e i hx hx1
  refine ⟨min r1 r2, by positivity, ((k + 1 : ℕ) : ℝ), fun δ hδ => ⟨C1 / δ + C1 + C2 / δ ^ 2, ?_⟩⟩
  filter_upwards [h1, eventually_ge_atTop 1] with Q q1 hQ ε hε hεr
  obtain ⟨a1, a2⟩ := q1 ε (hεr.trans (min_le_left _ _))
  have a3 := h2 δ hδ Q hQ ε hε (hεr.trans (min_le_right _ _))
  have hQ0 : 0 < Q := by linarith
  have p1 : Q ^ k ≤ Q ^ (k + 1) := pow_le_pow_right₀ hQ (Nat.le_succ k)
  have p2 : Q ≤ Q ^ (k + 1) := by simpa using pow_le_pow_right₀ hQ (Nat.le_add_left 1 k)
  rw [Real.rpow_natCast]
  unfold vtxDR
  have b1 : ‖-(realJet nf f e i x Q ε / ε)‖ ≤ C1 / δ * Q ^ (k + 1) := by
    rw [norm_neg, norm_div]
    calc _ ≤ C1 * Q ^ k / δ := div_le_div₀ (by positivity) a1 hδ hε
      _ = C1 / δ * Q ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p1 (by positivity)
  have b2 := a2.trans (mul_le_mul_of_nonneg_left p1 hC1)
  have b3 := a3.trans (mul_le_mul_of_nonneg_left p2 (by positivity))
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3).trans (le_of_eq (by ring)))

end DISFact.NonVac
