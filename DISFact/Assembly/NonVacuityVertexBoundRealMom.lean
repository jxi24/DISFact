import DISFact.Assembly.NonVacuityVertexBoundRealMet

/-!
# [P5.V.1.X11] The momenta mode of the exact real cut on `Re ε = -δ`

The leading terms of its four numerators cancel, so it is at most `(q⁻)^{δ-1}` times `q⁻` times its coefficient.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.25] The numerator of the momenta mode is `O(q² K⁺)`:** the terms of order `q³` and `q² x` cancel. -/
theorem mom_num {x q c v K M s : ℝ} (B : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hx : 0 < x) (hx1 : x ≤ 1) (hq : 1 ≤ q) (hK : 0 < K) (hK1 : K ≤ 1)
    (c0 : 0 ≤ c) (hc : c ≤ K) (v0 : 0 ≤ v) (hv : v ≤ q) (M0 : 0 ≤ M) (hM : M ≤ q) (s0 : 0 ≤ s) (hs : s ≤ 2 * K * M) :
    ‖realNum 1 (1 / 2) x q 0 B ε (c, (v, (K, (M, s))))‖ ≤ ‖B‖ * (20 * q ^ 2 * K) := by
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = c / K := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = s / (2 * K) := ⟨_, rfl⟩
  have ec : c = K * c1 := by rw [hc1]; field_simp
  have es : s = 2 * K * s1 := by rw [hs1]; field_simp
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  have c11 : c1 ≤ 1 := by rw [hc1, div_le_one hK]; exact hc
  have s10 : 0 ≤ s1 := by rw [hs1]; positivity
  have s11 : s1 ≤ q := by rw [hs1, div_le_iff₀ (by positivity)]; nlinarith
  have q0 : 0 < q := by linarith
  have t : ∀ {a b A B' : ℝ}, 0 ≤ A → |a| ≤ A → |b| ≤ B' → |a * b| ≤ A * B' := fun h0 h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) h0
  have ab : ∀ {a A : ℝ}, 0 ≤ a → a ≤ A → |a| ≤ A := fun h1 h2 => by rwa [abs_of_nonneg h1]
  have q2 : q ≤ q ^ 2 := by nlinarith
  have xv : x * v ≤ q := by nlinarith
  have qc : q * c ≤ q := by nlinarith
  have hD : |x * v - q * c| ≤ q := abs_le.2 ⟨by linarith [mul_nonneg hx.le v0], by linarith [mul_nonneg q0.le c0]⟩
  have hvq : |v - q| ≤ q := abs_le.2 ⟨by linarith, by linarith⟩
  have hcx : |c + x| ≤ 2 := ab (by linarith) (by linarith)
  have hP : |v - q + (c + x) / 2| ≤ q := abs_le.2 ⟨by linarith, by linarith⟩
  have hks : |K * s1 - K * q + x * M| ≤ 2 * q := by
    have h1 : K * s1 ≤ q := by nlinarith
    have h2 : K * q ≤ q := by nlinarith
    have h3 : x * M ≤ q := by nlinarith
    exact abs_le.2 ⟨by linarith [mul_nonneg hK.le s10, mul_nonneg hx.le M0], by linarith [mul_nonneg hK.le q0.le]⟩
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = -((x * v - q * c) / 4) - M * v * c1 / 2 - M * (c1 * (c + x)) / 4 + (v + c / 2) * (v - q) / 2 + s1 * (c + x) / 4 +
    (s1 - q) * v / 2 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2, e2 = (x * v - q * c) / 4 + M * (v - q + (c + x) / 2) * c1 / 2 - (v - q + (c + x) / 2) * v / 2 -
    (K * s1 - K * q + x * M) * c1 / 4 - s1 * (v - q) / 2 := ⟨_, rfl⟩
  have key : realNum 1 (1 / 2) x q 0 B ε (c, (v, (K, (M, s)))) = B * ((K : ℂ) * (e1 + ε * e2)) := by
    unfold realNum
    simp only [Fin.sum_univ_six, realCoef, realN, lkD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [he1, he2, ec, es]
    push_cast
    ring
  have b1 : |e1| ≤ 4 * q ^ 2 := by
    have a2 := t (B' := 1) (by positivity) (t (B' := q) q0.le (ab M0 hM) (ab v0 hv)) (ab c10 c11)
    have a3 := t (B' := 1 * 2) q0.le (ab M0 hM) (t zero_le_one (ab c10 c11) hcx)
    have a4 := t (A := 2 * q) (B' := q) (by positivity) (ab (by linarith) (by linarith : v + c / 2 ≤ 2 * q)) hvq
    have a5 := t (B' := 2) q0.le (ab s10 s11) hcx
    have a6 := t (A := q) (B' := q) q0.le (abs_le.2 ⟨by linarith, by linarith⟩ : |s1 - q| ≤ q) (ab v0 hv)
    rw [abs_le] at hD a2 a3 a4 a5 a6 ⊢
    rw [he1]
    constructor <;> linarith [hD.1, hD.2]
  have b2 : |e2| ≤ 4 * q ^ 2 := by
    have a2 := t (B' := 1) (by positivity) (t (B' := q) q0.le (ab M0 hM) hP) (ab c10 c11)
    have a3 := t (B' := q) q0.le hP (ab v0 hv)
    have a4 := t (B' := 1) (by positivity) hks (ab c10 c11)
    have a5 := t (B' := q) q0.le (ab s10 s11) hvq
    rw [abs_le] at hD a2 a3 a4 a5 ⊢
    rw [he2]
    constructor <;> linarith [hD.1, hD.2]
  rw [key, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hK.le]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h3 : ‖(e1 : ℂ) + ε * e2‖ ≤ 4 * q ^ 2 + 1 / 4 * (4 * q ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_real]; exact b1
    · rw [norm_mul, norm_real]; exact mul_le_mul hε b2 (norm_nonneg _) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h3 hK.le, mul_pos hK (by positivity : 0 < q ^ 2)]

/-- **[P5.V.1.X11.h35]** The weight `(1-y)^{δ-1}`. -/
theorem kpow_refl {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (fun y : ℝ => (1 - y) ^ (δ - 1)) (Ioo 0 1) ∧
    ∫ y in Ioo (0 : ℝ) 1, (1 - y) ^ (δ - 1) = 1 / δ := by
  obtain ⟨k1, k2⟩ := kpow_int hδ
  have i1 : IntervalIntegrable (fun k : ℝ => k ^ (δ - 1)) volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 k1
  have i2 := (i1.comp_sub_left 1).symm
  simp only [sub_zero, sub_self] at i2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 i2, ?_⟩
  rw [← k2, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_sub_left (fun k : ℝ => k ^ (δ - 1)) 1]
  simp

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.26]** The momenta mode at fixed `k` and `K²`, integrated over the directions of the gluon. -/
theorem mom_pt (nf : ℕ) (f : Fin nf) {x q δ : ℝ} (B : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) (hδ : 0 < δ) (hx : 0 < x) (hq : 1 ≤ q)
    (p : LF.Momentum) {σ : ℝ} (hσ : 0 < σ) (hX : 0 < p.1 - x) :
    ‖∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x q ε (p, (y, (σ, θ))) *
      polA (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q p y σ θ‖ ≤
      10 * q * ‖B‖ * (Real.pi / δ) * (gk p.1 * bW (polU x q p σ, p.2) * (2 * (p.1 - x) * σ) ^ (δ - 1)) := by
  have q0 : 0 < q := by linarith
  have g0 := gk_props.1 p.1
  have b0 : 0 ≤ bW (polU x q p σ, p.2) := by
    rcases le_or_gt 0 (polU x q p σ) with h | h
    · exact (bW_zero (z := (polU x q p σ, p.2)) h).ge
    · exact (bW_div (z := (polU x q p σ, p.2)) h).1
  obtain ⟨R, hR⟩ : ∃ R, R = gk p.1 * bW (polU x q p σ, p.2) * (2 * (p.1 - x) * σ) ^ (δ - 1) := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; have := g0.1; positivity
  rw [← hR]
  obtain ⟨k1, k2⟩ := kpow_refl hδ
  have hpt : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ‖polW x q ε (p, (y, (σ, θ))) *
      polA (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q p y σ θ‖ ≤ 10 * q * ‖B‖ * R * (1 - y) ^ (δ - 1) := fun y hy θ hθ => by
    have hy1 : 0 < 1 - y := sub_pos.2 hy.2
    have y1 : 0 ≤ (1 - y) ^ (δ - 1) := Real.rpow_nonneg hy1.le _
    by_cases h : p.1 < 1 ∧ polU x q p σ < 0
    swap
    · unfold polA; rw [polG_zero (struckDens_edge nf f) h, zero_mul, mul_zero, norm_zero]; positivity
    obtain ⟨m1, -, m3⟩ := polPt_mem hx q0 hX h.1 hy hσ.le θ h.2
    obtain ⟨c, hc⟩ : ∃ c, c = polPt x p y σ θ := ⟨_, rfl⟩
    rw [← hc] at m1 m3
    obtain ⟨⟨a0, a1⟩, ⟨v0, v1⟩, -, ⟨M0, M1⟩, ⟨s0, -⟩⟩ := m1
    have e1 : c.1 = (1 - y) * (p.1 - x) := by rw [hc]; rfl
    have e3 : c.2.2.1 = p.1 - x := by rw [hc]; rfl
    have e4 : c.2.2.2.2 ≤ 2 * (p.1 - x) * c.2.2.2.1 := by
      have h4 : c.2.2.2.1 = (2 * (p.1 - x) * σ + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) := by rw [hc]; rfl
      have h5 : c.2.2.2.2 = 2 * (p.1 - x) * σ := by rw [hc]; rfl
      rw [h4, h5, mul_div_cancel₀ _ (by positivity)]; linarith [sq_nonneg ‖p.2‖]
    have hN : ‖realNum 1 (1 / 2) x q 0 B ε c‖ ≤ ‖B‖ * (20 * q ^ 2 * (p.1 - x)) := by
      have := mom_num (x := x) (q := q) (c := c.1) (v := c.2.1) (K := p.1 - x) (M := c.2.2.2.1) (s := c.2.2.2.2) B hε hx (by linarith [h.1]) hq hX
        (by linarith [h.1]) a0 (by rw [e1]; nlinarith [hy.1]) v0 v1 M0 M1 s0 e4
      rw [← e3] at this ⊢; exact this
    have hS : 2 * ((1 - y) * (p.1 - x)) * q ≤ |realS x q c| := by
      have : realS x q c = -(2 * (x * (q - c.2.1) + (1 - y) * (p.1 - x) * q)) := by unfold realS lkS; rw [e1]; ring
      rw [this, abs_neg]
      refine le_trans ?_ (le_abs_self _)
      nlinarith [mul_nonneg hx.le (sub_nonneg.2 v1)]
    have hA : ‖polA (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q p y σ θ‖ ≤ gk p.1 * bW (polU x q p σ, p.2) * (10 * q * ‖B‖ * (1 - y)⁻¹) := by
      unfold polA
      rw [edgeDens_weight, ← hc, norm_mul, norm_mul, norm_inv, norm_real, norm_real, Real.norm_of_nonneg (mul_nonneg g0.1 b0), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg g0.1 b0)
      calc _ ≤ (2 * ((1 - y) * (p.1 - x)) * q)⁻¹ * (‖B‖ * (20 * q ^ 2 * (p.1 - x))) :=
            mul_le_mul (inv_anti₀ (by positivity) hS) hN (norm_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    have hs := Real.sin_pos_of_mem_Ioo hθ
    have w1 : ‖polX x ε p‖ = (2 * (p.1 - x)) ^ (δ - 1) := by
      unfold polX
      rw [ite_eq_left hX, norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, neg_re, hεδ, neg_neg, one_re]
    have w2 : ‖polS q ε σ‖ ≤ σ ^ (δ - 1) := by
      unfold polS
      by_cases h : σ ∈ Ioo (0 : ℝ) q
      · rw [indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos hσ, sub_re, neg_re, hεδ, neg_neg, one_re]
      · rw [indicator_of_notMem h, norm_zero]; positivity
    have w3 : ‖((y * (1 - y) : ℝ) : ℂ) ^ (-ε)‖ ≤ (1 - y) ^ δ := by
      rw [norm_cpow_eq_rpow_re_of_pos (mul_pos hy.1 hy1), neg_re, hεδ, neg_neg]
      exact Real.rpow_le_rpow (mul_pos hy.1 hy1).le (by nlinarith [hy.2]) hδ.le
    have w4 : ‖((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos hs]
      refine Real.rpow_le_one hs.le (Real.sin_le_one θ) ?_
      simp [hεδ, hδ.le]
    have w5 : (1 - y) ^ δ * (1 - y)⁻¹ = (1 - y) ^ (δ - 1) := by rw [Real.rpow_sub_one hy1.ne', div_eq_mul_inv]
    have w6 : (2 * (p.1 - x)) ^ (δ - 1) * σ ^ (δ - 1) = (2 * (p.1 - x) * σ) ^ (δ - 1) := (Real.mul_rpow (by positivity) hσ.le).symm
    have r1 : 0 ≤ (1 - y) ^ δ := by positivity
    have r2 : 0 ≤ (2 * (p.1 - x)) ^ (δ - 1) := by positivity
    have r3 : 0 ≤ σ ^ (δ - 1) := by positivity
    rw [norm_mul]
    unfold polW
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, w1]
    calc _ ≤ (2 * (p.1 - x)) ^ (δ - 1) * ((1 - y) ^ δ * (σ ^ (δ - 1) * 1)) * (gk p.1 * bW (polU x q p σ, p.2) * (10 * q * ‖B‖ * (1 - y)⁻¹)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul w3 (mul_le_mul w2 w4 (norm_nonneg _) r3) (by positivity) r1) r2) hA (norm_nonneg _)
            (by positivity)
      _ = 10 * q * ‖B‖ * (gk p.1 * bW (polU x q p σ, p.2) * ((2 * (p.1 - x)) ^ (δ - 1) * σ ^ (δ - 1))) * ((1 - y) ^ δ * (1 - y)⁻¹) := by ring
      _ = _ := by rw [w5, w6, hR]
  refine (norm_integral_le_of_norm_le (k1.const_mul (10 * q * ‖B‖ * R * Real.pi)) ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)).trans
    (le_of_eq ?_)
  · have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) Real.pi) (by simp) (hpt y hy)
    refine h.trans (le_of_eq ?_)
    simp [Real.pi_pos.le]; ring
  · rw [integral_const_mul, k2]; ring

/-- **[P5.V.1.X11.27]** The change of variables of [P5.V.1.X9.30] for a general integrable function. -/
theorem subst_outer (x q : ℝ) {J : LF.Momentum × ℝ → ℂ} (hJ : Integrable J) :
    Integrable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => J ((x + w.2, w.1.2), w.1.1 + (q - ‖w.1.2‖ ^ 2 / (2 * w.2)))) ∧
      ∫ w, J w = ∫ w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ, J ((x + w.2, w.1.2), w.1.1 + (q - ‖w.1.2‖ ^ 2 / (2 * w.2))) := by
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
  refine ⟨he.integrable_comp_of_integrable hJ, ?_⟩
  have h := integral_map (μ := volume) he.measurable.aemeasurable (f := J) (by rw [he.map_eq]; exact hJ.1)
  rw [he.map_eq] at h
  exact h

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.h36]** The `K⁺` integral of the momenta mode at fixed `(k⁻, k_T)`. -/
theorem mom_fixed {x q δ c : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hq : 1 ≤ q) (c0 : 0 ≤ c) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (hT : 0 < ‖z.2‖ ^ 2)
    {J : ℝ → ℂ} (hx : 0 < x) (hpt : ∀ K : ℝ, ‖J K‖ ≤ if 0 < K ∧ 0 < 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 then
      c * (gk (x + K) * bW z * (2 * K * (z.1 + q) - ‖z.2‖ ^ 2) ^ (δ - 1)) else 0) :
    ‖∫ K, J K‖ ≤ c * (6 * (1 / δ)) * (q ^ (δ - 1) * (2 * Real.exp 1)) * domZ δ z := by
  have q0 : 0 < q := by linarith
  obtain ⟨T, hTe⟩ : ∃ T, T = ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = z.1 + q := ⟨_, rfl⟩
  rw [← hTe, ← hMe] at hpt
  have dz : 0 ≤ domZ δ z := by unfold domZ; positivity
  have qd : 0 ≤ q ^ (δ - 1) := by positivity
  have rhs0 : 0 ≤ c * (6 * (1 / δ)) * (q ^ (δ - 1) * (2 * Real.exp 1)) * domZ δ z := by positivity
  rcases le_or_gt 0 z.1 with hz | hz
  · have : ∀ K : ℝ, J K = 0 := fun K => by
      have h := hpt K
      rw [bW_zero hz] at h
      simpa using h
    simp only [this, integral_zero, norm_zero]; exact rhs0
  obtain ⟨b0, -, b2⟩ := bW_div hz
  rw [← hTe] at hT
  by_cases hgood : 0 < M ∧ T < 2 * M
  swap
  · have : ∀ K : ℝ, J K = 0 := fun K => by
      refine norm_le_zero_iff.1 ((hpt K).trans ?_)
      split_ifs with h
      swap; · exact le_rfl
      have hM : 0 < M := by
        by_contra h'
        nlinarith [mul_nonpos_of_nonneg_of_nonpos h.1.le (not_lt.1 h'), h.2]
      have hK1 : 1 < K := by
        by_contra h'
        exact hgood ⟨hM, by nlinarith [not_lt.1 h', h.2]⟩
      have : gk (x + K) = 0 := by unfold gk; rw [ite_eq_right fun h => by linarith [h.2]]
      rw [this]; simp
    simp only [this, integral_zero, norm_zero]; exact rhs0
  obtain ⟨hM, hTM⟩ := hgood
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = T / (2 * M) := ⟨_, rfl⟩
  have K01 : K0 ≤ 1 := by rw [hK0, div_le_one (by positivity)]; exact hTM.le
  have K00 : 0 < K0 := by rw [hK0]; positivity
  obtain ⟨n1, n2⟩ := integral_edge_pow (s := 1 - δ) K01 (by linarith)
  have hpt2 : ∀ K : ℝ, ‖J K‖ ≤ c * (6 * bW z * (2 * M) ^ (δ - 1)) *
      (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K := fun K => by
    refine (hpt K).trans ?_
    have r0 : 0 ≤ (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K :=
      indicator_nonneg (fun (t : ℝ) (ht : t ∈ Ioo K0 1) => Real.rpow_nonneg (sub_pos.2 ht.1).le _) _
    split_ifs with h
    swap; · positivity
    by_cases hxK : x + K ≤ 1
    swap
    · have : gk (x + K) = 0 := by unfold gk; rw [ite_eq_right fun h => hxK h.2]
      rw [this, zero_mul, zero_mul, mul_zero]; positivity
    have hKm : K ∈ Ioo K0 1 := ⟨by rw [hK0, div_lt_iff₀ (by positivity)]; linarith [h.2], by linarith⟩
    rw [indicator_of_mem hKm, show 2 * K * M - T = 2 * M * (K - K0) by rw [hK0]; field_simp, Real.mul_rpow (by positivity) (sub_pos.2 hKm.1).le,
      show -(1 - δ) = δ - 1 by ring]
    have k0 : 0 ≤ (K - K0) ^ (δ - 1) := Real.rpow_nonneg (sub_pos.2 hKm.1).le _
    have g1 := gk_props.1 (x + K)
    calc _ ≤ c * (6 * bW z * ((2 * M) ^ (δ - 1) * (K - K0) ^ (δ - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g1.2 b0) (by positivity)) c0
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (n1.const_mul _) (Eventually.of_forall hpt2)).trans ?_
  rw [integral_const_mul, n2, show 1 - (1 - δ) = δ by ring]
  have h1 : (1 - K0) ^ δ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hδ.le
  have h3 : 0 ≤ (1 - K0) ^ δ := Real.rpow_nonneg (by linarith) _
  -- the power of `2M`
  have hu0 : 0 < |z.1| := abs_pos.2 hz.ne
  have T0 : 0 ≤ T ^ (δ - 1) := by positivity
  have h2 : (2 * M) ^ (δ - 1) ≤ q ^ (δ - 1) * (1 + 2 * |z.1| * T ^ (δ - 1)) := by
    rcases le_total (|z.1|) (q / 2) with h | h
    · have hMq : q ≤ 2 * M := by rw [hMe]; rw [abs_of_neg hz] at h; linarith
      refine (Real.rpow_le_rpow_of_nonpos q0 hMq (by linarith)).trans ?_
      exact le_mul_of_one_le_right qd (le_add_of_nonneg_right (by positivity))
    · refine (Real.rpow_le_rpow_of_nonpos hT hTM.le (by linarith)).trans ?_
      have h4 : 1 ≤ q ^ (δ - 1) * (2 * |z.1|) := by
        have h5 : 1 ≤ q ^ δ := Real.one_le_rpow hq hδ.le
        rw [Real.rpow_sub_one q0.ne', div_mul_eq_mul_div, le_div_iff₀ q0]
        nlinarith
      calc T ^ (δ - 1) = 1 * T ^ (δ - 1) := (one_mul _).symm
        _ ≤ q ^ (δ - 1) * (2 * |z.1|) * T ^ (δ - 1) := mul_le_mul_of_nonneg_right h4 T0
        _ ≤ q ^ (δ - 1) * (1 + 2 * |z.1| * T ^ (δ - 1)) := by linarith [qd]
  have h6 : bW z * (1 + 2 * |z.1| * T ^ (δ - 1)) ≤ 2 * Real.exp 1 * domZ δ z := by
    have w := weight_exp 1 z
    rw [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at w
    have w1 : (1 + |z.1| + ‖z.2‖ ^ 2) * bW z ≤ _ := (mul_le_mul_of_nonneg_left b2 (by positivity)).trans w
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2) := ⟨_, rfl⟩
    rw [← hE] at w1
    have E0 : 0 < E := by rw [hE]; positivity
    have hdom : domZ δ z = E * (1 + T ^ (δ - 1)) := by rw [hE, hTe]; unfold domZ; ring
    have p1 : bW z ≤ Real.exp 1 * E := by nlinarith [mul_nonneg hu0.le b0, mul_nonneg (sq_nonneg ‖z.2‖) b0]
    have p2 : |z.1| * bW z ≤ Real.exp 1 * E := by nlinarith [mul_nonneg (sq_nonneg ‖z.2‖) b0]
    have p3 : 0 ≤ Real.exp 1 * E := by positivity
    rw [hdom]
    calc _ = bW z + 2 * (|z.1| * bW z) * T ^ (δ - 1) := by ring
      _ ≤ Real.exp 1 * E + 2 * (Real.exp 1 * E) * T ^ (δ - 1) := by gcongr
      _ ≤ _ := by nlinarith
  calc _ ≤ c * (6 * bW z * (q ^ (δ - 1) * (1 + 2 * |z.1| * T ^ (δ - 1)))) * (1 / δ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) c0) (div_le_div_of_nonneg_right h1 hδ.le)
          (by positivity) (by positivity)
    _ = c * (6 * (1 / δ)) * q ^ (δ - 1) * (bW z * (1 + 2 * |z.1| * T ^ (δ - 1))) := by ring
    _ ≤ c * (6 * (1 / δ)) * q ^ (δ - 1) * (2 * Real.exp 1 * domZ δ z) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by ring

/-- **[P5.V.1.X11.h37]** An integral in the variables `(k, y, σ, θ)`, bounded through its sections at fixed `(k⁻, k_T)`. -/
theorem polMu_outer (x q : ℝ) {F : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℂ} (hF : Integrable F polMu) {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Integrable g)
    (hb : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), 0 < ‖z.2‖ ^ 2 → ∀ J : ℝ → ℂ, (∀ K σ : ℝ, σ = z.1 + (q - ‖z.2‖ ^ 2 / (2 * K)) →
      J K = if 0 < σ then ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, F ((x + K, z.2), (y, (σ, θ))) else 0) → ‖∫ K, J K‖ ≤ g z) :
    ‖∫ v, F v ∂polMu‖ ≤ ∫ z, g z := by
  obtain ⟨J0, hJ0⟩ : ∃ J0 : LF.Momentum × ℝ → ℂ, J0 = fun w => ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, F (w.1, (y, (w.2, θ))) := ⟨_, rfl⟩
  have hS : MeasurableSet ((univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
  have hm : (volume : Measure LF.Momentum).prod ((volume : Measure ℝ).restrict (Ioi 0)) =
      (volume : Measure (LF.Momentum × ℝ)).restrict (univ ×ˢ Ioi 0) := by
    rw [Measure.volume_eq_prod LF.Momentum ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  have j1 : Integrable J0 ((volume : Measure LF.Momentum).prod ((volume : Measure ℝ).restrict (Ioi 0))) := by rw [hJ0]; exact integrable_partial hF
  have hJi : Integrable ((univ ×ˢ Ioi (0 : ℝ)).indicator J0) := by
    refine (integrable_indicator_iff hS).2 ?_
    rw [IntegrableOn, ← hm]; exact j1
  have e2 : ∫ v, F v ∂polMu = ∫ w, (univ ×ˢ Ioi (0 : ℝ)).indicator J0 w := by
    rw [integral_indicator hS, ← hm, integral_prod _ j1, hJ0]
    unfold polMu at hF ⊢
    rw [integral_prod _ hF]
    refine integral_congr_ae (hF.prod_right_ae.mono fun p hp => ?_)
    beta_reduce
    rw [integral_swap3 hp]
  obtain ⟨s1, s2⟩ := subst_outer x q hJi
  rw [e2, s2]
  rw [Measure.volume_eq_prod (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ] at s1 ⊢
  rw [integral_prod _ s1]
  have hae : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin 2), 0 < ‖z.2‖ ^ 2 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.quasiMeasurePreserving_snd.ae (p := fun v : EuclideanSpace ℝ (Fin 2) => v ≠ 0) (Measure.ae_ne volume 0)).mono fun z hz => ?_
    have := norm_pos_iff.2 hz
    positivity
  refine norm_integral_le_of_norm_le hg (hae.mono fun z hT => hb z hT _ fun K σ hσ => ?_)
  dsimp only
  rw [← hσ]
  by_cases h : 0 < σ
  · rw [ite_eq_left h, indicator_of_mem (show ((x + K, z.2), σ) ∈ (univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, h⟩), hJ0]
  · rw [ite_eq_right h, indicator_of_notMem (fun h' : ((x + K, z.2), σ) ∈ (univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ) => h h'.2)]

/-- **[P5.V.1.X11.h38]** The section of the momenta mode at fixed `(k⁻, k_T)` as a function of `K⁺`. -/
theorem mom_sect (nf : ℕ) (f : Fin nf) {x q δ : ℝ} (B : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) (hδ : 0 < δ) (hx : 0 < x) (hq : 1 ≤ q)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) {K σ : ℝ} (hσ : σ = z.1 + (q - ‖z.2‖ ^ 2 / (2 * K))) :
    ‖if 0 < σ then ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x q ε ((x + K, z.2), (y, (σ, θ))) *
        polA (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q (x + K, z.2) y σ θ else 0‖ ≤
      if 0 < K ∧ 0 < 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 then
        10 * q * ‖B‖ * (Real.pi / δ) * (gk (x + K) * bW z * (2 * K * (z.1 + q) - ‖z.2‖ ^ 2) ^ (δ - 1)) else 0 := by
  by_cases h : 0 < σ
  swap
  · have hno : ¬(0 < K ∧ 0 < 2 * K * (z.1 + q) - ‖z.2‖ ^ 2) := fun h2 => h (by
      rw [hσ, show z.1 + (q - ‖z.2‖ ^ 2 / (2 * K)) = (2 * K * (z.1 + q) - ‖z.2‖ ^ 2) / (2 * K) by have := h2.1.ne'; field_simp; ring]
      exact div_pos h2.2 (by linarith [h2.1]))
    rw [ite_eq_right h, norm_zero, ite_eq_right hno]
  rw [ite_eq_left h]
  by_cases hK : 0 < K
  swap
  · have h0 : polX x ε (x + K, z.2) = 0 := by unfold polX; rw [ite_eq_right (by rw [add_sub_cancel_left]; exact hK)]
    rw [ite_eq_right fun h' : 0 < K ∧ 0 < 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 => hK h'.1]
    simp only [polW, h0, zero_mul, integral_zero, norm_zero, le_refl]
  have e5 : 2 * K * σ = 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 := by rw [hσ]; field_simp; ring
  have hs : 0 < 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 := by rw [← e5]; positivity
  have h5 := mom_pt nf f B hε hεδ hδ hx hq (x + K, z.2) h (by rw [add_sub_cancel_left]; exact hK)
  have hu : polU x q (x + K, z.2) σ = z.1 := by
    unfold polU; simp only [add_sub_cancel_left]; rw [hσ]; field_simp; ring
  rw [hu, add_sub_cancel_left, e5] at h5
  rw [ite_eq_left ⟨hK, hs⟩]
  exact h5

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.28] The momenta mode on `Re ε = -δ`** is at most its coefficient times `q⁻ (q⁻)^{δ-1}`. -/
theorem mom_bound (nf : ℕ) (f : Fin nf) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x q : ℝ) (B ε : ℂ), 0 < x → 1 ≤ q → ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
      ‖-((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q ε +
        realRest (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q ε‖ ≤ C * ‖B‖ * q * q ^ (δ - 1) := by
  have idom := integrable_domZ hδ
  have d0 : 0 ≤ ∫ z, domZ δ z := integral_nonneg fun z => by unfold domZ; positivity
  refine ⟨10 * (Real.pi / δ) * (6 * (1 / δ)) * (2 * Real.exp 1) * ∫ z, domZ δ z, by have := Real.pi_pos; positivity,
    fun x q B ε hx hq hε hεδ => ?_⟩
  have q0 : 0 < q := by linarith
  have hneg : ε.re < 0 := by linarith
  obtain ⟨i1, e1⟩ := real_unsub (struckDens_edge nf f) (by norm_num) hx q0
    (contDiff_realNum (Pp := 1) (Pm := 1 / 2) (x := x) (qm := q) 0 B ε).continuous hneg (by rw [hεδ, abs_neg, abs_of_pos hδ]; exact hδ1)
  rw [← e1]
  have c0 : 0 ≤ 10 * q * ‖B‖ * (Real.pi / δ) := by have := Real.pi_pos; positivity
  refine (polMu_outer x q i1 (idom.const_mul (10 * q * ‖B‖ * (Real.pi / δ) * (6 * (1 / δ)) * (q ^ (δ - 1) * (2 * Real.exp 1)))) fun z hT J hJ => ?_).trans
    (le_of_eq (by rw [integral_const_mul]; ring))
  refine mom_fixed hδ (by linarith) hq c0 z hT hx fun K => ?_
  rw [hJ K _ rfl]
  exact mom_sect nf f B hε hεδ hδ hx hq z rfl

end DISFact.NonVac
