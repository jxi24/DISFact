import DISFact.Assembly.NonVacuityLadderBoundInt

/-!
# [P5.V.1.L10.7] The two photon modes of the exact ladder cut against the region terms

`met_total`: metric mode minus region term is `O(1/Q)`. `mom_total`: the momentum mode is its leading term up to `O(Q^{3/2})`; its
coefficient is `O(1/Q²)`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory NonVacuityPdf

/-- **[P5.V.1.L10.7.a1]** The powers of `W` are absorbed by the weight. -/
theorem weight_bounds {z : LF.Momentum} (hz : z.1 < 0) :
    bW z * ((1 + |z.1| + ‖z.2‖ ^ 2) ^ 2 * (1 + (Real.sqrt |z.1|)⁻¹)) ≤ 8 * bD z ∧ bW z * (1 + |z.1| + ‖z.2‖ ^ 2) ≤ bD z := by
  obtain ⟨b0, -, b2, -⟩ := bW_bounds z
  have hu : 0 < |z.1| := abs_pos.2 hz.ne
  set a := |z.1| with ha
  set b := ‖z.2‖ ^ 2 with hb
  have b0' : 0 ≤ b := by positivity
  have hW : 1 + a + b ≤ 2 * Real.exp ((a + b) / 2) := by linarith [Real.add_one_le_exp ((a + b) / 2)]
  have hE : Real.exp ((a + b) / 2) ^ 2 = Real.exp a * Real.exp b := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hW2 : (1 + a + b) ^ 2 ≤ 4 * (Real.exp a * Real.exp b) := by
    calc (1 + a + b) ^ 2 ≤ (2 * Real.exp ((a + b) / 2)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, hE]; norm_num
  have hV : bW z * (Real.sqrt a)⁻¹ * (Real.exp a * Real.exp b) ≤ bD z := by
    have s0 : 0 < Real.sqrt a := Real.sqrt_pos.2 hu
    have h1 : spacelikeCutoff z.1 ^ 2 * (Real.sqrt a)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one s0]
      have c0 : 0 ≤ spacelikeCutoff z.1 := by unfold spacelikeCutoff; exact le_min zero_le_one (le_max_left _ _)
      have c1 : spacelikeCutoff z.1 ≤ 1 := min_le_left _ _
      have c2 : spacelikeCutoff z.1 ≤ a := by
        unfold spacelikeCutoff
        rw [ha, abs_of_neg hz, max_eq_right (by linarith)]; exact min_le_right _ _
      refine Real.le_sqrt_of_sq_le ?_
      calc (spacelikeCutoff z.1 ^ 2) ^ 2 = spacelikeCutoff z.1 ^ 3 * spacelikeCutoff z.1 := by ring
        _ ≤ 1 * a := by gcongr; exact pow_le_one₀ c0 c1
        _ = a := one_mul a
    have h2 : bW z * (Real.sqrt a)⁻¹ * (Real.exp a * Real.exp b) = (spacelikeCutoff z.1 ^ 2 * (Real.sqrt a)⁻¹) *
        ((Real.exp (-2 * a) * Real.exp a) * (Real.exp (-2 * b) * Real.exp b)) := by unfold bW edgeProf; ring
    have h3 : (Real.exp (-2 * a) * Real.exp a) * (Real.exp (-2 * b) * Real.exp b) = bD z := by
      unfold bD
      rw [← Real.exp_add, ← Real.exp_add, ← ha, ← hb]
      congr 2 <;> ring
    rw [h2, h3]
    exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) h1
  have V0 : 0 ≤ (Real.sqrt a)⁻¹ := by positivity
  constructor
  · calc bW z * ((1 + a + b) ^ 2 * (1 + (Real.sqrt a)⁻¹))
        ≤ bW z * (4 * (Real.exp a * Real.exp b) * (1 + (Real.sqrt a)⁻¹)) := by gcongr
      _ = 4 * (bW z * (Real.exp a * Real.exp b)) + 4 * (bW z * (Real.sqrt a)⁻¹ * (Real.exp a * Real.exp b)) := by ring
      _ ≤ _ := by linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ b0) b2
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (a + b)]

/-- **[P5.V.1.L10.7.a2]** The dominating function of the metric mode. -/
noncomputable def lD1 (w : LF.Momentum × ℝ) : ℝ := bD w.1 * (Ioo (0 : ℝ) 1).indicator (fun X => (X - 0) ^ (-(1 / 2) : ℝ)) w.2

/-- **[P5.V.1.L10.7.a3]** It is integrable. -/
theorem integrable_lD1 : Integrable lD1 ladMu1 :=
  integrable_bD.mul_prod (integral_edge_pow zero_le_one (by norm_num)).1.integrableOn

/-- **[P5.V.1.L10.7.a4]** The kinematic constants for `Q ≥ 2`. -/
theorem kin_large {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 2 ≤ Q) :
    x / 2 ≤ nx x Q ∧ nx x Q ≤ x ∧ 1 ≤ nq x Q ∧ Q ^ 2 = 2 * nx x Q * nq x Q ∧ x - nx x Q ≤ 1 / Q ^ 2 ∧
      (Real.sqrt (nq x Q))⁻¹ ≤ 2 * Q⁻¹ ∧ Real.sqrt (nq x Q) ≤ 2 / x * Q := by
  obtain ⟨n0, n1⟩ := nx_pos_le (Q := Q) hx
  have hQ0 : 0 < Q := by linarith
  obtain ⟨r1, -⟩ := nx_rel hx hQ0
  have hQ2 : 4 ≤ Q ^ 2 := by nlinarith
  have h3 : x * nx x Q ^ 2 ≤ x := mul_le_of_le_one_right hx.le (pow_le_one₀ n0.le (by linarith))
  have h1 : x - nx x Q ≤ x / Q ^ 2 := by rw [r1]; gcongr
  have h2 : x / Q ^ 2 ≤ x / 4 := by gcongr
  have h4 : x / 2 ≤ nx x Q := by linarith
  have e : Q ^ 2 = 2 * nx x Q * nq x Q := by unfold nq; field_simp
  have q1 : Q ^ 2 / 4 ≤ nq x Q := by
    have : 0 < nq x Q := by unfold nq; positivity
    nlinarith
  have q0 : 0 < nq x Q := by linarith
  refine ⟨h4, n1, by linarith, e, h1.trans (by gcongr), ?_, ?_⟩
  · have : Q / 2 ≤ Real.sqrt (nq x Q) := Real.le_sqrt_of_sq_le (by linarith)
    calc _ ≤ (Q / 2)⁻¹ := inv_anti₀ (by positivity) this
      _ = _ := by rw [inv_div]; ring
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : nq x Q ≤ Q ^ 2 / x := by rw [le_div_iff₀ hx]; nlinarith
    refine h5.trans ?_
    rw [mul_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ hx (by positivity)]
    nlinarith [mul_pos (pow_pos hQ0 2) hx, mul_pos (mul_pos (pow_pos hQ0 2) hx) (sub_pos.2 hx1)]

/-- **[P5.V.1.L10.7.a5]** The `k⁺` profile vanishes beyond `1`. -/
theorem gk_zero {t : ℝ} (h : 1 ≤ t) : gk t = 0 := by
  unfold gk
  split_ifs with h'
  · rw [le_antisymm h'.2 h]; norm_num
  · rfl

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L10.7.a] Metric mode minus region term**, and the size of the region term. -/
theorem met_total (nf : ℕ) (f : Fin nf) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ C, 0 ≤ C ∧ ∀ Q, 2 ≤ Q →
    |2 / Real.pi * (∫ t in ladSet (nq x Q), lF1 (nx x Q) (nq x Q) t ∂ladNu) -
        ∫ w, gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖ ∂ladMu1| ≤ C * Q⁻¹ ∧
      |∫ w, gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖ ∂ladMu1| ≤ C * Q := by
  set d := x / 2 with hd
  have d0 : 0 < d := by positivity
  obtain ⟨C₀, hC₀, hpt⟩ := met_point d0
  set I := ∫ w, lD1 w ∂ladMu1 with hI
  have hD0 : ∀ w, 0 ≤ lD1 w := fun w => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (indicator_nonneg (fun X hX => Real.rpow_nonneg (by linarith [hX.1]) _) _)
  have I0 : 0 ≤ I := integral_nonneg hD0
  set C₁ := 6 * C₀ + 420 / d ^ 5 with hC₁
  have C10 : 0 ≤ C₁ := by positivity
  have ae1 : ∀ᵐ w ∂ladMu1, 0 < ‖w.1.2‖ ∧ 0 < w.2 := by
    have h1 : ∀ᵐ w ∂ladMu1, 0 < ‖w.1.2‖ := Measure.quasiMeasurePreserving_fst.ae ae_kT
    have h2 : ∀ᵐ w ∂ladMu1, 0 < w.2 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h1, h2] with w a b using ⟨a, b⟩
  have hpow : ∀ X : ℝ, 0 < X → (X - 0) ^ (-(1 / 2) : ℝ) = (Real.sqrt X)⁻¹ := fun X hX => by
    rw [sub_zero, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
  -- passage from a bound with `W` to the dominating function
  have hdom : ∀ (w : LF.Momentum × ℝ) (A c : ℝ), 0 ≤ c → w.1.1 < 0 → 0 < w.2 → w.2 < 1 →
      |A| ≤ c * ((1 + |w.1.1| + ‖w.1.2‖ ^ 2) ^ 2 * (1 + (Real.sqrt |w.1.1|)⁻¹) * (Real.sqrt w.2)⁻¹) →
      |bW w.1 * A| ≤ 8 * c * lD1 w := by
    intro w A c hc hu hX hX1 hA
    obtain ⟨w1, -⟩ := weight_bounds hu
    have b0 := (bW_bounds w.1).1
    unfold lD1
    rw [indicator_of_mem (show w.2 ∈ Ioo (0 : ℝ) 1 from ⟨hX, hX1⟩), hpow _ hX, abs_mul, abs_of_nonneg b0]
    have s0 : 0 ≤ (Real.sqrt w.2)⁻¹ := by positivity
    calc bW w.1 * |A| ≤ bW w.1 * (c * ((1 + |w.1.1| + ‖w.1.2‖ ^ 2) ^ 2 * (1 + (Real.sqrt |w.1.1|)⁻¹) * (Real.sqrt w.2)⁻¹)) := by gcongr
      _ = c * (Real.sqrt w.2)⁻¹ * (bW w.1 * ((1 + |w.1.1| + ‖w.1.2‖ ^ 2) ^ 2 * (1 + (Real.sqrt |w.1.1|)⁻¹))) := by ring
      _ ≤ c * (Real.sqrt w.2)⁻¹ * (8 * bD w.1) := by gcongr
      _ = _ := by ring
  have hWle : ∀ (u m X : ℝ), 0 < X → X < 1 → (1 + |u| + m ^ 2) * (1 + (Real.sqrt |u|)⁻¹) ≤
      (1 + |u| + m ^ 2) ^ 2 * (1 + (Real.sqrt |u|)⁻¹) * (Real.sqrt X)⁻¹ := by
    intro u m X hX hX1
    have h1 : 1 ≤ (Real.sqrt X)⁻¹ := (one_le_inv₀ (Real.sqrt_pos.2 hX)).2 (Real.sqrt_le_one.2 hX1.le)
    have h2 : 1 ≤ 1 + |u| + m ^ 2 := by nlinarith [abs_nonneg u, sq_nonneg m]
    have h3 : 1 + |u| + m ^ 2 ≤ (1 + |u| + m ^ 2) ^ 2 := by nlinarith
    have h4 : 0 ≤ (1 + |u| + m ^ 2) ^ 2 * (1 + (Real.sqrt |u|)⁻¹) := by positivity
    calc _ ≤ (1 + |u| + m ^ 2) ^ 2 * (1 + (Real.sqrt |u|)⁻¹) := by gcongr
      _ ≤ _ := le_mul_of_one_le_right h4 h1
  -- region term
  have hreg : ∀ Q, 2 ≤ Q → ∀ᵐ w ∂ladMu1, ‖gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖‖ ≤
      8 * (120 / d ^ 4 * Q) * lD1 w := by
    intro Q hQ
    have hQ0 : 0 < Q := by linarith
    filter_upwards [ae1] with w hw
    have hnn : 0 ≤ 8 * (120 / d ^ 4 * Q) * lD1 w := mul_nonneg (by positivity) (hD0 w)
    by_cases hu : w.1.1 < 0
    swap
    · rw [bW_zero (not_lt.1 hu)]; simpa using hnn
    by_cases hk : x + w.2 < 1
    swap
    · rw [gk_zero (not_lt.1 hk)]; simpa using hnn
    have hX1 : w.2 < 1 := by linarith
    rw [show gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖ = bW w.1 * (gk (x + w.2) * lH Q x w.2 w.1.1 ‖w.1.2‖) by ring,
      Real.norm_eq_abs]
    refine hdom w _ _ (by positivity) hu hw.2 hX1 ?_
    have q1 : 1 ≤ Q ^ 2 / (2 * x) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hΛ := lH_log (m := ‖w.1.2‖) d0 (by linarith : d ≤ x) q1 (by field_simp : Q ^ 2 = 2 * x * (Q ^ 2 / (2 * x))) hw.2 hk.le hu
    have hH := lH_bound (m := ‖w.1.2‖) Q d0 (by linarith : d ≤ x) hx1.le hw.2 hu
    set Λ := 1 + |Real.log (Q ^ 2 * (x + w.2) ^ 2 / (x ^ 2 * lE x w.2 w.1.1 ‖w.1.2‖))|
    have Λ1 : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
    have sQ : Real.sqrt (Q ^ 2 / (2 * x)) ≤ Q / d := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), hd]
      nlinarith [mul_pos (pow_pos hQ0 2) hx, mul_pos (mul_pos (pow_pos hQ0 2) hx) (sub_pos.2 hx1)]
    have hW0 : 0 ≤ (1 + |w.1.1| + ‖w.1.2‖ ^ 2) * (1 + (Real.sqrt |w.1.1|)⁻¹) := by positivity
    have g0 := gk_props.1 (x + w.2)
    rw [abs_mul, abs_of_nonneg g0.1]
    calc gk (x + w.2) * |lH Q x w.2 w.1.1 ‖w.1.2‖| ≤ 6 * (2 * Λ / d ^ 2) := by
          refine mul_le_mul g0.2 (hH.trans ?_) (abs_nonneg _) (by norm_num)
          gcongr
          nlinarith [hw.2]
      _ ≤ 6 * (2 * (5 / d * (Q / d) * (1 + |w.1.1| + ‖w.1.2‖ ^ 2) * (1 + (Real.sqrt |w.1.1|)⁻¹)) / d ^ 2) := by
          gcongr
          exact hΛ.trans (by gcongr)
      _ = 60 / d ^ 4 * Q * ((1 + |w.1.1| + ‖w.1.2‖ ^ 2) * (1 + (Real.sqrt |w.1.1|)⁻¹)) := by field_simp; ring
      _ ≤ 120 / d ^ 4 * Q * ((1 + |w.1.1| + ‖w.1.2‖ ^ 2) * (1 + (Real.sqrt |w.1.1|)⁻¹)) := by gcongr; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWle _ _ _ hw.2 hX1) (by positivity)
  have hmeas : ∀ Q, Measurable fun w : LF.Momentum × ℝ => gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖ := fun Q => by
    have m1 : Measurable fun w : LF.Momentum × ℝ => gk (x + w.2) := gk_props.2.2.comp (by fun_prop)
    have m2 : Measurable fun w : LF.Momentum × ℝ => bW w.1 := bW_integrable.1.comp measurable_fst
    have m3 : Measurable fun w : LF.Momentum × ℝ => lH Q x w.2 w.1.1 ‖w.1.2‖ := by unfold lH lE; fun_prop
    exact (m1.mul m2).mul m3
  refine ⟨8 * (2 * C₁) * I + 8 * (120 / d ^ 4) * I, by positivity, fun Q hQ => ⟨?_, ?_⟩⟩
  swap
  · have h := norm_integral_le_of_norm_le (integrable_lD1.const_mul (8 * (120 / d ^ 4 * Q))) (hreg Q hQ)
    rw [integral_const_mul, Real.norm_eq_abs, ← hI] at h
    refine h.trans ?_
    have : 0 ≤ 8 * (2 * C₁) * I * Q := by positivity
    linarith
  have hQ0 : 0 < Q := by linarith
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := kin_large hx hx1 hQ
  have n0 : 0 < nx x Q := d0.trans_le n1
  have q0 : 0 < nq x Q := by linarith
  obtain ⟨i1, e1⟩ := exact_metric nf f n0 q0
  have i2 : Integrable (fun w : LF.Momentum × ℝ => gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖) ladMu1 :=
    (integrable_lD1.const_mul _).mono' (hmeas Q).aestronglyMeasurable (hreg Q hQ)
  rw [e1, ← integral_sub i1 i2]
  have hb : ∀ᵐ w ∂ladMu1, ‖gk (nx x Q + w.2) * bW w.1 * (if ‖w.1.2‖ ^ 2 < 2 * w.2 * (w.1.1 + nq x Q) then
      lK (nx x Q) (nq x Q) w.2 w.1.1 ‖w.1.2‖ else 0) - gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖‖ ≤
      8 * (C₁ * (2 * Q⁻¹)) * lD1 w := by
    filter_upwards [ae1] with w hw
    have hnn : 0 ≤ 8 * (C₁ * (2 * Q⁻¹)) * lD1 w := mul_nonneg (by positivity) (hD0 w)
    by_cases hu : w.1.1 < 0
    swap
    · rw [bW_zero (not_lt.1 hu)]; simpa using hnn
    by_cases hk : nx x Q + w.2 < 1
    swap
    · rw [gk_zero (not_lt.1 hk), gk_zero (by linarith [not_lt.1 hk])]; simpa using hnn
    have hX1 : w.2 < 1 := by linarith
    set K := (if ‖w.1.2‖ ^ 2 < 2 * w.2 * (w.1.1 + nq x Q) then lK (nx x Q) (nq x Q) w.2 w.1.1 ‖w.1.2‖ else 0) with hK
    have a1 := hpt (nx x Q) (nq x Q) Q w.2 w.1.1 ‖w.1.2‖ n1 n3 n4 hw.2 hk.le hu hw.1
    rw [← hK] at a1
    have a2 := lH_lip (m := ‖w.1.2‖) d0 n1 n2 hx1.le hQ0 hw.2 hX1.le hu
    have a3 := lH_log (m := ‖w.1.2‖) d0 n1 n3 n4 hw.2 hk.le hu
    rw [show gk (nx x Q + w.2) * bW w.1 * K - gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖ =
      bW w.1 * (gk (nx x Q + w.2) * (K - lH Q (nx x Q) w.2 w.1.1 ‖w.1.2‖) -
        (gk (x + w.2) * lH Q x w.2 w.1.1 ‖w.1.2‖ - gk (nx x Q + w.2) * lH Q (nx x Q) w.2 w.1.1 ‖w.1.2‖)) by ring, Real.norm_eq_abs]
    refine hdom w _ _ (by positivity) hu hw.2 hX1 ?_
    have hWl := hWle w.1.1 ‖w.1.2‖ w.2 hw.2 hX1
    set U := (1 + |w.1.1| + ‖w.1.2‖ ^ 2) ^ 2 * (1 + (Real.sqrt |w.1.1|)⁻¹) * (Real.sqrt w.2)⁻¹ with hU
    have U0 : 0 ≤ U := by positivity
    set s := Real.sqrt (nq x Q) with hs
    have s0 : 0 < s := Real.sqrt_pos.2 q0
    have s2 : s ^ 2 = nq x Q := Real.sq_sqrt q0.le
    have g0 := gk_props.1 (nx x Q + w.2)
    have b1 : |gk (nx x Q + w.2) * (K - lH Q (nx x Q) w.2 w.1.1 ‖w.1.2‖)| ≤ 6 * (C₀ * s⁻¹ * U) := by
      rw [abs_mul, abs_of_nonneg g0.1]
      exact mul_le_mul g0.2 a1 (abs_nonneg _) (by norm_num)
    have hΔ : x - nx x Q ≤ 1 / (d * s ^ 2) := by
      refine n5.trans ?_
      rw [n4, s2]
      gcongr
      nlinarith
    have b2 : |gk (x + w.2) * lH Q x w.2 w.1.1 ‖w.1.2‖ - gk (nx x Q + w.2) * lH Q (nx x Q) w.2 w.1.1 ‖w.1.2‖| ≤
        420 / d ^ 5 * (s⁻¹ * U) := by
      refine a2.trans ?_
      calc _ ≤ 84 / d ^ 3 * (1 / (d * s ^ 2)) * (5 / d * s * (1 + |w.1.1| + ‖w.1.2‖ ^ 2) * (1 + (Real.sqrt |w.1.1|)⁻¹)) := by gcongr
        _ = 420 / d ^ 5 * (s⁻¹ * ((1 + |w.1.1| + ‖w.1.2‖ ^ 2) * (1 + (Real.sqrt |w.1.1|)⁻¹))) := by field_simp; ring
        _ ≤ _ := by gcongr
    refine (abs_sub _ _).trans ?_
    calc _ ≤ 6 * (C₀ * s⁻¹ * U) + 420 / d ^ 5 * (s⁻¹ * U) := add_le_add b1 b2
      _ = C₁ * s⁻¹ * U := by rw [hC₁]; ring
      _ ≤ C₁ * (2 * Q⁻¹) * U := by gcongr
  have h := norm_integral_le_of_norm_le (integrable_lD1.const_mul (8 * (C₁ * (2 * Q⁻¹)))) hb
  rw [integral_const_mul, Real.norm_eq_abs, ← hI] at h
  refine h.trans ?_
  have : 0 ≤ 8 * (120 / d ^ 4) * I * Q⁻¹ := by positivity
  linarith

/-! ### The momentum mode -/

/-- **[P5.V.1.L10.7.d1]** The `k⁺` integral of the momentum mode. -/
noncomputable def lQ (x : ℝ) : ℝ := ∫ X in Ioi (0 : ℝ), gk (x + X) / (x + X) ^ 2

/-- **[P5.V.1.L10.7.b1]** Bounds of `lQ`: integrable, bounded, Lipschitz. -/
theorem lQ_props {d x₀ x₁ : ℝ} (hd : 0 < d) (h1 : d ≤ x₁) (h01 : x₁ ≤ x₀) (h0 : x₀ ≤ 1) :
    IntegrableOn (fun X => gk (x₁ + X) / (x₁ + X) ^ 2) (Ioi 0) ∧ |lQ x₁| ≤ 6 / d ^ 2 ∧ |lQ x₀ - lQ x₁| ≤ 24 / d ^ 3 * (x₀ - x₁) := by
  obtain ⟨g1, g2, g3⟩ := gk_props
  have hd1 : d ≤ 1 := by linarith
  have hone : IntegrableOn ((Ioo (0 : ℝ) 1).indicator fun _ => (1 : ℝ)) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
  have hI1 : ∫ X in Ioi (0 : ℝ), (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) X = 1 := by
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]; simp
  have hb : ∀ y, d ≤ y → ∀ᵐ X ∂(volume.restrict (Ioi (0 : ℝ))), ‖gk (y + X) / (y + X) ^ 2‖ ≤
      6 / d ^ 2 * (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) X := by
    intro y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    have hX' : (0 : ℝ) < X := hX
    by_cases hX1 : X < 1
    · rw [indicator_of_mem (show X ∈ Ioo (0 : ℝ) 1 from ⟨hX', hX1⟩), mul_one, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (g1 _).1 (sq_nonneg _))]
      have := g1 (y + X)
      gcongr
      · exact this.2
      · linarith
    · rw [gk_zero (by linarith [not_lt.1 hX1]), zero_div, norm_zero]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hi : ∀ y, d ≤ y → IntegrableOn (fun X => gk (y + X) / (y + X) ^ 2) (Ioi 0) := fun y hy =>
    (hone.const_mul (6 / d ^ 2)).mono' ((g3.comp (by fun_prop)).div (by fun_prop)).aestronglyMeasurable (hb y hy)
  refine ⟨hi x₁ h1, ?_, ?_⟩
  · have h := norm_integral_le_of_norm_le (hone.const_mul (6 / d ^ 2)) (hb x₁ h1)
    rwa [integral_const_mul, hI1, mul_one] at h
  · unfold lQ
    rw [← integral_sub (hi x₀ (h1.trans h01)) (hi x₁ h1)]
    have h := norm_integral_le_of_norm_le (f := fun X => gk (x₀ + X) / (x₀ + X) ^ 2 - gk (x₁ + X) / (x₁ + X) ^ 2)
      (hone.const_mul (24 / d ^ 3 * (x₀ - x₁))) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
        have hX' : (0 : ℝ) < X := hX
        have Δ0 : 0 ≤ x₀ - x₁ := sub_nonneg.2 h01
        by_cases hX1 : X < 1
        · rw [indicator_of_mem (show X ∈ Ioo (0 : ℝ) 1 from ⟨hX', hX1⟩), mul_one, Real.norm_eq_abs]
          have k1 : 0 < x₁ + X := by linarith
          have k0 : 0 < x₀ + X := by linarith
          have a1 := g2 (x₀ + X) (x₁ + X) k0 k1
          rw [show x₀ + X - (x₁ + X) = x₀ - x₁ by ring, abs_of_nonneg Δ0] at a1
          have e : gk (x₀ + X) / (x₀ + X) ^ 2 - gk (x₁ + X) / (x₁ + X) ^ 2 = (gk (x₀ + X) - gk (x₁ + X)) / (x₀ + X) ^ 2 -
              gk (x₁ + X) * ((x₀ - x₁) * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2)) := by field_simp; ring
          have b1 : |(gk (x₀ + X) - gk (x₁ + X)) / (x₀ + X) ^ 2| ≤ 12 * (x₀ - x₁) / d ^ 2 := by
            rw [abs_div, abs_of_pos (by positivity : 0 < (x₀ + X) ^ 2)]
            gcongr
            linarith
          have b2 : (x₀ - x₁) * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2) ≤ 2 * (x₀ - x₁) / d ^ 3 := by
            calc _ ≤ (x₀ - x₁) * ((x₀ + X) + (x₀ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2) := by gcongr
              _ = 2 * (x₀ - x₁) / ((x₀ + X) * (x₁ + X) ^ 2) := by field_simp; ring
              _ ≤ 2 * (x₀ - x₁) / (d * d ^ 2) := by
                  gcongr
                  · linarith
                  · linarith
              _ = _ := by ring
          have b3 : |gk (x₁ + X) * ((x₀ - x₁) * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2))| ≤ 6 * (2 * (x₀ - x₁) / d ^ 3) := by
            rw [abs_mul, abs_of_nonneg (g1 _).1,
              abs_of_nonneg (by positivity : 0 ≤ (x₀ - x₁) * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2))]
            exact mul_le_mul (g1 _).2 b2 (by positivity) (by norm_num)
          have b4 : 12 * (x₀ - x₁) / d ^ 2 ≤ 12 * (x₀ - x₁) / d ^ 3 := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_of_le_one hd.le hd1 (by norm_num))
          rw [e]
          refine (abs_sub _ _).trans ?_
          have : 24 / d ^ 3 * (x₀ - x₁) = 12 * (x₀ - x₁) / d ^ 3 + 6 * (2 * (x₀ - x₁) / d ^ 3) := by ring
          linarith
        · rw [gk_zero (by linarith [not_lt.1 hX1]), gk_zero (by linarith [not_lt.1 hX1])]
          simp only [zero_div, sub_zero, norm_zero]
          exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _))
    rwa [integral_const_mul, hI1, mul_one] at h

/-- **[P5.V.1.L10.7.b2]** The dominating function of the momentum mode. -/
noncomputable def lD2 (t : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℝ :=
  bD t.1 * ((Ioo (0 : ℝ) 1).indicator (fun X => (X - 0) ^ (-(1 / 4) : ℝ)) t.2.1 * ((1 - t.2.2.1) ^ (-(1 / 4) : ℝ) * (fun _ => (1 : ℝ)) t.2.2.2))

/-- **[P5.V.1.L10.7.b3]** It is integrable. -/
theorem integrable_lD2 : Integrable lD2 ladNu := by
  have h2 : IntegrableOn (fun y : ℝ => (1 - y) ^ (-(1 / 4) : ℝ)) (Ioo 0 1) := by
    have h3 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 4) : ℝ)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h4 := (h3.comp_sub_left 1).symm
    rw [sub_self, sub_zero] at h4
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h4
  have h7 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 Real.pi) := integrableOn_const (by simp)
  exact integrable_bD.mul_prod ((integral_edge_pow zero_le_one (by norm_num)).1.integrableOn.mul_prod (h2.mul_prod h7))

/-- **[P5.V.1.L10.7.b4]** The leading term of the momentum mode. -/
noncomputable def lG2 (x : ℝ) (t : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℝ :=
  bW t.1 * (gk (x + t.2.1) / (x + t.2.1) ^ 2 * (t.2.2.1 * (fun _ => (1 : ℝ)) t.2.2.2))

/-- **[P5.V.1.L10.7.b5]** Its integral. -/
theorem integral_lG2 {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    Integrable (lG2 x) ladNu ∧ ∫ t, lG2 x t ∂ladNu = (∫ z, bW z) * (lQ x * (Real.pi / 2)) := by
  have i1 : Integrable bW := by simpa using bW_integrable.2 (g := fun _ => 1) (C := 1) measurable_const (by simp)
  have i2 := (lQ_props hx le_rfl le_rfl hx1).1
  have i3 : IntegrableOn (fun y : ℝ => y) (Ioo 0 1) := (continuous_id.integrableOn_Icc (a := (0 : ℝ)) (b := 1)).mono_set Ioo_subset_Icc_self
  have i4 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 Real.pi) := integrableOn_const (by simp)
  refine ⟨i1.mul_prod (i2.mul_prod (i3.mul_prod i4)), ?_⟩
  unfold lG2 ladNu
  rw [integral_prod_mul (fun z : LF.Momentum => bW z) (fun a : ℝ × (ℝ × ℝ) => gk (x + a.1) / (x + a.1) ^ 2 * (a.2.1 * (fun _ => (1 : ℝ)) a.2.2)),
    integral_prod_mul (fun X : ℝ => gk (x + X) / (x + X) ^ 2) (fun a : ℝ × ℝ => a.1 * (fun _ => (1 : ℝ)) a.2),
    integral_prod_mul (fun y : ℝ => y) (fun _ : ℝ => (1 : ℝ))]
  have e1 : ∫ y in Ioo (0 : ℝ) 1, y = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  have e2 : ∫ _ in Ioo (0 : ℝ) Real.pi, (1 : ℝ) = Real.pi := by simp [Real.pi_pos.le]
  rw [e1, e2]
  unfold lQ
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L10.7.b] The momentum mode is its leading term** up to `O(Q^{3/2})`. -/
theorem mom_total (nf : ℕ) (f : Fin nf) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ C, 0 ≤ C ∧ ∀ Q, 2 ≤ Q →
    |(∫ t in ladSet (nq x Q), lF2 (nx x Q) (nq x Q) t ∂ladNu) - nq x Q * ((∫ z, bW z) * (lQ (nx x Q) * (Real.pi / 2)))| ≤
      C * Q ^ (3 / 2 : ℝ) := by
  set d := x / 2 with hd
  have d0 : 0 < d := by positivity
  set I := ∫ t, lD2 t ∂ladNu with hI
  have hD0 : ∀ t, t.2.2.1 ∈ Ioo (0 : ℝ) 1 → 0 ≤ lD2 t := fun t ht => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (mul_nonneg (indicator_nonneg (fun X hX => Real.rpow_nonneg (by linarith [hX.1]) _) _)
      (mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) zero_le_one))
  have I0 : 0 ≤ I := integral_nonneg_of_ae (ladNu_ae.mono fun t ht => hD0 t ht.2.2)
  refine ⟨72 / d ^ 2 * (2 / x) ^ (3 / 2 : ℝ) * I, by positivity, fun Q hQ => ?_⟩
  have hQ0 : 0 < Q := by linarith
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := kin_large hx hx1 hQ
  have n0 : 0 < nx x Q := d0.trans_le n1
  have q0 : 0 < nq x Q := by linarith
  obtain ⟨-, i1, -⟩ := exact_split nf f n0 q0
  obtain ⟨i2, e2⟩ := integral_lG2 n0 (n2.trans hx1.le)
  rw [← integrable_indicator_iff (measurableSet_ladSet _)] at i1
  rw [← integral_indicator (measurableSet_ladSet _), ← e2, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
  set ξ := nx x Q
  set q := nq x Q
  have hb : ∀ᵐ t ∂ladNu, ‖(ladSet q).indicator (lF2 ξ q) t - q * lG2 ξ t‖ ≤ 72 / d ^ 2 * q ^ (3 / 4 : ℝ) * lD2 t := by
    filter_upwards [ladNu_ae] with t ht
    obtain ⟨hm, hX, hy⟩ := ht
    have hnn : 0 ≤ 72 / d ^ 2 * q ^ (3 / 4 : ℝ) * lD2 t := mul_nonneg (by positivity) (hD0 t hy)
    have hind : ∀ c : ℝ, c = 0 → (ladSet q).indicator (fun _ => c) t = 0 := fun c hc => by rw [hc]; simp [indicator]
    by_cases hu : t.1.1 < 0
    swap
    · have h0 := bW_zero (not_lt.1 hu)
      have h1 : (ladSet q).indicator (lF2 ξ q) t = 0 := by
        by_cases h : t ∈ ladSet q
        · rw [indicator_of_mem h]; unfold lF2; rw [h0]; ring
        · rw [indicator_of_notMem h]
      rw [h1]; unfold lG2; rw [h0]; simpa using hnn
    by_cases hk : ξ + t.2.1 < 1
    swap
    · have h0 := gk_zero (not_lt.1 hk)
      have h1 : (ladSet q).indicator (lF2 ξ q) t = 0 := by
        by_cases h : t ∈ ladSet q
        · rw [indicator_of_mem h]; unfold lF2; rw [h0]; ring
        · rw [indicator_of_notMem h]
      rw [h1]; unfold lG2; rw [h0]; simpa using hnn
    have hX1 : t.2.1 < 1 := by linarith
    have hv : 0 < 1 - t.2.2.1 := sub_pos.2 hy.2
    obtain ⟨-, w2⟩ := weight_bounds hu
    have b0 := (bW_bounds t.1).1
    have g0 := gk_props.1 (ξ + t.2.1)
    set W := 1 + |t.1.1| + ‖t.1.2‖ ^ 2 with hW
    have W1 : 1 ≤ W := by rw [hW]; nlinarith [abs_nonneg t.1.1, sq_nonneg ‖t.1.2‖]
    set Z := (q * (t.2.1 * (1 - t.2.2.1))) ^ (-(1 / 4) : ℝ) with hZ
    have Z0 : 0 < Z := Real.rpow_pos_of_pos (by positivity) _
    have eZ : q * Z = q ^ (3 / 4 : ℝ) * ((t.2.1 - 0) ^ (-(1 / 4) : ℝ) * (1 - t.2.2.1) ^ (-(1 / 4) : ℝ)) := by
      rw [hZ, Real.mul_rpow q0.le (by positivity), Real.mul_rpow hX.le hv.le, sub_zero, ← mul_assoc]
      congr 1
      nth_rewrite 1 [← Real.rpow_one q]
      rw [← Real.rpow_add q0]; norm_num
    -- the kernel bound
    have hker : ∃ A, (ladSet q).indicator (lF2 ξ q) t - q * lG2 ξ t = gk (ξ + t.2.1) * bW t.1 * A ∧ |A| ≤ 12 / d ^ 2 * q * W * Z := by
      by_cases hs : t ∈ ladSet q
      · refine ⟨_, ?_, (lkN2_limit n0 n3 hX hk.le hu hm hs hy.1 hy.2).trans ?_⟩
        · rw [indicator_of_mem hs]; unfold lF2 lG2; ring
        · rw [← hW, ← hZ]; gcongr
      · refine ⟨-(q * t.2.2.1 / (ξ + t.2.1) ^ 2), ?_, ?_⟩
        · rw [indicator_of_notMem hs]; unfold lG2; ring
        · have hs' : 2 * t.2.1 * (t.1.1 + q) ≤ ‖t.1.2‖ ^ 2 := not_lt.1 hs
          have h1 : q * (t.2.1 * (1 - t.2.2.1)) ≤ W := by
            have h2 : q * (t.2.1 * (1 - t.2.2.1)) ≤ q * t.2.1 := by
              have : 0 < q * t.2.1 := by positivity
              nlinarith [hy.1]
            have h3 : t.2.1 * |t.1.1| ≤ |t.1.1| := mul_le_of_le_one_left (abs_nonneg _) hX1.le
            rw [abs_of_neg hu] at h3
            rw [hW, abs_of_neg hu]
            nlinarith [sq_nonneg ‖t.1.2‖]
          have h4 : 1 ≤ W * Z := by
            have h5 : W ^ (-(1 / 4) : ℝ) ≤ Z := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
            have h6 : 1 ≤ W * W ^ (-(1 / 4) : ℝ) := by
              nth_rewrite 1 [← Real.rpow_one W]
              rw [← Real.rpow_add (by linarith)]
              exact Real.one_le_rpow W1 (by norm_num)
            exact h6.trans (by gcongr)
          rw [abs_neg, abs_of_nonneg (by have := hy.1; positivity)]
          calc q * t.2.2.1 / (ξ + t.2.1) ^ 2 ≤ q * 1 / d ^ 2 := by
                gcongr
                · exact hy.2.le
                · linarith
            _ ≤ q * (W * Z) / d ^ 2 := by gcongr
            _ ≤ 12 * (q * (W * Z) / d ^ 2) := by
                have : 0 ≤ q * (W * Z) / d ^ 2 := by positivity
                linarith
            _ = _ := by ring
    obtain ⟨A, hA1, hA2⟩ := hker
    rw [hA1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg g0.1, abs_of_nonneg b0]
    unfold lD2
    rw [indicator_of_mem (show t.2.1 ∈ Ioo (0 : ℝ) 1 from ⟨hX, hX1⟩)]
    have hP0 : 0 ≤ (t.2.1 - 0) ^ (-(1 / 4) : ℝ) * (1 - t.2.2.1) ^ (-(1 / 4) : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hv.le _)
    calc gk (ξ + t.2.1) * bW t.1 * |A| ≤ 6 * bW t.1 * (12 / d ^ 2 * q * W * Z) := by
          have := g0.2
          gcongr
      _ = 72 / d ^ 2 * (bW t.1 * W) * (q * Z) := by ring
      _ ≤ 72 / d ^ 2 * bD t.1 * (q * Z) := by gcongr
      _ = _ := by rw [eZ]; ring
  have h := norm_integral_le_of_norm_le (integrable_lD2.const_mul (72 / d ^ 2 * q ^ (3 / 4 : ℝ))) hb
  rw [integral_const_mul, Real.norm_eq_abs, ← hI] at h
  refine h.trans ?_
  have hq34 : q ^ (3 / 4 : ℝ) ≤ (2 / x) ^ (3 / 2 : ℝ) * Q ^ (3 / 2 : ℝ) := by
    have e : q ^ (3 / 4 : ℝ) = Real.sqrt q ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul q0.le]; norm_num
    rw [e, ← Real.mul_rpow (by positivity) hQ0.le]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) n7 (by norm_num)
  calc _ ≤ 72 / d ^ 2 * ((2 / x) ^ (3 / 2 : ℝ) * Q ^ (3 / 2 : ℝ)) * I := by gcongr
    _ = _ := by ring

end DISFact.NonVac
