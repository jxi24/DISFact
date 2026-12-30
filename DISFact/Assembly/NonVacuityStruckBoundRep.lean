import DISFact.Assembly.NonVacuityStruckCoef
import DISFact.Assembly.NonVacuityLowBound

/-!
# [P5.V.1.S5] The metric density of the struck line in the variable `k⁻`, and pointwise bounds

`outPsi_rep`: with `t = (K + k_T²)/(2X)` in place of `X`, the metric density is an integral over `(k⁻, k_T)` with the same
weight as the region density. `bA_sub_reg`: the two integrands differ by `O(1/Q²)`. `bA_holder`: Hölder bound in `K`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.S5.d1]** The weight in `z = (k⁻, k_T)`. -/
noncomputable def bW (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (-2 * ‖z.2‖ ^ 2) * edgeProf z.1

/-- **[P5.V.1.S5.d2]** The `k⁺` profile at `X = (K + k_T²)/(2(k⁻ + q⁻))`. -/
noncomputable def bA (x q K : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < z.1 + q then gk (x + (K + ‖z.2‖ ^ 2) / (2 * (z.1 + q))) else 0

/-- **[P5.V.1.S5.d3]** The dominating function `exp(-|k⁻|) exp(-k_T²)`. -/
noncomputable def bD (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2)

/-- **[P5.V.1.S5.a1]** The dominating function is integrable. -/
theorem integrable_bD : Integrable bD := by
  rw [Measure.volume_eq_prod]
  exact NonVacuityZero.integrable_exp_abs.mul_prod NonVacuityZero.integrable_gauss

/-- **[P5.V.1.S5.a2]** The weight times `exp(|k⁻|) exp(k_T²)` is at most the dominating function. -/
theorem bW_bounds (z : ℝ × EuclideanSpace ℝ (Fin 2)) : 0 ≤ bW z ∧ bW z ≤ Real.exp (-1 * ‖z.2‖ ^ 2) ∧
    bW z * (Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2)) ≤ bD z ∧ bW z ≤ bD z := by
  have p0 := (edgeProf_props.1 z.1).1
  have p2 : edgeProf z.1 ≤ Real.exp (-2 * |z.1|) := by
    have h1 : spacelikeCutoff z.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_spacelikeCutoff_le _)
    unfold edgeProf
    nlinarith [Real.exp_pos (-2 * |z.1|)]
  have h0 : 0 ≤ bW z := mul_nonneg (Real.exp_pos _).le p0
  have h3 : bW z * (Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2)) ≤ bD z := by
    have e1 : Real.exp (-2 * |z.1|) * Real.exp |z.1| = Real.exp (-|z.1|) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-2 * ‖z.2‖ ^ 2) * Real.exp (‖z.2‖ ^ 2) = Real.exp (-1 * ‖z.2‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold bW bD
    calc _ = (edgeProf z.1 * Real.exp |z.1|) * (Real.exp (-2 * ‖z.2‖ ^ 2) * Real.exp (‖z.2‖ ^ 2)) := by ring
      _ ≤ (Real.exp (-2 * |z.1|) * Real.exp |z.1|) * (Real.exp (-2 * ‖z.2‖ ^ 2) * Real.exp (‖z.2‖ ^ 2)) := by gcongr
      _ = _ := by rw [e1, e2]
  refine ⟨h0, ?_, h3, le_trans ?_ h3⟩
  · unfold bW
    have : Real.exp (-2 * ‖z.2‖ ^ 2) ≤ Real.exp (-1 * ‖z.2‖ ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖z.2‖])
    exact (mul_le_mul this (edgeProf_props.1 z.1).2 p0 (Real.exp_pos _).le).trans_eq (mul_one _)
  · exact le_mul_of_one_le_right h0
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (abs_nonneg _)) (Real.one_le_exp (sq_nonneg _)))

/-- **[P5.V.1.S5.a3]** Measurability, and integrability of the weight times a bounded function. -/
theorem bW_integrable : Measurable bW ∧ ∀ {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ}, Measurable g → (∀ z, |g z| ≤ C) →
    Integrable fun z => bW z * g z := by
  have hm : Measurable bW := by
    unfold bW
    exact (by fun_prop : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Real.exp (-2 * ‖z.2‖ ^ 2)).mul
      (edgeProf_props.2.2.2.measurable.comp measurable_fst)
  refine ⟨hm, fun {g C} hg hC => ?_⟩
  refine (integrable_bD.mul_const C).mono' (hm.mul hg).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  obtain ⟨h0, -, -, h1⟩ := bW_bounds z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul h1 (hC z) (abs_nonneg _) (h0.trans h1)

/-- **[P5.V.1.S5.a4]** The profile function is measurable, with values in `[0, 6]`. -/
theorem bA_props (x q K : ℝ) : Measurable (bA x q K) ∧ ∀ z, 0 ≤ bA x q K z ∧ bA x q K z ≤ 6 := by
  obtain ⟨g1, -, g3⟩ := gk_props
  refine ⟨?_, fun z => ?_⟩
  · unfold bA
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (g3.comp (by fun_prop)) measurable_const
  · unfold bA
    split_ifs
    · exact g1 _
    · exact ⟨le_rfl, by norm_num⟩

/-- **[P5.V.1.S5.b1] Change of variable `X ↦ s/X - q`.** -/
theorem subst_minus (x q c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ X : ℝ, (if 0 < X then X⁻¹ * (gk (x + X) * (c * edgeProf (s / X - q)) * (s / X)) else 0) =
      ∫ u : ℝ, c * edgeProf u * (if 0 < u + q then gk (x + s / (u + q)) else 0) := by
  set g : ℝ → ℝ := fun t => c * edgeProf (t - q) * gk (x + s / t) with hg
  have h1 : ∫ u : ℝ, c * edgeProf u * (if 0 < u + q then gk (x + s / (u + q)) else 0) = ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_indicator measurableSet_Ioi]
    refine Eq.trans ?_ (integral_add_right_eq_self (μ := volume) _ q)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases h : 0 < u + q
    · simp [hg, h]
    · simp [h]
  have h2 := integral_comp_mul_left_Ioi' g 0 hs
  rw [mul_zero] at h2
  have h3 := integral_comp_rpow_Ioi (fun y => g (s * y)) (p := -1) (by norm_num)
  rw [h1, ← h2, ← h3, ← integral_smul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  by_cases h : 0 < X
  · have hX : X ≠ 0 := h.ne'
    have e : X ^ ((-1 : ℝ) - 1) = X⁻¹ * X⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -1 + -1 by ring, Real.rpow_add h, Real.rpow_neg_one]
    simp only [h, ite_true, mem_Ioi, indicator_of_mem, hg, smul_eq_mul, e, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
    rw [show s / (s * X⁻¹) = X by field_simp, ← div_eq_mul_inv s X]
    field_simp
  · simp [h]

/-- **[P5.V.1.S5.b2] The metric density in the variables `(k⁻, k_T)`.** -/
theorem outPsi_rep (nf : ℕ) (f : Fin nf) (x : ℝ) {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K) :
    outPsi (edgeDens nf f) x q 1 0 K = ((∫ z, bW z * bA x q K z : ℝ) : ℂ) := by
  have hi : Integrable (fun z => bW z * bA x q K z) := bW_integrable.2 (bA_props x q K).1 fun z => by
    rw [abs_of_nonneg ((bA_props x q K).2 z).1]; exact ((bA_props x q K).2 z).2
  have ho := integrable_outH (x := x) (α := 1) (β := 0) (struckDens_edge nf f) hq hK
  unfold outPsi
  rw [Measure.volume_eq_prod] at hi ho ⊢
  rw [integral_prod_symm _ ho, integral_prod_symm _ hi, ← integral_complex_ofReal]
  have h0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  refine integral_congr_ae (h0.mono fun v hv => ?_)
  have hs : 0 < (K + ‖v‖ ^ 2) / 2 := by have := norm_pos_iff.2 hv; positivity
  have h := subst_minus x q (Real.exp (-2 * ‖v‖ ^ 2)) hs
  dsimp only
  have e2 : ∫ u : ℝ, bW (u, v) * bA x q K (u, v) = ∫ u : ℝ, Real.exp (-2 * ‖v‖ ^ 2) * edgeProf u *
      (if 0 < u + q then gk (x + (K + ‖v‖ ^ 2) / 2 / (u + q)) else 0) := by
    simp only [bW, bA, div_div]
  rw [e2, ← h, ← integral_complex_ofReal]
  refine Eq.trans ?_ (integral_sub_right_eq_self (μ := volume) _ x)
  refine integral_congr_ae (Eventually.of_forall fun kp => ?_)
  simp only [outH, edgeDens_gk, div_div, add_sub_cancel]
  split_ifs
  · push_cast; ring
  · simp

/-- **[P5.V.1.S5.b3] The region density in the same variables.** -/
theorem regPsi_rep (nf : ℕ) (f : Fin nf) (x Q K : ℝ) :
    regPsi nf f x Q K = ((∫ z, bW z * gk (x + x * K / Q ^ 2) : ℝ) : ℂ) := by
  have hi : Integrable bW := by
    simpa using bW_integrable.2 (g := fun _ => 1) (C := 1) measurable_const (by simp)
  rw [regPsi_eq, integral_mul_const, mul_comm]
  congr 3
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  rfl

/-- **[P5.V.1.S5.b4]** Kinematics: `x - x_N = x x_N²/Q²` and `P·q = Q²/(2x)`. -/
theorem nx_rel {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) :
    x - nx x Q = x * nx x Q ^ 2 / Q ^ 2 ∧ npq x Q = Q ^ 2 / (2 * x) := by
  obtain ⟨n0, -⟩ := nx_pos_le (Q := Q) hx
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (1 + 4 * x ^ 2 * 1 ^ 2 / Q ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have r2 : r ^ 2 = 1 + 4 * x ^ 2 / Q ^ 2 := by rw [hr, Real.sq_sqrt (by positivity)]; ring
  have hn : nx x Q = 2 * x / (1 + r) := by rw [hr]; rfl
  have r3 : Q ^ 2 * (r ^ 2 - 1) = 4 * x ^ 2 := by rw [r2]; field_simp; ring
  have h1 : x - nx x Q = x * nx x Q ^ 2 / Q ^ 2 := by
    rw [hn]
    have : 1 + r ≠ 0 := by positivity
    field_simp
    linear_combination r3
  refine ⟨h1, ?_⟩
  have h2 : Q ^ 2 * (x - nx x Q) = x * nx x Q ^ 2 := by rw [h1]; field_simp
  unfold npq nq
  have := n0.ne'
  field_simp
  linear_combination h2

/-- **[P5.V.1.S5.b5] The integrands of the metric and the region density differ by `O(1/Q²)`**, for `0 ≤ K ≤ 2q⁻`. -/
theorem bA_sub_reg {x Q K : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hK : 0 ≤ K) (hK2 : K ≤ 2 * nq x Q)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) (hz : z.1 < 0) :
    |bA (nx x Q) (nq x Q) K z - gk (x + x * K / Q ^ 2)| ≤ 48 / Q ^ 2 * (Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2)) := by
  obtain ⟨u, v⟩ := z
  obtain ⟨n0, n1⟩ := nx_pos_le (Q := Q) hx
  obtain ⟨r1, -⟩ := nx_rel hx hQ
  obtain ⟨g1, g2, -⟩ := gk_props
  obtain ⟨n, hn⟩ : ∃ n, n = nx x Q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = nq x Q := ⟨_, rfl⟩
  have q1 : q = Q ^ 2 / (2 * n) := by rw [hq, hn]; rfl
  rw [← hn] at n0 n1 r1
  rw [← hq] at hK2
  rw [← hn, ← hq]
  dsimp only at hz ⊢
  have hQ2 : 0 < Q ^ 2 := by positivity
  have q0 : 0 < q := by rw [q1]; positivity
  have nq1 : 2 * n * q = Q ^ 2 := by rw [q1]; field_simp
  obtain ⟨w, hw⟩ : ∃ w, w = ‖v‖ ^ 2 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := hw ▸ sq_nonneg _
  rw [← hw, abs_of_neg hz]
  have hexp : 1 + -u + w ≤ Real.exp (-u) * Real.exp w := by
    have a := Real.add_one_le_exp (-u)
    have b := Real.add_one_le_exp w
    have := mul_le_mul a b (by linarith) (Real.exp_pos _).le
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hexp (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hQ2]
  have hb := g1 (x + x * K / Q ^ 2)
  have ha := (bA_props n q K).2 (u, v)
  by_cases ht : q / 2 ≤ u + q
  · have t0 : 0 < u + q := by linarith
    have e : bA n q K (u, v) = gk (n + (K + w) / (2 * (u + q))) := by unfold bA; rw [ite_eq_left t0, hw]
    rw [e]
    have hl := g2 (n + (K + w) / (2 * (u + q))) (x + x * K / Q ^ 2) (by positivity) (by positivity)
    have key : |n + (K + w) / (2 * (u + q)) - (x + x * K / Q ^ 2)| * Q ^ 2 ≤ 4 * (1 + -u + w) := by
      have b1 : (x - n) * Q ^ 2 = x * n ^ 2 := by rw [r1]; field_simp
      have b2 : x * n ^ 2 ≤ 1 := by
        have : n ^ 2 ≤ 1 := pow_le_one₀ n0.le (by linarith)
        nlinarith [sq_nonneg n]
      have b3 : n * K ≤ Q ^ 2 := by rw [← nq1]; nlinarith
      have b4 : (x - n) * K ≤ 1 := by
        have h : (x - n) * K * Q ^ 2 ≤ 1 * Q ^ 2 := by
          calc (x - n) * K * Q ^ 2 = x * n * (n * K) := by linear_combination K * b1
            _ ≤ x * n * Q ^ 2 := by gcongr
            _ ≤ 1 * Q ^ 2 := by gcongr; nlinarith
        exact le_of_mul_le_mul_right h hQ2
      -- the `k_T²` part
      have c1 : w / (2 * (u + q)) * Q ^ 2 ≤ 2 * w := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), ← nq1]
        nlinarith [mul_nonneg w0 q0.le, mul_nonneg w0 t0.le, mul_nonneg (mul_nonneg w0 q0.le) (by linarith : 0 ≤ 1 - n)]
      have c0 : 0 ≤ w / (2 * (u + q)) * Q ^ 2 := by positivity
      -- the `k⁻` part
      have d1 : K / (2 * (u + q)) * Q ^ 2 - n * K = n * K * (-u) / (u + q) := by
        rw [← nq1]; field_simp; ring
      have d2 : n * K * (-u) / (u + q) ≤ 4 * (-u) := by
        rw [div_le_iff₀ t0]
        have : n * K ≤ 4 * (u + q) := by nlinarith
        nlinarith
      have d0 : 0 ≤ n * K * (-u) / (u + q) := by
        have : 0 ≤ -u := by linarith
        positivity
      have e1 : (n + (K + w) / (2 * (u + q)) - (x + x * K / Q ^ 2)) * Q ^ 2 =
          -(x * n ^ 2) + n * K * (-u) / (u + q) - (x - n) * K + w / (2 * (u + q)) * Q ^ 2 := by
        rw [← d1, ← b1]; field_simp; ring
      rw [← abs_of_pos hQ2, ← abs_mul, abs_of_pos hQ2, e1]
      have b0 : 0 ≤ x * n ^ 2 := by positivity
      have b5 : 0 ≤ (x - n) * K := mul_nonneg (by linarith) hK
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ 12 * |n + (K + w) / (2 * (u + q)) - (x + x * K / Q ^ 2)| * Q ^ 2 := by gcongr
      _ ≤ _ := by linarith
  · have h1 : |bA n q K (u, v) - gk (x + x * K / Q ^ 2)| ≤ 6 := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    have h2 : Q ^ 2 ≤ 4 * (-u) := by rw [← nq1]; nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 hQ2.le
    linarith

/-- **[P5.V.1.S5.b6] Hölder bound of the metric integrand in `K`.** -/
theorem bA_holder {x q K : ℝ} (hx : 0 < x) (hK : 0 ≤ K) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (hz : 0 < z.1 + q) :
    |bA x q K z - bA x q 0 z| ≤ 6 * K ^ (1 / 2 : ℝ) * (z.1 + q) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨g1, g2, -⟩ := gk_props
  unfold bA
  rw [ite_eq_left hz, ite_eq_left hz]
  have a1 := g1 (x + (K + ‖z.2‖ ^ 2) / (2 * (z.1 + q)))
  have a2 := g1 (x + (0 + ‖z.2‖ ^ 2) / (2 * (z.1 + q)))
  have h1 := g2 (x + (K + ‖z.2‖ ^ 2) / (2 * (z.1 + q))) (x + (0 + ‖z.2‖ ^ 2) / (2 * (z.1 + q))) (by positivity) (by positivity)
  rw [show x + (K + ‖z.2‖ ^ 2) / (2 * (z.1 + q)) - (x + (0 + ‖z.2‖ ^ 2) / (2 * (z.1 + q))) = K / (2 * (z.1 + q)) by ring,
    abs_of_nonneg (show 0 ≤ K / (2 * (z.1 + q)) by positivity)] at h1
  refine (le_rpow_half (abs_nonneg _) (abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩ : _ ≤ (6 : ℝ)) h1).trans
    (le_of_eq ?_)
  rw [show (6 : ℝ) * (12 * (K / (2 * (z.1 + q)))) = 6 ^ 2 * (K * (z.1 + q)⁻¹) by field_simp; ring,
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK (by positivity), Real.inv_rpow hz.le,
    ← Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow (6 ^ 2), Real.sqrt_sq (by norm_num), mul_assoc]

/-- **[P5.V.1.S5.b7]** Integral of `(t - a)^{-s}` over `(a, b)`, `s < 1`. -/
theorem integral_edge_pow {a b s : ℝ} (hab : a ≤ b) (hs : s < 1) :
    Integrable ((Ioo a b).indicator fun t : ℝ => (t - a) ^ (-s)) ∧
      ∫ t, (Ioo a b).indicator (fun t : ℝ => (t - a) ^ (-s)) t = (b - a) ^ (1 - s) / (1 - s) := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-s)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 := h1.comp_sub_right a
  rw [zero_add, sub_add_cancel] at h2
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).2 ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 h2), ?_⟩
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun t : ℝ => t ^ (-s)) a, sub_self, integral_rpow (.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero, show -s + 1 = 1 - s by ring]

end DISFact.NonVac
