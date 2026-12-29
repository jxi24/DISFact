import DISFact.Assembly.NonVacuityLadderBoundMet
import DISFact.Assembly.NonVacuityStruckBound

/-!
# [P5.V.1.L10.5] Pointwise bound of the metric part of the ladder limit

`met_point`: exact kernel minus region integrand at the same `x`, everywhere in `(X, k⁻, k_T)`, with an integrable bound times `(q⁻)^{-1/2}`.
`lH_lip`: the region integrand times the `k⁺` profile is Lipschitz in `x`, which removes the target mass from `x_N`.
-/

namespace DISFact.NonVac

open Set MeasureTheory

/-- **[P5.V.1.L10.5.a1]** The angular weight of the crude bound. -/
noncomputable def lAng (a : ℝ × ℝ) : ℝ := (Real.sqrt (1 - a.1))⁻¹ * (Real.sqrt a.1)⁻¹

/-- **[P5.V.1.L10.5.a2]** The angular weight is integrable. -/
theorem integrable_lAng : IntegrableOn lAng (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) := by
  have h1 : IntegrableOn (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)
  have h2 : IntegrableOn (fun y : ℝ => (1 - y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := by
    have h3 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h4 := (h3.comp_sub_left 1).symm
    rw [sub_self, sub_zero] at h4
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h4
  have h5 : IntegrableOn (fun y : ℝ => (Real.sqrt (1 - y))⁻¹ * (Real.sqrt y)⁻¹) (Ioo 0 1) := by
    refine Integrable.mono' (h1.add h2) (by fun_prop : Measurable _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun y hy => ?_))
    have a0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy.1
    have b0 : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.2 (sub_pos.2 hy.2)
    have h6 : 1 ≤ Real.sqrt y + Real.sqrt (1 - y) := by
      nlinarith [Real.sq_sqrt hy.1.le, Real.sq_sqrt (sub_pos.2 hy.2).le]
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    rw [Real.rpow_neg hy.1.le, Real.rpow_neg (sub_pos.2 hy.2).le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have : (Real.sqrt y)⁻¹ + (Real.sqrt (1 - y))⁻¹ =
        (Real.sqrt y + Real.sqrt (1 - y)) * ((Real.sqrt (1 - y))⁻¹ * (Real.sqrt y)⁻¹) := by field_simp; ring
    rw [this]
    exact le_mul_of_one_le_left (by positivity) h6
  have h7 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 Real.pi) := integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (h5.mul_prod h7).congr (Filter.Eventually.of_forall fun a => by simp [lAng])

/-- **[P5.V.1.L10.5.b1]** The metric kernel is the angular integral. -/
theorem lK_integral {x q X u m : ℝ} (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, q ^ 2 * X / 2 * ((1 - a.1) * (lT x q X u m a ^ 2)⁻¹) =
      Real.pi / 2 * lK x q X u m := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  have h := (integral_angles p1 p2 p3 (by rw [hD]; positivity)).2
  rw [integral_const_mul]
  unfold lT
  rw [h]
  unfold lK lS
  ring

/-- **[P5.V.1.L10.5.b2]** Crude bound of the metric kernel. -/
theorem lK_crude {x q X u m : ℝ} (hx : 0 < x) (hX : 0 < X) (hk : x + X ≤ 1) (hu : u < 0) (hm : 0 < m)
    (hs : m ^ 2 < 2 * X * (u + q)) :
    |lK x q X u m| ≤ (∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, lAng a) / x * Real.sqrt q * ((Real.sqrt X)⁻¹ * (Real.sqrt |u|)⁻¹) := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  have hu' : 0 < |u| := abs_pos.2 hu.ne
  have hpi := Real.pi_gt_three
  have h1 : |Real.pi / 2 * lK x q X u m| ≤ ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
      Real.sqrt q / (2 * x) * ((Real.sqrt X)⁻¹ * (Real.sqrt |u|)⁻¹) * lAng a := by
    rw [← lK_integral hx hX hu hm hs, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (integrable_lAng.const_mul _)
      ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2 (Filter.Eventually.of_forall fun a ha => ?_))
    have hy : 0 < a.1 := ha.1.1
    have hv : 0 < 1 - a.1 := sub_pos.2 ha.1.2
    obtain ⟨t1, t2⟩ := lT_lower hx hX hk hu hm hs ha.1.1.le ha.1.2.le
    have t3 : x ^ 2 * |u| * a.1 ≤ lT x q X u m a := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hy.le) t2
      have : 2 * x * |u| ≤ lE x X u m := by
        unfold lE; rw [abs_of_neg hu]; nlinarith [sq_nonneg m, mul_pos hX (neg_pos.2 hu)]
      nlinarith
    set T := lT x q X u m a
    set v := 1 - a.1
    have a0 : 0 < q * (X * v) := by positivity
    have b0 : 0 < x ^ 2 * |u| * a.1 := by positivity
    have T0 : 0 < T := a0.trans_le t1
    clear_value T
    have h2 : (q * (X * v)) * (Real.sqrt (q * (X * v)) * Real.sqrt (x ^ 2 * |u| * a.1)) ≤ T ^ 2 := by
      rw [← Real.sqrt_mul a0.le, sq T]
      refine mul_le_mul t1 ?_ (Real.sqrt_nonneg _) T0.le
      refine Real.sqrt_le_iff.2 ⟨T0.le, ?_⟩
      rw [sq T]
      exact mul_le_mul t1 t3 b0.le T0.le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hv.le (by positivity)))]
    have e1 : Real.sqrt (q * (X * v)) = Real.sqrt q * (Real.sqrt X * Real.sqrt v) := by
      rw [Real.sqrt_mul hq.le, Real.sqrt_mul hX.le]
    have e2 : Real.sqrt (x ^ 2 * |u| * a.1) = x * Real.sqrt |u| * Real.sqrt a.1 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
    have s1 : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    have s2 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
    have s3 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    have s4 : 0 < Real.sqrt |u| := Real.sqrt_pos.2 hu'
    have s5 : 0 < Real.sqrt a.1 := Real.sqrt_pos.2 hy
    calc q ^ 2 * X / 2 * (v * (T ^ 2)⁻¹)
        ≤ q ^ 2 * X / 2 * (v * ((q * (X * v)) * (Real.sqrt (q * (X * v)) * Real.sqrt (x ^ 2 * |u| * a.1)))⁻¹) := by
          gcongr
      _ = Real.sqrt q ^ 2 / (2 * x) * ((Real.sqrt X)⁻¹ * (Real.sqrt |u|)⁻¹) * lAng a / Real.sqrt q := by
          rw [e1, e2, Real.sq_sqrt hq.le]
          have : lAng a = (Real.sqrt v)⁻¹ * (Real.sqrt a.1)⁻¹ := rfl
          rw [this]
          field_simp
      _ = _ := by field_simp
  rw [integral_const_mul, abs_mul, abs_of_pos (by positivity)] at h1
  set J := ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, lAng a with hJ
  have h3 : |lK x q X u m| ≤ Real.pi / 2 * |lK x q X u m| := le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  have J0 : 0 ≤ J := integral_nonneg fun a => by unfold lAng; positivity
  refine h3.trans (h1.trans ?_)
  have : J / x * Real.sqrt q * ((Real.sqrt X)⁻¹ * (Real.sqrt |u|)⁻¹) =
      2 * (Real.sqrt q / (2 * x) * ((Real.sqrt X)⁻¹ * (Real.sqrt |u|)⁻¹) * J) := by field_simp
  rw [this]
  have : 0 ≤ Real.sqrt q / (2 * x) * ((Real.sqrt X)⁻¹ * (Real.sqrt |u|)⁻¹) * J := by positivity
  linarith

set_option maxHeartbeats 4000000 in
/-- **[P5.V.1.L10.5.c1]** The bound for large `q⁻`. -/
theorem met_good {d x q Q X u m : ℝ} (hd : 0 < d) (hdx : d ≤ x) (hq : 1 ≤ q) (hQ : Q ^ 2 = 2 * x * q) (hX : 0 < X)
    (hk : x + X ≤ 1) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) (hg : 16 * (1 + |u| + m ^ 2) ≤ d ^ 2 * q) :
    |lK x q X u m - lH Q x X u m| ≤ 2000 * ((1 + |u| + m ^ 2) / q) *
      (1 + |Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * lE x X u m))|) / d ^ 5 := by
  have hx : 0 < x := hd.trans_le hdx
  have hq0 : 0 < q := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hX1 : X ≤ 1 := by linarith
  obtain ⟨p1, p2, p3, p4, -, -⟩ := lP_props hx hX hu hm hs
  obtain ⟨σ, s0, s1, s2, s3⟩ := lK_form hx hX hu hm hs
  have hua : |u| = -u := abs_of_neg hu
  set W := 1 + |u| + m ^ 2 with hW
  have W1 : 1 ≤ W := by rw [hW]; nlinarith [abs_nonneg u, sq_nonneg m]
  have he : m ^ 2 - 2 * X * u ≤ lE x X u m := by unfold lE; nlinarith [mul_pos hx (neg_pos.2 hu)]
  have he2 : lE x X u m ≤ 2 * W := by unfold lE; rw [hW, hua]; nlinarith [sq_nonneg m, neg_pos.2 hu]
  set e := lE x X u m with hed
  have hk0 : 0 < x + X := by linarith
  have hdk : d ≤ x + X := by linarith
  have eP : x + X - x * u / q - (x + X) = x * |u| / q := by rw [hua]; ring
  have uq : |u| / q ≤ 1 := by
    rw [div_le_one hq0]
    have : d ^ 2 ≤ 1 := pow_le_one₀ hd.le (by linarith)
    nlinarith [sq_nonneg m, abs_nonneg u]
  have hP : |x + X - x * u / q - (x + X)| ≤ W / q := by
    rw [eP, abs_of_nonneg (by positivity)]
    gcongr
    nlinarith [abs_nonneg u, sq_nonneg m]
  have hσ2 : |σ ^ 2 - (x + X) ^ 2| ≤ 7 * (W / q) := by
    have e1 : σ ^ 2 - (x + X) ^ 2 = 2 * (x + X) * x * (|u| / q) + x ^ 2 * (|u| / q) * (|u| / q) - 2 * x * (e / q) := by
      rw [s2, hua]; ring
    have h1 : 0 ≤ 2 * (x + X) * x * (|u| / q) ∧ 2 * (x + X) * x * (|u| / q) ≤ 2 * (W / q) := by
      refine ⟨by positivity, ?_⟩
      calc 2 * (x + X) * x * (|u| / q) ≤ 2 * 1 * 1 * (W / q) := by
            gcongr
            nlinarith [abs_nonneg u, sq_nonneg m]
        _ = _ := by ring
    have h2 : 0 ≤ x ^ 2 * (|u| / q) * (|u| / q) ∧ x ^ 2 * (|u| / q) * (|u| / q) ≤ W / q := by
      refine ⟨by positivity, ?_⟩
      calc x ^ 2 * (|u| / q) * (|u| / q) ≤ 1 * 1 * (W / q) := by
            gcongr
            · exact pow_le_one₀ hx.le hx1
            · nlinarith [abs_nonneg u, sq_nonneg m]
        _ = _ := by ring
    have h3 : 0 ≤ 2 * x * (e / q) ∧ 2 * x * (e / q) ≤ 4 * (W / q) := by
      refine ⟨by positivity, ?_⟩
      calc 2 * x * (e / q) ≤ 2 * 1 * (2 * W / q) := by gcongr
        _ = _ := by ring
    rw [e1, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hA : |X * (x + X) + (x * X * u - x * m ^ 2) / q - X * (x + X)| ≤ W / q := by
    rw [add_sub_cancel_left, abs_div, abs_of_pos hq0]
    gcongr
    rw [show x * X * u - x * m ^ 2 = -(x * (X * |u| + m ^ 2)) by rw [hua]; ring, abs_neg, abs_of_nonneg (by positivity)]
    calc x * (X * |u| + m ^ 2) ≤ 1 * (1 * |u| + m ^ 2) := by gcongr
      _ ≤ W := by rw [hW]; linarith
  have hγ : 0 ≤ (m ^ 2 - 2 * X * u) / e ∧ (m ^ 2 - 2 * X * u) / e ≤ 1 := by
    refine ⟨div_nonneg ?_ p4.le, (div_le_one p4).2 he⟩
    nlinarith [sq_nonneg m, mul_pos hX (neg_pos.2 hu)]
  have hL : Real.log ((x + X - x * u / q + σ) / (x + X - x * u / q - σ)) =
      Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e)) + 2 * Real.log ((x + X - x * u / q + σ) / (2 * (x + X))) := by
    set Pb := x + X - x * u / q
    have h1 : 0 < Pb - σ := sub_pos.2 s1
    have h2 : 0 < Pb + σ := by linarith
    have h3 : (Pb + σ) * (Pb - σ) = 2 * x * e / q := by
      have : (Pb + σ) * (Pb - σ) = Pb ^ 2 - σ ^ 2 := by ring
      rw [this, s2]; ring
    have h4 : (Pb + σ) / (Pb - σ) = Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e) * ((Pb + σ) / (2 * (x + X))) ^ 2 := by
      have h5 : (Pb + σ) / (Pb - σ) = (Pb + σ) ^ 2 / ((Pb + σ) * (Pb - σ)) := by field_simp
      rw [h5, h3, hQ]
      field_simp
    rw [h4, Real.log_mul (by rw [hQ]; positivity) (by positivity), Real.log_pow]
    norm_num
  have key := lK_stable hd hdk hk (by positivity) (by
    rw [div_le_div_iff₀ hq0 (by norm_num)]
    have : d ^ 2 ≤ (x + X) ^ 2 := by gcongr
    nlinarith) hP s0 hσ2 hA hX.le hX1 hγ hL
  have eH : lH Q x X u m = X * Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e)) / (x + X) ^ 2 +
      ((x + X) * ((m ^ 2 - 2 * X * u) / e) - 2 * X) / (x + X) ^ 2 := by
    unfold lH
    rw [← add_div, ← hed]
    congr 1
    have h6 : x * m ^ 2 / e = X + ((x + X) * ((m ^ 2 - 2 * X * u) / e) - 2 * X) := by
      field_simp
      rw [hed]; unfold lE; ring
    rw [h6]; ring
  rw [s3, eH]
  exact key

set_option maxHeartbeats 4000000 in
/-- **[P5.V.1.L10.5.c] Pointwise bound at the same `x`**, everywhere in `(X, k⁻, k_T)`. -/
theorem met_point {d : ℝ} (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ x q Q X u m : ℝ, d ≤ x → 1 ≤ q → Q ^ 2 = 2 * x * q → 0 < X → x + X ≤ 1 →
    u < 0 → 0 < m →
    |(if m ^ 2 < 2 * X * (u + q) then lK x q X u m else 0) - lH Q x X u m| ≤
      C * (Real.sqrt q)⁻¹ * ((1 + |u| + m ^ 2) ^ 2 * (1 + (Real.sqrt |u|)⁻¹) * (Real.sqrt X)⁻¹) := by
  set J := ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, lAng a with hJ
  have J0 : 0 ≤ J := integral_nonneg fun a => by unfold lAng; positivity
  refine ⟨(10200 + 16 * J) / d ^ 6, by positivity, fun x q Q X u m hdx hq hQ hX hk hu hm => ?_⟩
  have hx : 0 < x := hd.trans_le hdx
  have hq0 : 0 < q := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hX1 : X ≤ 1 := by linarith
  have hd1 : d ≤ 1 := by linarith
  have hu' : 0 < |u| := abs_pos.2 hu.ne
  have hΛ := lH_log (m := m) hd hdx hq hQ hX hk hu
  have hH := lH_bound (m := m) Q hd hdx hx1 hX hu
  set Λ := 1 + |Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * lE x X u m))|
  have Λ1 : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  set W := 1 + |u| + m ^ 2 with hW
  have W1 : 1 ≤ W := by rw [hW]; nlinarith [sq_nonneg m]
  obtain ⟨g, hg⟩ : ∃ g, g = Real.sqrt q := ⟨_, rfl⟩
  have g2 : g ^ 2 = q := by rw [hg, Real.sq_sqrt hq0.le]
  have g0 : 0 < g := hg ▸ Real.sqrt_pos.2 hq0
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt X := ⟨_, rfl⟩
  have t2 : t ^ 2 = X := by rw [ht, Real.sq_sqrt hX.le]
  have t0 : 0 < t := ht ▸ Real.sqrt_pos.2 hX
  have t1 : t ≤ 1 := by rw [ht]; exact Real.sqrt_le_one.2 hX1
  have ti : 1 ≤ t⁻¹ := (one_le_inv₀ t0).2 t1
  obtain ⟨V, hV⟩ : ∃ V, V = (Real.sqrt |u|)⁻¹ := ⟨_, rfl⟩
  have V0 : 0 < V := hV ▸ inv_pos.2 (Real.sqrt_pos.2 hu')
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).2 hd1
  rw [← hg, ← hV] at hΛ
  rw [← hg, ← hV, ← ht]
  set D := d⁻¹ with hD
  set M := g⁻¹ * (W ^ 2 * (1 + V) * t⁻¹) with hM
  have M0 : 0 < M := by positivity
  have hΛ' : Λ ≤ 5 * D * g * W * (1 + V) := by rw [hD]; exact hΛ.trans_eq (by ring)
  have eC : (10200 + 16 * J) / d ^ 6 * g⁻¹ * (W ^ 2 * (1 + V) * t⁻¹) = (10200 + 16 * J) * D ^ 6 * M := by
    rw [hD, hM, inv_pow]; ring
  have hH' : |lH Q x X u m| ≤ (1 + X * Λ) * D ^ 2 := by rw [hD, inv_pow, ← div_eq_mul_inv]; exact hH
  have pD : ∀ n ≤ 6, D ^ n ≤ D ^ 6 := fun n hn => pow_le_pow_right₀ di hn
  rw [eC]
  split_ifs with hs
  · rcases le_or_gt (16 * W) (d ^ 2 * q) with hgood | hbad
    · have h := met_good hd hdx hq hQ hX hk hu hm hs hgood
      refine h.trans ?_
      calc 2000 * (W / q) * Λ / d ^ 5 = 2000 * (W / q) * Λ * D ^ 5 := by rw [hD, inv_pow]; ring
        _ ≤ 2000 * (W / q) * (5 * D * g * W * (1 + V)) * D ^ 5 := by gcongr
        _ = 10000 * D ^ 6 * (g⁻¹ * (W ^ 2 * (1 + V) * 1)) := by rw [← g2]; field_simp; ring
        _ ≤ 10000 * D ^ 6 * M := by rw [hM]; gcongr
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) M0.le
          linarith
    · have hb : 1 ≤ 16 * W * D ^ 2 / g ^ 2 := by
        rw [le_div_iff₀ (by positivity), hD, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), g2]
        linarith
      have k1 : |lK x q X u m| ≤ J * D * g * (t⁻¹ * V) := by
        refine (lK_crude hx hX hk hu hm hs).trans ?_
        rw [← hJ, ← hg, ← hV, ← ht, div_eq_mul_inv, hD]
        gcongr
      have k2 : |lH Q x X u m| ≤ 10 * D ^ 3 * g * W * (1 + V) := by
        refine hH'.trans ?_
        have : 1 + X * Λ ≤ 2 * Λ := by nlinarith
        calc (1 + X * Λ) * D ^ 2 ≤ 2 * (5 * D * g * W * (1 + V)) * D ^ 2 := by gcongr; linarith
          _ = _ := by ring
      have k3 : J * D * g * (t⁻¹ * V) * (16 * W * D ^ 2 / g ^ 2) ≤ 16 * J * D ^ 6 * M := by
        calc _ = 16 * J * D ^ 3 * (g⁻¹ * (W * V * t⁻¹)) := by field_simp
          _ ≤ 16 * J * D ^ 6 * (g⁻¹ * (W ^ 2 * (1 + V) * t⁻¹)) := by
            gcongr
            · norm_num
            · nlinarith
            · linarith
      have k4 : 10 * D ^ 3 * g * W * (1 + V) * (16 * W * D ^ 2 / g ^ 2) ≤ 160 * D ^ 6 * M := by
        calc _ = 160 * D ^ 5 * (g⁻¹ * (W ^ 2 * (1 + V) * 1)) := by field_simp; ring
          _ ≤ _ := by
            rw [hM]; gcongr
            norm_num
      have k5 : ∀ A : ℝ, 0 ≤ A → A ≤ A * (16 * W * D ^ 2 / g ^ 2) := fun A hA => le_mul_of_one_le_right hA hb
      have k6 := k5 (J * D * g * (t⁻¹ * V)) (by positivity)
      have k7 := k5 (10 * D ^ 3 * g * W * (1 + V)) (by positivity)
      have k8 : 0 ≤ D ^ 6 * M := by positivity
      calc _ ≤ |lK x q X u m| + |lH Q x X u m| := abs_sub _ _
        _ ≤ 16 * J * D ^ 6 * M + 160 * D ^ 6 * M := by linarith
        _ ≤ _ := by nlinarith
  · have hqX : q * X ≤ W := by
      have := not_lt.1 hs
      rw [hW, abs_of_neg hu]
      nlinarith [sq_nonneg m, mul_le_mul_of_nonneg_right hX1 (neg_pos.2 hu).le]
    have h1 : g * t ≤ W := by
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [mul_pow, g2, t2]
      nlinarith
    have m1 : 1 ≤ M := by
      rw [hM]
      have : g⁻¹ * (W ^ 2 * (1 + V) * t⁻¹) = W ^ 2 * (1 + V) / (g * t) := by field_simp
      rw [this, le_div_iff₀ (by positivity), one_mul]
      nlinarith [sq_nonneg W]
    have m2 : X * Λ ≤ 5 * D * M := by
      calc X * Λ ≤ X * (5 * D * g * W * (1 + V)) := by gcongr
        _ = 5 * D * (g⁻¹ * ((q * X) * W * (1 + V) * 1)) := by rw [← g2]; field_simp
        _ ≤ 5 * D * (g⁻¹ * (W * W * (1 + V) * t⁻¹)) := by gcongr
        _ = _ := by rw [hM]; ring
    rw [zero_sub, abs_neg]
    calc _ ≤ (1 + X * Λ) * D ^ 2 := hH'
      _ ≤ (M * D + 5 * D * M) * D ^ 2 := by
          gcongr
          nlinarith
      _ = 6 * D ^ 3 * M := by ring
      _ ≤ 6 * D ^ 6 * M := by gcongr; norm_num
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) M0.le
          linarith

set_option maxHeartbeats 4000000 in
/-- **[P5.V.1.L10.5.d] The region integrand is Lipschitz in `x`.** -/
theorem lH_lip {d x₀ x₁ Q X u m : ℝ} (hd : 0 < d) (h1 : d ≤ x₁) (h01 : x₁ ≤ x₀) (h0 : x₀ ≤ 1) (hQ : 0 < Q) (hX : 0 < X) (hX1 : X ≤ 1)
    (hu : u < 0) :
    |gk (x₀ + X) * lH Q x₀ X u m - gk (x₁ + X) * lH Q x₁ X u m| ≤
      84 / d ^ 3 * (x₀ - x₁) * (1 + |Real.log (Q ^ 2 * (x₁ + X) ^ 2 / (x₁ ^ 2 * lE x₁ X u m))|) := by
  have hx1 : 0 < x₁ := hd.trans_le h1
  have hx0 : 0 < x₀ := hx1.trans_le h01
  have hd1 : d ≤ 1 := by linarith
  have hu' := neg_pos.2 hu
  have hH := lH_bound (m := m) Q hd h1 (h01.trans h0) hX hu
  have e1p : 2 * x₁ * -u ≤ lE x₁ X u m ∧ m ^ 2 ≤ lE x₁ X u m := by
    unfold lE; constructor <;> nlinarith [mul_pos hx1 hu', mul_pos hX hu', sq_nonneg m]
  have e10 : 0 < lE x₁ X u m := lt_of_lt_of_le (by positivity) e1p.1
  have e01 : lE x₀ X u m = lE x₁ X u m + 2 * (x₀ - x₁) * -u := by unfold lE; ring
  obtain ⟨g1, g2, -⟩ := gk_props
  set e₁ := lE x₁ X u m with he1
  set e₀ := lE x₀ X u m with he0
  set Δ := x₀ - x₁ with hΔ
  have Δ0 : 0 ≤ Δ := sub_nonneg.2 h01
  have e00 : 0 < e₀ := by rw [e01]; positivity
  have he10 : e₁ ≤ e₀ := by rw [e01]; linarith [show 0 ≤ 2 * Δ * -u by positivity]
  set L₁ := Real.log (Q ^ 2 * (x₁ + X) ^ 2 / (x₁ ^ 2 * e₁)) with hL1
  set L₀ := Real.log (Q ^ 2 * (x₀ + X) ^ 2 / (x₀ ^ 2 * e₀)) with hL0
  set Λ := 1 + |L₁| with hΛ
  have Λ1 : 1 ≤ Λ := le_add_of_nonneg_right (abs_nonneg _)
  have k1 : 0 < x₁ + X := by linarith
  have k0 : 0 < x₀ + X := by linarith
  have lr : ∀ a b : ℝ, 0 < b → b ≤ a → a - b ≤ b * (Δ / d) → |Real.log a - Real.log b| ≤ Δ / d := by
    intro a b hb hab h
    have ha : 0 < a := hb.trans_le hab
    rw [← Real.log_div ha.ne' hb.ne', abs_of_nonneg (Real.log_nonneg ((one_le_div hb).2 hab))]
    refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
    rw [div_sub_one hb.ne', div_le_iff₀ hb]
    linarith
  have hLL : |L₀ - L₁| ≤ 5 * (Δ / d) := by
    have a1 := lr (x₀ + X) (x₁ + X) k1 (by linarith) (by
      rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith)
    have a2 := lr x₀ x₁ hx1 h01 (by rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith)
    have a3 := lr e₀ e₁ e10 he10 (by
      rw [mul_div_assoc', le_div_iff₀ hd, e01]
      nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg Δ0 hu'.le), mul_le_mul_of_nonneg_left e1p.1 Δ0])
    have ex : ∀ x e : ℝ, 0 < x → 0 < e → Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e)) =
        2 * Real.log Q + 2 * Real.log (x + X) - (2 * Real.log x + Real.log e) := fun x e hx he => by
      have : 0 < x + X := by linarith
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) he.ne', Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num
    rw [hL0, hL1, ex x₀ e₀ hx0 e00, ex x₁ e₁ hx1 e10]
    rw [abs_le] at a1 a2 a3 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have hmm : |x₀ * m ^ 2 / e₀ - x₁ * m ^ 2 / e₁| ≤ Δ := by
    have : x₀ * m ^ 2 / e₀ - x₁ * m ^ 2 / e₁ = Δ * ((m ^ 2 / e₀) * ((e₁ - 2 * x₁ * -u) / e₁)) := by
      have hx : x₀ = x₁ + Δ := by rw [hΔ]; ring
      rw [div_sub_div _ _ e00.ne' e10.ne', div_mul_div_comm, mul_div_assoc']
      congr 1
      rw [e01, hx]; ring
    rw [this, abs_mul, abs_of_nonneg Δ0]
    refine mul_le_of_le_one_right Δ0 ?_
    have b1 : 0 ≤ m ^ 2 / e₀ ∧ m ^ 2 / e₀ ≤ 1 := ⟨by positivity, (div_le_one e00).2 (e1p.2.trans he10)⟩
    have b2 : 0 ≤ (e₁ - 2 * x₁ * -u) / e₁ ∧ (e₁ - 2 * x₁ * -u) / e₁ ≤ 1 :=
      ⟨div_nonneg (by linarith [e1p.1]) e10.le, (div_le_one e10).2 (by linarith [show 0 ≤ 2 * x₁ * -u by positivity])⟩
    rw [abs_of_nonneg (mul_nonneg b1.1 b2.1)]
    exact (mul_le_of_le_one_right b1.1 b2.2).trans b1.2
  set N₀ := x₀ * m ^ 2 / e₀ + X * (L₀ - 1) with hN0
  set N₁ := x₁ * m ^ 2 / e₁ + X * (L₁ - 1) with hN1
  have hNN : |N₀ - N₁| ≤ 6 * (Δ / d) := by
    have h5 : N₀ - N₁ = (x₀ * m ^ 2 / e₀ - x₁ * m ^ 2 / e₁) + X * (L₀ - L₁) := by rw [hN0, hN1]; ring
    have h6 : |X * (L₀ - L₁)| ≤ 1 * (5 * (Δ / d)) := by rw [abs_mul, abs_of_pos hX]; gcongr
    have h7 : Δ ≤ Δ / d := by rw [le_div_iff₀ hd]; nlinarith
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hN1b : |N₁| ≤ 2 * Λ := by
    have h5 : |x₁ * m ^ 2 / e₁| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one e10]
      nlinarith [sq_nonneg m, e1p.2, h01.trans h0]
    have h6 : |X * (L₁ - 1)| ≤ 1 * Λ := by
      rw [abs_mul, abs_of_pos hX]
      have : |L₁ - 1| ≤ Λ := (abs_sub _ _).trans (by rw [abs_one, hΛ]; linarith)
      gcongr
    refine (abs_add_le _ _).trans ?_
    linarith
  have hHH : |lH Q x₀ X u m - lH Q x₁ X u m| ≤ 10 * (Δ * Λ / d ^ 3) := by
    have h5 : lH Q x₀ X u m - lH Q x₁ X u m =
        (N₀ - N₁) / (x₀ + X) ^ 2 - N₁ * (Δ * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2)) := by
      unfold lH
      rw [← he1, ← he0, ← hL1, ← hL0, ← hN0, ← hN1]
      field_simp
      rw [hΔ]; ring
    have h6 : |(N₀ - N₁) / (x₀ + X) ^ 2| ≤ 6 * (Δ / d) / d ^ 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (x₀ + X) ^ 2)]
      gcongr
      linarith
    have h7 : Δ * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2) ≤ 2 * Δ / d ^ 3 := by
      calc _ ≤ Δ * ((x₀ + X) + (x₀ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2) := by gcongr
        _ = 2 * Δ / ((x₀ + X) * (x₁ + X) ^ 2) := by field_simp; ring
        _ ≤ 2 * Δ / (d * d ^ 2) := by
            gcongr
            · linarith
            · linarith
        _ = _ := by ring
    have h8 : |N₁ * (Δ * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2))| ≤ 2 * Λ * (2 * Δ / d ^ 3) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Δ * ((x₀ + X) + (x₁ + X)) / ((x₀ + X) ^ 2 * (x₁ + X) ^ 2))]
      gcongr
    rw [h5]
    refine (abs_sub _ _).trans ?_
    have h9 : 6 * (Δ / d) / d ^ 2 ≤ 6 * (Δ * Λ / d ^ 3) := by
      have : 6 * (Δ / d) / d ^ 2 = 6 * (Δ * 1 / d ^ 3) := by field_simp
      rw [this]; gcongr
    have h10 : 2 * Λ * (2 * Δ / d ^ 3) = 4 * (Δ * Λ / d ^ 3) := by ring
    linarith
  have hH1 : |lH Q x₁ X u m| ≤ 2 * Λ / d ^ 2 := by
    refine hH.trans ?_
    gcongr
    nlinarith
  have h5 : gk (x₀ + X) * lH Q x₀ X u m - gk (x₁ + X) * lH Q x₁ X u m =
      gk (x₀ + X) * (lH Q x₀ X u m - lH Q x₁ X u m) + (gk (x₀ + X) - gk (x₁ + X)) * lH Q x₁ X u m := by ring
  have h6 : |gk (x₀ + X) * (lH Q x₀ X u m - lH Q x₁ X u m)| ≤ 6 * (10 * (Δ * Λ / d ^ 3)) := by
    rw [abs_mul, abs_of_nonneg (g1 _).1]
    exact mul_le_mul (g1 _).2 hHH (abs_nonneg _) (by norm_num)
  have h7 : |(gk (x₀ + X) - gk (x₁ + X)) * lH Q x₁ X u m| ≤ 12 * Δ * (2 * Λ / d ^ 2) := by
    rw [abs_mul]
    have := g2 (x₀ + X) (x₁ + X) k0 k1
    rw [show x₀ + X - (x₁ + X) = Δ by rw [hΔ]; ring, abs_of_nonneg Δ0] at this
    gcongr
  have h8 : 12 * Δ * (2 * Λ / d ^ 2) ≤ 24 * (Δ * Λ / d ^ 3) := by
    have : 12 * Δ * (2 * Λ / d ^ 2) = 24 * (Δ * Λ * d / d ^ 3) := by field_simp; ring
    rw [this]
    have : Δ * Λ * d ≤ Δ * Λ := mul_le_of_le_one_right (by positivity) hd1
    gcongr
  rw [h5]
  refine (abs_add_le _ _).trans ?_
  have h9 : 84 / d ^ 3 * Δ * Λ = 84 * (Δ * Λ / d ^ 3) := by ring
  rw [h9]
  linarith

end DISFact.NonVac
