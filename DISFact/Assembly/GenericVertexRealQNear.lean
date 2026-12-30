import DISFact.Assembly.GenericVertexRealQPt

/-!
# [P5.G.r.4] Metric mode for a general density: distance to the limit at fixed `(k⁻, k_T)`

In the bulk `h w² ≤ c` the distance is `h^{β/2}` times a power of `w` ([P5.G.r.4.2]). The uniform bounds decay like `w^{-s}`, `s > 2`. Interpolation
gives a power of `h = 1/q⁻` that does not depend on `δ`, times an integrable function of `(k⁻, k_T)` ([P5.G.r.4.3]).
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M a : ℝ}

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.4.1] The limit integrand is Hölder continuous in the plus fraction near `x`**, also where `k² → 0`. -/
theorem genPhi_holder (hG : GenDens G α M) (hP : GenPlus G a) {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h : ℝ) (ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), 0 < h → h ≤ 1 → ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
      ∀ ξ ∈ Icc (x / 2) ((1 + x) / 2), ∀ ξ' ∈ Icc (x / 2) ((1 + x) / 2),
        ‖genPhi G x h ε z ξ - genPhi G x h ε z ξ'‖ ≤ C * zW z ^ 2 * |ξ - ξ'| ^ (min α a) := by
  have hα := hG.exp_pos
  have hα1 := hG.exp_le
  obtain ⟨β, hβ⟩ : ∃ β, β = min α a := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; exact lt_min hα hP.pos
  have βα : β ≤ α := hβ ▸ min_le_left _ _
  have βa : β ≤ a := hβ ▸ min_le_right _ _
  rw [← hβ]
  obtain ⟨B, hB, hBc⟩ := line_const hδ hδ1
  obtain ⟨C1, h1⟩ := hP.hol (min (x / 2) ((1 - x) / 2)) (lt_min (by positivity) (by linarith))
  obtain ⟨C2, h2⟩ := hG.holder (x / 2) (by positivity)
  obtain ⟨Dg, hDg, h3⟩ := hG.bdd (x := x / 2) (by positivity)
  obtain ⟨R, hR⟩ : ∃ R, R = 2 / x := ⟨_, rfl⟩
  have R2 : 2 ≤ R := by rw [hR, le_div_iff₀ hx]; linarith
  have xR : x * R = 2 := by rw [hR]; field_simp
  obtain ⟨D, hD⟩ : ∃ D, D = |C2| * ((1 - x) / 2) ^ (-M) * R ^ α := ⟨_, rfl⟩
  have xx : 0 < (1 - x) / 2 := by linarith
  have D0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨Cq, hCq⟩ : ∃ Cq, Cq = 4 * R * (|C1| + (2 + 1 / δ) * D * (3 * R ^ 2)) := ⟨_, rfl⟩
  have Cq0 : 0 ≤ Cq := by rw [hCq]; positivity
  refine ⟨|C1| * (R * (5 * B) + B) + Dg * R ^ 2 * (5 * B) + 2 * B * (R * Cq + R ^ 2 * (Dg * (4 * R))), by positivity,
    fun h ε z h0 hh1 hε hεδ ξ hξ ξ' hξ' => ?_⟩
  obtain ⟨w1, w2, w3⟩ := zW_ge z
  obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
  rw [← hw] at w1 w2 w3 ⊢
  have T0 := sq_nonneg ‖z.2‖
  have w0 : 0 < w := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = |ξ - ξ'| := ⟨_, rfl⟩
  have Δ0 : 0 ≤ Δ := hΔ ▸ abs_nonneg _
  have Δ1 : Δ ≤ 1 := by rw [hΔ, abs_le]; constructor <;> linarith [hξ.1, hξ.2, hξ'.1, hξ'.2]
  have Δβ : 0 ≤ Δ ^ β := Real.rpow_nonneg Δ0 _
  have ex : ∀ y : ℝ, β ≤ y → Δ ^ y ≤ Δ ^ β := fun y hy => Real.rpow_le_rpow_of_exponent_ge' Δ0 Δ1 β0.le hy
  have Δ2 : Δ ≤ Δ ^ β := (Real.rpow_one Δ).symm.le.trans (ex 1 (βα.trans hα1))
  -- facts at one point
  have P : ∀ ξ ∈ Icc (x / 2) ((1 + x) / 2), 0 < ξ ∧ 0 < ξ⁻¹ ∧ ξ⁻¹ ≤ R ∧ (genA x z ξ ≤ 0 → G ξ z.1 z.2 = 0) ∧ ‖G ξ z.1 z.2‖ ≤ D * |genA x z ξ| ^ α ∧
      genA x z ξ ≤ 4 * R * w ∧ ‖G ξ z.1 z.2‖ ≤ Dg ∧ genA x z ξ = x * (‖z.2‖ ^ 2 / 2 * ξ⁻¹ ^ 2 - z.1 * ξ⁻¹) := fun ξ hξ => by
    have ξ0 : 0 < ξ := by linarith [hξ.1]
    have ξ1 : ξ < 1 := by linarith [hξ.2]
    have i0 : 0 < ξ⁻¹ := inv_pos.2 ξ0
    have i1 : ξ⁻¹ ≤ R := by rw [hR, inv_le_comm₀ ξ0 (by positivity), inv_div]; exact hξ.1
    have e : genA x z ξ = x * (‖z.2‖ ^ 2 / 2 * ξ⁻¹ ^ 2 - z.1 * ξ⁻¹) := by unfold genA; field_simp
    refine ⟨ξ0, i0, i1, fun hA => ?_, ?_, ?_, h3 _ _ _ hξ.1, e⟩
    · refine hG.space _ _ _ ξ0 ?_
      by_contra hc
      have : 0 < ‖z.2‖ ^ 2 - 2 * ξ * z.1 := by linarith
      have : 0 < genA x z ξ := by unfold genA; positivity
      linarith
    · have q1 := h2 ξ z.1 (‖z.2‖ ^ 2 / (2 * ξ)) z.2 hξ.1 ξ1
      rw [hG.space ξ (‖z.2‖ ^ 2 / (2 * ξ)) z.2 ξ0 (le_of_eq (by field_simp)), sub_zero] at q1
      have q2 : |z.1 - ‖z.2‖ ^ 2 / (2 * ξ)| ≤ R * |genA x z ξ| := by
        have e2 : z.1 - ‖z.2‖ ^ 2 / (2 * ξ) = -(ξ / x) * genA x z ξ := by unfold genA; field_simp; ring
        rw [e2, abs_mul, abs_neg, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [hR]; gcongr; linarith
      have q3 : (1 - ξ) ^ (-M) ≤ ((1 - x) / 2) ^ (-M) := Real.rpow_le_rpow_of_nonpos xx (by linarith [hξ.2]) (by linarith [hG.growth])
      have q4 : |z.1 - ‖z.2‖ ^ 2 / (2 * ξ)| ^ α ≤ R ^ α * |genA x z ξ| ^ α := by
        rw [← Real.mul_rpow (by linarith) (abs_nonneg _)]
        exact Real.rpow_le_rpow (abs_nonneg _) q2 hα.le
      have q5 : 0 ≤ (1 - ξ) ^ (-M) := Real.rpow_nonneg (by linarith) _
      calc _ ≤ C2 * (1 - ξ) ^ (-M) * |z.1 - ‖z.2‖ ^ 2 / (2 * ξ)| ^ α := q1
        _ ≤ |C2| * ((1 - x) / 2) ^ (-M) * (R ^ α * |genA x z ξ| ^ α) := by
            have := le_abs_self C2
            gcongr
        _ = _ := by rw [hD]; ring
    · rw [e]
      have t1 : ξ⁻¹ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ i0.le i1 2
      have t2 : ‖z.2‖ ^ 2 / 2 * ξ⁻¹ ^ 2 ≤ w / 2 * R ^ 2 := by gcongr
      have t3 : -(z.1 * ξ⁻¹) ≤ w * R := by
        have := neg_le_abs (z.1 * ξ⁻¹)
        rw [abs_mul, abs_of_pos i0] at this
        exact this.trans (mul_le_mul w2 i1 i0.le w0.le)
      have t4 : x * (w / 2 * R ^ 2 + w * R) = w * R + 2 * w := by linear_combination (w / 2 * R + w) * xR
      have t5 : x * (‖z.2‖ ^ 2 / 2 * ξ⁻¹ ^ 2 - z.1 * ξ⁻¹) ≤ x * (w / 2 * R ^ 2 + w * R) := mul_le_mul_of_nonneg_left (by linarith) hx.le
      nlinarith
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := P ξ hξ
  obtain ⟨p1', p2', p3', p4', p5', p6', p7', p8'⟩ := P ξ' hξ'
  obtain ⟨g, hg⟩ : ∃ g, g = G ξ z.1 z.2 := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = G ξ' z.1 z.2 := ⟨_, rfl⟩
  rw [← hg] at p4 p5 p7
  rw [← hg'] at p4' p5' p7'
  have dg : ‖g - g'‖ ≤ |C1| * Δ ^ β := by
    have m1 := min_le_left (x / 2) ((1 - x) / 2)
    have m2 := min_le_right (x / 2) ((1 - x) / 2)
    have := h1 ξ ξ' z.1 z.2 (by linarith [hξ.1]) (by linarith [hξ.2]) (by linarith [hξ'.1]) (by linarith [hξ'.2])
    rw [← hg, ← hg', ← hΔ] at this
    exact this.trans (mul_le_mul (le_abs_self _) (ex a βa) (Real.rpow_nonneg Δ0 _) (abs_nonneg _))
  have dr : |ξ⁻¹ - ξ'⁻¹| ≤ R ^ 2 * Δ := by
    rw [show ξ⁻¹ - ξ'⁻¹ = (ξ' - ξ) * (ξ⁻¹ * ξ'⁻¹) by field_simp, abs_mul, abs_sub_comm, ← hΔ, abs_of_pos (by positivity), mul_comm, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul p3 p3' p2'.le (by linarith)) Δ0
  have dA : |genA x z ξ - genA x z ξ'| ≤ 3 * R ^ 2 * w * Δ := by
    rw [p8, p8', show x * (‖z.2‖ ^ 2 / 2 * ξ⁻¹ ^ 2 - z.1 * ξ⁻¹) - x * (‖z.2‖ ^ 2 / 2 * ξ'⁻¹ ^ 2 - z.1 * ξ'⁻¹) =
      x * (‖z.2‖ ^ 2 / 2 * (ξ⁻¹ + ξ'⁻¹) - z.1) * (ξ⁻¹ - ξ'⁻¹) by ring, abs_mul]
    have t1 : |x * (‖z.2‖ ^ 2 / 2 * (ξ⁻¹ + ξ'⁻¹) - z.1)| ≤ 3 * w := by
      rw [abs_mul, abs_of_pos hx]
      have t2 : |‖z.2‖ ^ 2 / 2 * (ξ⁻¹ + ξ'⁻¹) - z.1| ≤ w * R + w := by
        refine (abs_sub _ _).trans (add_le_add ?_ w2)
        rw [abs_of_nonneg (by positivity)]
        calc _ ≤ w / 2 * (R + R) := by gcongr
          _ = _ := by ring
      calc _ ≤ x * (w * R + w) := mul_le_mul_of_nonneg_left t2 hx.le
        _ = 2 * w + x * w := by linear_combination w * xR
        _ ≤ _ := by nlinarith
    calc _ ≤ 3 * w * (R ^ 2 * Δ) := mul_le_mul t1 dr (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have dAα : |genA x z ξ - genA x z ξ'| ^ α ≤ 3 * R ^ 2 * w * Δ ^ β := by
    have c1 : 1 ≤ 3 * R ^ 2 * w := by nlinarith
    calc _ ≤ (3 * R ^ 2 * w * Δ) ^ α := Real.rpow_le_rpow (abs_nonneg _) dA hα.le
      _ = (3 * R ^ 2 * w) ^ α * Δ ^ α := Real.mul_rpow (by linarith) Δ0
      _ ≤ (3 * R ^ 2 * w) * Δ ^ β := by
          refine mul_le_mul ?_ (ex α βα) (Real.rpow_nonneg Δ0 _) (by linarith)
          exact (Real.rpow_le_rpow_of_exponent_le c1 hα1).trans_eq (Real.rpow_one _)
  have W1 : 1 ≤ 4 * R * w := by nlinarith
  have dQ := vir_holder hε hεδ hδ hα hα1 p4 p4' p5 p5' D0 p6 p6' W1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = g * ((genA x z ξ : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = g' * ((genA x z ξ' : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  rw [← hQ, ← hQ'] at dQ
  have dQ1 : ‖Q - Q'‖ ≤ Cq * w ^ 2 * Δ ^ β := by
    have c1 : 0 ≤ 1 / δ := by positivity
    refine dQ.trans ?_
    calc _ ≤ 4 * R * w * (|C1| * Δ ^ β + (2 + 1 / δ) * D * (3 * R ^ 2 * w * Δ ^ β)) := by gcongr
      _ ≤ 4 * R * w * ((|C1| * w) * Δ ^ β + (2 + 1 / δ) * D * (3 * R ^ 2 * w * Δ ^ β)) := by
          have : |C1| ≤ |C1| * w := le_mul_of_one_le_right (abs_nonneg _) w1
          gcongr
      _ = _ := by rw [hCq]; ring
  have nQ' : ‖Q'‖ ≤ Dg * (4 * R) * w := by
    rw [hQ']
    rcases le_or_gt (genA x z ξ') 0 with hA | hA
    · rw [p4' hA, zero_mul, norm_zero]; positivity
    · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hA, neg_re, hεδ, neg_neg, mul_assoc]
      refine mul_le_mul p7' ?_ (Real.rpow_nonneg hA.le _) hDg
      exact (Real.rpow_le_rpow hA.le p6' hδ.le).trans ((Real.rpow_le_rpow_of_exponent_le W1 (by linarith)).trans_eq (Real.rpow_one _))
  -- the closed form
  obtain ⟨b1, b2, b3⟩ := hBc ε hεδ
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 2 * (1 + ε) * x * betaIntegral (1 - ε) (1 - ε) - 2 * x * betaIntegral (-ε) (1 - ε) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = -(2 * ε * betaIntegral (1 - ε) (1 - ε)) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = 2 * x * (Gamma ε * Gamma (1 - ε)) * (h : ℂ) ^ (-ε) := ⟨_, rfl⟩
  have nx : ‖(x : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hx.le]; exact hx1.le
  have n1 : ‖c1‖ ≤ 5 * B := by
    rw [hc1]
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖(1 + ε : ℂ)‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    simp only [norm_mul, Complex.norm_ofNat]
    calc _ ≤ 2 * (5 / 4) * 1 * B + 2 * 1 * B := by gcongr
      _ ≤ _ := by linarith
  have n2 : ‖c2‖ ≤ B := by
    rw [hc2, norm_neg]
    simp only [norm_mul, Complex.norm_ofNat]
    calc _ ≤ 2 * (1 / 4) * B := by gcongr
      _ ≤ _ := by linarith
  have n3 : ‖c3‖ ≤ 2 * B := by
    rw [hc3]
    have e1 : ‖(h : ℂ) ^ (-ε)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos h0, neg_re, hεδ, neg_neg]; exact Real.rpow_le_one h0.le hh1 hδ.le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc _ ≤ 2 * 1 * B * 1 := by gcongr
      _ = _ := by ring
  have form : ∀ ξ ∈ Icc (x / 2) ((1 + x) / 2), genPhi G x h ε z ξ = G ξ z.1 z.2 * ((ξ⁻¹ : ℝ) * c1 + c2) -
      c3 * ((ξ⁻¹ : ℝ) * (G ξ z.1 z.2 * ((genA x z ξ : ℝ) : ℂ) ^ (-ε))) := fun ξ hξ => by
    obtain ⟨q1, -, -, q4, -⟩ := P ξ hξ
    have ξC : (ξ : ℂ) ≠ 0 := by exact_mod_cast q1.ne'
    unfold genPhi
    rcases le_or_gt (genA x z ξ) 0 with hA | hA
    · rw [q4 hA]; ring
    · unfold sB0
      rw [ofReal_mul h, mul_cpow_ofReal_nonneg h0.le hA.le, hc1, hc2, hc3]
      push_cast; field_simp; ring
  rw [form ξ hξ, form ξ' hξ', ← hg, ← hg', ← hQ, ← hQ']
  rw [show g * ((ξ⁻¹ : ℝ) * c1 + c2) - c3 * ((ξ⁻¹ : ℝ) * Q) - (g' * ((ξ'⁻¹ : ℝ) * c1 + c2) - c3 * ((ξ'⁻¹ : ℝ) * Q')) =
    (g - g') * ((ξ⁻¹ : ℝ) * c1 + c2) + g' * (((ξ⁻¹ - ξ'⁻¹ : ℝ) : ℂ) * c1) - c3 * ((ξ⁻¹ : ℝ) * (Q - Q') + ((ξ⁻¹ - ξ'⁻¹ : ℝ) : ℂ) * Q') by push_cast; ring]
  have dr' : |ξ⁻¹ - ξ'⁻¹| ≤ R ^ 2 * Δ ^ β := dr.trans (mul_le_mul_of_nonneg_left Δ2 (by positivity))
  have R0 : 0 ≤ R := by linarith
  have s1 : ‖((ξ⁻¹ : ℝ) : ℂ) * c1 + c2‖ ≤ R * (5 * B) + B := (norm_add_le _ _).trans (add_le_add (by
    rw [norm_mul, norm_real, Real.norm_of_nonneg p2.le]; exact mul_le_mul p3 n1 (norm_nonneg _) R0) n2)
  have s2 : ‖((ξ⁻¹ - ξ'⁻¹ : ℝ) : ℂ) * c1‖ ≤ R ^ 2 * Δ ^ β * (5 * B) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]; exact mul_le_mul dr' n1 (norm_nonneg _) (by positivity)
  have s3 : ‖((ξ⁻¹ : ℝ) : ℂ) * (Q - Q') + ((ξ⁻¹ - ξ'⁻¹ : ℝ) : ℂ) * Q'‖ ≤ R * (Cq * w ^ 2 * Δ ^ β) + R ^ 2 * Δ ^ β * (Dg * (4 * R) * w) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_real, Real.norm_of_nonneg p2.le]; exact mul_le_mul p3 dQ1 (norm_nonneg _) R0
    · rw [norm_mul, norm_real, Real.norm_eq_abs]; exact mul_le_mul dr' nQ' (norm_nonneg _) (by positivity)
  have w12 : w ≤ w ^ 2 := by nlinarith
  have w11 : 1 ≤ w ^ 2 := by nlinarith
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul g', norm_mul c3]
  calc _ ≤ |C1| * Δ ^ β * (R * (5 * B) + B) + Dg * (R ^ 2 * Δ ^ β * (5 * B)) +
        2 * B * (R * (Cq * w ^ 2 * Δ ^ β) + R ^ 2 * Δ ^ β * (Dg * (4 * R) * w)) := by gcongr
    _ = (|C1| * (R * (5 * B) + B) + Dg * R ^ 2 * (5 * B)) * 1 * Δ ^ β + 2 * B * (R * Cq * w ^ 2 + R ^ 2 * (Dg * (4 * R)) * w) * Δ ^ β := by ring
    _ ≤ (|C1| * (R * (5 * B) + B) + Dg * R ^ 2 * (5 * B)) * w ^ 2 * Δ ^ β + 2 * B * (R * Cq * w ^ 2 + R ^ 2 * (Dg * (4 * R)) * w ^ 2) * Δ ^ β := by gcongr
    _ = _ := by rw [← hΔ]; ring

/-- **[P5.G.r.4.h1]** The limit integrand is measurable in the plus fraction. -/
theorem measurable_genPhi (hG : GenDens G α M) (x h : ℝ) (ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : Measurable (genPhi G x h ε z) := by
  have m1 : Measurable fun ξ : ℝ => G ξ z.1 z.2 := hG.meas.comp (f := fun ξ : ℝ => (ξ, z.1, z.2)) (by fun_prop)
  have m2 : Measurable (genA x z) := by unfold genA; fun_prop
  unfold genPhi sB0
  fun_prop

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.4.2] Distance to the limit in the bulk.** The powers `n` and `β/2` do not depend on `δ`. -/
theorem genI_bulk (hG : GenDens G α M) (hP : GenPlus G a) {x s Cd : ℝ} (hx : 0 < x) (hx1 : x < 1) (hs : 0 < s) (hCd : 0 ≤ Cd)
    (hdec : ∀ (ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), x / 2 ≤ ξ → zW z * ‖G ξ z.1 z.2‖ ≤ Cd * zW z ^ (-s)) :
    ∃ n : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x' q : ℝ) (A ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), |x' - x| ≤ q⁻¹ → x / 2 ≤ x' → x' ≤ 1 → 1 ≤ q → ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
        q⁻¹ * zW z ^ 2 ≤ min (x ^ 2 / 64) ((1 - x) / 8) → Integrable (fun K => genI G x' q A ε z K) →
        ‖(∫ K, genI G x' q A ε z K) - metC0 A ε q * endS ε (genPhi G x q⁻¹ ε z) x‖ ≤
          ‖A‖ * (2 * q) ^ δ * (C * zW z ^ n * q⁻¹ ^ (min α a / 2)) := by
  obtain ⟨n, hn⟩ := bulkG_near (c := 1) hx hx1 zero_le_one
  obtain ⟨β, hβ⟩ : ∃ β, β = min α a := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; exact lt_min hG.exp_pos hP.pos
  have β1 : β ≤ 1 := by rw [hβ]; exact (min_le_left _ _).trans hG.exp_le
  obtain ⟨Dg, hDg, h3⟩ := hG.bdd (x := x / 2) (by positivity)
  refine ⟨n + 3, fun δ hδ hδ1 => ?_⟩
  obtain ⟨Cb, hCb, hb⟩ := hn δ hδ hδ1
  obtain ⟨Cs, hCs, hsh⟩ := endS_shift (β := β) hx hx1 hδ hδ1 β0 β1
  obtain ⟨Cp, hCp, hp⟩ := genPhi_bound hG hx hx1 hδ hδ1 hCd hdec
  obtain ⟨Ch, hCh, hh⟩ := genPhi_holder hG hP hx hx1 hδ hδ1
  rw [← hβ] at hh ⊢
  refine ⟨2 * (Dg * Cb / δ + Cs * (Cp + Ch) * 2), by positivity, fun x' q A ε z hxx hx' hx1' hq hε hεδ hbk hI => ?_⟩
  have q0 : 0 < q := by linarith
  obtain ⟨h, hhe⟩ : ∃ h, h = q⁻¹ := ⟨_, rfl⟩
  have h0 : 0 < h := hhe ▸ inv_pos.2 q0
  have h1 : h ≤ 1 := by rw [hhe]; exact inv_le_one_of_one_le₀ hq
  have qh : q * h = 1 := by rw [hhe]; exact mul_inv_cancel₀ q0.ne'
  rw [← hhe] at hxx hbk ⊢
  have hbk1 := hbk.trans (min_le_left _ _)
  have hbk2 := hbk.trans (min_le_right _ _)
  obtain ⟨w1, w2, w3⟩ := zW_ge z
  obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ sq_nonneg _
  have hw' : w = 1 + |z.1| + T := by rw [hw, hT]; rfl
  rw [← hw] at w1 w2 w3 hbk1 hbk2 ⊢
  rw [← hT] at w3
  have w0 : 0 < w := by linarith
  have w12 : w ≤ w ^ 2 := by nlinarith
  have hhw : h * w ≤ h * w ^ 2 := mul_le_mul_of_nonneg_left w12 h0.le
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + h * z.1 := ⟨_, rfl⟩
  have m12 : 1 / 2 ≤ m := by
    have a1 : -(h * z.1) ≤ h * w := by
      have := neg_le_abs (h * z.1)
      rw [abs_mul, abs_of_pos h0] at this
      exact this.trans (mul_le_mul_of_nonneg_left w2 h0.le)
    have : x ^ 2 / 64 ≤ 1 / 2 := by nlinarith
    rw [hm]; linarith
  have m0 : 0 < m := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = x' + h * T / 2 / m := ⟨_, rfl⟩
  have tx' : x' ≤ t := by rw [ht]; linarith [show 0 ≤ h * T / 2 / m by positivity]
  have htx : |t - x| ≤ 2 * (h * w) := by
    have a1 : h * T / 2 / m ≤ h * T := by
      rw [div_le_iff₀ m0]; nlinarith [mul_nonneg h0.le T0]
    have a2 : h * T + h ≤ h * w := by rw [hw']; nlinarith [mul_nonneg h0.le (abs_nonneg z.1)]
    have a3 : 0 ≤ h * T / 2 / m := by positivity
    obtain ⟨b1, b2⟩ := abs_le.1 hxx
    rw [abs_le, ht]
    constructor <;> nlinarith [mul_nonneg h0.le T0]
  have htx2 : |t - x| ≤ (1 - x) / 4 := htx.trans (by linarith)
  have t1 : t < 1 := by linarith [(abs_le.1 htx2).2]
  have hΦB : ∀ ξ ∈ Ioo (x / 2) 1, ‖genPhi G x h ε z ξ‖ ≤ Cp := fun ξ hξ => by
    refine (hp h ε z ξ h0 h1 hε hεδ hξ.1.le).trans (mul_le_of_le_one_right hCp ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (hw ▸ w1) (by linarith)
  have mΦ := measurable_genPhi hG x h ε z
  obtain ⟨j1, -, -, -⟩ := endS_split (t := t) (r := (1 - t) / 2) (Φ := genPhi G x h ε z) hεδ hδ mΦ (fun ξ hξ => hΦB ξ ⟨by linarith [hξ.1], hξ.2⟩)
    (by linarith) (by linarith) (by linarith)
  have hshift := hsh ε (genPhi G x h ε z) Cp (Ch * zW z ^ 2) t hε hεδ mΦ (by positivity) hΦB (hh h ε z h0 h1 hε hεδ) (by linarith) htx2
  have c1 := metC0_le A q0 hδ1 hε hεδ
  obtain ⟨N, hN⟩ : ∃ N, N = ‖A‖ * (2 * q) ^ δ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have c2 : ‖metC0 A ε q‖ ≤ 2 * N := by rw [hN]; linarith
  -- first step: the kernel at fixed `k⁺`
  obtain ⟨i1, i2⟩ := integral_edge_pow (s := 1 - δ) t1.le (by linarith)
  have f1 : Integrable fun ξ : ℝ => genI G x' q A ε z (ξ - x') := hI.comp_sub_right x'
  have f2 : ∫ ξ : ℝ, genI G x' q A ε z (ξ - x') = ∫ K, genI G x' q A ε z K := integral_sub_right_eq_self _ x'
  have f3 : Integrable fun ξ : ℝ => metC0 A ε q * (Ioo t 1).indicator (fun ξ : ℝ => ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * genPhi G x h ε z ξ) ξ :=
    ((integrable_indicator_iff measurableSet_Ioo).2 j1).const_mul _
  have f4 : ∫ ξ : ℝ, metC0 A ε q * (Ioo t 1).indicator (fun ξ : ℝ => ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * genPhi G x h ε z ξ) ξ =
      metC0 A ε q * endS ε (genPhi G x h ε z) t := by
    rw [integral_const_mul, integral_indicator measurableSet_Ioo]; rfl
  have s0 := Real.sqrt_nonneg h
  have hpt : ∀ ξ : ℝ, ‖genI G x' q A ε z (ξ - x') - metC0 A ε q * (Ioo t 1).indicator (fun ξ : ℝ => ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) *
      genPhi G x h ε z ξ) ξ‖ ≤ 2 * N * (Dg * (Cb * w ^ n * Real.sqrt h)) * (Ioo t 1).indicator (fun ξ => (ξ - t) ^ (-(1 - δ))) ξ := fun ξ => by
    have ek : m * (ξ - x') - h * ‖z.2‖ ^ 2 / 2 = m * (ξ - t) := by rw [ht, ← hT]; field_simp; ring
    have r0 : 0 ≤ 2 * N * (Dg * (Cb * w ^ n * Real.sqrt h)) * (Ioo t 1).indicator (fun ξ => (ξ - t) ^ (-(1 - δ))) ξ :=
      mul_nonneg (by positivity) (indicator_nonneg (fun (y : ℝ) (hy : y ∈ Ioo t 1) => Real.rpow_nonneg (sub_pos.2 hy.1).le _) _)
    have ex' : x' + (ξ - x') = ξ := by ring
    by_cases hc : 0 < ξ - x' ∧ 0 < m * (ξ - t) ∧ G ξ z.1 z.2 ≠ 0
    swap
    · rw [genI_zero A ε q0 qh hm ek.symm (by rw [ex']; exact hc), zero_sub, norm_neg]
      by_cases hξ : ξ ∈ Ioo t 1
      · have hg : G ξ z.1 z.2 = 0 := by
          by_contra hg
          exact hc ⟨by linarith [hξ.1], mul_pos m0 (by linarith [hξ.1]), hg⟩
        rw [indicator_of_mem hξ, show genPhi G x h ε z ξ = 0 by unfold genPhi; rw [hg, zero_mul], mul_zero, mul_zero, norm_zero]; exact r0
      · rw [indicator_of_notMem hξ, mul_zero, norm_zero]; exact r0
    obtain ⟨a1, a2, a3⟩ := hc
    obtain ⟨-, b2, b3, -, b5⟩ := genI_val hG A hε hεδ hδ (by linarith) hx1' q0 qh hm ek.symm a1 a2 (by rw [ex']; exact a3)
    rw [ex'] at b2 b3 b5
    have hξt : 0 < ξ - t := (mul_pos_iff_of_pos_left m0).1 a2
    have hξ : ξ ∈ Ioo t 1 := ⟨by linarith, b2⟩
    obtain ⟨i, hi⟩ : ∃ i : BulkPt, i = ⟨ε, h, x', z.1, T, m * (ξ - t)⟩ := ⟨_, rfl⟩
    have ie : i.e = ε := by rw [hi]
    have ix : i.x = x' := by rw [hi]
    have ik : i.k = m * (ξ - t) := by rw [hi]
    have ih : i.h = h := by rw [hi]
    have iw : i.w = w := by rw [hi, hw']; rfl
    have im : i.m = m := by rw [hi, hm]; rfl
    have iK : i.K = ξ - x' := by
      unfold BulkPt.K; rw [im, ik, ih, show i.T = T by rw [hi], ht]; field_simp; ring
    have ip : i.p = ξ := by unfold BulkPt.p; rw [iK, ix]; ring
    have iV : i.V = ‖z.2‖ ^ 2 - 2 * ξ * z.1 := by unfold BulkPt.V; rw [ip, ← hT, hi]
    have ib : i.b x = h * genA x z ξ := by unfold BulkPt.b genA; rw [ih, iV, ip]
    have hmem : i ∈ BulkPt.bulkG x δ 1 := by
      refine ⟨by rw [ie]; exact hεδ, by rw [ie]; exact hε, by rw [ih]; exact h0, by rw [ih, iw]; exact hbk1, by rw [ix, ih, one_mul]; exact hxx,
        by rw [ix]; exact hx', by rw [ix]; exact hx1', by rw [iV]; exact b3, by rw [hi]; exact T0, by rw [ik]; exact a2, by rw [iK]; linarith⟩
    have key := hb i hmem
    rw [ie, ix, im, iK, ik, ip, ib, iw, ih] at key
    have e1 : ((m * (ξ - t) : ℝ) : ℂ) ^ (-ε - 1) = (m : ℂ) ^ (-ε - 1) * ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) := by
      rw [ofReal_mul m, mul_cpow_ofReal_nonneg m0.le hξt.le]
    rw [b5, e1, indicator_of_mem hξ, indicator_of_mem hξ]
    unfold genPhi
    rw [show metC0 A ε q * ((m : ℂ) ^ (-ε - 1) * ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * (G ξ z.1 z.2 * sB ε x' m (ξ - x') (m * (ξ - t)))) -
        metC0 A ε q * (((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * (G ξ z.1 z.2 * sB0 ε x ξ (h * genA x z ξ))) =
      metC0 A ε q * (G ξ z.1 z.2 * ((m : ℂ) ^ (-ε - 1) * sB ε x' m (ξ - x') (m * (ξ - t)) - sB0 ε x ξ (h * genA x z ξ))) *
        ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) by ring, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hξt]
    simp only [sub_re, neg_re, hεδ, neg_neg, one_re, neg_sub]
    have k0 : 0 ≤ (ξ - t) ^ (δ - 1) := Real.rpow_nonneg hξt.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul c2 (mul_le_mul (h3 _ _ _ (by linarith)) key (norm_nonneg _) hDg) (by positivity) (by positivity)) k0
  have first : ‖(∫ K, genI G x' q A ε z K) - metC0 A ε q * endS ε (genPhi G x h ε z) t‖ ≤ 2 * N * (Dg * (Cb * w ^ n * Real.sqrt h)) * (1 / δ) := by
    rw [← f2, ← f4, ← integral_sub f1 f3]
    refine (norm_integral_le_of_norm_le (i1.const_mul _) (Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul, i2, show 1 - (1 - δ) = δ by ring]
    have : (1 - t) ^ δ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hδ.le
    gcongr
  -- powers
  have p1 : Real.sqrt h ≤ h ^ (β / 2) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
  have p2 : |t - x| ^ β ≤ 2 * w * h ^ (β / 2) := by
    calc _ ≤ (2 * w * h) ^ β := Real.rpow_le_rpow (abs_nonneg _) (htx.trans_eq (by ring)) β0.le
      _ = (2 * w) ^ β * h ^ β := Real.mul_rpow (by positivity) h0.le
      _ ≤ _ := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)) (Real.rpow_nonneg h0.le _) (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) β1).trans_eq (Real.rpow_one _)
  have hβ0 : 0 ≤ h ^ (β / 2) := Real.rpow_nonneg h0.le _
  rw [← hw] at hshift
  have second : ‖metC0 A ε q * endS ε (genPhi G x h ε z) t - metC0 A ε q * endS ε (genPhi G x h ε z) x‖ ≤
      2 * N * (Cs * ((Cp + Ch) * w ^ 2) * (2 * w * h ^ (β / 2))) := by
    rw [← mul_sub, norm_mul]
    refine mul_le_mul c2 (hshift.trans ?_) (norm_nonneg _) (by positivity)
    have : Cp + Ch * w ^ 2 ≤ (Cp + Ch) * w ^ 2 := by
      have : Cp * 1 ≤ Cp * w ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hCp
      linarith
    gcongr
  have w3' : w ^ n ≤ w ^ (n + 3) := pow_le_pow_right₀ w1 (by omega)
  have w4 : w ^ 3 ≤ w ^ (n + 3) := pow_le_pow_right₀ w1 (by omega)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (metC0 A ε q * endS ε (genPhi G x h ε z) t) _).trans ((add_le_add first second).trans ?_)
  rw [← hN]
  calc _ ≤ 2 * N * (Dg * (Cb * w ^ (n + 3) * h ^ (β / 2))) * (1 / δ) + 2 * N * (Cs * (Cp + Ch) * 2 * w ^ 3 * h ^ (β / 2)) := by
        refine add_le_add (by gcongr) (le_of_eq (by ring))
    _ ≤ 2 * N * (Dg * (Cb * w ^ (n + 3) * h ^ (β / 2))) * (1 / δ) + 2 * N * (Cs * (Cp + Ch) * 2 * w ^ (n + 3) * h ^ (β / 2)) := by gcongr
    _ = _ := by field_simp

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.4.3] The metric mode at fixed `(k⁻, k_T)` for a general density: distance to its limit.** The power `p > 0` of `1/q⁻` and the decay
`s > 2` do not depend on `δ`. The bound holds for all `(k⁻, k_T)` with `k_T ≠ 0`. -/
theorem genI_near (hG : GenDens G α M) (hP : GenPlus G a) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ p > (0 : ℝ), ∃ s > (2 : ℝ),
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x' q : ℝ) (A ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), |x' - x| ≤ q⁻¹ → x / 2 ≤ x' → x' ≤ 1 → 1 ≤ q → ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
        0 < ‖z.2‖ ^ 2 → Integrable (fun K => genI G x' q A ε z K) →
        ‖(∫ K, genI G x' q A ε z K) - metC0 A ε q * endS ε (genPhi G x q⁻¹ ε z) x‖ ≤
          ‖A‖ * (2 * q) ^ δ * q⁻¹ ^ p * (C * (zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)))) := by
  obtain ⟨s, hs2, hd⟩ := hG.dec
  obtain ⟨Cd, hCd, hdec⟩ := hd x hx
  obtain ⟨n, hn⟩ := genI_bulk hG hP hx hx1 (by linarith) hCd hdec
  obtain ⟨β, hβ⟩ : ∃ β, β = min α a := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; exact lt_min hG.exp_pos hP.pos
  have β1 : β ≤ 1 := by rw [hβ]; exact (min_le_left _ _).trans hG.exp_le
  rw [← hβ] at hn
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (s - 2) / (2 * (n + s + 2)) := ⟨_, rfl⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have θ0 : 0 < θ := by rw [hθ]; exact div_pos (by linarith) (by linarith)
  have θe : θ * (n + s + 2) = (s - 2) / 2 := by rw [hθ]; field_simp
  have θ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]; linarith
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = min (x ^ 2 / 64) ((1 - x) / 8) := ⟨_, rfl⟩
  have c00 : 0 < c0 := by rw [hc0]; exact lt_min (by positivity) (by linarith)
  refine ⟨β / 2 * θ, by positivity, (s + 2) / 2, by linarith, fun δ hδ hδ1 => ?_⟩
  obtain ⟨C1, hC1, k1⟩ := genI_crude hG hx hδ hδ1 hCd hdec
  obtain ⟨Cp, hCp, k2⟩ := genPhi_bound hG hx hx1 hδ hδ1 hCd hdec
  obtain ⟨C2, hC2, k3⟩ := hn δ hδ hδ1
  obtain ⟨E, hE⟩ : ∃ E, E = C1 + 2 * (Cp / δ) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨E * c0⁻¹ ^ θ + E ^ (1 - θ) * C2 ^ θ, by positivity, fun x' q A ε z hxx hx' hx1' hq hε hεδ hT hI => ?_⟩
  have q0 : 0 < q := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = q⁻¹ := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ inv_pos.2 q0
  have h1 : h ≤ 1 := by rw [hh]; exact inv_le_one_of_one_le₀ hq
  have w1 := (zW_ge z).1
  have b1 := k1 x' q A ε z hx' hx1' hq hε hεδ hT
  have b2 : ‖endS ε (genPhi G x h ε z) x‖ ≤ Cp * zW z ^ (-s) / δ :=
    (endS_split (r := (1 - x) / 2) hεδ hδ (measurable_genPhi hG x h ε z) (fun ξ hξ => k2 h ε z ξ h0 h1 hε hεδ (by linarith [hξ.1]))
      (by linarith) hx.le (by linarith)).2.1
  have b3 := metC0_le A q0 hδ1 hε hεδ
  have b4 := k3 x' q A ε z hxx hx' hx1' hq hε hεδ
  rw [← hh, ← hc0] at b4
  rw [← hh]
  obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 1 + (‖z.2‖ ^ 2) ^ (δ - 1) := ⟨_, rfl⟩
  have τ1 : 1 ≤ τ := by rw [hτ]; linarith [Real.rpow_nonneg hT.le (δ - 1)]
  rw [← hw] at w1 b1 b2 b4 ⊢
  rw [← hτ] at b1 ⊢
  have w0 : 0 < w := by linarith
  have ws : 0 < w ^ (-s) := Real.rpow_pos_of_pos w0 _
  have ws' : 0 < w ^ (-((s + 2) / 2)) := Real.rpow_pos_of_pos w0 _
  obtain ⟨N, hN⟩ : ∃ N, N = ‖A‖ * (2 * q) ^ δ := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  rw [← hN] at b1 b4 ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = ‖(∫ K, genI G x' q A ε z K) - metC0 A ε q * endS ε (genPhi G x h ε z) x‖ := ⟨_, rfl⟩
  rw [← hX] at b4 ⊢
  have a1 : X ≤ N * (E * (w ^ (-s) * τ)) := by
    rw [hX]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have c1 : ‖metC0 A ε q‖ ≤ 2 * N := by rw [hN]; linarith
    have c2 := mul_le_mul c1 b2 (norm_nonneg _) (by positivity)
    have c3 : 2 * N * (Cp * w ^ (-s) / δ) ≤ N * (2 * (Cp / δ) * (w ^ (-s) * τ)) := by
      calc _ = N * (2 * (Cp / δ) * (w ^ (-s) * 1)) := by ring
        _ ≤ _ := by gcongr
    refine (add_le_add b1 (c2.trans c3)).trans (le_of_eq ?_)
    rw [hE]; ring
  have hpw : ∀ y : ℝ, y ≤ -((s + 2) / 2) → w ^ y ≤ w ^ (-((s + 2) / 2)) := fun y hy => Real.rpow_le_rpow_of_exponent_le w1 hy
  have hhp : h ^ θ ≤ h ^ (β / 2 * θ) := Real.rpow_le_rpow_of_exponent_ge h0 h1 (by nlinarith)
  have hp0 : 0 < h ^ (β / 2 * θ) := Real.rpow_pos_of_pos h0 _
  have cc : 0 ≤ c0⁻¹ ^ θ := by positivity
  have cc2 : 0 ≤ E ^ (1 - θ) * C2 ^ θ := by positivity
  by_cases hc : h * w ^ 2 ≤ c0
  · -- interpolation in the bulk
    have a2 := b4 hc hI
    have a3 : X ≤ N * min (E * (w ^ (-s) * τ)) (C2 * w ^ n * h ^ (β / 2)) := by
      rcases min_choice (E * (w ^ (-s) * τ)) (C2 * w ^ n * h ^ (β / 2)) with h' | h' <;> rw [h'] <;> assumption
    have a4 : min (E * (w ^ (-s) * τ)) (C2 * w ^ n * h ^ (β / 2)) ≤ (E * (w ^ (-s) * τ)) ^ (1 - θ) * (C2 * w ^ n * h ^ (β / 2)) ^ θ :=
      le_interp (le_min (by positivity) (by positivity)) (min_le_left _ _) (min_le_right _ _) θ0.le θ1
    have a5 : (E * (w ^ (-s) * τ)) ^ (1 - θ) * (C2 * w ^ n * h ^ (β / 2)) ^ θ =
        E ^ (1 - θ) * C2 ^ θ * (w ^ (-s * (1 - θ) + n * θ) * τ ^ (1 - θ)) * h ^ (β / 2 * θ) := by
      rw [Real.mul_rpow E0 (by positivity), Real.mul_rpow ws.le (by linarith), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hC2 (by positivity), ← Real.rpow_mul w0.le, ← Real.rpow_natCast w n, ← Real.rpow_mul w0.le, ← Real.rpow_mul h0.le,
        Real.rpow_add w0]
      ring
    have a6 : w ^ (-s * (1 - θ) + n * θ) ≤ w ^ (-((s + 2) / 2)) := hpw _ (by nlinarith)
    have a7 : τ ^ (1 - θ) ≤ τ := (Real.rpow_le_rpow_of_exponent_le τ1 (by linarith)).trans_eq (Real.rpow_one _)
    have a8 : 0 ≤ τ ^ (1 - θ) := by positivity
    calc X ≤ N * (E ^ (1 - θ) * C2 ^ θ * (w ^ (-s * (1 - θ) + n * θ) * τ ^ (1 - θ)) * h ^ (β / 2 * θ)) := a3.trans (mul_le_mul_of_nonneg_left (a4.trans_eq a5) N0)
      _ ≤ N * (E ^ (1 - θ) * C2 ^ θ * (w ^ (-((s + 2) / 2)) * τ) * h ^ (β / 2 * θ)) := by gcongr
      _ = N * h ^ (β / 2 * θ) * (E ^ (1 - θ) * C2 ^ θ * (w ^ (-((s + 2) / 2)) * τ)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          linarith [mul_nonneg E0 cc]
  · -- outside the bulk
    have a2 : 1 ≤ c0⁻¹ ^ θ * (h ^ θ * w ^ (2 * θ)) := by
      have : 1 ≤ c0⁻¹ * (h * w ^ 2) := by rw [← div_eq_inv_mul, one_le_div c00]; exact (not_le.1 hc).le
      have := Real.one_le_rpow this θ0.le
      rwa [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow h0.le (by positivity), ← Real.rpow_natCast w 2, ← Real.rpow_mul w0.le] at this
    have a3 : w ^ (-s) * w ^ (2 * θ) ≤ w ^ (-((s + 2) / 2)) := by
      rw [← Real.rpow_add w0]; exact hpw _ (by nlinarith)
    have a4 : 0 ≤ N * (E * (w ^ (-s) * τ)) := by positivity
    calc X ≤ N * (E * (w ^ (-s) * τ)) * (c0⁻¹ ^ θ * (h ^ θ * w ^ (2 * θ))) := a1.trans (le_mul_of_one_le_right a4 a2)
      _ = N * h ^ θ * (E * c0⁻¹ ^ θ * ((w ^ (-s) * w ^ (2 * θ)) * τ)) := by ring
      _ ≤ N * h ^ (β / 2 * θ) * (E * c0⁻¹ ^ θ * (w ^ (-((s + 2) / 2)) * τ)) := by gcongr
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          linarith

end DISFact.NonVac
