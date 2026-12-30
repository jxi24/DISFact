import DISFact.Assembly.GenericVertexRealQGrow

/-!
# [P5.G.r.10] Bounds of the region terms of the real vertex cut on both sides of `Re ε = 0`

The region terms are bounded for `δ ≤ |ε| ≤ r`, on both sides of `Re ε = 0`. For `Re ε > 0` the factor `|k²|^{-ε}` is singular at `k² = 0`. There the density
vanishes like a power of `|k²|` ([P5.G.a.5]), and one part of this power, taken by interpolation with the decay, makes the integral finite ([P5.G.r.10.1]).
The Hölder bound at `ξ = x` is [P5.G.r.10.2]. The result is used for `EpsSmall` in [P5.G.r.11].
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M a : ℝ}

/-- **[P5.G.r.10.h1]** A small real power of either sign is at most `t^{-r} (1 + b)` above `t ≤ 1`. -/
theorem rpow_two_sided {b t r e : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hb : t ≤ b) (he : |e| ≤ r) (hr : r ≤ 1) : b ^ (-e) ≤ t ^ (-r) * (1 + b) := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have b0 : 0 < b := ht.trans_le hb
  have r0 : 0 ≤ r := (abs_nonneg e).trans he
  have t1 : 1 ≤ t ^ (-r) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by linarith)
  rcases le_total 0 e with h | h
  · have h1 : b ^ (-e) ≤ t ^ (-e) := Real.rpow_le_rpow_of_nonpos ht hb (by linarith)
    have h2 : t ^ (-e) ≤ t ^ (-r) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
    exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · have h1 : b ^ (-e) ≤ 1 + b := rpow_le_big b0.le (by linarith) (by linarith) (by linarith) (by linarith)
    exact h1.trans (le_mul_of_one_le_left (by linarith) t1)

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.10.1] The endpoint integrand decays for both signs of `Re ε`**, with an integrable factor `(1-ξ)^{-1/4}`. -/
theorem endU_decay (hG : GenDens G α M) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ s > (2 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℂ) (ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), |ε.re| ≤ r → x ≤ ξ → ξ < 1 →
      ‖G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε)‖ ≤ C * (1 - ξ) ^ (-(1 / 4) : ℝ) * zW z ^ (-s) := by
  obtain ⟨s, hs2, hd⟩ := hG.dec
  obtain ⟨Cd, hCd, hdec⟩ := hd x hx
  obtain ⟨K, hK, bK⟩ := hG.weighted hx
  obtain ⟨b0, b1⟩ := genExp_mem hG
  obtain ⟨b, hb⟩ : ∃ b, b = genExp α M := ⟨_, rfl⟩
  rw [← hb] at b0 b1 bK
  obtain ⟨t, ht⟩ : ∃ t, t = (s - 2) / (2 * s) := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  have t0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by positivity)
  have t1 : t ≤ 1 := by rw [ht, div_le_iff₀ (by positivity)]; linarith
  have st : s * (1 - t) = s / 2 + 1 := by rw [ht]; field_simp; ring
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / x := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by rw [hR, le_div_iff₀ hx]; linarith
  refine ⟨b * t, by positivity, s / 2 + 1, by linarith, Cd * (5 * R) + (1 + Cd) * (1 + K * R ^ 2), by positivity, fun ε ξ z hε hξ ξ1 => ?_⟩
  have hd := hdec ξ z (by linarith)
  obtain ⟨w1, w2, w3⟩ := zW_ge z
  obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
  rw [← hw] at w1 w2 w3 hd ⊢
  have w0 : 0 < w := by linarith
  have ξ0 : 0 < ξ := by linarith
  have u0 : 0 < 1 - ξ := by linarith
  have L1 : 1 ≤ (1 - ξ) ^ (-(1 / 4) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos u0 (by linarith) (by norm_num)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (1 - ξ) ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  rw [← hΛ] at L1 ⊢
  have ws : w ^ (-s) ≤ w ^ (-(s / 2 + 1)) := Real.rpow_le_rpow_of_exponent_le w1 (by linarith)
  have wp : 0 < w ^ (-(s / 2 + 1)) := Real.rpow_pos_of_pos w0 _
  by_cases hne : G ξ z.1 z.2 = 0
  · rw [hne, zero_mul, norm_zero]; positivity
  have V0 : 0 < ‖z.2‖ ^ 2 - 2 * ξ * z.1 := by by_contra hc; exact hne (hG.space _ _ _ ξ0 (by linarith))
  obtain ⟨A, hA⟩ : ∃ A, A = genA x z ξ := ⟨_, rfl⟩
  have a0 : 0 < A := by rw [hA]; unfold genA; positivity
  have a1 : A ≤ 2 * R * w := by
    rw [hA, hR]
    have e : (2 * (1 / x) * w : ℝ) = (2 * w) / x := by ring
    rw [e]
    unfold genA
    rw [div_le_div_iff₀ (by positivity) hx]
    have p1 : ‖z.2‖ ^ 2 - 2 * ξ * z.1 ≤ 4 * w := by
      have h1 : -(ξ * z.1) ≤ w := by
        have h2 := neg_le_abs (ξ * z.1)
        rw [abs_mul, abs_of_pos ξ0] at h2
        nlinarith [abs_nonneg z.1]
      linarith
    have p2 : x * x ≤ ξ ^ 2 := by nlinarith
    calc x * (‖z.2‖ ^ 2 - 2 * ξ * z.1) * x = x * x * (‖z.2‖ ^ 2 - 2 * ξ * z.1) := by ring
      _ ≤ ξ ^ 2 * (4 * w) := mul_le_mul p2 p1 V0.le (by positivity)
      _ = _ := by ring
  obtain ⟨g, hg⟩ : ∃ g, g = ‖G ξ z.1 z.2‖ := ⟨_, rfl⟩
  have g0 : 0 ≤ g := hg ▸ norm_nonneg _
  rw [← hA, norm_mul, norm_cpow_eq_rpow_re_of_pos a0, neg_re, ← hg]
  rw [← hg] at hd
  have hgd : g ≤ Cd * w ^ (-s) := (le_mul_of_one_le_left g0 w1).trans hd
  have hbt : b * t ≤ 1 := by nlinarith
  -- the two parts of the constant
  have fin1 : ∀ y : ℝ, y ≤ Cd * (5 * R) * w ^ (-s) → y ≤ (Cd * (5 * R) + (1 + Cd) * (1 + K * R ^ 2)) * Λ * w ^ (-(s / 2 + 1)) := fun y hy => by
    refine hy.trans ?_
    calc _ ≤ Cd * (5 * R) * 1 * w ^ (-(s / 2 + 1)) := by rw [mul_one]; gcongr
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  by_cases hA1 : 1 ≤ A
  · refine fin1 _ ?_
    have h := rpow_two_sided one_pos le_rfl hA1 hε hbt
    rw [Real.one_rpow, one_mul] at h
    have h2 : 1 + A ≤ 5 * R * w := by nlinarith
    calc _ ≤ g * (5 * R * w) := mul_le_mul_of_nonneg_left (h.trans h2) g0
      _ = w * g * (5 * R) := by ring
      _ ≤ Cd * w ^ (-s) * (5 * R) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  · have hA1 := (not_le.1 hA1).le
    have h1 : A ^ (-ε.re) ≤ A ^ (-(b * t)) := Real.rpow_le_rpow_of_exponent_ge a0 hA1 (by linarith [(abs_le.1 hε).2])
    have h2 : g ≤ K * R ^ 2 * Λ * A ^ b := by
      have h := dens_vanish hG hx b0 hK bK (kp := ξ) (u := z.1) (v := z.2) hξ ξ1 V0
      rw [← hg, ← hΛ] at h
      have e : (‖z.2‖ ^ 2 - 2 * ξ * z.1) / (2 * x) = (ξ * R) ^ 2 * A := by rw [hA, hR]; unfold genA; field_simp
      rw [e, Real.mul_rpow (by positivity) a0.le] at h
      have h3 : ((ξ * R) ^ 2) ^ b ≤ R ^ 2 := by
        refine rpow_le_big (by positivity) ?_ (one_le_pow₀ R1) b0.le (by linarith)
        exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by linarith) ξ1.le) 2
      calc _ ≤ K * Λ * (R ^ 2 * A ^ b) := h.trans (by gcongr)
        _ = _ := by ring
    have h4 := le_interp g0 hgd h2 t0.le t1
    have h5 : (Cd * w ^ (-s)) ^ (1 - t) ≤ (1 + Cd) * w ^ (-(s / 2 + 1)) := by
      rw [Real.mul_rpow hCd (by positivity), ← Real.rpow_mul w0.le, show -s * (1 - t) = -(s / 2 + 1) by rw [← st]; ring]
      exact mul_le_mul_of_nonneg_right (rpow_le_big hCd (by linarith) (by linarith) (by linarith) (by linarith)) wp.le
    have h6 : (K * R ^ 2 * Λ * A ^ b) ^ t ≤ (1 + K * R ^ 2) * Λ * A ^ (b * t) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul a0.le]
      refine mul_le_mul_of_nonneg_right (rpow_le_big (by positivity) ?_ ?_ t0.le t1) (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      · exact one_le_mul_of_one_le_of_one_le (by linarith [show 0 ≤ K * R ^ 2 by positivity]) L1
    have h7 : A ^ (b * t) * A ^ (-(b * t)) = 1 := by rw [← Real.rpow_add a0, add_neg_cancel, Real.rpow_zero]
    calc _ ≤ (1 + Cd) * w ^ (-(s / 2 + 1)) * ((1 + K * R ^ 2) * Λ * A ^ (b * t)) * A ^ (-(b * t)) :=
          mul_le_mul (h4.trans (mul_le_mul h5 h6 (by positivity) (by positivity))) h1 (by positivity) (by positivity)
      _ = (1 + Cd) * (1 + K * R ^ 2) * Λ * w ^ (-(s / 2 + 1)) * (A ^ (b * t) * A ^ (-(b * t))) := by ring
      _ ≤ _ := by
        rw [h7, mul_one]
        gcongr
        exact le_add_of_nonneg_left (by positivity)

set_option maxHeartbeats 3200000 in
/-- **[P5.G.r.10.2] The endpoint integrand is Hölder continuous in `ξ` at `ξ = x`** for both signs of `Re ε`, with a polynomial weight. The points with
`|k²|` below `(ξ-x)^{1/2}` use the zero of the density, the others the derivative of the power. -/
theorem endU_holder (hG : GenDens G α M) (hP : GenPlus G a) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ β > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℂ) (ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), ‖ε‖ ≤ r → x < ξ → ξ ≤ (1 + x) / 2 →
      ‖G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε) - G x z.1 z.2 * (genA x z x : ℂ) ^ (-ε)‖ ≤ C * zW z ^ 2 * (ξ - x) ^ β := by
  have hα := hG.exp_pos
  have hα1 := hG.exp_le
  have ha := hP.pos
  have ha1 := hP.le
  obtain ⟨C1, h1⟩ := hP.hol (min (x / 2) ((1 - x) / 2)) (lt_min (by positivity) (by linarith))
  obtain ⟨C2, h2⟩ := hG.holder x hx
  obtain ⟨Dg, hDg, h3⟩ := hG.bdd hx
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / x := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by rw [hR, le_div_iff₀ hx]; linarith
  have R0 : 0 < R := by linarith
  have xx : 0 < (1 - x) / 2 := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = |C2| * ((1 - x) / 2) ^ (-M) * R ^ α := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = min α a / 4 := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; have := lt_min hα ha; positivity
  have βα : β ≤ α / 4 := by rw [hβ]; linarith [min_le_left α a]
  have βa : β ≤ a / 4 := by rw [hβ]; linarith [min_le_right α a]
  obtain ⟨r, hr⟩ : ∃ r, r = min (α / 2) (a / 4) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min (by positivity) (by positivity)
  have rα : r ≤ α / 2 := hr ▸ min_le_left _ _
  have ra : r ≤ a / 4 := hr ▸ min_le_right _ _
  refine ⟨r, r0, β, β0, 2 * (D * (1 + 4 * R ^ 3) * (3 * R)) + (|C1| * (3 * R) + Dg * (4 * R ^ 3)), by positivity, fun ε ξ z hε hξ hξ1 => ?_⟩
  have hre : |ε.re| ≤ r := (abs_re_le_norm ε).trans hε
  obtain ⟨re1, re2⟩ := abs_le.1 hre
  obtain ⟨w1, w2, w3⟩ := zW_ge z
  obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
  rw [← hw] at w1 w2 w3 ⊢
  have w0 : 0 < w := by linarith
  have ww : w ≤ w ^ 2 := le_self_pow₀ w1 (by norm_num)
  have T0 := sq_nonneg ‖z.2‖
  obtain ⟨d, hd⟩ : ∃ d, d = ξ - x := ⟨_, rfl⟩
  rw [← hd]
  have d0 : 0 < d := by rw [hd]; linarith
  have d1 : d ≤ 1 := by rw [hd]; linarith
  have dβ : 0 < d ^ β := Real.rpow_pos_of_pos d0 _
  have ex : ∀ y : ℝ, β ≤ y → d ^ y ≤ d ^ β := fun y hy => Real.rpow_le_rpow_of_exponent_ge d0 d1 hy
  -- facts at one point
  have P : ∀ ξ, x ≤ ξ → ξ ≤ (1 + x) / 2 → ξ⁻¹ ≤ R ∧ (genA x z ξ ≤ 0 → G ξ z.1 z.2 = 0) ∧ (0 < genA x z ξ → ‖G ξ z.1 z.2‖ ≤ D * genA x z ξ ^ α) ∧
      genA x z ξ ≤ 2 * R * w ∧ genA x z ξ = x * (‖z.2‖ ^ 2 / 2 * ξ⁻¹ ^ 2 - z.1 * ξ⁻¹) := fun ξ hξ hξ1 => by
    have ξ0 : 0 < ξ := by linarith
    have i0 : 0 < ξ⁻¹ := inv_pos.2 ξ0
    have i1 : ξ⁻¹ ≤ R := by rw [hR, one_div]; exact inv_anti₀ hx hξ
    have xi : x * ξ⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one ξ0]; exact hξ
    have e : genA x z ξ = x * (‖z.2‖ ^ 2 / 2 * ξ⁻¹ ^ 2 - z.1 * ξ⁻¹) := by unfold genA; field_simp
    refine ⟨i1, fun hA => ?_, fun hA => ?_, ?_, e⟩
    · refine hG.space _ _ _ ξ0 ?_
      by_contra hc
      have : 0 < ‖z.2‖ ^ 2 - 2 * ξ * z.1 := by linarith
      have : 0 < genA x z ξ := by unfold genA; positivity
      linarith
    · have q1 := h2 ξ z.1 (‖z.2‖ ^ 2 / (2 * ξ)) z.2 hξ (by linarith)
      rw [hG.space ξ (‖z.2‖ ^ 2 / (2 * ξ)) z.2 ξ0 (le_of_eq (by field_simp)), sub_zero] at q1
      have q2 : |z.1 - ‖z.2‖ ^ 2 / (2 * ξ)| ≤ R * genA x z ξ := by
        have e2 : z.1 - ‖z.2‖ ^ 2 / (2 * ξ) = -(ξ / x) * genA x z ξ := by unfold genA; field_simp; ring
        rw [e2, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos hA]
        refine mul_le_mul_of_nonneg_right ?_ hA.le
        rw [hR]; gcongr; linarith
      have q3 : (1 - ξ) ^ (-M) ≤ ((1 - x) / 2) ^ (-M) := Real.rpow_le_rpow_of_nonpos xx (by linarith) (by linarith [hG.growth])
      have u0 : 0 < 1 - ξ := by linarith
      calc _ ≤ |C2| * (1 - ξ) ^ (-M) * |z.1 - ‖z.2‖ ^ 2 / (2 * ξ)| ^ α := q1.trans (by gcongr; exact le_abs_self _)
        _ ≤ |C2| * ((1 - x) / 2) ^ (-M) * (R * genA x z ξ) ^ α := by gcongr
        _ = _ := by rw [Real.mul_rpow R0.le hA.le, hD]; ring
    · have e3 : genA x z ξ = x * ξ⁻¹ * (‖z.2‖ ^ 2 / 2 * ξ⁻¹ - z.1) := by rw [e]; ring
      have h4 : ‖z.2‖ ^ 2 / 2 * ξ⁻¹ - z.1 ≤ 2 * R * w := by
        have := mul_le_mul (by linarith : ‖z.2‖ ^ 2 / 2 ≤ w / 2) i1 i0.le (by positivity)
        have := neg_le_abs z.1
        nlinarith
      rw [e3]
      exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (mul_le_of_le_one_left (by positivity) xi)
  obtain ⟨i1, z1, v1, u1, e1⟩ := P ξ hξ.le hξ1
  obtain ⟨i2, z2, v2, u2, e2⟩ := P x le_rfl (by linarith)
  have ξ0 : 0 < ξ := by linarith
  -- the scale is Lipschitz
  have hL : |genA x z ξ - genA x z x| ≤ 4 * R ^ 3 * w * d := by
    have q1 : |ξ⁻¹ - x⁻¹| ≤ R ^ 2 * d := by
      have : ξ⁻¹ - x⁻¹ = -(ξ⁻¹ * x⁻¹ * d) := by rw [hd]; field_simp; ring
      rw [this, abs_neg, abs_of_pos (by positivity), pow_two]
      gcongr
    have q2 : |‖z.2‖ ^ 2 / 2 * (ξ⁻¹ + x⁻¹) - z.1| ≤ 2 * R * w := by
      have p1 : 0 ≤ ‖z.2‖ ^ 2 / 2 * (ξ⁻¹ + x⁻¹) := by positivity
      have p2 : ‖z.2‖ ^ 2 / 2 * (ξ⁻¹ + x⁻¹) ≤ w / 2 * (R + R) := by gcongr
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg p1]
      nlinarith
    have q3 : genA x z ξ - genA x z x = x * ((ξ⁻¹ - x⁻¹) * (‖z.2‖ ^ 2 / 2 * (ξ⁻¹ + x⁻¹) - z.1)) := by rw [e1, e2]; ring
    rw [q3, abs_mul, abs_of_pos hx, abs_mul]
    calc _ ≤ 1 * (R ^ 2 * d * (2 * R * w)) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ R ^ 3 * w * d by positivity]
  have hgg : ‖G ξ z.1 z.2 - G x z.1 z.2‖ ≤ |C1| * d ^ a := by
    have m1 := min_le_left (x / 2) ((1 - x) / 2)
    have m2 := min_le_right (x / 2) ((1 - x) / 2)
    have h := h1 ξ x z.1 z.2 (by linarith) (by linarith) (by linarith) (by linarith)
    rw [← hd, abs_of_pos d0] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hG' := h3 x z.1 z.2 le_rfl
  obtain ⟨A, hA⟩ : ∃ A, A = genA x z ξ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = genA x z x := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = G ξ z.1 z.2 := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = G x z.1 z.2 := ⟨_, rfl⟩
  simp only [← hA, ← hB, ← hg, ← hg'] at *
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = d ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have τ1 : τ ≤ 1 := by rw [hτ]; exact Real.rpow_le_one d0.le d1 (by norm_num)
  have dτ : d ≤ τ := by
    rw [hτ]; exact (Real.rpow_one d).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge d0 d1 (by norm_num))
  have R3 : 0 < R ^ 3 := by positivity
  have oneA : ∀ b : ℝ, b ≤ 2 * R * w → 1 + b ≤ 3 * R * w := fun b hb => by nlinarith
  -- small scale
  have small : ∀ (b : ℝ) (y : ℂ), (b ≤ 0 → y = 0) → (0 < b → ‖y‖ ≤ D * b ^ α) → b ≤ 2 * R * w → b ≤ (1 + 4 * R ^ 3) * w * τ →
      ‖y * (b : ℂ) ^ (-ε)‖ ≤ D * (1 + 4 * R ^ 3) * (3 * R) * w ^ 2 * d ^ β := fun b y y0 y1 y2 y3 => by
    rcases le_or_gt b 0 with h | h
    · rw [y0 h, zero_mul, norm_zero]; positivity
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h, neg_re]
    have k1 : b ^ α * b ^ (-ε.re) = b ^ (α / 2) * b ^ (α / 2 - ε.re) := by rw [← Real.rpow_add h, ← Real.rpow_add h]; congr 1; ring
    have k2 : b ^ (α / 2 - ε.re) ≤ 1 + b := rpow_le_big h.le (by linarith) (by linarith) (by linarith) (by linarith)
    have k3 : b ^ (α / 2) ≤ (1 + 4 * R ^ 3) * w * d ^ β := by
      have c1 : 1 ≤ (1 + 4 * R ^ 3) * w := one_le_mul_of_one_le_of_one_le (by linarith) w1
      calc _ ≤ ((1 + 4 * R ^ 3) * w * τ) ^ (α / 2) := Real.rpow_le_rpow h.le y3 (by positivity)
        _ = ((1 + 4 * R ^ 3) * w) ^ (α / 2) * τ ^ (α / 2) := Real.mul_rpow (by positivity) τ0.le
        _ ≤ _ := by
          refine mul_le_mul (rpow_le_big (by positivity) le_rfl c1 (by positivity) (by linarith)) ?_ (by positivity) (by positivity)
          rw [hτ, ← Real.rpow_mul d0.le]
          exact ex _ (by linarith)
    calc _ ≤ D * b ^ α * b ^ (-ε.re) := mul_le_mul_of_nonneg_right (y1 h) (by positivity)
      _ = D * (b ^ (α / 2) * b ^ (α / 2 - ε.re)) := by rw [← k1]; ring
      _ ≤ D * ((1 + 4 * R ^ 3) * w * d ^ β * (3 * R * w)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul k3 (k2.trans (oneA b y2)) (by positivity) (by positivity)) D0
      _ = _ := by ring
  have hLτ : 4 * R ^ 3 * w * d ≤ 4 * R ^ 3 * w * τ := by gcongr
  obtain ⟨l1, l2⟩ := abs_le.1 hL
  have wτ : τ ≤ w * τ := le_mul_of_one_le_left τ0.le w1
  have eτ : (1 + 4 * R ^ 3) * w * τ = w * τ + 4 * R ^ 3 * w * τ := by ring
  by_cases hs : A ≤ τ ∨ B ≤ τ
  · have a3 : A ≤ (1 + 4 * R ^ 3) * w * τ := by rw [eτ]; rcases hs with h | h <;> nlinarith [show 0 ≤ R ^ 3 * w * τ by positivity]
    have b3 : B ≤ (1 + 4 * R ^ 3) * w * τ := by rw [eτ]; rcases hs with h | h <;> nlinarith [show 0 ≤ R ^ 3 * w * τ by positivity]
    refine (norm_sub_le _ _).trans ((add_le_add (small A g z1 v1 u1 a3) (small B g' z2 v2 u2 b3)).trans ?_)
    have : 0 ≤ (|C1| * (3 * R) + Dg * (4 * R ^ 3)) * w ^ 2 * d ^ β := by positivity
    linarith
  · obtain ⟨hs1, hs2⟩ := not_or.1 hs
    have hs1 := (not_le.1 hs1).le
    have hs2 := (not_le.1 hs2).le
    have A0 : 0 < A := τ0.trans_le hs1
    have hdiff : ‖(A : ℂ) ^ (-ε) - (B : ℂ) ^ (-ε)‖ ≤ τ ^ (-r - 1) * |A - B| := by
      by_cases h0 : ε = 0
      · rw [h0]; simp; positivity
      have h := (convex_Ici τ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y : ℝ => (y : ℂ) ^ (-ε)) (f' := fun y : ℝ => -ε * (y : ℂ) ^ (-ε - 1))
        (C := τ ^ (-r - 1)) (fun y hy => (hasDerivAt_ofReal_cpow_const (τ0.trans_le hy).ne' (neg_ne_zero.2 h0)).hasDerivWithinAt) (fun y hy => ?_) hs2 hs1
      · simpa [Real.norm_eq_abs] using h
      · have y0 : 0 < y := τ0.trans_le hy
        rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos y0, sub_re, neg_re, one_re]
        have k1 : y ^ (-ε.re - 1) ≤ τ ^ (-ε.re - 1) := Real.rpow_le_rpow_of_nonpos τ0 hy (by linarith)
        have k2 : τ ^ (-ε.re - 1) ≤ τ ^ (-r - 1) := Real.rpow_le_rpow_of_exponent_ge τ0 τ1 (by linarith)
        calc _ ≤ 1 * τ ^ (-r - 1) := mul_le_mul (by linarith) (k1.trans k2) (by positivity) zero_le_one
          _ = _ := one_mul _
    have e : g * (A : ℂ) ^ (-ε) - g' * (B : ℂ) ^ (-ε) = (g - g') * (A : ℂ) ^ (-ε) + g' * ((A : ℂ) ^ (-ε) - (B : ℂ) ^ (-ε)) := by ring
    have T1 : ‖(g - g') * (A : ℂ) ^ (-ε)‖ ≤ |C1| * (3 * R) * w ^ 2 * d ^ β := by
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos A0, neg_re]
      have k1 := rpow_two_sided τ0 τ1 hs1 hre (by linarith)
      have k2 : d ^ a * τ ^ (-r) ≤ d ^ β := by
        rw [hτ, ← Real.rpow_mul d0.le, ← Real.rpow_add d0]; exact ex _ (by linarith)
      calc _ ≤ |C1| * d ^ a * (τ ^ (-r) * (3 * R * w)) := by
            refine mul_le_mul hgg (k1.trans ?_) (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left (oneA A u1) (by positivity)
        _ = |C1| * (3 * R) * w * (d ^ a * τ ^ (-r)) := by ring
        _ ≤ _ := by gcongr
    have T2 : ‖g' * ((A : ℂ) ^ (-ε) - (B : ℂ) ^ (-ε))‖ ≤ Dg * (4 * R ^ 3) * w ^ 2 * d ^ β := by
      have k2 : τ ^ (-r - 1) * d ≤ d ^ β := by
        calc τ ^ (-r - 1) * d = d ^ (1 / 2 * (-r - 1)) * d ^ (1 : ℝ) := by rw [hτ, ← Real.rpow_mul d0.le, Real.rpow_one]
          _ = d ^ (1 / 2 * (-r - 1) + 1) := (Real.rpow_add d0 _ _).symm
          _ ≤ _ := ex _ (by linarith)
      rw [norm_mul]
      calc _ ≤ Dg * (τ ^ (-r - 1) * (4 * R ^ 3 * w * d)) := by
            refine mul_le_mul hG' (hdiff.trans ?_) (norm_nonneg _) hDg
            gcongr
        _ = Dg * (4 * R ^ 3) * w * (τ ^ (-r - 1) * d) := by ring
        _ ≤ _ := by gcongr
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add T1 T2).trans ?_)
    have : 0 ≤ 2 * (D * (1 + 4 * R ^ 3) * (3 * R)) * w ^ 2 * d ^ β := by positivity
    linarith

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.10.3] The endpoint density** is at most `(1-ξ)^{-1/4}` and Hölder continuous at `ξ = x`, uniformly for `|ε| ≤ r`. -/
theorem treeU_reg (hG : GenDens G α M) (hP : GenPlus G a) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ β > (0 : ℝ), β ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℂ, ‖ε‖ ≤ r → (∀ ξ, x ≤ ξ → ξ < 1 → ‖treeU G x ε ξ‖ ≤ C * (1 - ξ) ^ (-(1 / 4) : ℝ)) ∧
      ∀ ξ, x < ξ → ξ ≤ (1 + x) / 2 → ‖treeU G x ε ξ - treeU G x ε x‖ ≤ C * (ξ - x) ^ β := by
  obtain ⟨r1, hr1, s, hs, C1, hC1, k1⟩ := endU_decay hG hx hx1
  obtain ⟨r2, hr2, β, hβ, C2, hC2, k2⟩ := endU_holder hG hP hx hx1
  obtain ⟨t, ht⟩ : ∃ t, t = (s - 2) / (2 * (s + 2)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact div_pos (by linarith) (by linarith)
  have t1 : t ≤ 1 := by rw [ht, div_le_iff₀ (by linarith)]; linarith
  have st : -s * (1 - t) + 2 * t = -(s / 2 + 1) := by rw [ht]; field_simp; ring
  have xx : 0 < (1 - x) / 2 := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * (C1 * ((1 - x) / 2) ^ (-(1 / 4) : ℝ)) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have i1 := integrable_zW0 hs
  have i2 := integrable_zW0 (s := s / 2 + 1) (by linarith)
  have wp : ∀ (z : ℝ × EuclideanSpace ℝ (Fin 2)) (y : ℝ), 0 ≤ zW z ^ y := fun z y => Real.rpow_nonneg (by linarith [(zW_ge z).1]) _
  obtain ⟨I1, hI1⟩ : ∃ I, I = ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I, I = ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-(s / 2 + 1)) := ⟨_, rfl⟩
  have I10 : 0 ≤ I1 := hI1 ▸ integral_nonneg fun z => wp z _
  have I20 : 0 ≤ I2 := hI2 ▸ integral_nonneg fun z => wp z _
  refine ⟨min r1 r2, lt_min hr1 hr2, min (β * t) 1, by positivity, min_le_right _ _, C1 * I1 + (1 + E) * (1 + C2) * I2, by positivity, fun ε hε => ?_⟩
  have e1 : |ε.re| ≤ r1 := (abs_re_le_norm ε).trans (hε.trans (min_le_left _ _))
  have e2 : ‖ε‖ ≤ r2 := hε.trans (min_le_right _ _)
  have mφ : ∀ ξ : ℝ, Measurable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε) := fun ξ => by
    have m1 : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => G ξ z.1 z.2 :=
      hG.meas.comp (f := fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (ξ, z.1, z.2)) (by fun_prop)
    have m2 : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => genA x z ξ := by unfold genA; fun_prop
    exact m1.mul ((measurable_ofReal.comp m2).pow_const _)
  have iφ : ∀ ξ, x ≤ ξ → ξ < 1 → Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε) := fun ξ h1 h2 =>
    (i1.const_mul _).mono' (mφ ξ).aestronglyMeasurable (Eventually.of_forall fun z => k1 ε ξ z e1 h1 h2)
  constructor
  · intro ξ h1 h2
    have u0 : 0 < 1 - ξ := by linarith
    have h := norm_integral_le_of_norm_le (i1.const_mul (C1 * (1 - ξ) ^ (-(1 / 4) : ℝ))) (Eventually.of_forall fun z => k1 ε ξ z e1 h1 h2)
    rw [integral_const_mul, ← hI1] at h
    refine h.trans ?_
    have : 0 ≤ (1 + E) * (1 + C2) * I2 * (1 - ξ) ^ (-(1 / 4) : ℝ) := by positivity
    nlinarith
  · intro ξ h1 h2
    have d0 : 0 < ξ - x := by linarith
    have d1 : ξ - x ≤ 1 := by linarith
    unfold treeU
    rw [← integral_sub (iφ ξ h1.le (by linarith)) (iφ x le_rfl hx1)]
    have hpt : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), ‖G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε) - G x z.1 z.2 * (genA x z x : ℂ) ^ (-ε)‖ ≤
        (1 + E) * (1 + C2) * (ξ - x) ^ (min (β * t) 1) * zW z ^ (-(s / 2 + 1)) := fun z => by
      have a1 := k1 ε ξ z e1 h1.le (by linarith)
      have a2 := k1 ε x z e1 le_rfl hx1
      have a3 := k2 ε ξ z e2 h1 h2
      have w1 := (zW_ge z).1
      obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
      rw [← hw] at a1 a2 a3 w1 ⊢
      have w0 : 0 < w := by linarith
      have c1 : (1 - ξ) ^ (-(1 / 4) : ℝ) ≤ ((1 - x) / 2) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos xx (by linarith) (by norm_num)
      have c2 : (1 - x) ^ (-(1 / 4) : ℝ) ≤ ((1 - x) / 2) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos xx (by linarith) (by norm_num)
      have a4 : ‖G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε) - G x z.1 z.2 * (genA x z x : ℂ) ^ (-ε)‖ ≤ E * w ^ (-s) := by
        refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans ?_)
        have b1 : C1 * (1 - ξ) ^ (-(1 / 4) : ℝ) * w ^ (-s) ≤ C1 * ((1 - x) / 2) ^ (-(1 / 4) : ℝ) * w ^ (-s) := by gcongr
        have b2 : C1 * (1 - x) ^ (-(1 / 4) : ℝ) * w ^ (-s) ≤ C1 * ((1 - x) / 2) ^ (-(1 / 4) : ℝ) * w ^ (-s) := by gcongr
        rw [hE]; linarith
      refine (le_interp (norm_nonneg _) a4 a3 t0.le t1).trans ?_
      have q1 : (E * w ^ (-s)) ^ (1 - t) ≤ (1 + E) * w ^ (-s * (1 - t)) := by
        rw [Real.mul_rpow E0 (by positivity), ← Real.rpow_mul w0.le]
        exact mul_le_mul_of_nonneg_right (rpow_le_big E0 (by linarith) (by linarith) (by linarith) (by linarith)) (by positivity)
      have q2 : (C2 * w ^ 2 * (ξ - x) ^ β) ^ t ≤ (1 + C2) * w ^ (2 * t) * (ξ - x) ^ (β * t) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC2 (by positivity), ← Real.rpow_two, ← Real.rpow_mul w0.le, ← Real.rpow_mul d0.le]
        gcongr
        exact rpow_le_big hC2 (by linarith) (by linarith) t0.le t1
      have q3 : (ξ - x) ^ (β * t) ≤ (ξ - x) ^ (min (β * t) 1) := Real.rpow_le_rpow_of_exponent_ge d0 d1 (min_le_left _ _)
      calc _ ≤ (1 + E) * w ^ (-s * (1 - t)) * ((1 + C2) * w ^ (2 * t) * (ξ - x) ^ (β * t)) := by gcongr
        _ = (1 + E) * (1 + C2) * (ξ - x) ^ (β * t) * (w ^ (-s * (1 - t)) * w ^ (2 * t)) := by ring
        _ = (1 + E) * (1 + C2) * (ξ - x) ^ (β * t) * w ^ (-(s / 2 + 1)) := by rw [← Real.rpow_add w0, st]
        _ ≤ _ := by gcongr
    have h := norm_integral_le_of_norm_le (i2.const_mul ((1 + E) * (1 + C2) * (ξ - x) ^ (min (β * t) 1))) (Eventually.of_forall hpt)
    rw [integral_const_mul, ← hI2] at h
    refine h.trans ?_
    have : 0 ≤ C1 * I1 * (ξ - x) ^ (min (β * t) 1) := by positivity
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.10.4] The continued integral is bounded by `1/|ε|`** for a density with the bounds [P5.G.r.10.3] times `P/ξ + P'`. -/
theorem endC_bound {x β C : ℝ} (hx : 0 < x) (hx1 : x < 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hC : 0 ≤ C) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (U : ℝ → ℂ) (P P' : ℂ) (L : ℝ) (ε : ℂ),
    (∀ ξ, x ≤ ξ → ξ < 1 → ‖U ξ‖ ≤ C * (1 - ξ) ^ (-(1 / 4) : ℝ)) → (∀ ξ, x < ξ → ξ ≤ (1 + x) / 2 → ‖U ξ - U x‖ ≤ C * (ξ - x) ^ β) →
      ‖P‖ ≤ L → ‖P'‖ ≤ L → ε ≠ 0 → ‖ε‖ ≤ β / 2 → ‖endC ε (fun ξ => U ξ * (P * (ξ : ℂ)⁻¹ + P')) x‖ ≤ E * L * (1 + 1 / ‖ε‖) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 / (1 - x) := ⟨_, rfl⟩
  have xx : 0 < 1 - x := by linarith
  have c2 : 2 ≤ c := by rw [hc, le_div_iff₀ xx]; linarith
  have cinv : ((1 - x) / 2)⁻¹ = c := by rw [hc, inv_div]
  have hmid : 0 < (1 - x) / 2 := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / x := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by rw [hR, le_div_iff₀ hx]; linarith
  obtain ⟨H, hH⟩ : ∃ H, H = C * (R + 1) + C * c * R ^ 2 + 2 * (C * c * (R + 1)) * c := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; positivity
  have i1 : IntegrableOn (fun ξ : ℝ => (ξ - x) ^ (β / 2 - 1)) (Ioo x 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - x) (r := β / 2 - 1) (by linarith)).comp_sub_right x
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hx1.le).1 ?_
    simpa using this
  have i2 : IntegrableOn (fun ξ : ℝ => (1 - ξ) ^ (-(1 / 4) : ℝ)) (Ioo x 1) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - x) (b := 0) (r := -(1 / 4)) (by norm_num)).comp_sub_left 1
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hx1.le).1 ?_
    simpa using this
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ ξ in Ioo x 1, H * c * ((ξ - x) ^ (β / 2 - 1) + (1 - ξ) ^ (-(1 / 4) : ℝ)) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]
    refine setIntegral_nonneg measurableSet_Ioo fun ξ hξ => ?_
    have := sub_pos.2 hξ.1; have := sub_pos.2 hξ.2
    positivity
  refine ⟨J + C * c * (R + 1) * c, by positivity, fun U P P' L ε hU hUh hP hP' hε0 hε => ?_⟩
  have L0 : 0 ≤ L := (norm_nonneg _).trans hP
  have hre : |ε.re| ≤ β / 2 := (abs_re_le_norm ε).trans hε
  obtain ⟨re1, re2⟩ := abs_le.1 hre
  have near1 : ∀ ξ, ξ ≤ (1 + x) / 2 → (1 - ξ) ^ (-(1 / 4) : ℝ) ≤ c := fun ξ h => by
    have h1 : (1 - ξ) ^ (-(1 / 4) : ℝ) ≤ ((1 - x) / 2) ^ (-(1 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos hmid (by linarith) (by norm_num)
    refine h1.trans ?_
    rw [Real.rpow_neg hmid.le, ← Real.inv_rpow hmid.le, cinv]
    exact rpow_le_big (by linarith) le_rfl (by linarith) (by norm_num) (by norm_num)
  have hk : ∀ ξ, x ≤ ξ → ‖P * (ξ : ℂ)⁻¹ + P'‖ ≤ L * (R + 1) := fun ξ h => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 : ξ⁻¹ ≤ R := by rw [hR, one_div]; exact inv_anti₀ hx h
    have h2 : 0 ≤ ξ⁻¹ := inv_nonneg.2 (by linarith)
    have := mul_le_mul hP h1 h2 L0
    linarith
  have hx0 : ‖U x * (P * (x : ℂ)⁻¹ + P')‖ ≤ C * c * (R + 1) * L := by
    rw [norm_mul]
    calc _ ≤ C * c * (L * (R + 1)) := mul_le_mul ((hU x le_rfl hx1).trans (mul_le_mul_of_nonneg_left (near1 x (by linarith)) hC)) (hk x le_rfl) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- the difference with the end point
  have hdiff : ∀ ξ ∈ Ioo x 1, ‖U ξ * (P * (ξ : ℂ)⁻¹ + P') - U x * (P * (x : ℂ)⁻¹ + P')‖ ≤ H * L * ((ξ - x) ^ β * (1 - ξ) ^ (-(1 / 4) : ℝ)) := fun ξ hξ => by
    have d0 := sub_pos.2 hξ.1
    have u0 := sub_pos.2 hξ.2
    have ξ0 : 0 < ξ := hx.trans hξ.1
    have L1 : 1 ≤ (1 - ξ) ^ (-(1 / 4) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos u0 (by linarith) (by norm_num)
    have dβ : 0 ≤ (ξ - x) ^ β := by positivity
    rcases le_or_gt ξ ((1 + x) / 2) with h | h
    · have e : U ξ * (P * (ξ : ℂ)⁻¹ + P') - U x * (P * (x : ℂ)⁻¹ + P') = (U ξ - U x) * (P * (ξ : ℂ)⁻¹ + P') + U x * (P * ((ξ⁻¹ - x⁻¹ : ℝ) : ℂ)) := by push_cast; ring
      have q1 : |ξ⁻¹ - x⁻¹| ≤ R ^ 2 * (ξ - x) ^ β := by
        have h1 : ξ⁻¹ - x⁻¹ = -(ξ⁻¹ * x⁻¹ * (ξ - x)) := by field_simp; ring
        have h2 : ξ⁻¹ ≤ R := by rw [hR, one_div]; exact inv_anti₀ hx hξ.1.le
        have h3 : x⁻¹ ≤ R := by rw [hR, one_div]
        have h4 : ξ - x ≤ (ξ - x) ^ β := (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge d0 (by linarith) hβ1)
        rw [h1, abs_neg, abs_of_pos (by positivity), pow_two]
        gcongr
      have q2 : ‖(U ξ - U x) * (P * (ξ : ℂ)⁻¹ + P')‖ ≤ C * (ξ - x) ^ β * (L * (R + 1)) := by
        rw [norm_mul]; exact mul_le_mul (hUh ξ hξ.1 h) (hk ξ hξ.1.le) (norm_nonneg _) (by positivity)
      have q3 : ‖U x * (P * ((ξ⁻¹ - x⁻¹ : ℝ) : ℂ))‖ ≤ C * c * (L * (R ^ 2 * (ξ - x) ^ β)) := by
        rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul ((hU x le_rfl hx1).trans (mul_le_mul_of_nonneg_left (near1 x (by linarith)) hC)) (mul_le_mul hP q1 (abs_nonneg _) L0) (by positivity) (by positivity)
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add q2 q3).trans ?_)
      calc _ = (C * (R + 1) + C * c * R ^ 2) * L * ((ξ - x) ^ β * 1) := by ring
        _ ≤ _ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ L0) (mul_le_mul_of_nonneg_left L1 dβ) (by positivity) (by positivity)
          rw [hH]; exact le_add_of_nonneg_right (by positivity)
    · have h1 : 1 ≤ c * (ξ - x) ^ β := by
        have h2 : ((1 - x) / 2) ^ β ≤ (ξ - x) ^ β := Real.rpow_le_rpow hmid.le (by linarith) hβ.le
        have h3 : (1 - x) / 2 ≤ ((1 - x) / 2) ^ β := (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge hmid (by linarith) hβ1)
        have h4 : c * ((1 - x) / 2) = 1 := by rw [hc]; field_simp
        calc 1 = c * ((1 - x) / 2) := h4.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h2) (by linarith)
      have q1 : ‖U ξ * (P * (ξ : ℂ)⁻¹ + P')‖ ≤ C * (1 - ξ) ^ (-(1 / 4) : ℝ) * (L * (R + 1)) := by
        rw [norm_mul]; exact mul_le_mul (hU ξ hξ.1.le hξ.2) (hk ξ hξ.1.le) (norm_nonneg _) (by positivity)
      obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (1 - ξ) ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
      rw [← hΛ] at q1 L1 ⊢
      have q2 : C * Λ * (L * (R + 1)) ≤ C * c * (R + 1) * L * Λ := by
        have : C * 1 * (R + 1) * L * Λ ≤ C * c * (R + 1) * L * Λ := by gcongr; linarith
        linarith
      have q3 : C * c * (R + 1) * L ≤ C * c * (R + 1) * L * Λ := le_mul_of_one_le_right (by positivity) L1
      refine (norm_sub_le _ _).trans ((add_le_add q1 hx0).trans ?_)
      calc _ ≤ 2 * (C * c * (R + 1)) * L * Λ * 1 := by linarith
        _ ≤ 2 * (C * c * (R + 1)) * L * Λ * (c * (ξ - x) ^ β) := by gcongr
        _ = 2 * (C * c * (R + 1)) * c * L * ((ξ - x) ^ β * Λ) := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ L0) (by positivity)
          rw [hH]; exact le_add_of_nonneg_left (by positivity)
  -- the integral
  have T1 : ‖∫ ξ in Ioo x 1, ((ξ - x : ℝ) : ℂ) ^ (-ε - 1) * (U ξ * (P * (ξ : ℂ)⁻¹ + P') - U x * (P * (x : ℂ)⁻¹ + P'))‖ ≤ J * L := by
    rw [hJ, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (((i1.add i2).const_mul (H * c)).mul_const L) ((ae_restrict_mem measurableSet_Ioo).mono fun ξ hξ => ?_)
    have d0 := sub_pos.2 hξ.1
    have u0 := sub_pos.2 hξ.2
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos d0, sub_re, neg_re, one_re]
    have q1 : (ξ - x) ^ (-ε.re - 1) * (ξ - x) ^ β ≤ (ξ - x) ^ (β / 2 - 1) := by
      rw [← Real.rpow_add d0]; exact Real.rpow_le_rpow_of_exponent_ge d0 (by linarith) (by linarith)
    have q2 : (ξ - x) ^ (β / 2 - 1) * (1 - ξ) ^ (-(1 / 4) : ℝ) ≤ c * ((ξ - x) ^ (β / 2 - 1) + (1 - ξ) ^ (-(1 / 4) : ℝ)) := by
      have p1 : 0 ≤ (ξ - x) ^ (β / 2 - 1) := by positivity
      have p2 : 0 ≤ (1 - ξ) ^ (-(1 / 4) : ℝ) := by positivity
      rcases le_or_gt ξ ((1 + x) / 2) with h | h
      · have := mul_le_mul_of_nonneg_left (near1 ξ h) p1
        nlinarith
      · have h1 : (ξ - x) ^ (β / 2 - 1) ≤ c := by
          have h2 : (ξ - x) ^ (β / 2 - 1) ≤ ((1 - x) / 2) ^ (β / 2 - 1) := Real.rpow_le_rpow_of_nonpos hmid (by linarith) (by linarith)
          have h3 : ((1 - x) / 2) ^ (β / 2 - 1) ≤ ((1 - x) / 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hmid (by linarith) (by linarith)
          rw [Real.rpow_neg_one, cinv] at h3
          exact h2.trans h3
        have := mul_le_mul_of_nonneg_right h1 p2
        nlinarith
    calc _ ≤ (ξ - x) ^ (-ε.re - 1) * (H * L * ((ξ - x) ^ β * (1 - ξ) ^ (-(1 / 4) : ℝ))) := mul_le_mul_of_nonneg_left (hdiff ξ hξ) (by positivity)
      _ = H * L * ((ξ - x) ^ (-ε.re - 1) * (ξ - x) ^ β * (1 - ξ) ^ (-(1 / 4) : ℝ)) := by ring
      _ ≤ H * L * (c * ((ξ - x) ^ (β / 2 - 1) + (1 - ξ) ^ (-(1 / 4) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right q1 (by positivity)).trans q2) (by positivity)
      _ = _ := by ring
  have T2 : ‖U x * (P * (x : ℂ)⁻¹ + P') * (((1 - x : ℝ) : ℂ) ^ (-ε) / (-ε))‖ ≤ C * c * (R + 1) * L * (c * (1 / ‖ε‖)) := by
    rw [norm_mul, norm_div, norm_neg, norm_cpow_eq_rpow_re_of_pos xx, neg_re, div_eq_mul_one_div]
    refine mul_le_mul hx0 (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity) (by positivity)
    have h1 : (1 - x) ^ (-ε.re) ≤ (1 - x) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge xx (by linarith) (by linarith)
    refine h1.trans ?_
    rw [Real.rpow_neg_one, hc, inv_eq_one_div]; gcongr; norm_num
  unfold endC
  refine (norm_add_le _ _).trans ((add_le_add T1 T2).trans ?_)
  have e0 : 0 < ‖ε‖ := norm_pos_iff.2 hε0
  have p1 : 0 ≤ J * L * (1 / ‖ε‖) := by positivity
  have p2 : 0 ≤ C * c * (R + 1) * c * L := by positivity
  calc _ ≤ J * L + C * c * (R + 1) * L * (c * (1 / ‖ε‖)) + J * L * (1 / ‖ε‖) + C * c * (R + 1) * c * L := by linarith
    _ = _ := by ring

end DISFact.NonVac
