import DISFact.Assembly.GenericVertexVirtInt

/-!
# [P5.G.v] The closed form of the exact virtual cut for a general density

`virtPol_closed` [P5.V.1.X10.13] uses a density that vanishes linearly at `k⁻ = 0`. Here the density is only bounded and vanishes for
`k² ≥ 0`. The four families are then bounded by `κ^{-3/4} (k⁺-X)^{-13/8}` with `κ = -k²`, which is integrable over the target leg.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology
open scoped ENNReal

set_option maxHeartbeats 3200000

/-- **[P5.G.v.d22]** The support of the exact cut for a general density: `κ = -k² > 0`, both signs of `k⁻`. -/
structure GSupp (X qm p T : ℝ) : Prop where
  X0 : 0 < X
  q0 : 0 < qm
  K0 : 0 < p - X
  p1 : p < 1
  T0 : 0 ≤ T
  kap : 0 < T - 2 * p * (T / (2 * (p - X)) - qm)

/-- **[P5.G.v.d23]** The constant of the bounds. -/
noncomputable def gCc (X qm : ℝ) : ℝ := (1 + (X ^ 2)⁻¹) * (1 + 2 * qm) * (1 + (2 * X * qm)⁻¹)

namespace GSupp

variable {X qm p T : ℝ}

/-- **[P5.G.v.39]** Elementary consequences. -/
theorem facts (h : GSupp X qm p T) : 0 < p ∧ X < 1 ∧ 1 < p⁻¹ ∧ p⁻¹ < X⁻¹ ∧ (p - X) * p⁻¹ + X * p⁻¹ = 1 ∧ 0 ≤ T / (2 * (p - X)) ∧
    T / (2 * (p - X)) ≤ X⁻¹ * qm ∧ 0 < T - 2 * p * (T / (2 * (p - X)) - qm) ∧
    T - 2 * p * (T / (2 * (p - X)) - qm) ≤ 2 * qm ∧ T ≤ 2 * (X⁻¹ * qm) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hp : 0 < p := by linarith
  have hb : 0 ≤ T / (2 * (p - X)) := by positivity
  have e : T - 2 * p * (T / (2 * (p - X)) - qm) = 2 * p * qm - 2 * X * (T / (2 * (p - X))) := by field_simp; ring
  have eT : T = 2 * (p - X) * (T / (2 * (p - X))) := by field_simp
  have k1 : T / (2 * (p - X)) ≤ X⁻¹ * qm := by
    rw [inv_mul_eq_div, le_div_iff₀ h1]; rw [e] at h6; nlinarith
  refine ⟨hp, by linarith, one_lt_inv_iff₀.2 ⟨hp, h4⟩, (inv_lt_inv₀ hp h1).2 (by linarith), by field_simp; ring, hb, k1, h6, ?_, ?_⟩
  · rw [e]; nlinarith [mul_nonneg h1.le hb]
  · calc T = 2 * (p - X) * (T / (2 * (p - X))) := eT
      _ ≤ 2 * 1 * (X⁻¹ * qm) := by gcongr; linarith
      _ = _ := by ring

/-- **[P5.G.v.40]** The lower bound of the brackets is positive. -/
theorem lowpos (h : GSupp X qm p T) : 0 < X ^ 2 * (T - 2 * p * (T / (2 * (p - X)) - qm)) := mul_pos (pow_pos h.X0 2) h.kap

/-- **[P5.G.v.41]** Bounds of the bracket of the first region. -/
theorem BL (h : GSupp X qm p T) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1) :
    let κ := T - 2 * p * (T / (2 * (p - X)) - qm)
    let b := virtBL κ (2 * X * qm) ((p - X) * y * p⁻¹) y τ
    X ^ 2 * κ ≤ b ∧ (1 - τ) * y * (2 * X * qm) ≤ b ∧ b ≤ 6 * qm := by
  intro κ b
  obtain ⟨hp, hX1, hi, -, hs, hK, ha, hκ, hκ', -⟩ := h.facts
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hκ3 : κ ≤ 2 * qm := hκ'
  have hκ2 : κ ≤ 4 * qm := by linarith
  have hu0 : 0 ≤ (p - X) * y * p⁻¹ := by have := hy.1; positivity
  have hu1 : (p - X) * y * p⁻¹ ≤ (p - X) * p⁻¹ := by
    have : (p - X) * y * p⁻¹ = (p - X) * p⁻¹ * y := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hy.2.le
  have hXi : X ≤ X * p⁻¹ := by nlinarith
  set u := (p - X) * y * p⁻¹
  have hu2 : u ≤ 1 - X := by linarith
  have x2 : 0 ≤ (1 - τ) * y := mul_nonneg (by linarith [hτ.2]) hy.1.le
  have hτu : τ * u ≤ τ := by nlinarith [hτ.1]
  have x0 : 0 ≤ 1 - τ * u - (1 - τ) * y := by
    have : (1 - τ) * y ≤ 1 - τ := by nlinarith [hτ.2, hy.2]
    linarith
  have hsum : X ≤ (1 - τ * u - (1 - τ) * y) + (1 - τ) * y := by nlinarith [hτ.1, hτ.2]
  have hκ0 : 0 ≤ κ := hκ.le
  have hq : X * κ ≤ 2 * X * qm := by nlinarith
  have hXa : 0 ≤ X * κ := by positivity
  change _ ≤ (1 - τ * u - (1 - τ) * y) * κ + (1 - τ) * y * (2 * X * qm) ∧ _ ≤ (1 - τ * u - (1 - τ) * y) * κ + (1 - τ) * y * (2 * X * qm) ∧
    (1 - τ * u - (1 - τ) * y) * κ + (1 - τ) * y * (2 * X * qm) ≤ _
  refine ⟨?_, ?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left (show X * κ ≤ κ by nlinarith) x0
    have e2 := mul_le_mul_of_nonneg_left hq x2
    have e3 := mul_le_mul_of_nonneg_right hsum hXa
    nlinarith
  · have := mul_nonneg x0 hκ0; linarith
  · have e1 : (1 - τ * u - (1 - τ) * y) * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hτ.1 hu0]) hκ0
    have e2 : (1 - τ) * y * (2 * X * qm) ≤ 1 * (2 * X * qm) := mul_le_mul_of_nonneg_right (by nlinarith [hτ.1, hτ.2, hy.1, hy.2]) (by positivity)
    nlinarith

/-- **[P5.G.v.42]** Bounds of the bracket of the second region. -/
theorem BH (h : GSupp X qm p T) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    let κ := T - 2 * p * (T / (2 * (p - X)) - qm)
    let b := virtBH κ (2 * X * qm) (X * p⁻¹) τ
    let x := virtX1 (X * p⁻¹) y τ
    X ^ 2 * κ ≤ b ∧ (1 - τ) * (2 * X * qm) ≤ b ∧ b ≤ 6 * qm ∧ 1 - y ≤ x ∧ τ * y * (p - X) ≤ x ∧ x ≤ 1 := by
  intro κ b x
  obtain ⟨hp, hX1, hi, -, hs, hK, ha, hκ, hκ', -⟩ := h.facts
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hκ3 : κ ≤ 2 * qm := hκ'
  have hκ2 : κ ≤ 4 * qm := by linarith
  have hXi : X ≤ X * p⁻¹ := by nlinarith
  have hKi : p - X ≤ (p - X) * p⁻¹ := by nlinarith
  set w := X * p⁻¹
  have hw1 : p - X ≤ 1 - w := by linarith
  have hκ0 : 0 ≤ κ := hκ.le
  have hXa : 0 ≤ X * κ := by positivity
  have hq : X * κ ≤ 2 * X * qm := by nlinarith
  have hw0 : 0 ≤ w := by linarith
  have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have ex : x = 1 - y + τ * y * (1 - w) := by simp only [x, virtX1]; ring
  have hty : 0 ≤ τ * y := mul_nonneg hτ.1.le hy.1.le
  have hsum : X ≤ τ * w + (1 - τ) := by nlinarith [hτ.1]
  change _ ≤ τ * w * κ + (1 - τ) * (2 * X * qm) ∧ _ ≤ τ * w * κ + (1 - τ) * (2 * X * qm) ∧ τ * w * κ + (1 - τ) * (2 * X * qm) ≤ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left (show X * κ ≤ κ by nlinarith) (mul_nonneg hτ.1.le hw0)
    have e2 := mul_le_mul_of_nonneg_left hq t1.le
    have e3 := mul_le_mul_of_nonneg_right hsum hXa
    nlinarith
  · have := mul_nonneg (mul_nonneg hτ.1.le hw0) hκ0; linarith
  · have e1 : τ * w * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right (by nlinarith [hτ.1, hτ.2]) hκ0
    have e2 : (1 - τ) * (2 * X * qm) ≤ 1 * (2 * X * qm) := mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (by positivity)
    nlinarith
  · rw [ex]; nlinarith
  · rw [ex]
    have := mul_le_mul_of_nonneg_left hw1 hty
    linarith [hy.2]
  · rw [ex]
    have : τ * y * (1 - w) ≤ y := by
      have : τ * y * (1 - w) ≤ 1 * y * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hτ.2.le hy.1.le) (by linarith) (by linarith) (by linarith [hy.1])
      linarith
    linarith

/-- **[P5.G.v.43]** A power of a bracket below the singular factor `κ^{-3/4}`. -/
theorem pow_le (h : GSupp X qm p T) {b s e : ℝ} (hb1 : X ^ 2 * (T - 2 * p * (T / (2 * (p - X)) - qm)) ≤ b) (hs : 0 < s) (hs1 : s ≤ 1)
    (hb2 : s * (2 * X * qm) ≤ b) (he0 : 0 ≤ e) (he1 : e ≤ 11 / 8) :
    b ^ (-e) ≤ gCc X qm * (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ) * s ^ (-(5 / 8) : ℝ) := by
  have h1 := h.X0
  have h2 := h.q0
  obtain ⟨-, hX1, -, -, -, -, -, hκ, hκ', -⟩ := h.facts
  have hlow := h.lowpos
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = T - 2 * p * (T / (2 * (p - X)) - qm) := ⟨_, rfl⟩
  rw [← hκe] at hb1 hκ hκ' hlow ⊢
  have hb : 0 < b := hlow.trans_le hb1
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t, 0 ≤ t ∧ t ≤ 3 / 4 ∧ 0 ≤ e - t ∧ e - t ≤ 5 / 8 := by
    rcases le_total e (3 / 4) with h | h
    · exact ⟨e, he0, h, by linarith, by linarith⟩
    · exact ⟨3 / 4, by norm_num, le_rfl, by linarith, by linarith⟩
  have p1 : b ^ (-t) ≤ (1 + (X ^ 2)⁻¹) * ((1 + 2 * qm) * κ ^ (-(3 / 4) : ℝ)) := by
    calc b ^ (-t) ≤ (X ^ 2 * κ) ^ (-t) := Real.rpow_le_rpow_of_nonpos hlow hb1 (by linarith)
      _ = (X ^ 2) ^ (-t) * κ ^ (-t) := Real.mul_rpow (by positivity) hκ.le
      _ ≤ (1 + (X ^ 2)⁻¹) * ((1 + 2 * qm) * κ ^ (-(3 / 4) : ℝ)) := by
          gcongr
          · exact rpow_neg_le_const (by positivity) ht0 (by linarith)
          · have e1 : κ ^ (-t) = κ ^ (3 / 4 - t) * κ ^ (-(3 / 4) : ℝ) := by rw [← Real.rpow_add hκ]; congr 1; ring
            rw [e1]
            gcongr
            calc κ ^ (3 / 4 - t) ≤ (1 + 2 * qm) ^ (3 / 4 - t) := Real.rpow_le_rpow hκ.le (by linarith) (by linarith)
              _ ≤ (1 + 2 * qm) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
              _ = _ := Real.rpow_one _
  have p2 : b ^ (-(e - t)) ≤ s ^ (-(5 / 8) : ℝ) * (1 + (2 * X * qm)⁻¹) := by
    calc b ^ (-(e - t)) ≤ (s * (2 * X * qm)) ^ (-(e - t)) := Real.rpow_le_rpow_of_nonpos (by positivity) hb2 (by linarith)
      _ = s ^ (-(e - t)) * (2 * X * qm) ^ (-(e - t)) := Real.mul_rpow hs.le (by positivity)
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)) (rpow_neg_le_const (by positivity) ht2 (by linarith))
          (by positivity) (by positivity)
  rw [show -e = -t + -(e - t) by ring, Real.rpow_add hb]
  calc _ ≤ (1 + (X ^ 2)⁻¹) * ((1 + 2 * qm) * κ ^ (-(3 / 4) : ℝ)) * (s ^ (-(5 / 8) : ℝ) * (1 + (2 * X * qm)⁻¹)) := by gcongr
    _ = _ := by unfold gCc; ring

/-- **[P5.G.v.44]** The first region, for every `0 ≤ τ < 1`. -/
theorem low (h : GSupp X qm p T) {g y τ e e' : ℝ} (hg : 0 ≤ g) (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1) (he0 : 0 ≤ e)
    (he1 : e ≤ 9 / 8) (hf0 : 0 ≤ e') (hf1 : e' ≤ 11 / 8) :
    g * (y * (((p - X) * y * p⁻¹) ^ (-e) *
        virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ ^ (-e'))) ≤
      g * (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ) * gCc X qm * ((p - X) ^ (-(13 / 8) : ℝ) * virtOm (15 / 16) y) *
        (1 - τ) ^ (-(15 / 16) : ℝ) := by
  obtain ⟨b1, b2, -⟩ := h.BL hy hτ
  obtain ⟨hp, -, hi, -, -, -, -, hκ, -, -⟩ := h.facts
  have hy0 := hy.1
  have hK := h.K0
  have h1 := h.X0
  have h2 := h.q0
  have hK1 : p - X ≤ 1 := by linarith [h.p1]
  have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have sle : (1 - τ) * y ≤ 1 := mul_le_one₀ (by linarith [hτ.1]) hy0.le hy.2.le
  have b := h.pow_le b1 (by positivity) sle b2 hf0 hf1
  have n0 : 0 ≤ gCc X qm := by unfold gCc; positivity
  have u1 : ((p - X) * y * p⁻¹) ^ (-e) ≤ (p - X) ^ (-(13 / 8) : ℝ) * y ^ (-(9 / 8) : ℝ) := by
    calc _ ≤ ((p - X) * y) ^ (-e) := Real.rpow_le_rpow_of_nonpos (by positivity) (le_mul_of_one_le_right (by positivity) hi.le) (by linarith)
      _ = (p - X) ^ (-e) * y ^ (-e) := Real.mul_rpow hK.le hy0.le
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hK hK1 (by linarith)) (Real.rpow_le_rpow_of_exponent_ge hy0 hy.2.le (by linarith))
          (by positivity) (by positivity)
  have u2 : ((1 - τ) * y) ^ (-(5 / 8) : ℝ) ≤ (1 - τ) ^ (-(15 / 16) : ℝ) * y ^ (-(5 / 8) : ℝ) := by
    rw [Real.mul_rpow t1.le hy0.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge t1 (by linarith [hτ.1]) (by norm_num)) (by positivity)
  have u3 : y * (y ^ (-(9 / 8) : ℝ) * y ^ (-(5 / 8) : ℝ)) ≤ virtOm (15 / 16) y := by
    have e1 : y * (y ^ (-(9 / 8) : ℝ) * y ^ (-(5 / 8) : ℝ)) = y ^ (-(3 / 4) : ℝ) * (1 - y) ^ (-0 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one y]
      rw [← Real.rpow_add hy0, ← Real.rpow_add hy0, neg_zero, Real.rpow_zero, mul_one]; norm_num
    rw [e1]; exact le_virtOm hy (by norm_num) (by norm_num)
  obtain ⟨R, hR⟩ : ∃ R, R = (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ) := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; exact Real.rpow_nonneg hκ.le _
  rw [← hR] at b ⊢
  have hb0 : 0 ≤ virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ := h.lowpos.le.trans b1
  calc _ ≤ g * (y * ((p - X) ^ (-(13 / 8) : ℝ) * y ^ (-(9 / 8) : ℝ) * (gCc X qm * R * ((1 - τ) ^ (-(15 / 16) : ℝ) * y ^ (-(5 / 8) : ℝ))))) := by
        gcongr
        exact b.trans (by gcongr)
    _ = g * R * gCc X qm * ((p - X) ^ (-(13 / 8) : ℝ) * (y * (y ^ (-(9 / 8) : ℝ) * y ^ (-(5 / 8) : ℝ)))) * (1 - τ) ^ (-(15 / 16) : ℝ) := by ring
    _ ≤ _ := by gcongr

/-- **[P5.G.v.45] The terms of the two regions and of the tadpole below the weight.** -/
theorem terms (h : GSupp X qm p T) {g : ℝ} (hg : 0 ≤ g) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) {e : ℝ} (he0 : 0 ≤ e)
    (he1 : e ≤ 9 / 8) :
    (e ≤ 15 / 16 → g * (y * (τ * ((p - X) * y * p⁻¹) *
      virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ) ^ (-e)) ≤
        g * (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ) * gCc X qm * VirtSupp.wt X p (15 / 16) y τ) ∧
    g * (y * (virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ) ^ (-e)) *
      (p - X)⁻¹ ≤ g * (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ) * gCc X qm * VirtSupp.wt X p (15 / 16) y τ ∧
    (e ≤ 15 / 16 → g * (p - X)⁻¹ * (y * (1 - y) * (2 * X * qm)) ^ (-e) ≤
      g * (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ) * gCc X qm * VirtSupp.wt X p (15 / 16) y τ) := by
  have oτ := one_le_virtOm hτ (by norm_num : (0 : ℝ) ≤ 15 / 16)
  have hK := h.K0
  have h1 := h.X0
  have h2 := h.q0
  obtain ⟨hp, hX1, hi, -, -, hKm, -, hκ, hκ', -⟩ := h.facts
  have hK1 : p - X ≤ 1 := by linarith [h.p1]
  have n0 : 0 ≤ gCc X qm := by unfold gCc; positivity
  have k0 : 0 ≤ (p - X) ^ (-(13 / 8) : ℝ) := Real.rpow_nonneg hK.le _
  have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have y1 : 0 < 1 - y := sub_pos.2 hy.2
  have hy0 := hy.1
  have hτ0 := hτ.1
  have oy0 : 0 ≤ virtOm (15 / 16) y := le_trans zero_le_one (one_le_virtOm hy (by norm_num))
  have oτ0 : 0 ≤ virtOm (15 / 16) τ := le_trans zero_le_one oτ
  refine ⟨fun heβ => ?_, ?_, fun heβ => ?_⟩
  · have b := h.low hg hy ⟨hτ0.le, hτ.2⟩ he0 he1 he0 (by linarith)
    obtain ⟨b1, -, -⟩ := h.BL hy ⟨hτ0.le, hτ.2⟩
    have hb' := h.lowpos.trans_le b1
    have hR := Real.rpow_nonneg hκ.le (-(3 / 4) : ℝ)
    set R := (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ)
    set b' := virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ
    have hu : 0 < (p - X) * y * p⁻¹ := by positivity
    rw [Real.mul_rpow (x := τ * ((p - X) * y * p⁻¹)) (y := b') (by positivity) hb'.le, Real.mul_rpow (x := τ) hτ0.le hu.le]
    have hom : τ ^ (-e) * (1 - τ) ^ (-(15 / 16) : ℝ) ≤ virtOm (15 / 16) τ := le_virtOm hτ heβ le_rfl
    calc _ = τ ^ (-e) * (g * (y * (((p - X) * y * p⁻¹) ^ (-e) * b' ^ (-e)))) := by ring
      _ ≤ τ ^ (-e) * (g * R * gCc X qm * ((p - X) ^ (-(13 / 8) : ℝ) * virtOm (15 / 16) y) * (1 - τ) ^ (-(15 / 16) : ℝ)) := by gcongr
      _ = g * R * gCc X qm * ((p - X) ^ (-(13 / 8) : ℝ) * virtOm (15 / 16) y) * (τ ^ (-e) * (1 - τ) ^ (-(15 / 16) : ℝ)) := by ring
      _ ≤ g * R * gCc X qm * ((p - X) ^ (-(13 / 8) : ℝ) * virtOm (15 / 16) y) * virtOm (15 / 16) τ := by gcongr
      _ = _ := by unfold VirtSupp.wt; ring
  · obtain ⟨b1, b2, -, x1, x2, x3⟩ := h.BH hy hτ
    have b := h.pow_le b1 t1 (by linarith) b2 he0 (by linarith)
    have hb' := h.lowpos.trans_le b1
    have hR := Real.rpow_nonneg hκ.le (-(3 / 4) : ℝ)
    set R := (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ)
    set b' := virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ
    set x := virtX1 (X * p⁻¹) y τ
    have hx : 0 < x := lt_of_lt_of_le y1 x1
    have ux : x ^ (-e) ≤ (1 - y) ^ (-(3 / 4) : ℝ) * (τ ^ (-(3 / 8) : ℝ) * y ^ (-(3 / 8) : ℝ) * (p - X) ^ (-(3 / 8) : ℝ)) := by
      calc x ^ (-e) ≤ x ^ (-(9 / 8) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx x3 (by linarith)
        _ = x ^ (-(3 / 4) : ℝ) * x ^ (-(3 / 8) : ℝ) := by rw [← Real.rpow_add hx]; norm_num
        _ ≤ (1 - y) ^ (-(3 / 4) : ℝ) * (τ * y * (p - X)) ^ (-(3 / 8) : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow_of_nonpos y1 x1 (by norm_num)) (Real.rpow_le_rpow_of_nonpos (by positivity) x2 (by norm_num))
              (by positivity) (by positivity)
        _ = _ := by rw [Real.mul_rpow (by positivity) hK.le, Real.mul_rpow hτ0.le hy0.le]
    have uy : y ^ (-e) ≤ y ^ (-(9 / 8) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hy0 hy.2.le (by linarith)
    have u3 : y * (y ^ (-(9 / 8) : ℝ) * y ^ (-(3 / 8) : ℝ)) * (1 - y) ^ (-(3 / 4) : ℝ) ≤ virtOm (15 / 16) y := by
      have e1 : y * (y ^ (-(9 / 8) : ℝ) * y ^ (-(3 / 8) : ℝ)) = y ^ (-(1 / 2) : ℝ) := by
        nth_rewrite 1 [← Real.rpow_one y]
        rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; norm_num
      rw [e1]; exact le_virtOm hy (by norm_num) (by norm_num)
    have u4 : τ ^ (-(3 / 8) : ℝ) * (1 - τ) ^ (-(5 / 8) : ℝ) ≤ virtOm (15 / 16) τ := le_virtOm hτ (by norm_num) (by norm_num)
    have u5 : (p - X) ^ (-(3 / 8) : ℝ) * (p - X)⁻¹ ≤ (p - X) ^ (-(13 / 8) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hK]; exact Real.rpow_le_rpow_of_exponent_ge hK hK1 (by norm_num)
    rw [Real.mul_rpow (x := x * y) (y := b') (by positivity) hb'.le, Real.mul_rpow (x := x) hx.le hy0.le]
    calc _ ≤ g * (y * ((1 - y) ^ (-(3 / 4) : ℝ) * (τ ^ (-(3 / 8) : ℝ) * y ^ (-(3 / 8) : ℝ) * (p - X) ^ (-(3 / 8) : ℝ)) * y ^ (-(9 / 8) : ℝ) *
          (gCc X qm * R * (1 - τ) ^ (-(5 / 8) : ℝ)))) * (p - X)⁻¹ := by gcongr
      _ = g * R * gCc X qm * (((p - X) ^ (-(3 / 8) : ℝ) * (p - X)⁻¹) * ((y * (y ^ (-(9 / 8) : ℝ) * y ^ (-(3 / 8) : ℝ)) * (1 - y) ^ (-(3 / 4) : ℝ)) *
          (τ ^ (-(3 / 8) : ℝ) * (1 - τ) ^ (-(5 / 8) : ℝ)))) := by ring
      _ ≤ g * R * gCc X qm * ((p - X) ^ (-(13 / 8) : ℝ) * (virtOm (15 / 16) y * virtOm (15 / 16) τ)) := by gcongr
      _ = _ := by unfold VirtSupp.wt; ring
  · rw [Real.mul_rpow (x := y * (1 - y)) (by positivity) (by positivity)]
    have c2 := rpow_neg_le_const (c := 2 * X * qm) (s := e) (by positivity) he0 (by linarith)
    have c3 : (y * (1 - y)) ^ (-e) ≤ virtOm (15 / 16) y := by
      rw [Real.mul_rpow hy0.le y1.le]; exact le_virtOm hy heβ heβ
    have kk : (p - X)⁻¹ ≤ (p - X) ^ (-(13 / 8) : ℝ) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hK hK1 (by norm_num)
    have hR := Real.rpow_nonneg hκ.le (-(3 / 4) : ℝ)
    have r1 : 1 ≤ (1 + 2 * qm) * (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ) := by
      rw [Real.rpow_neg hκ.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hκ _), one_mul]
      calc _ ≤ (1 + 2 * qm) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hκ.le (by linarith) (by norm_num)
        _ ≤ (1 + 2 * qm) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = _ := Real.rpow_one _
    set R := (T - 2 * p * (T / (2 * (p - X)) - qm)) ^ (-(3 / 4) : ℝ)
    have x2 : 1 ≤ 1 + (X ^ 2)⁻¹ := by linarith [inv_nonneg.2 (sq_nonneg X)]
    calc _ ≤ g * (p - X) ^ (-(13 / 8) : ℝ) * (virtOm (15 / 16) y * (1 + (2 * X * qm)⁻¹)) := by gcongr
      _ = g * (p - X) ^ (-(13 / 8) : ℝ) * (virtOm (15 / 16) y * (1 + (2 * X * qm)⁻¹)) * (1 * 1 * 1) := by ring
      _ ≤ g * (p - X) ^ (-(13 / 8) : ℝ) * (virtOm (15 / 16) y * (1 + (2 * X * qm)⁻¹)) *
          ((1 + (X ^ 2)⁻¹) * ((1 + 2 * qm) * R) * virtOm (15 / 16) τ) := by gcongr
      _ = _ := by unfold VirtSupp.wt gCc; ring

/-- **[P5.G.v.46]** Both brackets are in `(0, 6 q⁻]`, that of the tadpole too. -/
theorem brackets (h : GSupp X qm p T) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ ∈ Ioc 0 (6 * qm)) ∧
    (virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ ∈ Ioc 0 (6 * qm)) ∧
    (y * (1 - y) * (2 * X * qm) ∈ Ioc 0 (6 * qm)) := by
  obtain ⟨b1, -, b3⟩ := h.BL hy ⟨hτ.1.le, hτ.2⟩
  obtain ⟨d1, -, d3, x1, -, x3⟩ := h.BH hy hτ
  have hK := h.K0
  have h1 := h.X0
  have h2 := h.q0
  obtain ⟨hp, hX1, hi, -, hs, hKm, ha, -, -, -⟩ := h.facts
  have y1 : 0 < 1 - y := sub_pos.2 hy.2
  have hy0 := hy.1
  have hτ0 := hτ.1
  set b := virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ
  set d := virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ
  have hb : 0 < b := h.lowpos.trans_le b1
  have hd : 0 < d := h.lowpos.trans_le d1
  have hx : 0 < virtX1 (X * p⁻¹) y τ := lt_of_lt_of_le y1 x1
  have hu : (p - X) * y * p⁻¹ ≤ 1 := by
    have : (p - X) * y * p⁻¹ = (p - X) * p⁻¹ * y := by ring
    rw [this]
    exact mul_le_one₀ (by linarith [mul_pos h1 (inv_pos.2 hp)]) hy0.le hy.2.le
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · refine (mul_le_mul (mul_le_one₀ hτ.2.le (by positivity) hu) b3 hb.le zero_le_one).trans (by linarith)
  · refine (mul_le_mul (mul_le_one₀ x3 hy0.le hy.2.le) d3 hd.le zero_le_one).trans (by linarith)
  · refine (mul_le_mul (mul_le_one₀ hy.2.le y1.le (by linarith)) (show 2 * X * qm ≤ 6 * qm by nlinarith) (by positivity) zero_le_one).trans
      (by linarith)

end GSupp

section Num

variable (A B : ℂ) (Pp Pm X qm : ℝ)

omit A B Pp Pm in
/-- **[P5.G.v.47]** A continuous function of these variables is bounded on the support. -/
theorem gBound_of_cont {f : ℂ × ℝ × ℝ × ℝ × ℝ × ℝ × ℂ → ℂ} (hf : Continuous f) : ∃ N : ℝ, 0 ≤ N ∧ ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ {p T : ℝ},
    GSupp X qm p T → ∀ y ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 2 * (X⁻¹ * qm) + 1 → ‖f (ε, p, p⁻¹, T / (2 * (p - X)), T, y, z)‖ ≤ N := by
  have hS : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc 0 X⁻¹ ×ˢ Icc 0 (X⁻¹ * qm) ×ˢ Icc 0 (2 * (X⁻¹ * qm)) ×ˢ Icc (0 : ℝ) 1 ×ˢ
      Metric.closedBall (0 : ℂ) (2 * (X⁻¹ * qm) + 1)) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))))))
  obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max N 0, le_max_right _ _, fun ε hε p T h y hy z hz => (hN _ ?_).trans (le_max_left _ _)⟩
  obtain ⟨hp, hX1, hi, hi', hs, hK, ha, hκ, hκ', hT⟩ := h.facts
  exact ⟨by simpa using hε, ⟨hp.le, h.p1.le⟩, ⟨by linarith, hi'.le⟩, ⟨hK, by linarith⟩, ⟨h.T0, hT⟩, hy, by simpa using hz⟩

/-- **[P5.G.v.48]** All numerators are bounded on the support. -/
theorem gExists_numBound : ∃ N : ℝ, 0 ≤ N ∧ ∀ ε : ℂ, ‖ε‖ ≤ 1 → ∀ {p T : ℝ}, GSupp X qm p T → ∀ y ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
    |t| ≤ 2 * (X⁻¹ * qm) →
    ‖virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y t‖ ≤ N ∧
    ‖virtNL2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtWL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtNH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y t‖ ≤ N ∧
    ‖virtNH2 A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtWH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y‖ ≤ N ∧
    ‖virtFS A B ε Pp Pm (p - X) (T / (2 * (p - X)))‖ ≤ N ∧
    ‖(virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y 1 - virtNL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y (-1)) / 2‖ ≤ N := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cont_nums A B Pp Pm X qm
  obtain ⟨N1, p1, h1⟩ := gBound_of_cont X qm c1
  obtain ⟨N2, p2, h2⟩ := gBound_of_cont X qm c2
  obtain ⟨N3, p3, h3⟩ := gBound_of_cont X qm c3
  obtain ⟨N4, p4, h4⟩ := gBound_of_cont X qm c4
  obtain ⟨N5, p5, h5⟩ := gBound_of_cont X qm c5
  obtain ⟨N6, p6, h6⟩ := gBound_of_cont X qm c6
  obtain ⟨N7, p7, h7⟩ := gBound_of_cont X qm c7
  refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7, by positivity, fun ε hε p T h y hy t ht => ?_⟩
  have hq : 0 < X⁻¹ * qm := mul_pos (inv_pos.2 h.X0) h.q0
  have hz1 : ‖(t : ℂ)‖ ≤ 2 * (X⁻¹ * qm) + 1 := by rw [norm_real, Real.norm_eq_abs]; linarith
  have hz2 : ‖(1 : ℂ)‖ ≤ 2 * (X⁻¹ * qm) + 1 := by rw [norm_one]; linarith
  have hz3 : ‖(-1 : ℂ)‖ ≤ 2 * (X⁻¹ * qm) + 1 := by rw [norm_neg, norm_one]; linarith
  refine ⟨(h1 ε hε h y hy t hz1).trans (by linarith), (h2 ε hε h y hy t hz1).trans (by linarith), (h3 ε hε h y hy t hz1).trans (by linarith),
    (h4 ε hε h y hy t hz1).trans (by linarith), (h5 ε hε h y hy t hz1).trans (by linarith), (h6 ε hε h y hy t hz1).trans (by linarith),
    (h7 ε hε h y hy t hz1).trans (by linarith), ?_⟩
  have a1 := h1 ε hε h y hy 1 hz2
  have a2 := h1 ε hε h y hy (-1) hz3
  have key : ∀ a b : ℂ, ‖a‖ ≤ N1 → ‖b‖ ≤ N1 → ‖(a - b) / 2‖ ≤ N1 := fun a b ha hb => by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ two_pos]
    have := norm_sub_le a b
    linarith
  exact (key _ _ a1 a2).trans (by linarith)

end Num

/-- **[P5.G.v.49]** The joined centres are bounded. -/
theorem gCentre_le {X qm p T : ℝ} (h : GSupp X qm p T) {y τ : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    |(τ * ((p - X) * y * p⁻¹) + (1 - τ) * y) * T| ≤ 2 * (X⁻¹ * qm) ∧ |(τ * (1 - X * y * p⁻¹) + (1 - τ) * 1) * T| ≤ 2 * (X⁻¹ * qm) := by
  obtain ⟨hp, hX1, hi, -, hs, hKm, ha, -, -, hT⟩ := h.facts
  have hK := h.K0
  have h1 := h.X0
  have h2 := h.q0
  have hT0 := h.T0
  have i0 : 0 < p⁻¹ := inv_pos.2 hp
  have hu0 : 0 ≤ (p - X) * y * p⁻¹ := mul_nonneg (mul_nonneg hK.le hy.1) i0.le
  have hu : (p - X) * y * p⁻¹ ≤ 1 := by
    have : (p - X) * y * p⁻¹ = (p - X) * p⁻¹ * y := by ring
    rw [this]
    exact mul_le_one₀ (by linarith [mul_pos h1 i0]) hy.1 hy.2
  have hw0 : 0 ≤ X * y * p⁻¹ := mul_nonneg (mul_nonneg h1.le hy.1) i0.le
  have hw : X * y * p⁻¹ ≤ 1 := by
    have : X * y * p⁻¹ = X * p⁻¹ * y := by ring
    rw [this]
    exact mul_le_one₀ (by linarith [mul_pos hK i0]) hy.1 hy.2
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → |c * T| ≤ 2 * (X⁻¹ * qm) := fun c c0 c1 => by
    rw [abs_of_nonneg (mul_nonneg c0 hT0)]
    exact (mul_le_of_le_one_left hT0 c1).trans hT
  obtain ⟨t0, t1⟩ := hτ
  have t2 : 0 ≤ 1 - τ := by linarith
  refine ⟨key _ (add_nonneg (mul_nonneg t0 hu0) (mul_nonneg t2 hy.1)) ?_, key _ ?_ ?_⟩
  · have := mul_le_mul_of_nonneg_left hu t0
    have := mul_le_mul_of_nonneg_left hy.2 t2
    linarith
  · have := mul_nonneg t0 (sub_nonneg.2 hw); linarith
  · have := mul_nonneg t0 hw0; linarith

/-- **[P5.G.v.50]** The prefactors on the support. -/
theorem gPref_le {X qm p T y : ℝ} (h : GSupp X qm p T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖((y * p⁻¹ / 2 : ℝ) : ℂ)‖ ≤ X⁻¹ * y ∧ ‖((X / (p - X) : ℝ) : ℂ)‖ ≤ (p - X)⁻¹ ∧ ‖((p⁻¹ / (4 * X) : ℝ) : ℂ)‖ ≤ X⁻¹ * X⁻¹ ∧
      ‖((T : ℝ) : ℂ) / 2‖ ≤ X⁻¹ * qm := by
  obtain ⟨hp, hX1, -, hi2, -, -, -, -, -, hT⟩ := h.facts
  have hK := h.K0
  have h1 := h.X0
  have hy0 := hy.1
  have i0 : 0 < p⁻¹ := inv_pos.2 hp
  have x0 : 0 < X⁻¹ := inv_pos.2 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hi2.le hy0.le
    have : 0 ≤ y * p⁻¹ := by positivity
    linarith
  · rw [norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hK.le) hX1.le
  · rw [norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_inv]
    refine mul_le_mul hi2.le ?_ (by positivity) x0.le
    linarith
  · rw [norm_div, norm_real, Real.norm_of_nonneg h.T0]
    simp only [Complex.norm_ofNat]
    linarith

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M X qm : ℝ}

/-- **[P5.G.v.51]** The density vanishes, or the point lies in the support [P5.G.v.d22]. -/
theorem gDens_supp (hG : GenDens G α M) (hX : 0 < X) (hq : 0 < qm) (m : LF.Momentum) :
    GSupp X qm m.1 (‖m.2‖ ^ 2) ∨ vDens G X qm m = 0 := by
  unfold vDens
  split_ifs with hK
  swap
  · exact .inr rfl
  rcases le_or_gt 1 m.1 with h | h
  · exact .inr (hG.edge _ _ _ h)
  rcases le_or_gt (‖m.2‖ ^ 2 - 2 * m.1 * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm)) 0 with h1 | h1
  · exact .inr (hG.space _ _ _ (by linarith) (by linarith))
  · exact .inl ⟨hX, hq, hK, h, by positivity, h1⟩

/-- **[P5.G.v.d24]** The weight at one target momentum: density times the singular factors. -/
noncomputable def gWt (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (X qm : ℝ) (m : LF.Momentum) : ℝ :=
  ‖vDens G X qm m‖ * (‖m.2‖ ^ 2 - 2 * m.1 * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm)) ^ (-(3 / 4) : ℝ) * (m.1 - X) ^ (-(13 / 8) : ℝ)

/-- **[P5.G.v.52]** Bound of the jet coefficient, uniform for `|ε| ≤ 1/8`. -/
theorem gFamJ_bound (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ m : LF.Momentum, GSupp X qm m.1 (‖m.2‖ ^ 2) → ∀ y ∈ Ioo (0 : ℝ) 1,
      ‖famJ G A B Pp Pm X qm ε m y‖ ≤ C * (gWt G X qm m * virtOm (15 / 16) y) := by
  obtain ⟨N, hN0, hN⟩ := gExists_numBound A B Pp Pm X qm
  have hbC : 0 ≤ gCc X qm := by unfold gCc; positivity
  refine ⟨X⁻¹ * N * gCc X qm, by positivity, fun ε hε m h y hy => ?_⟩
  have hr := abs_le.1 ((Complex.abs_re_le_norm ε).trans hε)
  obtain ⟨cc, -⟩ := gCentre_le h (Ioo_subset_Icc_self hy) (τ := 0) ⟨le_rfl, zero_le_one⟩
  rw [show (0 * ((m.1 - X) * y * m.1⁻¹) + (1 - 0) * y) * ‖m.2‖ ^ 2 = y * ‖m.2‖ ^ 2 by ring] at cc
  have a1 := (hN ε (by linarith) h y (Ioo_subset_Icc_self hy) _ cc).1
  obtain ⟨b1, -, b3⟩ := h.BL hy (τ := 0) ⟨le_rfl, zero_lt_one⟩
  obtain ⟨hp, -, -, -, -, -, -, -, -, -⟩ := h.facts
  have hK := h.K0
  have hy0 := hy.1
  have l := h.low (norm_nonneg (vDens G X qm m)) hy (τ := 0) ⟨le_rfl, zero_lt_one⟩ (e := 1 + ε.re) (e' := 1 + ε.re) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [sub_zero, Real.one_rpow, mul_one] at l
  have u1 := (norm_cpow_pos (Δ := (m.1 - X) * y * m.1⁻¹) (by positivity) le_rfl hε).1
  have u2 := (norm_cpow_pos (h.lowpos.trans_le b1) le_rfl hε).1
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) (norm_mul_le_of (gPref_le h hy).1 (norm_mul_le_of u1 (norm_mul_le_of a1 u2)))
  unfold gWt
  refine e.trans ?_
  refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left l (show 0 ≤ X⁻¹ * N by positivity)).trans_eq (by ring))

/-- **[P5.G.v.53]** Bound of the second region, uniform for `|ε| ≤ 1/8`. -/
theorem gFamH_bound (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ q : LF.Momentum × (ℝ × ℝ), GSupp X qm q.1.1 (‖q.1.2‖ ^ 2) → q.2.1 ∈ Ioo (0 : ℝ) 1 → q.2.2 ∈ Ioo (0 : ℝ) 1 →
      ‖famH G A B Pp Pm X qm ε q.1 q.2.1 q.2.2‖ ≤ C * (gWt G X qm q.1 * (virtOm (15 / 16) q.2.1 * virtOm (15 / 16) q.2.2)) := by
  obtain ⟨N, hN0, hN⟩ := gExists_numBound A B Pp Pm X qm
  refine ⟨X⁻¹ * N * gCc X qm, fun ε hε q h hy hτ => ?_⟩
  obtain ⟨m, y, τ⟩ := q
  dsimp only at h hy hτ ⊢
  have hr := abs_le.1 ((Complex.abs_re_le_norm ε).trans hε)
  obtain ⟨-, cc⟩ := gCentre_le h (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hτ)
  obtain ⟨-, -, -, a4, -, -, -, -⟩ := hN ε (by linarith) h y (Ioo_subset_Icc_self hy) _ cc
  obtain ⟨-, t2, -⟩ := h.terms (norm_nonneg (vDens G X qm m)) hy hτ (e := 1 + ε.re) (by linarith) (by linarith)
  obtain ⟨-, bH, -⟩ := h.brackets hy hτ
  have u := (norm_cpow_pos bH.1 bH.2 hε).1
  obtain ⟨r1, r2, -, -⟩ := gPref_le h hy
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) (norm_mul_le_of r2 (norm_mul_le_of r1 (norm_mul_le_of a4 u)))
  have hX' : 0 ≤ X⁻¹ * N := by positivity
  unfold gWt
  refine e.trans ?_
  refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left t2 hX').trans_eq (by unfold VirtSupp.wt; ring))

/-- **[P5.G.v.54]** Bound of the UV coefficient, uniform for `|ε| ≤ 1/8`. -/
theorem gFamU_bound (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ q : LF.Momentum × (ℝ × ℝ), GSupp X qm q.1.1 (‖q.1.2‖ ^ 2) → q.2.1 ∈ Ioo (0 : ℝ) 1 → q.2.2 ∈ Ioo (0 : ℝ) 1 →
      ‖famU G A B Pp Pm X qm ε q.1 q.2.1 q.2.2‖ ≤ C * (gWt G X qm q.1 * (virtOm (15 / 16) q.2.1 * virtOm (15 / 16) q.2.2)) := by
  obtain ⟨N, hN0, hN⟩ := gExists_numBound A B Pp Pm X qm
  set D := 6 * qm + 1 with hD
  refine ⟨X⁻¹ * (X⁻¹ * qm) * N * D * gCc X qm + X⁻¹ * (X⁻¹ * qm) * N * D * gCc X qm +
    X⁻¹ * X⁻¹ * N * D * gCc X qm, fun ε hε q h hy hτ => ?_⟩
  obtain ⟨m, y, τ⟩ := q
  dsimp only at h hy hτ ⊢
  have hε1 : ‖ε‖ ≤ 1 := by linarith
  obtain ⟨-, a2, -, -, a5, a6, -, -⟩ := hN ε hε1 h y (Ioo_subset_Icc_self hy) 0 (by rw [abs_zero]; positivity)
  obtain ⟨t1, t2, t4⟩ := h.terms (norm_nonneg (vDens G X qm m)) hy hτ (e := 1 / 8) (by norm_num) (by norm_num)
  have t1 := t1 (by norm_num)
  have t4 := t4 (by norm_num)
  obtain ⟨bL, bH, bT⟩ := h.brackets hy hτ
  have uL := (norm_cpow_pos bL.1 bL.2 hε).2
  have uH := (norm_cpow_pos bH.1 bH.2 hε).2
  have uT := (norm_cpow_pos bT.1 bT.2 hε).2
  obtain ⟨r1, r2, r3, r4⟩ := gPref_le h hy
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of r1 (norm_mul_le_of (norm_mul_le_of r4 a2) uL))
    (norm_mul_le_of r2 ((norm_sub_le _ _).trans (add_le_add (norm_mul_le_of r1 (norm_mul_le_of (norm_mul_le_of r4 a5) uH))
      (norm_mul_le_of (norm_mul_le_of r3 a6) uT))))))
  have k1 : 0 ≤ X⁻¹ * (X⁻¹ * qm) * N * D := by positivity
  have k2 : 0 ≤ X⁻¹ * X⁻¹ * N * D := by positivity
  unfold gWt
  refine e.trans ?_
  refine (le_of_eq (by rw [hD]; ring)).trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 k1) (mul_le_mul_of_nonneg_left t2 k1))
    (mul_le_mul_of_nonneg_left t4 k2)).trans_eq (by unfold VirtSupp.wt; ring))

/-- **[P5.G.v.55]** Bound of the rest of the first region, uniform for `|ε| ≤ 1/8`. -/
theorem gFamR_bound (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ q : LF.Momentum × (ℝ × ℝ), GSupp X qm q.1.1 (‖q.1.2‖ ^ 2) → q.2.1 ∈ Ioo (0 : ℝ) 1 → q.2.2 ∈ Ioo (0 : ℝ) 1 →
      ‖famR G A B Pp Pm X qm ε q.1 q.2.1 q.2.2‖ ≤ C * (gWt G X qm q.1 * (virtOm (15 / 16) q.2.1 * virtOm (15 / 16) q.2.2)) := by
  obtain ⟨N, hN0, hN⟩ := gExists_numBound A B Pp Pm X qm
  have hbC : 0 ≤ gCc X qm := by unfold gCc; positivity
  set c1 := 2 * (X⁻¹ * qm) * (N + N * (4 * (X⁻¹ * qm))) with hc1
  set c2 := N * (2 * (6 * qm) ^ (1 / 4 : ℝ)) with hc2
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  refine ⟨X⁻¹ * (c1 + c2 + c2) * gCc X qm, fun ε hε q h hy hτ => ?_⟩
  obtain ⟨m, y, τ⟩ := q
  dsimp only at h hy hτ ⊢
  have hr := abs_le.1 ((Complex.abs_re_le_norm ε).trans hε)
  have hε1 : ‖ε‖ ≤ 1 := by linarith
  have yI := Ioo_subset_Icc_self hy
  have τI := Ioo_subset_Icc_self hτ
  have τJ : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have oI : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨cc0, -⟩ := gCentre_le h yI (τ := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨cc, -⟩ := gCentre_le h yI τI
  rw [show (0 * ((m.1 - X) * y * m.1⁻¹) + (1 - 0) * y) * ‖m.2‖ ^ 2 = y * ‖m.2‖ ^ 2 by ring] at cc0
  have a0 := (hN ε hε1 h y yI _ cc0).1
  obtain ⟨-, a2, -, -, -, -, -, a8⟩ := hN ε hε1 h y yI _ cc
  obtain ⟨b1, -, b3⟩ := h.BL hy τJ
  obtain ⟨d1, -, d3⟩ := h.BL hy oI
  obtain ⟨hp, hX1, hi, -, hs, -, ha, hκ, hκ', hT⟩ := h.facts
  have hK := h.K0
  have hy0 := hy.1
  have hτ0 := hτ.1
  have hT0 := h.T0
  have i0 : 0 < m.1⁻¹ := inv_pos.2 hp
  have l1 := h.low (norm_nonneg (vDens G X qm m)) hy τJ (e := 1 + ε.re) (e' := 1 + ε.re) (by linarith) (by linarith) (by linarith) (by linarith)
  have l2 := h.low (norm_nonneg (vDens G X qm m)) hy τJ (e := 1 + ε.re) (e' := 1 + ε.re + 1 / 4) (by linarith) (by linarith) (by linarith) (by linarith)
  have l3 := h.low (norm_nonneg (vDens G X qm m)) hy oI (e := 1 + ε.re) (e' := 1 + ε.re + 1 / 4) (by linarith) (by linarith) (by linarith) (by linarith)
  have hu0 : 0 < (m.1 - X) * y * m.1⁻¹ := by positivity
  have hu1 : (m.1 - X) * y * m.1⁻¹ ≤ 1 := by
    have e : (m.1 - X) * y * m.1⁻¹ = (m.1 - X) * m.1⁻¹ * y := by ring
    have e' : (m.1 - X) * m.1⁻¹ ≤ 1 := by linarith [mul_pos hX i0]
    rw [e]; nlinarith [mul_pos hK i0, hy.2]
  have u1 := (norm_cpow_pos hu0 le_rfl hε).1
  have uτ := (norm_cpow_pos hτ0 le_rfl hε).1
  have hBτ := h.lowpos.trans_le b1
  have hB0 := h.lowpos.trans_le d1
  have hdiff : |virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ - virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0| ≤
      τ * (6 * qm) := by
    have hk0 : 0 ≤ vKap X qm m := hκ.le
    have hk1 : vKap X qm m ≤ 4 * qm := le_trans hκ' (by linarith)
    have e : virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ - virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 =
        τ * ((y - (m.1 - X) * y * m.1⁻¹) * vKap X qm m - y * (2 * X * qm)) := by unfold virtBL; ring
    rw [e, abs_mul, abs_of_pos hτ0]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    have f1 : |(y - (m.1 - X) * y * m.1⁻¹) * vKap X qm m| ≤ 1 * (4 * qm) := by
      rw [abs_mul, abs_of_nonneg hk0]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith [hy.2]⟩) hk1 hk0 zero_le_one
    have f2 : |y * (2 * X * qm)| ≤ 1 * (2 * 1 * qm) := by
      rw [abs_of_nonneg (by positivity)]
      have := hy.2.le
      gcongr
    refine (abs_sub _ _).trans ?_
    linarith
  have τ4 : τ ≤ τ ^ (1 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one τ]; exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ.2.le (by norm_num)
  have hτ4 : 0 ≤ τ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hτ0.le _
  have nN : ‖virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y
        (((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ) -
      virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ)‖ ≤ τ ^ (1 / 4 : ℝ) * c1 := by
    rw [virtNL_sub]
    have f1 : ‖(((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ) - ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ)‖ ≤ τ ^ (1 / 4 : ℝ) * (2 * (X⁻¹ * qm)) := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, show (τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 - y * ‖m.2‖ ^ 2 =
        τ * (((m.1 - X) * y * m.1⁻¹ - y) * ‖m.2‖ ^ 2) by ring, abs_mul, abs_of_pos hτ0, abs_mul, abs_of_nonneg hT0]
      have g1 : |(m.1 - X) * y * m.1⁻¹ - y| ≤ 1 := abs_le.2 ⟨by linarith [hy.2], by linarith⟩
      calc τ * (|(m.1 - X) * y * m.1⁻¹ - y| * ‖m.2‖ ^ 2) ≤ τ ^ (1 / 4 : ℝ) * (1 * (2 * (X⁻¹ * qm))) := by gcongr
        _ = _ := by ring
    have f2 : ‖(((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ) + ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ)‖ ≤ 4 * (X⁻¹ * qm) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    refine (norm_mul_le_of f1 ((norm_add_le _ _).trans (add_le_add a8 (norm_mul_le_of a2 f2)))).trans_eq ?_
    rw [hc1]; ring
  have hs1 : ‖-1 - ε‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_one]; linarith
  have hsr : (-1 - ε).re = -(1 + ε.re) := by simp; ring
  have nB := norm_cpow_sub_cpow_le hBτ hB0 hs1 (by rw [hsr]; linarith)
  rw [hsr, show -(1 + ε.re) - 1 / 4 = -(1 + ε.re + 1 / 4) by ring] at nB
  have uB := (norm_cpow_pos hBτ le_rfl hε).1
  have hd4 : |virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ - virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0| ^ (1 / 4 : ℝ) ≤
      τ ^ (1 / 4 : ℝ) * (6 * qm) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow hτ0.le (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) hdiff (by norm_num)
  set PB := virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ ^ (-(1 + ε.re)) with hPB
  set PC := virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ ^ (-(1 + ε.re + 1 / 4)) with hPC
  set PD := virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 ^ (-(1 + ε.re + 1 / 4)) with hPD
  have pc0 : 0 ≤ PC := Real.rpow_nonneg hBτ.le _
  have pd0 : 0 ≤ PD := Real.rpow_nonneg hB0.le _
  have nB' : ‖((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ : ℝ) : ℂ) ^ (-1 - ε) -
      ((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 : ℝ) : ℂ) ^ (-1 - ε)‖ ≤
        τ ^ (1 / 4 : ℝ) * ((2 * (6 * qm) ^ (1 / 4 : ℝ)) * (PC + PD)) :=
    nB.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 zero_le_two) (add_nonneg pc0 pd0)).trans_eq (by ring))
  have key : ∀ n n0 x x0 : ℂ, ‖n - n0‖ ≤ τ ^ (1 / 4 : ℝ) * c1 → ‖n0‖ ≤ N → ‖x‖ ≤ PB →
      ‖x - x0‖ ≤ τ ^ (1 / 4 : ℝ) * ((2 * (6 * qm) ^ (1 / 4 : ℝ)) * (PC + PD)) →
      ‖n * x - n0 * x0‖ ≤ τ ^ (1 / 4 : ℝ) * (c1 * PB + c2 * PC + c2 * PD) := fun n n0 x x0 h1 h2 h3 h4 => by
    rw [show n * x - n0 * x0 = (n - n0) * x + n0 * (x - x0) by ring]
    refine ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of h1 h3) (norm_mul_le_of h2 h4))).trans_eq ?_
    rw [hc2]; ring
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) (norm_mul_le_of (gPref_le h hy).1 (norm_mul_le_of u1 (norm_mul_le_of uτ
    (key _ _ _ _ nN a0 uB nB'))))
  have t1 : τ ^ (-(1 + ε.re)) * τ ^ (1 / 4 : ℝ) * (1 - τ) ^ (-(15 / 16) : ℝ) ≤ virtOm (15 / 16) τ := by
    rw [← Real.rpow_add hτ0, show -(1 + ε.re) + 1 / 4 = -(1 + ε.re - 1 / 4) by ring]
    exact le_virtOm hτ (by linarith) le_rfl
  have t2 : τ ^ (-(1 + ε.re)) * τ ^ (1 / 4 : ℝ) ≤ virtOm (15 / 16) τ := by
    refine le_trans ?_ t1
    refine le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hτ0.le _) hτ4) ?_
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.2 hτ.2) (by linarith) (by norm_num)
  rw [sub_zero, Real.one_rpow, mul_one] at l3
  unfold gWt
  obtain ⟨D, hD⟩ : ∃ D, D = ‖vDens G X qm m‖ * (‖m.2‖ ^ 2 - 2 * m.1 * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm)) ^ (-(3 / 4) : ℝ) := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hκ.le _)
  rw [← hD] at l1 l2 l3 ⊢
  set Y := D * gCc X qm * ((m.1 - X) ^ (-(13 / 8) : ℝ) * virtOm (15 / 16) y) with hY
  have hY0 : 0 ≤ Y := by
    have := one_le_virtOm hy (show (0 : ℝ) ≤ 15 / 16 by norm_num)
    have := Real.rpow_nonneg hK.le (-(13 / 8))
    positivity
  set Q := τ ^ (-(1 + ε.re)) * τ ^ (1 / 4 : ℝ) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hτ0.le _) hτ4
  have x0 : 0 ≤ X⁻¹ := (inv_pos.2 hX).le
  have m1 := mul_le_mul_of_nonneg_left l1 (mul_nonneg (mul_nonneg x0 c10) hQ0)
  have m2 := mul_le_mul_of_nonneg_left l2 (mul_nonneg (mul_nonneg x0 c20) hQ0)
  have m3 := mul_le_mul_of_nonneg_left l3 (mul_nonneg (mul_nonneg x0 c20) hQ0)
  have n1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg (mul_nonneg x0 (add_nonneg c10 c20)) hY0)
  have n2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg (mul_nonneg x0 c20) hY0)
  refine e.trans ((le_of_eq ?_).trans ((add_le_add (add_le_add m1 m2) m3).trans ((le_of_eq ?_).trans ((add_le_add n1 n2).trans_eq ?_))))
  · rw [hQ, hPB, hPC, hPD]; unfold vKap; ring
  · ring
  · rw [hY]; ring

/-- **[P5.G.v.56]** The numerators, the brackets and the density are measurable. -/
theorem gMeasurable_parts (hG : GenDens G α M) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) :
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => G q.1.1 (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)) - qm) q.1.2) ∧
    (∀ t : LF.Momentum × (ℝ × ℝ) → ℂ, Measurable t →
      (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNL A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1 (t q)) ∧
      Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNH A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1 (t q)) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNL2 A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtWL A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtNH2 A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtWH A B Pp Pm X qm ε q.1.1 q.1.1⁻¹ (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X))) (‖q.1.2‖ ^ 2) q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtFS A B ε Pp Pm (q.1.1 - X) (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)))) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 * ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) *
      virtBL (‖q.1.2‖ ^ 2 - 2 * q.1.1 * (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)) - qm)) (2 * X * qm) ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) q.2.1 q.2.2) ∧
    Measurable fun q : LF.Momentum × (ℝ × ℝ) => virtX1 (X * q.1.1⁻¹) q.2.1 q.2.2 * q.2.1 *
      virtBH (‖q.1.2‖ ^ 2 - 2 * q.1.1 * (‖q.1.2‖ ^ 2 / (2 * (q.1.1 - X)) - qm)) (2 * X * qm) (X * q.1.1⁻¹) q.2.2 := by
  have hp : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.1.1 := by fun_prop
  have hT : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ‖q.1.2‖ ^ 2 := by fun_prop
  have hd : Measurable fun q : LF.Momentum × (ℝ × ℝ) => 2 * (q.1.1 - X) := by fun_prop
  have hv : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.1.2 := by fun_prop
  have hu : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 * ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) := by fun_prop
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cont_nums A B Pp Pm X qm
  have hy : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 := by fun_prop
  have hτ : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 := by fun_prop
  have hu' : Measurable fun q : LF.Momentum × (ℝ × ℝ) => (q.1.1 - X) * q.2.1 * q.1.1⁻¹ := by fun_prop
  have m1 := (meas_brackets (meas_kap X qm) hu' hy hτ (2 * X * qm)).1
  have m3 := (meas_brackets (meas_kap X qm) (hp.inv.const_mul X) hy hτ (2 * X * qm)).2.2
  have z : Measurable fun _ : LF.Momentum × (ℝ × ℝ) => (0 : ℂ) := measurable_const
  exact ⟨hG.meas.comp (hp.prodMk (((hT.div hd).sub_const qm).prodMk hv)), fun t ht => ⟨meas_comp X ε c1 ht, meas_comp X ε c4 ht⟩,
    meas_comp X ε c2 z, meas_comp X ε c3 z, meas_comp X ε c5 z, meas_comp X ε c6 z, meas_comp X ε c7 z, hu.mul m1, m3⟩

/-- **[P5.G.v.57]** The four families are measurable. -/
theorem gMeasurable_fams (hG : GenDens G α M) (A B : ℂ) (Pp Pm X qm : ℝ) (ε : ℂ) :
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => famJ G A B Pp Pm X qm ε q.1 q.2.1) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => famR G A B Pp Pm X qm ε q.1 q.2.1 q.2.2) ∧
    (Measurable fun q : LF.Momentum × (ℝ × ℝ) => famH G A B Pp Pm X qm ε q.1 q.2.1 q.2.2) ∧
    Measurable fun q : LF.Momentum × (ℝ × ℝ) => famU G A B Pp Pm X qm ε q.1 q.2.1 q.2.2 := by
  obtain ⟨mg, mN, m2, m3, m5, m6, -, dL, dH⟩ := gMeasurable_parts hG A B Pp Pm X qm ε
  have n0 := (mN (fun q => ((q.2.1 * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).1
  have n1 := (mN (fun q => (((q.2.2 * ((q.1.1 - X) * q.2.1 * q.1.1⁻¹) + (1 - q.2.2) * q.2.1) * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).1
  have n4 := (mN (fun q => (((q.2.2 * (1 - X * q.2.1 * q.1.1⁻¹) + (1 - q.2.2) * 1) * ‖q.1.2‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)).2
  have pw : ∀ {Δ : LF.Momentum × (ℝ × ℝ) → ℝ} (w : ℂ), Measurable Δ → Measurable fun q => (Δ q : ℂ) ^ w := fun {Δ} w h =>
    (measurable_ofReal.comp h).pow_const w
  have hset : MeasurableSet {q : LF.Momentum × (ℝ × ℝ) | 0 < q.1.1 - X} := measurableSet_lt measurable_const (by fun_prop)
  have mv : Measurable fun q : LF.Momentum × (ℝ × ℝ) => vDens G X qm q.1 := Measurable.ite hset mg measurable_const
  have a1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.2.1 * q.1.1⁻¹ / 2 : ℝ) : ℂ) := by fun_prop
  have t2 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((‖q.1.2‖ ^ 2 : ℝ) : ℂ) / 2 := by fun_prop
  have c1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((X / (q.1.1 - X) : ℝ) : ℂ) := by fun_prop
  have d1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.1.1⁻¹ / (4 * X) : ℝ) : ℂ) := by fun_prop
  have dT : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 * (1 - q.2.1) * (2 * X * qm) := by fun_prop
  have hu : Measurable fun q : LF.Momentum × (ℝ × ℝ) => (q.1.1 - X) * q.2.1 * q.1.1⁻¹ := by fun_prop
  have hy : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.1 := by fun_prop
  have hτ : Measurable fun q : LF.Momentum × (ℝ × ℝ) => q.2.2 := by fun_prop
  obtain ⟨b1, b0, -⟩ := meas_brackets (meas_kap X qm) hu hy hτ (2 * X * qm)
  exact ⟨mv.mul (a1.mul ((pw _ hu).mul (n0.mul (pw _ b0)))),
    mv.mul (a1.mul ((pw _ hu).mul ((pw _ hτ).mul ((n1.mul (pw _ b1)).sub (n0.mul (pw _ b0)))))),
    mv.mul (c1.mul (a1.mul (n4.mul (pw _ dH)))),
    mv.mul ((a1.mul ((t2.mul m2).mul (pw _ dL))).add (c1.mul ((a1.mul ((t2.mul m5).mul (pw _ dH))).sub ((d1.mul m6).mul (pw _ dT)))))⟩

/-- **[P5.G.v.58]** The four families are entire in `ε`. -/
theorem gDifferentiable_fams (hG : GenDens G α M) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) (m : LF.Momentum) {y τ : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (Differentiable ℂ fun ε => famJ G A B Pp Pm X qm ε m y) ∧ (Differentiable ℂ fun ε => famR G A B Pp Pm X qm ε m y τ) ∧
      (Differentiable ℂ fun ε => famH G A B Pp Pm X qm ε m y τ) ∧ Differentiable ℂ fun ε => famU G A B Pp Pm X qm ε m y τ := by
  rcases gDens_supp hG hX hq m with h | hd
  swap
  · unfold famJ famR famH famU
    simp only [hd, zero_mul]
    exact ⟨differentiable_const _, differentiable_const _, differentiable_const _, differentiable_const _⟩
  obtain ⟨bL, bH, bT⟩ := h.brackets hy hτ
  obtain ⟨b1, -, -⟩ := h.BL hy (τ := τ) ⟨hτ.1.le, hτ.2⟩
  obtain ⟨d1, -, -⟩ := h.BL hy (τ := 0) ⟨le_rfl, zero_lt_one⟩
  obtain ⟨hp, -, -, -, -, -, -, -, -, -⟩ := h.facts
  have hK := h.K0
  have hy0 := hy.1
  have hu : 0 < (m.1 - X) * y * m.1⁻¹ := by positivity
  have p1 : ∀ {Δ : ℝ}, 0 < Δ → Differentiable ℂ fun ε : ℂ => (Δ : ℂ) ^ (-1 - ε) := fun {Δ} hΔ =>
    ((differentiable_const _).sub differentiable_id).const_cpow (Or.inl (ofReal_ne_zero.2 hΔ.ne'))
  have p0 : ∀ {Δ : ℝ}, 0 < Δ → Differentiable ℂ fun ε : ℂ => (Δ : ℂ) ^ (-ε) := fun {Δ} hΔ =>
    differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.2 hΔ.ne'))
  have hBτ := h.lowpos.trans_le b1
  have hB0 := h.lowpos.trans_le d1
  have nL : ∀ t : ℂ, Differentiable ℂ fun ε => virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y t := fun t =>
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 t).1
  have nL2 : Differentiable ℂ fun ε => virtNL2 A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y :=
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 0).2.1
  have nH : ∀ t : ℂ, Differentiable ℂ fun ε => virtNH A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y t := fun t =>
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 t).1
  have nH2 : Differentiable ℂ fun ε => virtNH2 A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y :=
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ 0 0 0).2.1
  have nW : Differentiable ℂ fun ε => virtWH A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y :=
    (differentiable_virtNum A B Pp Pm _ _ _ _ _ _ _ _ _ _ _ _ _ _).2.2.1
  exact ⟨(((p1 hu).mul ((nL _).mul (p1 hB0))).const_mul _).const_mul _,
    (((p1 hu).mul ((p1 hτ.1).mul (((nL _).mul (p1 hBτ)).sub ((nL _).mul (p1 hB0))))).const_mul _).const_mul _,
    ((((nH _).mul (p1 bH.1)).const_mul _).const_mul _).const_mul _,
    ((((nL2.const_mul _).mul (p0 bL.1)).const_mul _).add ((((((nH2.const_mul _).mul (p0 bH.1)).const_mul _).sub
      ((nW.const_mul _).mul (p0 bT.1))).const_mul _))).const_mul _⟩

end DISFact.NonVac
