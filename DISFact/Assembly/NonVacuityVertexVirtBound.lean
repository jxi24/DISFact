import DISFact.Assembly.NonVacuityVertexVirtFam

/-!
# [P5.V.1.X6] Bounds of the brackets of the exact virtual vertex cut

On the support of the target density: `0 < K⁺ = k⁺ - X`, `k⁺ < 1`, `a = -k⁻ ∈ (0, q⁻]`, `κ = -k² ≥ 2 X a`. The density is
`O(a)`, which controls the negative powers of `κ`.
-/

namespace DISFact.NonVac

open Set

/-- **[P5.V.1.X6.h17]** Elementary bounds of negative powers. -/
theorem rpow_neg_le_const {c s : ℝ} (hc : 0 < c) (h0 : 0 ≤ s) (h1 : s ≤ 1) : c ^ (-s) ≤ 1 + c⁻¹ := by
  have hi : 0 < c⁻¹ := inv_pos.2 hc
  rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le]
  calc c⁻¹ ^ s ≤ (1 + c⁻¹) ^ s := Real.rpow_le_rpow hi.le (by linarith) h0
    _ ≤ (1 + c⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
    _ = _ := Real.rpow_one _

/-- **[P5.V.1.X6.h17a]** Two lower bounds give their geometric mean. -/
theorem rpow_neg_geom {b c₁ c₂ e : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) (hb1 : c₁ ≤ b) (hb2 : c₂ ≤ b) (he : 0 ≤ e) :
    b ^ (-e) ≤ c₁ ^ (-(e / 2)) * c₂ ^ (-(e / 2)) := by
  have hb : 0 < b := h1.trans_le hb1
  rw [← Real.mul_rpow h1.le h2.le, show b ^ (-e) = (b * b) ^ (-(e / 2)) by
    rw [Real.mul_rpow hb.le hb.le, ← Real.rpow_add hb]; congr 1; ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul hb1 hb2 h2.le hb.le) (by linarith)

/-- **[P5.V.1.X6.h17b]** On `(0, 1]` a more negative power is larger. -/
theorem rpow_neg_mono {x s t : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (h : s ≤ t) : x ^ (-s) ≤ x ^ (-t) :=
  Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)

/-- **[P5.V.1.X6.d26]** The weight in `y` and `τ`. -/
noncomputable def virtOm (β x : ℝ) : ℝ := (x * (1 - x)) ^ (-β)

/-- **[P5.V.1.X6.h18]** Powers of `x` and `1 - x` below the weight. -/
theorem le_virtOm {β s r x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs0 : s ≤ β) (hr0 : r ≤ β) :
    x ^ (-s) * (1 - x) ^ (-r) ≤ virtOm β x := by
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  unfold virtOm
  rw [Real.mul_rpow hx.1.le h1.le]
  exact mul_le_mul (rpow_neg_mono hx.1 hx.2.le hs0) (rpow_neg_mono h1 (by linarith [hx.1]) hr0) (Real.rpow_nonneg h1.le _)
    (Real.rpow_nonneg hx.1.le _)

/-- **[P5.V.1.X6.h18a]** The weight is integrable for `β < 1`. -/
theorem integrable_virtOm {β : ℝ} (hβ : β < 1) : MeasureTheory.IntegrableOn (virtOm β) (Ioo 0 1) := by
  have h := (Complex.betaIntegral_convergent (u := ((1 - β : ℝ) : ℂ)) (v := ((1 - β : ℝ) : ℂ)) (by simpa using hβ)
    (by simpa using hβ)).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioo
  have h1 : 0 < 1 - x := sub_pos.2 hx.2
  have e : (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  dsimp only
  rw [norm_mul, e, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos h1, virtOm, Real.mul_rpow hx.1.le h1.le]
  simp

/-- **[P5.V.1.X6.d27]** The kinematics on the support of the target density. -/
structure VirtSupp (X qm p T : ℝ) : Prop where
  X0 : 0 < X
  q0 : 0 < qm
  K0 : 0 < p - X
  p1 : p < 1
  T0 : 0 ≤ T
  T1 : T < 2 * (p - X) * qm

namespace VirtSupp

variable {X qm p T : ℝ}

/-- **[P5.V.1.X6.h19]** Elementary consequences; `a = q⁻ - K⁻`. -/
theorem facts (h : VirtSupp X qm p T) : 0 < p ∧ X < 1 ∧ 1 < p⁻¹ ∧ p⁻¹ < X⁻¹ ∧ (p - X) * p⁻¹ + X * p⁻¹ = 1 ∧ 0 ≤ T / (2 * (p - X)) ∧
    0 < qm - T / (2 * (p - X)) ∧ 2 * X * (qm - T / (2 * (p - X))) ≤ T - 2 * p * (T / (2 * (p - X)) - qm) ∧
    T - 2 * p * (T / (2 * (p - X)) - qm) ≤ 4 * qm ∧ T ≤ 2 * qm := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hp : 0 < p := by linarith
  have ha : T / (2 * (p - X)) < qm := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hb : 0 ≤ T / (2 * (p - X)) := by positivity
  refine ⟨hp, by linarith, one_lt_inv_iff₀.2 ⟨hp, h4⟩, (inv_lt_inv₀ hp h1).2 (by linarith), by field_simp; ring, hb, by linarith, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- **[P5.V.1.X6.h20]** Lower and upper bounds of the bracket of the first region, also at `τ = 0`. -/
theorem BL (h : VirtSupp X qm p T) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1) :
    let κ := T - 2 * p * (T / (2 * (p - X)) - qm)
    let b := virtBL κ (2 * X * qm) ((p - X) * y * p⁻¹) y τ
    2 * X ^ 2 * (qm - T / (2 * (p - X))) ≤ b ∧ (1 - τ) * y * (2 * X * qm) ≤ b ∧ b ≤ 6 * qm := by
  intro κ b
  obtain ⟨hp, hX1, hi, -, hs, hK, ha, hκ, hκ', -⟩ := h.facts
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hκ1 : 2 * X * (qm - T / (2 * (p - X))) ≤ κ := hκ
  have hκ2 : κ ≤ 4 * qm := hκ'
  set a := qm - T / (2 * (p - X)) with hadef
  have haq : a ≤ qm := by linarith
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
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ1
  have hq : 2 * X * a ≤ 2 * X * qm := by nlinarith
  have hXa : 0 ≤ 2 * X * a := by positivity
  change _ ≤ (1 - τ * u - (1 - τ) * y) * κ + (1 - τ) * y * (2 * X * qm) ∧ _ ≤ (1 - τ * u - (1 - τ) * y) * κ + (1 - τ) * y * (2 * X * qm) ∧
    (1 - τ * u - (1 - τ) * y) * κ + (1 - τ) * y * (2 * X * qm) ≤ _
  refine ⟨?_, ?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hκ1 x0
    have e2 := mul_le_mul_of_nonneg_left hq x2
    have e3 := mul_le_mul_of_nonneg_right hsum hXa
    nlinarith
  · have := mul_nonneg x0 hκ0; linarith
  · have e1 : (1 - τ * u - (1 - τ) * y) * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hτ.1 hu0]) hκ0
    have e2 : (1 - τ) * y * (2 * X * qm) ≤ 1 * (2 * X * qm) := mul_le_mul_of_nonneg_right (by nlinarith [hτ.1, hτ.2, hy.1, hy.2]) (by positivity)
    nlinarith

/-- **[P5.V.1.X6.h21]** Lower and upper bounds of the bracket of the second region. -/
theorem BH (h : VirtSupp X qm p T) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    let κ := T - 2 * p * (T / (2 * (p - X)) - qm)
    let b := virtBH κ (2 * X * qm) (X * p⁻¹) τ
    let x := virtX1 (X * p⁻¹) y τ
    2 * X ^ 2 * (qm - T / (2 * (p - X))) ≤ b ∧ (1 - τ) * (2 * X * qm) ≤ b ∧ b ≤ 6 * qm ∧ 1 - y ≤ x ∧ τ * y * (p - X) ≤ x ∧ x ≤ 1 := by
  intro κ b x
  obtain ⟨hp, hX1, hi, -, hs, hK, ha, hκ, hκ', -⟩ := h.facts
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hκ1 : 2 * X * (qm - T / (2 * (p - X))) ≤ κ := hκ
  have hκ2 : κ ≤ 4 * qm := hκ'
  set a := qm - T / (2 * (p - X)) with hadef
  have haq : a ≤ qm := by linarith
  have hXi : X ≤ X * p⁻¹ := by nlinarith
  have hKi : p - X ≤ (p - X) * p⁻¹ := by nlinarith
  set w := X * p⁻¹
  have hw1 : p - X ≤ 1 - w := by linarith
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ1
  have hXa : 0 ≤ 2 * X * a := by positivity
  have hq : 2 * X * a ≤ 2 * X * qm := by nlinarith
  have hw0 : 0 ≤ w := by linarith
  have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have ex : x = 1 - y + τ * y * (1 - w) := by simp only [x, virtX1]; ring
  have hty : 0 ≤ τ * y := mul_nonneg hτ.1.le hy.1.le
  have hsum : X ≤ τ * w + (1 - τ) := by nlinarith [hτ.1]
  change _ ≤ τ * w * κ + (1 - τ) * (2 * X * qm) ∧ _ ≤ τ * w * κ + (1 - τ) * (2 * X * qm) ∧ τ * w * κ + (1 - τ) * (2 * X * qm) ≤ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := mul_le_mul_of_nonneg_left hκ1 (mul_nonneg hτ.1.le hw0)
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

/-- **[P5.V.1.X6.d28]** The constant of the bounds. -/
noncomputable def bC (X qm : ℝ) : ℝ := (1 + (2 * X ^ 2)⁻¹) * (1 + (2 * X * qm)⁻¹) * (1 + qm)

/-- **[P5.V.1.X6.h22] The first region is integrable against the density `O(a)`.** -/
theorem bound_low (h : VirtSupp X qm p T) {y τ e e' β : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1) (he0 : 0 ≤ e)
    (he1 : e ≤ 9 / 8) (hf0 : 0 ≤ e') (hf1 : e' ≤ 11 / 8) (hβ : 15 / 16 ≤ β) :
    y * ((p - X) * y * p⁻¹) ^ (-e) *
        virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ ^ (-e') * (qm - T / (2 * (p - X))) ≤
      bC X qm * (p - X) ^ (-(13 / 8) : ℝ) * virtOm β y * (1 - τ) ^ (-β) := by
  obtain ⟨b1, b2, -⟩ := h.BL hy hτ
  obtain ⟨hp, hX1, hi, -, -, hK, ha, -, -, -⟩ := h.facts
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set a := qm - T / (2 * (p - X)) with hadef
  have haq : a ≤ qm := by linarith
  have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have y0 := hy.1
  have g := rpow_neg_geom (e := e') (by positivity) (by positivity) b1 b2 hf0
  have hu : ((p - X) * y * p⁻¹) ^ (-e) ≤ (p - X) ^ (-e) * y ^ (-e) := by
    rw [← Real.mul_rpow h3.le y0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_mul_of_one_le_right (by positivity) hi.le) (by linarith)
  rw [Real.mul_rpow (x := 2 * X ^ 2) (y := a) (by positivity) ha.le, Real.mul_rpow (x := (1 - τ) * y) (y := 2 * X * qm) (by positivity)
    (by positivity), Real.mul_rpow (x := 1 - τ) (y := y) t1.le y0.le] at g
  have c1 := rpow_neg_le_const (c := 2 * X ^ 2) (s := e' / 2) (by positivity) (by linarith) (by linarith)
  have c2 := rpow_neg_le_const (c := 2 * X * qm) (s := e' / 2) (by positivity) (by linarith) (by linarith)
  have c3 : a * a ^ (-(e' / 2)) ≤ 1 + qm := by
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    calc a ^ (1 + -(e' / 2)) ≤ (1 + qm) ^ (1 + -(e' / 2)) := Real.rpow_le_rpow ha.le (by linarith) (by linarith)
      _ ≤ (1 + qm) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  have c4 : (p - X) ^ (-e) ≤ (p - X) ^ (-(13 / 8) : ℝ) := rpow_neg_mono h3 (by linarith) (by linarith)
  have c5 : y * y ^ (-e) * y ^ (-(e' / 2)) ≤ virtOm β y := by
    have e1 : y * y ^ (-e) * y ^ (-(e' / 2)) = y ^ (-(e + e' / 2 - 1)) * (1 - y) ^ (-(0 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one y]
      rw [← Real.rpow_add y0, ← Real.rpow_add y0, neg_zero, Real.rpow_zero, mul_one]
      congr 1; ring
    rw [e1]
    exact le_virtOm hy (by linarith) (by linarith)
  have c6 : (1 - τ) ^ (-(e' / 2)) ≤ (1 - τ) ^ (-β) := rpow_neg_mono t1 (by linarith [hτ.1]) (by linarith)
  have p1 : 0 ≤ virtOm β y := Real.rpow_nonneg (mul_nonneg y0.le (by linarith [hy.2])) _
  have n0 := Real.rpow_nonneg (le_trans (by positivity) b1) (-e')
  calc _ ≤ y * ((p - X) ^ (-e) * y ^ (-e)) * ((2 * X ^ 2) ^ (-(e' / 2)) * a ^ (-(e' / 2)) *
        ((1 - τ) ^ (-(e' / 2)) * y ^ (-(e' / 2)) * (2 * X * qm) ^ (-(e' / 2)))) * a := by gcongr
    _ = (2 * X ^ 2) ^ (-(e' / 2)) * (2 * X * qm) ^ (-(e' / 2)) * (a * a ^ (-(e' / 2))) * (p - X) ^ (-e) *
        (y * y ^ (-e) * y ^ (-(e' / 2))) * (1 - τ) ^ (-(e' / 2)) := by ring
    _ ≤ _ := by unfold bC; gcongr

/-- **[P5.V.1.X6.h23] The second region is integrable against the density `O(a)`,** also near `ε = 0`: it has no pole. -/
theorem bound_high (h : VirtSupp X qm p T) {y τ e β : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) (he0 : 0 ≤ e)
    (he1 : e ≤ 9 / 8) (hβ : 15 / 16 ≤ β) :
    y * (virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ) ^ (-e) *
        (qm - T / (2 * (p - X))) * (p - X)⁻¹ ≤
      bC X qm * (p - X) ^ (-(13 / 8) : ℝ) * virtOm β y * virtOm β τ := by
  obtain ⟨b1, b2, -, x1, x2, -⟩ := h.BH hy hτ
  obtain ⟨hp, hX1, hi, -, -, hK, ha, -, -, -⟩ := h.facts
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  set a := qm - T / (2 * (p - X)) with hadef
  have haq : a ≤ qm := by linarith
  have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have t0 := hτ.1
  have y0 := hy.1
  have y1 : 0 < 1 - y := sub_pos.2 hy.2
  have g := rpow_neg_geom (e := e) (by positivity) (by positivity) b1 b2 he0
  have g' := rpow_neg_geom (e := e) y1 (by positivity) x1 x2 he0
  set b := virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ
  set x := virtX1 (X * p⁻¹) y τ
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) b1
  have hx0 : 0 < x := lt_of_lt_of_le y1 x1
  rw [Real.mul_rpow (x := 2 * X ^ 2) (y := a) (by positivity) ha.le, Real.mul_rpow (x := 1 - τ) (y := 2 * X * qm) t1.le (by positivity)] at g
  rw [Real.mul_rpow (x := τ * y) (y := p - X) (by positivity) h3.le, Real.mul_rpow (x := τ) (y := y) t0.le y0.le] at g'
  have c1 := rpow_neg_le_const (c := 2 * X ^ 2) (s := e / 2) (by positivity) (by linarith) (by linarith)
  have c2 := rpow_neg_le_const (c := 2 * X * qm) (s := e / 2) (by positivity) (by linarith) (by linarith)
  have c3 : a * a ^ (-(e / 2)) ≤ 1 + qm := by
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    calc a ^ (1 + -(e / 2)) ≤ (1 + qm) ^ (1 + -(e / 2)) := Real.rpow_le_rpow ha.le (by linarith) (by linarith)
      _ ≤ (1 + qm) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  have c4 : (p - X) ^ (-(e / 2)) * (p - X)⁻¹ ≤ (p - X) ^ (-(13 / 8) : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h3]
    exact Real.rpow_le_rpow_of_exponent_ge h3 (by linarith) (by linarith)
  have c5 : y * y ^ (-e) * y ^ (-(e / 2)) * (1 - y) ^ (-(e / 2)) ≤ virtOm β y := by
    have e1 : y * y ^ (-e) * y ^ (-(e / 2)) = y ^ (-(e + e / 2 - 1)) := by
      nth_rw 1 [← Real.rpow_one y]
      rw [← Real.rpow_add y0, ← Real.rpow_add y0]
      congr 1; ring
    rw [e1]
    exact le_virtOm hy (by linarith) (by linarith)
  have c6 : τ ^ (-(e / 2)) * (1 - τ) ^ (-(e / 2)) ≤ virtOm β τ := le_virtOm hτ (by linarith) (by linarith)
  have p1 : 0 ≤ virtOm β y := Real.rpow_nonneg (mul_nonneg y0.le y1.le) _
  rw [Real.mul_rpow (x := x * y) (y := b) (by positivity) hb0.le, Real.mul_rpow (x := x) (y := y) hx0.le y0.le]
  calc _ ≤ y * ((1 - y) ^ (-(e / 2)) * (τ ^ (-(e / 2)) * y ^ (-(e / 2)) * (p - X) ^ (-(e / 2))) * y ^ (-e) *
        ((2 * X ^ 2) ^ (-(e / 2)) * a ^ (-(e / 2)) * ((1 - τ) ^ (-(e / 2)) * (2 * X * qm) ^ (-(e / 2))))) * a * (p - X)⁻¹ := by gcongr
    _ = (2 * X ^ 2) ^ (-(e / 2)) * (2 * X * qm) ^ (-(e / 2)) * (a * a ^ (-(e / 2))) * ((p - X) ^ (-(e / 2)) * (p - X)⁻¹) *
        (y * y ^ (-e) * y ^ (-(e / 2)) * (1 - y) ^ (-(e / 2))) * (τ ^ (-(e / 2)) * (1 - τ) ^ (-(e / 2))) := by ring
    _ ≤ _ := by unfold bC; gcongr

end VirtSupp

end DISFact.NonVac
