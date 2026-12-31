import DISFact.Assembly.NonVacuityLadderBoundMap
import DISFact.Assembly.NonVacuityLadderBoundAng

/-!
# [P5.V.1.L10.3] The kernel of the exact ladder cut in the new variables

With `S² = -2T` the metric numerator is `2 (q⁻)² c⁺` exactly, and `T = p y + p' (1 - y) + √(b y (1 - y)) cos θ`. The kernel of the
momentum photon mode is bounded by `C q⁻` and tends to `q⁻ y / (k⁺)²` with the rate `(q⁻ X (1 - y))^{-1/4}`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.L10.3.d1]** `T` at `c⁺ = 0`. -/
noncomputable def lP (x X u m : ℝ) : ℝ := x * (m ^ 2 / (2 * X) - u)

/-- **[P5.V.1.L10.3.d2]** `T` at `c⁺ = X`. -/
noncomputable def lP' (x q X m : ℝ) : ℝ := q * (x + X) - x * (m ^ 2 / (2 * X))

/-- **[P5.V.1.L10.3.d3]** The square of the coefficient of `√(y(1-y)) cos θ`. -/
noncomputable def lBb (x q X u m : ℝ) : ℝ := (x * m / X) ^ 2 * (2 * X * (u + q) - m ^ 2)

/-- **[P5.V.1.L10.3.d4]** The virtuality `-k²` of the target leg. -/
def lE (x X u m : ℝ) : ℝ := m ^ 2 - 2 * (x + X) * u

/-- **[P5.V.1.L10.3.d5]** `T = -S²/2`. -/
noncomputable def lT (x q X u m : ℝ) (a : ℝ × ℝ) : ℝ :=
  lP x X u m * a.1 + lP' x q X m * (1 - a.1) + Real.sqrt (lBb x q X u m * (a.1 * (1 - a.1))) * Real.cos a.2

/-- **[P5.V.1.L10.3.d6]** `c⁻` in the new variables. -/
noncomputable def lCm (q X u m : ℝ) (a : ℝ × ℝ) : ℝ :=
  lcm' X m a.1 (2 * X * (u + q) - m ^ 2) (Real.sqrt (2 * X * (u + q) - m ^ 2) * Real.cos a.2)

/-- **[P5.V.1.L10.3.a]** Signs and the discriminant. -/
theorem lP_props {x q X u m : ℝ} (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    0 < lP x X u m ∧ 0 < lP' x q X m ∧ 0 < lBb x q X u m ∧ 0 < lE x X u m ∧ 0 < q ∧
      4 * lP x X u m * lP' x q X m - lBb x q X u m = 2 * x * q * lE x X u m := by
  have h1 : 0 < u + q := by
    by_contra h
    have : 2 * X * (u + q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    nlinarith [sq_pos_of_pos hm]
  have hq : 0 < q := by linarith
  have h2 : m ^ 2 / (2 * X) < u + q := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h3 : 0 < m ^ 2 / (2 * X) := by positivity
  refine ⟨mul_pos hx (by linarith), ?_, ?_, ?_, hq, ?_⟩
  · unfold lP'
    nlinarith [mul_pos hq hX, mul_lt_mul_of_pos_left h2 hx, mul_pos hx (neg_pos.2 hu)]
  · unfold lBb
    exact mul_pos (by positivity) (by linarith)
  · unfold lE
    nlinarith [sq_pos_of_pos hm, mul_pos (add_pos hx hX) (neg_pos.2 hu)]
  · unfold lP lP' lBb lE
    field_simp
    ring

/-- **[P5.V.1.L10.3.b]** `S² = -2T`, and `c⁻` from `T`. -/
theorem lT_eq {x q X u m : ℝ} (hx : 0 < x) (hX : 0 < X) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) (a : ℝ × ℝ) :
    lT x q X u m a = q * (x + (1 - a.1) * X) - x * lCm q X u m a := by
  have hs' : 0 ≤ 2 * X * (u + q) - m ^ 2 := by linarith
  have e : Real.sqrt (lBb x q X u m * (a.1 * (1 - a.1))) =
      x * m / X * (Real.sqrt (2 * X * (u + q) - m ^ 2) * Real.sqrt (a.1 * (1 - a.1))) := by
    unfold lBb
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul hs']
  unfold lT lCm lcm'
  rw [e]
  unfold lP lP'
  field_simp
  ring

/-- **[P5.V.1.L10.3.c]** The kernel at `i0 = 0` through `T`. -/
theorem lker_eq (α β : ℂ) (x q X y T cm : ℝ) (hT : T = q * (x + (1 - y) * X) - x * cm) :
    lker α β 1 (1 / 2) x q 0 ((1 - y) * X) cm =
      α * ((q ^ 2 * X / 2 * ((1 - y) * (T ^ 2)⁻¹) : ℝ) : ℂ) +
        β * ((lkN2 1 (1 / 2) x q ((1 - y) * X) cm / (4 * T ^ 2) : ℝ) : ℂ) := by
  have h1 : lkS x q ((1 - y) * X) cm = -2 * T := by rw [hT]; unfold lkS; ring
  have h2 : lkN1 x q ((1 - y) * X) cm = 2 * q ^ 2 * ((1 - y) * X) := by unfold lkN1 lkD lkS; ring
  unfold lker
  rw [h1, h2]
  have e : ((-2 * T) ^ 2 + (0 : ℝ) ^ 2)⁻¹ = (T ^ 2)⁻¹ / 4 := by
    rw [show (-2 * T) ^ 2 + (0 : ℝ) ^ 2 = T ^ 2 * 4 by ring, mul_inv]; ring
  have e' : lkN2 1 (1 / 2) x q ((1 - y) * X) cm / (4 * T ^ 2) = (T ^ 2)⁻¹ / 4 * lkN2 1 (1 / 2) x q ((1 - y) * X) cm := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [e, e']
  push_cast
  ring

/-- **[P5.V.1.L10.3.d]** Lower bounds of `T`. -/
theorem lT_lower {x q X u m : ℝ} (hx : 0 < x) (hX : 0 < X) (hk : x + X ≤ 1) (hu : u < 0) (hm : 0 < m)
    (hs : m ^ 2 < 2 * X * (u + q)) {a : ℝ × ℝ} (h0 : 0 ≤ a.1) (h1 : a.1 ≤ 1) :
    q * (X * (1 - a.1)) ≤ lT x q X u m a ∧ x * lE x X u m / 2 * a.1 ≤ lT x q X u m a := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  obtain ⟨l1, l2⟩ := polar_lower (v := 1 - a.1) p1 p2 p3.le (by linarith) (by linarith) (Real.abs_cos_le_one a.2)
  rw [sub_sub_cancel, mul_comm (1 - a.1) a.1, hD] at l1 l2
  refine ⟨le_trans ?_ l1, le_trans ?_ l2⟩
  · rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [le_div_iff₀ (by positivity)]
    have : q * X * (4 * lP x X u m) = 2 * x * q * (m ^ 2 - 2 * X * u) := by unfold lP; field_simp; ring
    rw [this]
    have h3 : m ^ 2 - 2 * X * u ≤ lE x X u m := by unfold lE; nlinarith [mul_pos hx (neg_pos.2 hu)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · refine mul_le_mul_of_nonneg_right ?_ h0
    rw [div_le_div_iff₀ two_pos (by positivity)]
    have h3 : lP' x q X m ≤ q := by
      unfold lP'
      have : 0 < x * (m ^ 2 / (2 * X)) := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hx p4).le]

/-- **[P5.V.1.L10.3.e1]** Algebraic form of the numerator of the momentum mode. -/
theorem lkN2_eq {x q cp cm T : ℝ} (hx : 0 < x) (hT : T = q * (x + cp) - x * cm) :
    lkN2 1 (1 / 2) x q cp cm / 4 = cm * ((T - q * cp) / x) ^ 2 -
      ((q * cp - cp * ((T - q * cp) / x) + cp * (cp + x) / 4) * ((T - q * cp) / x)) + T * cp / 4 := by
  have hcm : cm = (q * (x + cp) - T) / x := by rw [hT]; field_simp; ring
  rw [hcm]
  unfold lkN2 lkD lkS
  field_simp
  ring

/-- **[P5.V.1.L10.3.e2]** The kernel of the momentum mode is its leading term up to a constant. -/
theorem lkN2_main {x q cp cm T : ℝ} (hx : 0 < x) (hq : 1 ≤ q) (h0 : 0 ≤ cp) (h1 : cp + x ≤ 1) (hT0 : 0 < T)
    (hT : T = q * (x + cp) - x * cm) (hC : q * cp ≤ T) :
    |lkN2 1 (1 / 2) x q cp cm / (4 * T ^ 2) - cm * ((T - q * cp) / T) ^ 2 / x ^ 2| ≤ 3 / x ^ 2 := by
  have hx1 : x ≤ 1 := by linarith
  have e : lkN2 1 (1 / 2) x q cp cm / (4 * T ^ 2) - cm * ((T - q * cp) / T) ^ 2 / x ^ 2 =
      (T * cp / 4 - (q * cp - cp * ((T - q * cp) / x) + cp * (cp + x) / 4) * ((T - q * cp) / x)) / T ^ 2 := by
    have : lkN2 1 (1 / 2) x q cp cm / (4 * T ^ 2) = lkN2 1 (1 / 2) x q cp cm / 4 / T ^ 2 := by rw [div_div]
    rw [this, lkN2_eq hx hT]
    field_simp
    ring
  have hcp : cp ≤ T := by nlinarith
  have hcp1 : cp ≤ 1 := by linarith
  set D := T - q * cp with hD
  have D0 : 0 ≤ D := by linarith
  have D1 : D ≤ T := by nlinarith
  have hqc : 0 ≤ q * cp := by positivity
  rw [e, abs_div, abs_of_pos (by positivity : 0 < T ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
  have e2 : (T * cp / 4 - (q * cp - cp * (D / x) + cp * (cp + x) / 4) * (D / x)) * x ^ 2 =
      T * cp / 4 * x ^ 2 - (q * cp) * D * x + cp * D ^ 2 - cp * (cp + x) / 4 * D * x := by field_simp; ring
  have ex : ∀ A : ℝ, |A| * x ^ 2 = |A * x ^ 2| := fun A => by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  rw [ex, e2]
  have a1 : 0 ≤ T * cp / 4 * x ^ 2 ∧ T * cp / 4 * x ^ 2 ≤ T ^ 2 / 4 := by
    refine ⟨by positivity, ?_⟩
    have : T * cp / 4 * x ^ 2 ≤ T * T / 4 * 1 := by gcongr; exact pow_le_one₀ hx.le hx1
    linarith
  have a2 : 0 ≤ (q * cp) * D * x ∧ (q * cp) * D * x ≤ T ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have : (q * cp) * D * x ≤ T * T * 1 := by gcongr
    linarith
  have a3 : 0 ≤ cp * D ^ 2 ∧ cp * D ^ 2 ≤ T ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have : cp * D ^ 2 ≤ 1 * T ^ 2 := by gcongr
    linarith
  have a4 : 0 ≤ cp * (cp + x) / 4 * D * x ∧ cp * (cp + x) / 4 * D * x ≤ T ^ 2 := by
    refine ⟨by positivity, ?_⟩
    have : cp * (cp + x) / 4 * D * x ≤ T * 1 / 4 * T * 1 := by gcongr
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **[P5.V.1.L10.3.e3]** Interpolation. -/
theorem quarter_bound {δ W C : ℝ} (hW : 1 ≤ W) (hC : 0 < C) (h1 : δ ≤ 1) (h2 : δ * C ≤ W + W * Real.sqrt (2 * C)) :
    δ ≤ 3 * W * C ^ (-(1 / 4) : ℝ) := by
  rcases le_or_gt C 1 with h | h
  · have : 1 ≤ C ^ (-(1 / 4) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hC h (by norm_num)
    nlinarith
  · have e1 : Real.sqrt (2 * C) ≤ 2 * Real.sqrt C := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have e2 : 1 ≤ Real.sqrt C := Real.one_le_sqrt.2 h.le
    have e3 : Real.sqrt C ≤ C * C ^ (-(1 / 4) : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      nth_rewrite 2 [← Real.rpow_one C]
      rw [← Real.rpow_add hC]
      exact Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
    have e4 : δ * C ≤ (3 * W * C ^ (-(1 / 4) : ℝ)) * C := by
      calc δ * C ≤ W + W * Real.sqrt (2 * C) := h2
        _ ≤ 3 * W * Real.sqrt C := by nlinarith
        _ ≤ 3 * W * (C * C ^ (-(1 / 4) : ℝ)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right e4 hC

/-- **[P5.V.1.L10.3.e4]** `c⁻` is near `q⁻ y`. -/
theorem lCm_sub {q X u m : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) {a : ℝ × ℝ}
    (h0 : 0 < a.1) (h1 : a.1 < 1) :
    X * |lCm q X u m a - q * a.1| ≤
      (1 + |u| + m ^ 2) + (1 + |u| + m ^ 2) * Real.sqrt (2 * (q * (X * (1 - a.1)))) := by
  obtain ⟨y, θ⟩ := a
  simp only at h0 h1 ⊢
  have hs' : 0 ≤ 2 * X * (u + q) - m ^ 2 := by linarith
  have hy : 0 < 1 - y := by linarith
  have e : X * (lCm q X u m (y, θ) - q * y) = y * u * X + (1 - 2 * y) * m ^ 2 / 2 -
      m * Real.cos θ * (Real.sqrt (y * (1 - y)) * Real.sqrt (2 * X * (u + q) - m ^ 2)) := by
    unfold lCm lcm'; field_simp; ring
  have hsq : Real.sqrt (y * (1 - y)) * Real.sqrt (2 * X * (u + q) - m ^ 2) ≤ Real.sqrt (2 * (q * (X * (1 - y)))) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : 2 * X * (u + q) - m ^ 2 ≤ 2 * X * q := by nlinarith [mul_pos hX (neg_pos.2 hu), sq_nonneg m]
    calc y * (1 - y) * (2 * X * (u + q) - m ^ 2) ≤ 1 * (1 - y) * (2 * X * q) := by gcongr
      _ = _ := by ring
  set S := Real.sqrt (y * (1 - y)) * Real.sqrt (2 * X * (u + q) - m ^ 2)
  have S0 : 0 ≤ S := by positivity
  rw [← abs_of_pos hX, ← abs_mul, abs_of_pos hX, e]
  have b1 : |y * u * X| ≤ |u| := by
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos hX]
    calc y * |u| * X ≤ 1 * |u| * 1 := by gcongr
      _ = _ := by ring
  have b2 : |(1 - 2 * y) * m ^ 2 / 2| ≤ m ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg m), abs_two]
    have : |1 - 2 * y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [sq_nonneg m, abs_nonneg (1 - 2 * y)]
  have b3 : |m * Real.cos θ * S| ≤ (1 + |u| + m ^ 2) * Real.sqrt (2 * (q * (X * (1 - y)))) := by
    rw [abs_mul, abs_mul, abs_of_pos hm, abs_of_nonneg S0]
    have : m * |Real.cos θ| ≤ 1 + |u| + m ^ 2 := by
      nlinarith [Real.abs_cos_le_one θ, abs_nonneg u, sq_nonneg (m - 1), mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hm.le]
    exact mul_le_mul this hsq S0 (by positivity)
  calc _ ≤ |y * u * X| + |(1 - 2 * y) * m ^ 2 / 2| + |m * Real.cos θ * S| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by linarith

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.L10.3.e] The kernel of the momentum mode and its limit**, with a rate. -/
theorem lkN2_limit {x q X u m : ℝ} (hx : 0 < x) (hq : 1 ≤ q) (hX : 0 < X) (hk : x + X ≤ 1) (hu : u < 0) (hm : 0 < m)
    (hs : m ^ 2 < 2 * X * (u + q)) {a : ℝ × ℝ} (h0 : 0 < a.1) (h1 : a.1 < 1) :
    |lkN2 1 (1 / 2) x q ((1 - a.1) * X) (lCm q X u m a) / (4 * lT x q X u m a ^ 2) - q * a.1 / (x + X) ^ 2| ≤
      12 / x ^ 2 * q * (1 + |u| + m ^ 2) * (q * (X * (1 - a.1))) ^ (-(1 / 4) : ℝ) := by
  have hy : 0 < 1 - a.1 := by linarith
  have hX1 : X ≤ 1 := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hs' : 0 ≤ 2 * X * (u + q) - m ^ 2 := by linarith
  obtain ⟨t1, -⟩ := lT_lower hx hX hk hu hm hs h0.le h1.le
  have hTe := lT_eq hx hX hm hs a
  have hδ := lCm_sub hX hX1 hu hm hs h0 h1
  have hC0 : 0 < q * (X * (1 - a.1)) := by positivity
  have hcm : 0 ≤ lCm q X u m a ∧ lCm q X u m a ≤ q := by
    have h := lcm'_mem (m := m) (s := 2 * X * (u + q) - m ^ 2) (w := Real.sqrt (2 * X * (u + q) - m ^ 2) * Real.cos a.2) hX h0.le h1.le (by
      rw [mul_pow, Real.sq_sqrt hs']
      exact mul_le_of_le_one_right hs' (Real.cos_sq_le_one _))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [sub_add_cancel, mul_div_cancel_left₀ _ (by positivity)]
    linarith
  set W := 1 + |u| + m ^ 2 with hW
  have W1 : 1 ≤ W := by rw [hW]; nlinarith [abs_nonneg u, sq_nonneg m]
  set T := lT x q X u m a with hTd
  set cm := lCm q X u m a with hcmd
  set y := a.1 with hyd
  have T0 : 0 < T := hC0.trans_le t1
  set C := q * (X * (1 - y)) with hCd
  have eC : q * ((1 - y) * X) = C := by rw [hCd]; ring
  have hmain := lkN2_main (cp := (1 - y) * X) hx hq (by positivity) (by nlinarith) T0 hTe (by rw [eC]; exact t1)
  rw [eC] at hmain
  -- the two small quantities
  have s1 : |cm - q * y| / q ≤ 3 * W * C ^ (-(1 / 4) : ℝ) := by
    have h2 : |cm - q * y| / q ≤ 3 * W * (q * X) ^ (-(1 / 4) : ℝ) := by
      refine quarter_bound W1 (by positivity) ?_ ?_
      · rw [div_le_one hq0, abs_le]
        constructor <;> nlinarith [hcm.1, hcm.2]
      · have : |cm - q * y| / q * (q * X) = X * |cm - q * y| := by field_simp
        rw [this]
        refine hδ.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith)) _)
        rw [hCd]
        nlinarith [mul_pos (mul_pos hq0 hX) h0]
    refine h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hC0 ?_ (by norm_num)) (by linarith))
    rw [hCd]
    nlinarith [mul_pos (mul_pos hq0 hX) h0]
  have s2 : |(T - C) / T - x / (x + X)| ≤ 3 * W * C ^ (-(1 / 4) : ℝ) := by
    have k0 : 0 < x + X := by linarith
    have e : (T - C) / T - x / (x + X) = X * (-(x * (cm - q * y))) / ((x + X) * T) := by
      rw [div_sub_div _ _ T0.ne' k0.ne', mul_comm T (x + X)]
      congr 1
      have : T = q * (x + (1 - y) * X) - x * cm := hTe
      rw [hCd]
      linear_combination X * this
    refine quarter_bound W1 hC0 ?_ ?_
    · have r1 : 0 ≤ (T - C) / T ∧ (T - C) / T ≤ 1 := ⟨div_nonneg (by linarith) T0.le, (div_le_one T0).2 (by linarith)⟩
      have r2 : 0 ≤ x / (x + X) ∧ x / (x + X) ≤ 1 := ⟨by positivity, (div_le_one k0).2 (by linarith)⟩
      rw [abs_le]; constructor <;> linarith [r1.1, r1.2, r2.1, r2.2]
    · rw [e, abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos hX, abs_of_pos hx, abs_of_pos (mul_pos k0 T0)]
      refine le_trans ?_ hδ
      have : X * (x * |cm - q * y|) / ((x + X) * T) * C = X * |cm - q * y| * ((x / (x + X)) * (C / T)) := by field_simp
      rw [this]
      refine mul_le_of_le_one_right (by positivity) ?_
      exact (mul_le_of_le_one_right (by positivity) ((div_le_one T0).2 t1)).trans ((div_le_one k0).2 (by linarith))
  set Z := C ^ (-(1 / 4) : ℝ) with hZ
  have Z0 : 0 < Z := Real.rpow_pos_of_pos hC0 _
  have hqZ : 1 ≤ q * Z := by
    have h2 : q ^ (-(1 / 4) : ℝ) ≤ Z := Real.rpow_le_rpow_of_nonpos hC0 (by
      rw [hCd]; exact mul_le_of_le_one_right hq0.le ((mul_le_of_le_one_right hX.le (by linarith)).trans hX1)) (by norm_num)
    have h3 : 1 ≤ q * q ^ (-(1 / 4) : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one q]
      rw [← Real.rpow_add hq0]
      exact Real.one_le_rpow hq (by norm_num)
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hq0.le)
  set ρ := (T - C) / T with hρ
  have r1 : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨div_nonneg (by linarith) T0.le, (div_le_one T0).2 (by linarith)⟩
  set ρ0 := x / (x + X) with hρ0
  have r2 : 0 ≤ ρ0 ∧ ρ0 ≤ 1 := ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  have e0 : q * y / (x + X) ^ 2 = q * y * ρ0 ^ 2 / x ^ 2 := by rw [hρ0]; field_simp
  have m1 : |cm * ρ ^ 2 - q * y * ρ0 ^ 2| ≤ 9 * q * W * Z := by
    have e1 : cm * ρ ^ 2 - q * y * ρ0 ^ 2 = (cm - q * y) * ρ ^ 2 + q * y * ((ρ - ρ0) * (ρ + ρ0)) := by ring
    have b1 : |(cm - q * y) * ρ ^ 2| ≤ 3 * W * Z * q := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ r1.1 r1.2)).trans ((div_le_iff₀ hq0).1 s1)
    have b2 : |q * y * ((ρ - ρ0) * (ρ + ρ0))| ≤ q * 1 * (3 * W * Z * 2) := by
      rw [abs_mul (q * y), abs_mul (ρ - ρ0), abs_of_pos (mul_pos hq0 h0), abs_of_nonneg (add_nonneg r1.1 r2.1)]
      have : ρ + ρ0 ≤ 2 := by linarith [r1.2, r2.2]
      have h4 : 0 ≤ ρ + ρ0 := add_nonneg r1.1 r2.1
      gcongr
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    linarith
  have m2 : |cm * ρ ^ 2 / x ^ 2 - q * y / (x + X) ^ 2| ≤ 9 * q * W * Z / x ^ 2 := by
    rw [e0, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < x ^ 2)]
    gcongr
  have m3 : 3 / x ^ 2 ≤ 3 * q * W * Z / x ^ 2 := by
    gcongr
    calc (3 : ℝ) = 3 * (1 * 1) := by norm_num
      _ ≤ 3 * ((q * Z) * W) := by gcongr
      _ = _ := by ring
  calc _ ≤ 3 / x ^ 2 + 9 * q * W * Z / x ^ 2 := (abs_sub_le _ (cm * ρ ^ 2 / x ^ 2) _).trans (add_le_add hmain m2)
    _ ≤ 3 * q * W * Z / x ^ 2 + 9 * q * W * Z / x ^ 2 := by linarith
    _ = _ := by ring

end DISFact.NonVac
