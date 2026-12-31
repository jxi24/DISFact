import DISFact.Assembly.GenericLadderAngles

/-!
# [P5.G.b.3] The leading singular part cancels, with a rate

The exact ladder kernels for `γ⁺` and for a transverse component minus the terms `2x/|k²|` and `-2x k_T/(k⁺|k²|)` of the
gluon-in-PDF region. The rest is at most a constant times `(|k²| + k_T²)/(Q² |k²|)` and one logarithm, for every `k` below the
end of phase space and every `Q`. No large-`Q` condition is needed.
-/

namespace DISFact.NonVac

open Set MeasureTheory

/-! ### Real inequalities

`U = |k²|`, `t = k_T²`, `k = k·K`, `s = K²`, `Q2 = Q²`, `B² = k² + sU`, `L` the logarithm, `z = x/ξ`, `A = Q²/(2z)`. -/

/-- **[P5.G.b.3.a1]** Signs and the two-sided bound of the logarithm. -/
theorem lad_log {U k B s Q2 : ℝ} (hU : 0 < U) (hB : 0 < B) (hs : 0 < s) (hQ : 0 < Q2) (e1 : Q2 = 2 * k + U - s)
    (e2 : B ^ 2 = k ^ 2 + s * U) :
    0 < U + k - B ∧ 0 < U + k + B ∧ (U + k + B) * (U + k - B) = U * Q2 ∧ |k| ≤ B ∧ s ≤ 2 * B ∧ B ≤ U + k ∧
      2 * B / (U + k + B) ≤ Real.log ((U + k + B) / (U + k - B)) ∧
      Real.log ((U + k + B) / (U + k - B)) ≤ 2 * B / (U + k - B) := by
  have h1 : 0 < U + k := by linarith
  have e3 : (U + k + B) * (U + k - B) = U * Q2 := by rw [e1]; linear_combination -e2
  have hp : 0 < U + k + B := by linarith
  have hm : 0 < U + k - B := by
    have h : 0 < (U + k + B) * (U + k - B) := by rw [e3]; positivity
    exact (pos_iff_pos_of_mul_pos h).1 hp
  have hsU : 0 < s * U := by positivity
  refine ⟨hm, hp, e3, abs_le_of_sq_le_sq (by linarith) hB.le, ?_, by linarith, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity) |>.trans le_rfl
    nlinarith [sq_nonneg (s - 2 * k)]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hp hm)
    refine le_trans (le_of_eq ?_) h
    rw [inv_div]; field_simp; ring
  · have h := Real.log_le_sub_one_of_pos (div_pos hp hm)
    refine h.trans (le_of_eq ?_)
    field_simp; ring

/-- **[P5.G.b.3.a2]** The transverse kernel is at most `2/|k²|`. -/
theorem lad_crude {U k B s Q2 : ℝ} (hU : 0 < U) (hB : 0 < B) (hs : 0 < s) (hQ : 0 < Q2) (e1 : Q2 = 2 * k + U - s)
    (e2 : B ^ 2 = k ^ 2 + s * U) :
    |Q2 / (2 * B ^ 2) * (k / U + (s - k) * Real.log ((U + k + B) / (U + k - B)) / (2 * B))| ≤ 2 / U := by
  obtain ⟨hm, hp, e3, hk, hsB, -, l1, l2⟩ := lad_log hU hB hs hQ e1 e2
  set L := Real.log ((U + k + B) / (U + k - B))
  -- `w₁`, `w₂` are the weights of the two end points of the cut angle
  set w1 := (2 * B * (U + k + B) / U - Q2 * L) / (4 * B ^ 2) with hw1
  set w2 := (Q2 * L - 2 * B * (U + k - B) / U) / (4 * B ^ 2) with hw2
  have p1 : 0 ≤ w1 := by
    refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
    calc Q2 * L ≤ Q2 * (2 * B / (U + k - B)) := mul_le_mul_of_nonneg_left l2 hQ.le
      _ = 2 * B * (U + k + B) / U := by
        rw [mul_div_assoc', div_eq_div_iff hm.ne' hU.ne']; linear_combination -(2 * B) * e3
  have p2 : 0 ≤ w2 := by
    refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
    calc 2 * B * (U + k - B) / U = Q2 * (2 * B / (U + k + B)) := by
          rw [mul_div_assoc', div_eq_div_iff hU.ne' hp.ne']; linear_combination (2 * B) * e3
      _ ≤ Q2 * L := mul_le_mul_of_nonneg_left l1 hQ.le
  have hsum : w1 + w2 = 1 / U := by rw [hw1, hw2]; field_simp; ring
  have hid : Q2 / (2 * B ^ 2) * (k / U + (s - k) * L / (2 * B)) =
      (w1 + w2) / 2 + (s - k) / (2 * B) * (w2 - w1) := by
    rw [hsum, hw1, hw2]
    have hs' : s = (B ^ 2 - k ^ 2) / U := by rw [e2]; field_simp; ring
    rw [e1, hs']
    field_simp
    ring
  have hr : |(s - k) / (2 * B)| ≤ 3 / 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * B), div_le_iff₀ (by positivity)]
    have := abs_sub s k
    rw [abs_of_pos hs] at this
    linarith
  have hd : |w2 - w1| ≤ w1 + w2 := by rw [abs_le]; constructor <;> linarith
  rw [hid]
  calc _ ≤ |(w1 + w2) / 2| + |(s - k) / (2 * B) * (w2 - w1)| := abs_add_le _ _
    _ ≤ (w1 + w2) / 2 + 3 / 2 * (w1 + w2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (w1 + w2) / 2)]
        gcongr
    _ = 2 / U := by rw [hsum]; ring

/-- **[P5.G.b.3.a3]** The kinematics for `8 (|k²| + k_T²) ≤ Q²`. -/
theorem lad_small {U t z A k B s Q2 : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (hz : 0 < z) (hz1 : z ≤ 1) (hB : 0 < B) (hs : 0 < s)
    (hQ : 0 < Q2) (e1 : Q2 = 2 * k + U - s) (e2 : B ^ 2 = k ^ 2 + s * U) (hA : Q2 = 2 * z * A)
    (hk : U + k = A + z * (U - t) / 2) (hG : 8 * (U + t) ≤ Q2) :
    0 < A ∧ 3 / 4 * A ≤ B ∧ U + k ≤ 9 / 8 * A ∧ |A - k| ≤ U + t ∧ 0 ≤ Real.log ((U + k + B) / (U + k - B)) ∧
      z * Real.log ((U + k + B) / (U + k - B)) ≤ 3 + |Real.log (Q2 / U)| := by
  obtain ⟨hm, hp, e3, -, -, hBW, l1, -⟩ := lad_log hU hB hs hQ e1 e2
  have A0 : 0 < A := by
    by_contra h
    have : z * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz.le (not_lt.1 h)
    linarith
  have A1 : Q2 ≤ 2 * A := by rw [hA]; nlinarith
  have zU : z * U ≤ U := by nlinarith
  have zt : z * t ≤ t := by nlinarith
  have zU0 : 0 ≤ z * U := by positivity
  have zt0 : 0 ≤ z * t := by positivity
  have hW : U + k ≤ 9 / 8 * A := by nlinarith
  have hAk : |A - k| ≤ U + t := by rw [abs_le]; constructor <;> nlinarith
  have hk1 : 3 / 4 * A ≤ k := by have := (abs_le.1 hAk).2; linarith
  have hB1 : 3 / 4 * A ≤ B := by
    refine hk1.trans ((le_abs_self k).trans (abs_le_of_sq_le_sq ?_ hB.le))
    rw [e2]; nlinarith [mul_pos hs hU]
  refine ⟨A0, hB1, hW, hAk, le_trans (by positivity) l1, ?_⟩
  have hr : (U + k + B) / (U + k - B) ≤ (9 / (8 * z)) ^ 2 * (Q2 / U) := by
    have e4 : (U + k + B) / (U + k - B) = (U + k + B) ^ 2 / (U * Q2) := by
      rw [div_eq_div_iff hm.ne' (by positivity)]; linear_combination -(U + k + B) * e3
    rw [e4, div_le_iff₀ (by positivity)]
    have e5 : (9 / (8 * z)) ^ 2 * (Q2 / U) * (U * Q2) = (9 / 4 * A) ^ 2 := by
      rw [hA]; field_simp; ring
    rw [e5]
    have : U + k + B ≤ 9 / 4 * A := by linarith
    gcongr
  have hl : Real.log ((U + k + B) / (U + k - B)) ≤ 2 * (9 / (8 * z)) + Real.log (Q2 / U) := by
    refine (Real.log_le_log (div_pos hp hm) hr).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 9 / (8 * z))
    push_cast
    linarith
  calc _ ≤ z * (2 * (9 / (8 * z)) + Real.log (Q2 / U)) := mul_le_mul_of_nonneg_left hl hz.le
    _ = 9 / 4 + z * Real.log (Q2 / U) := by field_simp; ring
    _ ≤ 3 + |Real.log (Q2 / U)| := by
        have h1 : z * Real.log (Q2 / U) ≤ z * |Real.log (Q2 / U)| := mul_le_mul_of_nonneg_left (le_abs_self _) hz.le
        have h2 : z * |Real.log (Q2 / U)| ≤ 1 * |Real.log (Q2 / U)| := mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
        linarith

/-- **[P5.G.b.3.a4]** The transverse kernel minus its leading singular part `z/|k²|`. -/
theorem lad_trans {U t z A k B s Q2 : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (hz : 0 < z) (hz1 : z ≤ 1) (hB : 0 < B) (hs : 0 < s)
    (hQ : 0 < Q2) (e1 : Q2 = 2 * k + U - s) (e2 : B ^ 2 = k ^ 2 + s * U) (hA : Q2 = 2 * z * A)
    (hk : U + k = A + z * (U - t) / 2) :
    |Q2 / (2 * B ^ 2) * (k / U + (s - k) * Real.log ((U + k + B) / (U + k - B)) / (2 * B)) - z / U| ≤
      24 * (1 + |Real.log (Q2 / U)|) * ((U + t) / (Q2 * U)) := by
  have hl0 := abs_nonneg (Real.log (Q2 / U))
  have hG0 : 0 < U + t := by linarith
  rcases le_or_gt (8 * (U + t)) Q2 with hG | hG
  · obtain ⟨-, -, -, hkB, hsB, -, -, -⟩ := lad_log hU hB hs hQ e1 e2
    obtain ⟨A0, hB1, -, hAk, L0, hL⟩ := lad_small hU ht hz hz1 hB hs hQ e1 e2 hA hk hG
    set L := Real.log ((U + k + B) / (U + k - B))
    set l := |Real.log (Q2 / U)|
    have hz2 : z * (z * L) ≤ 3 + l := by
      calc z * (z * L) ≤ 1 * (3 + l) := mul_le_mul hz1 hL (by positivity) (by norm_num)
        _ = _ := one_mul _
    have c1 : |z * (A * k - B ^ 2) / (B ^ 2 * U)| ≤ 8 * ((U + t) / (Q2 * U)) := by
      have h1 : |A * k - B ^ 2| ≤ 3 * B * (U + t) := by
        have : A * k - B ^ 2 = k * (A - k) - s * U := by rw [e2]; ring
        rw [this]
        calc _ ≤ |k * (A - k)| + |s * U| := abs_sub _ _
          _ ≤ B * (U + t) + 2 * B * (U + t) := by
              rw [abs_mul, abs_of_pos (mul_pos hs hU)]
              gcongr
              linarith
          _ = _ := by ring
      rw [abs_div, abs_mul, abs_of_pos hz, abs_of_pos (by positivity : 0 < B ^ 2 * U), mul_div_assoc',
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc z * |A * k - B ^ 2| * (Q2 * U) ≤ z * (3 * B * (U + t)) * (Q2 * U) := by gcongr
        _ = 6 * z ^ 2 * (U + t) * U * B * A := by rw [hA]; ring
        _ ≤ 6 * 1 * (U + t) * U * B * (4 / 3 * B) := by
            gcongr
            · exact pow_le_one₀ hz.le hz1
            · linarith
        _ = _ := by ring
    have c2 : |Q2 / (2 * B ^ 2) * ((s - k) * L / (2 * B))| ≤ 16 / 3 * (3 + l) * ((U + t) / (Q2 * U)) := by
      have h1 : |s - k| ≤ 3 * B := by
        have := abs_sub s k
        rw [abs_of_pos hs] at this
        linarith
      rw [abs_mul, abs_div (_ * _), abs_mul, abs_of_pos (by positivity : 0 < Q2 / (2 * B ^ 2)), abs_of_nonneg L0,
        abs_of_pos (by positivity : 0 < 2 * B)]
      calc Q2 / (2 * B ^ 2) * (|s - k| * L / (2 * B)) ≤ Q2 / (2 * B ^ 2) * (3 * B * L / (2 * B)) := by gcongr
        _ = 3 / 4 * (Q2 * L) / B ^ 2 := by field_simp; ring
        _ ≤ 3 / 4 * (Q2 * L) / (3 / 4 * A) ^ 2 := by gcongr
        _ = 16 / 3 * (z * (z * L)) * (1 / Q2) := by rw [hA]; field_simp; ring
        _ ≤ 16 / 3 * (3 + l) * ((U + t) / (Q2 * U)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hz2 (by norm_num)) ?_ (by positivity) (by positivity)
            rw [div_le_div_iff₀ hQ (by positivity)]
            nlinarith
    have hid : Q2 / (2 * B ^ 2) * (k / U + (s - k) * L / (2 * B)) - z / U =
        z * (A * k - B ^ 2) / (B ^ 2 * U) + Q2 / (2 * B ^ 2) * ((s - k) * L / (2 * B)) := by
      rw [hA]; field_simp; ring
    rw [hid]
    refine (abs_add_le _ _).trans ((add_le_add c1 c2).trans ?_)
    have : 0 ≤ (U + t) / (Q2 * U) := by positivity
    nlinarith [mul_nonneg hl0 this]
  · have h1 := lad_crude hU hB hs hQ e1 e2
    have h2 : |z / U| ≤ 1 / U := by rw [abs_of_pos (by positivity)]; gcongr
    have h3 : 1 / U ≤ 8 * ((U + t) / (Q2 * U)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hU (by positivity)]
      nlinarith
    have h4 : 0 ≤ (U + t) / (Q2 * U) := by positivity
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    have h5 : 2 / U + 1 / U = 3 * (1 / U) := by ring
    rw [h5]
    nlinarith [mul_nonneg hl0 h4]

/-! ### The kernels -/

variable {x q X u m : ℝ}

/-- **[P5.G.b.3.b1]** The exact kernels in the variables of the inequalities. -/
theorem lad_kin (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    0 < q ∧ 0 < lE x X u m ∧ 0 < lS x q X u m ∧ lP x X u m + lP' x q X m = lE x X u m + lKk x q X u m ∧
      2 * x * q = 2 * lKk x q X u m + lE x X u m - (2 * X * (u + q) - m ^ 2) ∧
      lS x q X u m ^ 2 = lKk x q X u m ^ 2 + (2 * X * (u + q) - m ^ 2) * lE x X u m ∧
      2 * x * q = 2 * (x / (x + X)) * (q * (x + X)) ∧
      lE x X u m + lKk x q X u m = q * (x + X) + x / (x + X) * (lE x X u m - m ^ 2) / 2 := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  have hk : 0 < x + X := by linarith
  refine ⟨hq, p4, Real.sqrt_pos.2 (by positivity), ?_, ?_, ?_, ?_, ?_⟩
  · unfold lKk lP lP'; ring
  · unfold lKk lE; ring
  · rw [show lS x q X u m ^ 2 = (lP' x q X m - lP x X u m) ^ 2 + lBb x q X u m from Real.sq_sqrt (by positivity)]
    unfold lKk lP lP' lBb lE
    field_simp
    ring
  · field_simp
  · unfold lKk lE
    field_simp
    ring

/-- **[P5.G.b.3.b] The transverse component: the leading singular part cancels.** For every `k = (x + X, u, m)` with `u < 0`
below the end of phase space, `Q² = 2xq`. The subtracted term is the gluon-in-PDF region [P5.G.b.4.b]. -/
theorem lKT_sub_region (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    |lKT x q X u m - -(2 * x * m / ((x + X) * lE x X u m))| ≤
      48 * m * (1 + |Real.log (2 * x * q / lE x X u m)|) * ((lE x X u m + m ^ 2) / (2 * x * q * lE x X u m)) := by
  obtain ⟨hq, hE, hS, r1, r2, r3, r4, r5⟩ := lad_kin hx hX hu hm hs
  have hk : 0 < x + X := by linarith
  have h := lad_trans hE (sq_nonneg m) (div_pos hx hk) ((div_le_one hk).2 (by linarith)) hS (sub_pos.2 hs)
    (by positivity) r2 r3 r4 r5
  have hL : lLg x q X u m = Real.log ((lE x X u m + lKk x q X u m + lS x q X u m) /
      (lE x X u m + lKk x q X u m - lS x q X u m)) := by unfold lLg; rw [r1]
  rw [← hL] at h
  have hid : lKT x q X u m - -(2 * x * m / ((x + X) * lE x X u m)) = -(2 * m) * (2 * x * q / (2 * lS x q X u m ^ 2) *
      (lKk x q X u m / lE x X u m + (2 * X * (u + q) - m ^ 2 - lKk x q X u m) * lLg x q X u m / (2 * lS x q X u m)) -
        x / (x + X) / lE x X u m) := by
    unfold lKT; field_simp; ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * m)]
  calc _ ≤ 2 * m * _ := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- **[P5.G.b.3.c1]** Crude bound of the metric kernel: `0 ≤ lK ≤ 2 q X/(x |k²|)`. -/
theorem lK_crude' (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    0 ≤ lK x q X u m ∧ lK x q X u m ≤ 2 * q * X / (x * lE x X u m) := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  have hD' : 0 < 4 * lP x X u m * lP' x q X m - lBb x q X u m := by rw [hD]; positivity
  have h := lK_integral hx hX hu hm hs
  obtain ⟨i0, -⟩ := integral_angles p1 p2 p3 hD'
  obtain ⟨i1, h1⟩ := integral_angles_sq p1 p2 p3 hD'
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  have k1 : 0 ≤ Real.pi / 2 * lK x q X u m := by
    rw [← h]
    refine setIntegral_nonneg hmeas fun a ha => ?_
    have : 0 ≤ 1 - a.1 := by linarith [ha.1.2]
    positivity
  have k2 : Real.pi / 2 * lK x q X u m ≤ q ^ 2 * X / 2 * (Real.pi * (4 / (2 * x * q * lE x X u m))) := by
    rw [← h, ← hD, ← h1, ← integral_const_mul]
    refine setIntegral_mono_on (i0.const_mul _) (i1.const_mul _) hmeas fun a ha => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_left (by positivity) (by linarith [ha.1.1])
  have hpi : 0 < Real.pi / 2 := by positivity
  refine ⟨nonneg_of_mul_nonneg_right k1 hpi, le_of_mul_le_mul_left (k2.trans (le_of_eq ?_)) hpi⟩
  field_simp
  ring

/-- **[P5.G.b.3.c2]** The logarithm for large `|k²| + k_T²`. -/
theorem lad_log_sqrt {U t k B s Q2 : ℝ} (hU : 0 < U) (ht : 0 ≤ t) (hB : 0 < B) (hs : 0 < s) (hQ : 0 < Q2)
    (e1 : Q2 = 2 * k + U - s) (e2 : B ^ 2 = k ^ 2 + s * U) (hG : Q2 < 8 * (U + t)) :
    Real.log ((U + k + B) / (U + k - B)) / B ≤ 12 * ((U + t) / (Q2 * U)) := by
  obtain ⟨hm, hp, e3, -, -, -, -, -⟩ := lad_log hU hB hs hQ e1 e2
  obtain ⟨V, hV⟩ : ∃ V, V = Real.sqrt (U * Q2) := ⟨_, rfl⟩
  have V0 : 0 < V := hV ▸ Real.sqrt_pos.2 (by positivity)
  have V2 : V ^ 2 = U * Q2 := by rw [hV, Real.sq_sqrt (by positivity)]
  have hVm : U + k - B ≤ V := by
    refine le_of_sq_le_sq ?_ V0.le
    rw [V2, ← e3]; nlinarith
  have hVG : V ≤ 3 * (U + t) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [V2]; nlinarith
  have e4 : (U + k + B) / (U + k - B) = ((U + k + B) / V) ^ 2 := by
    rw [div_pow, div_eq_div_iff hm.ne' (by positivity), V2]; linear_combination -(U + k + B) * e3
  have h1 : Real.log ((U + k + B) / (U + k - B)) ≤ 4 * B / V := by
    rw [e4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (div_pos hp V0)
    have h2 : (U + k + B) / V - 1 ≤ 2 * B / V := by
      rw [sub_le_iff_le_add, ← sub_nonneg]
      have : 2 * B / V + 1 - (U + k + B) / V = (V - (U + k - B)) / V := by field_simp; ring
      rw [this]
      exact div_nonneg (by linarith) V0.le
    push_cast
    have h3 : 4 * B / V = 2 * (2 * B / V) := by ring
    linarith
  calc _ ≤ 4 * B / V / B := by gcongr
    _ = 4 / V := by field_simp
    _ ≤ 12 * ((U + t) / (Q2 * U)) := by
        rw [mul_div_assoc', div_le_div_iff₀ V0 (by positivity), mul_comm Q2, ← V2]
        nlinarith

set_option maxHeartbeats 800000 in
/-- **[P5.G.b.3.c] The `γ⁺` component: the leading singular part cancels**, as [P5.G.b.3.b]. -/
theorem lKP_sub_region (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    |lKP x q X u m - 2 * x / lE x X u m| ≤
      30 * (x + X) * (1 + |Real.log (2 * x * q / lE x X u m)|) * ((lE x X u m + m ^ 2) / (2 * x * q * lE x X u m)) := by
  obtain ⟨hq, hE, hS, r1, r2, r3, r4, r5⟩ := lad_kin hx hX hu hm hs
  obtain ⟨p1, p2, p3, -, -, hD⟩ := lP_props hx hX hu hm hs
  have hk : 0 < x + X := by linarith
  have hz : 0 < x / (x + X) := div_pos hx hk
  have hz1 : x / (x + X) ≤ 1 := (div_le_one hk).2 (by linarith)
  have hs0 := sub_pos.2 hs
  have hQ : 0 < 2 * x * q := by positivity
  have hL : lLg x q X u m = Real.log ((lE x X u m + lKk x q X u m + lS x q X u m) /
      (lE x X u m + lKk x q X u m - lS x q X u m)) := by unfold lLg; rw [r1]
  obtain ⟨-, -, e3, -, -, -, -, -⟩ := lad_log hE hS hs0 hQ r2 r3
  have hl0 := abs_nonneg (Real.log (2 * x * q / lE x X u m))
  have hm2 := sq_nonneg m
  rw [show lKP x q X u m - 2 * x / lE x X u m = x / q * lK x q X u m - x * lLg x q X u m / lS x q X u m by unfold lKP; ring]
  have hR : 0 < (lE x X u m + m ^ 2) / (2 * x * q * lE x X u m) := by positivity
  rcases le_or_gt (8 * (lE x X u m + m ^ 2)) (2 * x * q) with hG | hG
  · obtain ⟨A0, hB1, hW, -, L0, hzL⟩ := lad_small hE hm2 hz hz1 hS hs0 hQ r2 r3 r4 r5 hG
    rw [← hL] at L0 hzL
    have hSS : lS x q X u m ^ 2 = (lP' x q X m - lP x X u m) ^ 2 + lBb x q X u m := Real.sq_sqrt (by positivity)
    have hn : |lP' x q X m - lP x X u m| ≤ lS x q X u m := abs_le_of_sq_le_sq (by rw [hSS]; linarith) hS.le
    have hXp : X * lP x X u m ≤ x * lE x X u m / 2 := by
      have : X * lP x X u m = x * (m ^ 2 - 2 * X * u) / 2 := by unfold lP; field_simp
      rw [this]
      unfold lE
      nlinarith [mul_pos hx (mul_pos hx (neg_pos.2 hu))]
    have hXp0 : 0 < X * lP x X u m := mul_pos hX p1
    have hb : lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m) =
        2 * lP x X u m * (lE x X u m + lKk x q X u m) - lE x X u m * (2 * x * q) := by
      rw [← e3, ← r1]; linear_combination -hSS
    have hid : x / q * lK x q X u m - x * lLg x q X u m / lS x q X u m =
        x * q * X * (lP' x q X m - lP x X u m) * lLg x q X u m / lS x q X u m ^ 3 +
          2 * (X * lP x X u m) * (lE x X u m + lKk x q X u m) / (lS x q X u m ^ 2 * lE x X u m) -
          2 * x * q * X / lS x q X u m ^ 2 - x * lLg x q X u m / lS x q X u m := by
      have : lK x q X u m = q ^ 2 * X * ((lP' x q X m - lP x X u m) / lS x q X u m ^ 3 * lLg x q X u m +
        2 * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) /
          (lS x q X u m ^ 2 * (4 * lP x X u m * lP' x q X m - lBb x q X u m))) := rfl
      rw [this, hD, hb]
      field_simp
      ring
    have hWp : 0 < lE x X u m + lKk x q X u m := by rw [← r1]; positivity
    rw [hid]
    set A := q * (x + X) with hA
    set z := x / (x + X) with hzd
    set L := lLg x q X u m
    set S := lS x q X u m
    set E := lE x X u m
    set W := E + lKk x q X u m
    set l := |Real.log (2 * x * q / E)|
    set n := lP' x q X m - lP x X u m
    have hqX : q * X ≤ A := by rw [hA]; nlinarith
    have hSq : 9 / 16 * A ^ 2 ≤ S ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hB1 2
      linarith
    have hLA : L / A = 2 * (z * L) / (2 * x * q) := by rw [r4]; field_simp
    have hLA' : L / A ≤ 2 * (3 + l) / (2 * x * q) := by rw [hLA]; gcongr
    have hA1 : 1 / A ≤ 2 / (2 * x * q) := by
      rw [r4, div_le_div_iff₀ A0 (by positivity)]
      have : z * A ≤ 1 * A := mul_le_mul_of_nonneg_right hz1 A0.le
      linarith
    have t1 : |x * q * X * n * L / S ^ 3| ≤ 16 / 9 * x * (2 * (3 + l) / (2 * x * q)) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < x * q * X), abs_of_nonneg L0,
        abs_of_pos (by positivity : 0 < S ^ 3)]
      calc x * q * X * |n| * L / S ^ 3 ≤ x * q * X * S * L / S ^ 3 := by gcongr
        _ = x * (q * X) * L / S ^ 2 := by field_simp
        _ ≤ x * A * L / (9 / 16 * A ^ 2) := by gcongr
        _ = 16 / 9 * x * (L / A) := by field_simp
        _ ≤ _ := by gcongr
    have t2 : |2 * (X * lP x X u m) * W / (S ^ 2 * E)| ≤ 2 * x * (2 / (2 * x * q)) := by
      rw [abs_of_pos (by positivity)]
      calc _ ≤ 2 * (x * E / 2) * (9 / 8 * A) / (9 / 16 * A ^ 2 * E) := by gcongr
        _ = 2 * x * (1 / A) := by field_simp; ring
        _ ≤ _ := by gcongr
    have t3 : |2 * x * q * X / S ^ 2| ≤ 32 / 9 * X * (2 / (2 * x * q)) := by
      rw [abs_of_pos (by positivity)]
      calc 2 * x * q * X / S ^ 2 ≤ 2 * x * q * X / (9 / 16 * A ^ 2) := by gcongr
        _ = 32 / 9 * X * (z * (1 / A)) := by rw [r4]; field_simp; ring
        _ ≤ 32 / 9 * X * (1 * (1 / A)) := by gcongr
        _ ≤ _ := by rw [one_mul]; gcongr
    have t4 : |x * L / S| ≤ 4 / 3 * x * (2 * (3 + l) / (2 * x * q)) := by
      rw [abs_of_nonneg (by positivity)]
      calc x * L / S ≤ x * L / (3 / 4 * A) := by gcongr
        _ = 4 / 3 * x * (L / A) := by field_simp
        _ ≤ _ := by gcongr
    have hR1 : 1 / (2 * x * q) ≤ (E + m ^ 2) / (2 * x * q * E) := by
      rw [div_le_div_iff₀ hQ (by positivity)]
      have : 0 ≤ m ^ 2 * (2 * x * q) := by positivity
      linarith
    have hsum : 16 / 9 * x * (2 * (3 + l) / (2 * x * q)) + 2 * x * (2 / (2 * x * q)) + 32 / 9 * X * (2 / (2 * x * q)) +
        4 / 3 * x * (2 * (3 + l) / (2 * x * q)) ≤ 30 * (x + X) * (1 + l) * (1 / (2 * x * q)) := by
      have : 16 / 9 * x * (2 * (3 + l) / (2 * x * q)) + 2 * x * (2 / (2 * x * q)) + 32 / 9 * X * (2 / (2 * x * q)) +
        4 / 3 * x * (2 * (3 + l) / (2 * x * q)) =
          (56 / 9 * x * (3 + l) + 4 * x + 64 / 9 * X) * (1 / (2 * x * q)) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have g1 : 0 ≤ x * l := by positivity
      have g2 : 0 ≤ X * l := by positivity
      have g3 : 30 * (x + X) * (1 + l) - (56 / 9 * x * (3 + l) + 4 * x + 64 / 9 * X) =
        22 / 3 * x + 206 / 9 * X + 214 / 9 * (x * l) + 30 * (X * l) := by ring
      linarith
    calc _ ≤ |x * q * X * n * L / S ^ 3| + |2 * (X * lP x X u m) * W / (S ^ 2 * E)| + |2 * x * q * X / S ^ 2| +
          |x * L / S| := (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := add_le_add (add_le_add (add_le_add t1 t2) t3) t4
      _ ≤ _ := hsum
      _ ≤ _ := by gcongr
  · obtain ⟨c0, c1⟩ := lK_crude' hx hX hu hm hs
    have h1 := lad_log_sqrt hE hm2 hS hs0 hQ r2 r3 hG
    rw [← hL] at h1
    have L0 : 0 ≤ lLg x q X u m := by
      rw [hL]
      obtain ⟨-, hp, -, -, -, -, l1, -⟩ := lad_log hE hS hs0 hQ r2 r3
      exact le_trans (by positivity) l1
    have k1 : |x / q * lK x q X u m| ≤ 16 * X * ((lE x X u m + m ^ 2) / (2 * x * q * lE x X u m)) := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ x / q * (2 * q * X / (x * lE x X u m)) := by gcongr
        _ = 2 * X * (1 / lE x X u m) := by field_simp
        _ ≤ 2 * X * (8 * ((lE x X u m + m ^ 2) / (2 * x * q * lE x X u m))) := by
            gcongr
            rw [mul_div_assoc', div_le_div_iff₀ hE (by positivity)]
            nlinarith
        _ = _ := by ring
    have k2 : |x * lLg x q X u m / lS x q X u m| ≤ x * (12 * ((lE x X u m + m ^ 2) / (2 * x * q * lE x X u m))) := by
      rw [abs_of_nonneg (by positivity), mul_div_assoc]
      gcongr
    refine (abs_sub _ _).trans ((add_le_add k1 k2).trans ?_)
    set R := (lE x X u m + m ^ 2) / (2 * x * q * lE x X u m)
    set l := |Real.log (2 * x * q / lE x X u m)|
    have g1 : 0 ≤ 30 * (x + X) * l * R := by positivity
    have g2 : 0 < x * R := by positivity
    have g3 : 0 < X * R := by positivity
    linarith

end DISFact.NonVac
