import DISFact.Assembly.NonVacuityLadderBoundKin

/-!
# [P5.V.1.L10.4] The metric kernel and the integrand of the region terms

`lK` is the metric kernel of the exact cut after both angular integrals, `lH` the integrand of the two region terms. Both are
functions of `(X, k⁻, |k_T|)`. For `q⁻` large against `W = 1 + |k⁻| + k_T²` they differ by `O(W (q⁻)^{-1/2})`, up to integrable factors.
-/

namespace DISFact.NonVac

open Set

/-- **[P5.V.1.L10.4.d1]** The square root in the logarithm of the exact kernel. -/
noncomputable def lS (x q X u m : ℝ) : ℝ := Real.sqrt ((lP' x q X m - lP x X u m) ^ 2 + lBb x q X u m)

/-- **[P5.V.1.L10.4.d2]** The metric kernel of the exact cut after both angular integrals, times `2/π`. -/
noncomputable def lK (x q X u m : ℝ) : ℝ :=
  q ^ 2 * X * ((lP' x q X m - lP x X u m) / lS x q X u m ^ 3 *
      Real.log ((lP x X u m + lP' x q X m + lS x q X u m) / (lP x X u m + lP' x q X m - lS x q X u m)) +
    2 * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) /
      (lS x q X u m ^ 2 * (4 * lP x X u m * lP' x q X m - lBb x q X u m)))

/-- **[P5.V.1.L10.4.d3]** The integrand of the two region terms at `k⁺ = x + X`. -/
noncomputable def lH (Q x X u m : ℝ) : ℝ :=
  (x * m ^ 2 / lE x X u m + X * (Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * lE x X u m)) - 1)) / (x + X) ^ 2

/-- **[P5.V.1.L10.4.a1]** A power bound of the logarithm. -/
theorem abs_log_le_sqrt {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ 2 * (Real.sqrt t + (Real.sqrt t)⁻¹) := by
  have h0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have e : Real.log t = 2 * Real.log (Real.sqrt t) := by rw [Real.log_sqrt ht.le]; ring
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at h2
  have h3 := inv_pos.2 h0
  rw [e, abs_le]
  constructor <;> linarith

/-- **[P5.V.1.L10.4.a2]** Bound of the logarithm of the region integrand. -/
theorem lH_log {d x q Q X u m : ℝ} (hd : 0 < d) (hdx : d ≤ x) (hq : 1 ≤ q) (hQ : Q ^ 2 = 2 * x * q) (hX : 0 < X)
    (hk : x + X ≤ 1) (hu : u < 0) :
    1 + |Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * lE x X u m))| ≤
      5 / d * Real.sqrt q * (1 + |u| + m ^ 2) * (1 + (Real.sqrt |u|)⁻¹) := by
  have hx : 0 < x := hd.trans_le hdx
  have hq0 : 0 < q := by linarith
  have hu' : 0 < |u| := abs_pos.2 hu.ne
  have hua : u = -|u| := by rw [abs_of_neg hu]; ring
  have he1 : 2 * x * |u| ≤ lE x X u m := by unfold lE; rw [hua, abs_neg, abs_abs]; nlinarith [sq_nonneg m, mul_pos hX hu']
  have he2 : lE x X u m ≤ 2 * (1 + |u| + m ^ 2) := by unfold lE; rw [hua, abs_neg, abs_abs]; nlinarith [sq_nonneg m]
  have he0 : 0 < lE x X u m := lt_of_lt_of_le (by positivity) he1
  set e := lE x X u m
  set W := 1 + |u| + m ^ 2 with hW
  have W1 : 1 ≤ W := by rw [hW]; nlinarith [sq_nonneg m]
  have hk0 : 0 < x + X := by linarith
  have ht : 0 < Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e) := by rw [hQ]; positivity
  have hd1 : d ≤ 1 := by linarith
  have sq1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 hq
  have t1 : Real.sqrt (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e)) ≤ Real.sqrt q * (Real.sqrt |u|)⁻¹ / d := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt hu'.le, hQ, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (x + X) ^ 2 ≤ 1 := pow_le_one₀ hk0.le hk
    calc 2 * x * q * (x + X) ^ 2 * d ^ 2 ≤ 2 * x * q * 1 * x ^ 2 := by gcongr
      _ = q * |u|⁻¹ * (x ^ 2 * (2 * x * |u|)) := by field_simp
      _ ≤ q * |u|⁻¹ * (x ^ 2 * e) := by gcongr
  have t2 : (Real.sqrt (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e)))⁻¹ ≤ W / d := by
    rw [← Real.sqrt_inv, inv_div]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hQ, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ^ 2 ≤ (x + X) ^ 2 := by gcongr; linarith
    calc x ^ 2 * e * d ^ 2 ≤ x ^ 2 * (2 * W) * (x * 1) := by
          gcongr
          nlinarith
      _ = 1 * W * (2 * x * 1 * x ^ 2) := by ring
      _ ≤ W * W * (2 * x * q * (x + X) ^ 2) := by gcongr
      _ = _ := by ring
  have h := abs_log_le_sqrt ht
  set U := (Real.sqrt |u|)⁻¹ with hU
  have U0 : 0 < U := by positivity
  have i1 : 1 ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
  have k1 : 1 ≤ Real.sqrt q * W := one_le_mul_of_one_le_of_one_le sq1 W1
  have k2 : W ≤ Real.sqrt q * W := le_mul_of_one_le_left (by linarith) sq1
  have k3 : Real.sqrt q * U ≤ Real.sqrt q * W * U := by
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) W1) U0.le
  calc _ ≤ 1 + 2 * (Real.sqrt q * U / d + W / d) := by linarith
    _ = 1 + (2 * (Real.sqrt q * U) + 2 * W) * (1 / d) := by ring
    _ ≤ (Real.sqrt q * W) * (1 / d) + (2 * (Real.sqrt q * W * U) + 2 * (Real.sqrt q * W)) * (1 / d) := by
        gcongr
        exact one_le_mul_of_one_le_of_one_le k1 i1
    _ ≤ 5 / d * Real.sqrt q * W * (1 + U) := by
        have : 0 ≤ Real.sqrt q * W * U * (1 / d) := by positivity
        have h2 : 0 ≤ Real.sqrt q * W * (1 / d) := by positivity
        have : 5 / d * Real.sqrt q * W * (1 + U) = 5 * (Real.sqrt q * W * (1 / d)) + 5 * (Real.sqrt q * W * U * (1 / d)) := by ring
        rw [this]
        nlinarith

/-- **[P5.V.1.L10.4.a3]** Bound of the region integrand. -/
theorem lH_bound {d x X u m : ℝ} (Q : ℝ) (hd : 0 < d) (hdx : d ≤ x) (hx1 : x ≤ 1) (hX : 0 < X) (hu : u < 0) :
    |lH Q x X u m| ≤ (1 + X * (1 + |Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * lE x X u m))|)) / d ^ 2 := by
  have hx : 0 < x := hd.trans_le hdx
  have hu' := neg_pos.2 hu
  have he : m ^ 2 ≤ lE x X u m ∧ 2 * x * -u ≤ lE x X u m := by
    unfold lE; constructor <;> nlinarith [mul_pos hx hu', mul_pos hX hu', sq_nonneg m]
  have he0 : 0 < lE x X u m := lt_of_lt_of_le (by positivity) he.2
  unfold lH
  set e := lE x X u m
  set L := Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e))
  have a1 : 0 ≤ x * m ^ 2 / e ∧ x * m ^ 2 / e ≤ 1 := by
    refine ⟨by positivity, (div_le_one he0).2 ?_⟩
    nlinarith [sq_nonneg m]
  have a2 : |X * (L - 1)| ≤ X * (1 + |L|) := by
    rw [abs_mul, abs_of_pos hX]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hX.le
    rw [abs_one]; linarith
  rw [abs_div, abs_of_nonneg (sq_nonneg (x + X))]
  have a3 : |x * m ^ 2 / e + X * (L - 1)| ≤ 1 + X * (1 + |L|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg a1.1]
    linarith [a1.2]
  have : 0 ≤ 1 + X * (1 + |L|) := by positivity
  gcongr
  linarith

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L10.4.b1]** Stability of the closed form: `P = k`, `σ = k`, `A = Xk` up to `O(δ)`. -/
theorem lK_stable {d k δ P σ A X γ L L0 : ℝ} (hd : 0 < d) (hdk : d ≤ k) (hk : k ≤ 1) (h0 : 0 ≤ δ) (hδ : δ ≤ k ^ 2 / 16)
    (hP : |P - k| ≤ δ) (hσ : 0 < σ) (hσ2 : |σ ^ 2 - k ^ 2| ≤ 7 * δ) (hA : |A - X * k| ≤ δ) (hX0 : 0 ≤ X) (hX : X ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hL : L = L0 + 2 * Real.log ((P + σ) / (2 * k))) :
    |A * L / σ ^ 3 + (P * γ - 2 * X) / σ ^ 2 - (X * L0 / k ^ 2 + (k * γ - 2 * X) / k ^ 2)| ≤ 2000 * δ * (1 + |L0|) / d ^ 5 := by
  have hk0 : 0 < k := hd.trans_le hdk
  have hσ3 : k / 2 ≤ σ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hσ.le ?_
    have := (abs_le.1 hσ2).1
    nlinarith
  have hσk : |σ - k| ≤ 7 * δ / k := by
    rw [le_div_iff₀ hk0]
    have e : |σ ^ 2 - k ^ 2| = |σ - k| * (σ + k) := by
      rw [show σ ^ 2 - k ^ 2 = (σ - k) * (σ + k) by ring, abs_mul, abs_of_pos (by linarith : 0 < σ + k)]
    rw [e] at hσ2
    nlinarith [abs_nonneg (σ - k)]
  obtain ⟨r, hr⟩ : ∃ r, r = σ⁻¹ := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = k⁻¹ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = d⁻¹ := ⟨_, rfl⟩
  have D0 : 0 < D := hD ▸ inv_pos.2 hd
  have D1 : 1 ≤ D := hD ▸ (one_le_inv₀ hd).2 (hdk.trans hk)
  have rp : 0 < r := hr ▸ inv_pos.2 hσ
  have r0p : 0 < r0 := hr0 ▸ inv_pos.2 hk0
  have r0D : r0 ≤ D := by rw [hr0, hD]; exact inv_anti₀ hd hdk
  have rD : r ≤ 2 * D := by
    have : r ≤ (k / 2)⁻¹ := by rw [hr]; exact inv_anti₀ (by positivity) hσ3
    rw [inv_div, div_eq_mul_inv, ← hr0] at this
    linarith
  have hrr : |r - r0| ≤ 14 * δ * D ^ 3 := by
    have e : r - r0 = -(σ - k) * (r * r0) := by rw [hr, hr0]; field_simp; ring
    rw [e, abs_mul, abs_neg, abs_of_pos (mul_pos rp r0p)]
    calc |σ - k| * (r * r0) ≤ (7 * δ * r0) * (r * r0) := by
          gcongr; rw [hr0, ← div_eq_mul_inv]; exact hσk
      _ ≤ (7 * δ * D) * (2 * D * D) := by gcongr
      _ = _ := by ring
  -- the logarithm
  have hLL : |L - L0| ≤ 16 * δ * D ^ 2 := by
    set t := (P + σ) / (2 * k) with ht
    have t1 : |t - 1| ≤ 4 * δ / k ^ 2 := by
      have e : t - 1 = ((P - k) + (σ - k)) / (2 * k) := by rw [ht]; field_simp; ring
      rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * k), div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : |P - k + (σ - k)| ≤ δ + 7 * δ / k := (abs_add_le _ _).trans (add_le_add hP hσk)
      calc |P - k + (σ - k)| * k ^ 2 ≤ (δ + 7 * δ / k) * k ^ 2 := by gcongr
        _ = δ * k * k + 7 * δ * k := by field_simp
        _ ≤ δ * 1 * k + 7 * δ * k := by gcongr
        _ = _ := by ring
    have t2 : 4 * δ / k ^ 2 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have t3 := abs_le.1 (t1.trans t2)
    have t0 : 0 < t := by linarith [t3.1]
    have l1 := Real.log_le_sub_one_of_pos t0
    have l2 := Real.one_sub_inv_le_log_of_pos t0
    have l3 : |Real.log t| ≤ 2 * |t - 1| := by
      have h4 : 1 - t⁻¹ = (t - 1) / t := by field_simp
      have h5 : |(t - 1) / t| ≤ 2 * |t - 1| := by
        rw [abs_div, abs_of_pos t0, div_le_iff₀ t0]
        nlinarith [abs_nonneg (t - 1), t3.1]
      rw [abs_le]
      constructor
      · linarith [(abs_le.1 h5).1]
      · linarith [le_abs_self (t - 1), abs_nonneg (t - 1)]
    have e : L - L0 = 2 * Real.log t := by rw [hL]; ring
    rw [e, abs_mul, abs_two]
    have h6 : 4 * δ / k ^ 2 ≤ 4 * δ * D ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow, ← hr0]; gcongr
    linarith
  have hδs : |L - L0| ≤ 1 := by
    have t1 : |(P + σ) / (2 * k) - 1| ≤ 1 / 4 := by
      have e : (P + σ) / (2 * k) - 1 = ((P - k) + (σ - k)) / (2 * k) := by field_simp; ring
      have h1 : |P - k + (σ - k)| ≤ δ + 7 * δ / k := (abs_add_le _ _).trans (add_le_add hP hσk)
      rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * k), div_le_iff₀ (by positivity)]
      refine h1.trans ?_
      have h2 : 7 * δ / k ≤ 7 * k / 16 := by rw [div_le_iff₀ hk0]; nlinarith
      nlinarith
    have t3 := abs_le.1 t1
    have t0 : 0 < (P + σ) / (2 * k) := by linarith [t3.1]
    have l1 := Real.log_le_sub_one_of_pos t0
    have l2 := Real.one_sub_inv_le_log_of_pos t0
    have l4 : ((P + σ) / (2 * k))⁻¹ ≤ (3 / 4)⁻¹ := inv_anti₀ (by norm_num) (by linarith [t3.1])
    rw [hL, add_sub_cancel_left, abs_le]
    rw [show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num] at l4
    constructor <;> linarith [t3.2]
  have hLb : |L| ≤ 1 + |L0| := by
    have := abs_sub_abs_le_abs_sub L L0
    linarith
  have Λ0 : 0 ≤ |L0| := abs_nonneg _
  have e : A * L / σ ^ 3 + (P * γ - 2 * X) / σ ^ 2 - (X * L0 / k ^ 2 + (k * γ - 2 * X) / k ^ 2) =
      (A - X * k) * L * r ^ 3 + X * k * (L - L0) * r ^ 3 + X * k * L0 * ((r - r0) * (r ^ 2 + r * r0 + r0 ^ 2)) +
        (P - k) * γ * r ^ 2 + (k * γ - 2 * X) * ((r - r0) * (r + r0)) := by
    have hkr : k * r0 = 1 := by rw [hr0]; exact mul_inv_cancel₀ hk0.ne'
    have e1 : X * L0 / k ^ 2 = X * L0 * r0 ^ 2 * (k * r0) := by rw [hkr, hr0]; field_simp
    rw [e1, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, ← inv_pow, ← hr, ← hr0]
    ring
  have hγ' : |k * γ - 2 * X| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hγ.1, hγ.2, mul_nonneg hk0.le hγ.1, mul_le_mul hk hγ.2 hγ.1 zero_le_one]
  have b1 : |(A - X * k) * L * r ^ 3| ≤ δ * (1 + |L0|) * (2 * D) ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos rp 3)]; gcongr
  have b2 : |X * k * (L - L0) * r ^ 3| ≤ 1 * 1 * (16 * δ * D ^ 2) * (2 * D) ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_pos hk0, abs_of_pos (pow_pos rp 3)]; gcongr
  have b3 : |X * k * L0 * ((r - r0) * (r ^ 2 + r * r0 + r0 ^ 2))| ≤
      1 * 1 * |L0| * (14 * δ * D ^ 3 * ((2 * D) ^ 2 + 2 * D * D + D ^ 2)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hX0, abs_of_pos hk0,
      abs_of_pos (by positivity : 0 < r ^ 2 + r * r0 + r0 ^ 2)]
    gcongr
  have b4 : |(P - k) * γ * r ^ 2| ≤ δ * 1 * (2 * D) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hγ.1, abs_of_pos (pow_pos rp 2)]
    have := hγ.2
    have := hγ.1
    gcongr
  have b5 : |(k * γ - 2 * X) * ((r - r0) * (r + r0))| ≤ 3 * (14 * δ * D ^ 3 * (2 * D + D)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r + r0)]; gcongr
  have p3 : D ^ 3 ≤ D ^ 5 := pow_le_pow_right₀ D1 (by norm_num)
  have p2 : D ^ 2 ≤ D ^ 5 := pow_le_pow_right₀ D1 (by norm_num)
  have p4 : D ^ 4 ≤ D ^ 5 := pow_le_pow_right₀ D1 (by norm_num)
  have e5 : 2000 * δ * (1 + |L0|) / d ^ 5 = 2000 * (δ * D ^ 5) + 2000 * (δ * |L0| * D ^ 5) := by
    rw [hD, inv_pow]; field_simp
  rw [e, e5]
  have q1 : δ * (1 + |L0|) * (2 * D) ^ 3 ≤ 8 * (δ * D ^ 5) + 8 * (δ * |L0| * D ^ 5) := by
    have h1 : δ * D ^ 3 ≤ δ * D ^ 5 := by gcongr
    have h2 : δ * |L0| * D ^ 3 ≤ δ * |L0| * D ^ 5 := by gcongr
    linarith
  have q4 : δ * D ^ 2 ≤ δ * D ^ 5 := by gcongr
  have q5 : δ * D ^ 4 ≤ δ * D ^ 5 := by gcongr
  have q6 : 0 ≤ δ * |L0| * D ^ 5 := by positivity
  have q7 : 0 ≤ δ * D ^ 5 := by positivity
  refine ((abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left
    ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) _)).trans ?_
  linarith

/-- **[P5.V.1.L10.4.b2]** The exact kernel in units of `q⁻`. -/
theorem lK_form {x q X u m : ℝ} (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    ∃ σ, 0 < σ ∧ σ < x + X - x * u / q ∧ σ ^ 2 = (x + X - x * u / q) ^ 2 - 2 * x * lE x X u m / q ∧
      lK x q X u m = (X * (x + X) + (x * X * u - x * m ^ 2) / q) *
          Real.log ((x + X - x * u / q + σ) / (x + X - x * u / q - σ)) / σ ^ 3 +
        ((x + X - x * u / q) * ((m ^ 2 - 2 * X * u) / lE x X u m) - 2 * X) / σ ^ 2 := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  have hr : 0 < (lP' x q X m - lP x X u m) ^ 2 + lBb x q X u m := by positivity
  have s0 : 0 < lS x q X u m := Real.sqrt_pos.2 hr
  have s2 : lS x q X u m ^ 2 = (lP' x q X m - lP x X u m) ^ 2 + lBb x q X u m := Real.sq_sqrt hr.le
  have eP : lP x X u m + lP' x q X m = q * (x + X - x * u / q) := by unfold lP lP'; field_simp; ring
  have eA : X * (lP' x q X m - lP x X u m) = q * (X * (x + X) + (x * X * u - x * m ^ 2) / q) := by
    unfold lP lP'; field_simp; ring
  have eB : X * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) =
      x * q * ((x + X - x * u / q) * (m ^ 2 - 2 * X * u) - 2 * X * lE x X u m) := by
    have h1 : lBb x q X u m = 4 * lP x X u m * lP' x q X m - 2 * x * q * lE x X u m := by linarith
    have h2 : X * lP x X u m = x * (m ^ 2 - 2 * X * u) / 2 := by unfold lP; field_simp
    calc _ = 2 * (X * lP x X u m) * (lP x X u m + lP' x q X m) - 2 * x * q * X * lE x X u m := by rw [h1]; ring
      _ = _ := by rw [h2, eP]; ring
  have s3 : lS x q X u m ^ 2 = q ^ 2 * ((x + X - x * u / q) ^ 2 - 2 * x * lE x X u m / q) := by
    have h1 : lS x q X u m ^ 2 = (lP x X u m + lP' x q X m) ^ 2 - 2 * x * q * lE x X u m := by rw [s2, ← hD]; ring
    rw [h1, eP]; field_simp
  have hPp : 0 < x + X - x * u / q := by
    have : x * u / q < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx hu) hq
    linarith
  have σ2 : (lS x q X u m / q) ^ 2 = (x + X - x * u / q) ^ 2 - 2 * x * lE x X u m / q := by
    rw [div_pow, s3]; field_simp
  have σlt : lS x q X u m / q < x + X - x * u / q := by
    refine lt_of_pow_lt_pow_left₀ 2 hPp.le ?_
    rw [σ2]
    have : 0 < 2 * x * lE x X u m / q := by positivity
    linarith
  refine ⟨lS x q X u m / q, by positivity, σlt, σ2, ?_⟩
  unfold lK
  rw [hD, eP]
  set s := lS x q X u m
  have eS : s = q * (s / q) := by field_simp
  set σ := s / q
  have σ0 : 0 < σ := by positivity
  set Pb := x + X - x * u / q
  have hlog : (q * Pb + s) / (q * Pb - s) = (Pb + σ) / (Pb - σ) := by
    rw [eS, ← mul_add, ← mul_sub, mul_div_mul_left _ _ hq.ne']
  rw [hlog, eS]
  set L := Real.log ((Pb + σ) / (Pb - σ))
  have e1 : q ^ 2 * X * ((lP' x q X m - lP x X u m) / (q * σ) ^ 3 * L +
      2 * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) / ((q * σ) ^ 2 * (2 * x * q * lE x X u m))) =
      q ^ 2 * ((X * (lP' x q X m - lP x X u m)) / (q * σ) ^ 3 * L +
      2 * (X * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m))) / ((q * σ) ^ 2 * (2 * x * q * lE x X u m))) := by
    ring
  rw [e1, eA, eB]
  field_simp

end DISFact.NonVac
