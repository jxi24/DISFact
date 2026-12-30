import DISFact.Assembly.NonVacuityVertexBoundVirtJ

/-!
# [P5.V.1.X10] The closed form minus its two regions at a fixed target leg

`u = -k⁻ > 0`, `T = k_T²`, `h = q⁻ - u`, `K = T/(2h)`, `κ = T + 2 (X + K) u`. For `S = 1 + u + T` small against `q⁻` the closed form is
the hard region (`Q^{-2ε}`) plus the region of the PDF (`(T + 2xu)^{-ε}`) up to `O(1/q⁻)`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 3200000

/-- **[P5.V.1.X10.d20]** The two regions at a fixed target leg, without `Γ(1+ε) B(1-ε, 1-ε)`. -/
noncomputable def vMz (x X q : ℝ) (ε : ℂ) (u T : ℝ) : ℂ :=
  (1 - ε) ^ 2 / (2 * ε ^ 2) * ((T + 2 * x * u : ℝ) : ℂ) ^ (-ε) -
    (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * ((2 * X * q : ℝ) : ℂ) ^ (-ε)

/-- **[P5.V.1.X10.d21]** The closed form in the variables `(k⁻, k_T)`, without the profile. -/
noncomputable def vP (c : Fin 3 → Fin 3 → ℂ) (n : ℂ) (w : ℂ × ℂ) (X q : ℝ) (ε : ℂ) (K h : ℝ) : ℂ :=
  vW c n w ε (2 * K * h - 2 * (X + K) * (h - q)) (2 * X * q) (2 * K * h) / (2 * h * ((X : ℂ) + K) ^ 2 * ε)

/-- **[P5.V.1.X10.h29]** Difference of two powers. -/
theorem cpow_sub_le {a b m S : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) (hS : 1 ≤ S) (ha' : a ≤ 4 * S) (hb' : b ≤ 4 * S) {ε : ℂ}
    (hε : ‖ε‖ ≤ 1 / 16) : ‖(a : ℂ) ^ (-ε) - (b : ℂ) ^ (-ε)‖ ≤ m⁻¹ * (4 * S * (1 + (Real.sqrt m)⁻¹)) * |a - b| := by
  have hr : |(-ε).re| ≤ 1 / 16 := by rw [neg_re, abs_neg]; exact (abs_re_le_norm ε).trans hε
  have hS' : S ^ (1 / 16 : ℝ) ≤ S := by
    calc S ^ (1 / 16 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
      _ = S := Real.rpow_one S
  have h := (convex_Icc m (4 * S)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ => (t : ℂ) ^ (-ε))
    (f' := fun t : ℝ => -ε * (t : ℂ) ^ (-ε - 1)) (C := m⁻¹ * (4 * S * (1 + (Real.sqrt m)⁻¹))) (x := b) (y := a) (fun t ht => by
      have ht0 : 0 < t := hm.trans_le ht.1
      have e := ((hasDerivAt_id (t : ℂ)).cpow_const (c := -ε) (ofReal_mem_slitPlane.2 ht0)).comp_ofReal
      refine HasDerivAt.hasDerivWithinAt (e.congr_deriv ?_)
      simp) (fun t ht => by
      have ht0 : 0 < t := hm.trans_le ht.1
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, Real.rpow_sub ht0, Real.rpow_one]
      have b1 := rpow_sixteenth ht0 hS ht.2 hr
      have b2 : (Real.sqrt t)⁻¹ ≤ (Real.sqrt m)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hm) (Real.sqrt_le_sqrt ht.1)
      have b3 : t ^ (-ε).re ≤ 4 * S * (1 + (Real.sqrt m)⁻¹) := b1.trans (by gcongr)
      have b4 : t⁻¹ ≤ m⁻¹ := inv_anti₀ hm ht.1
      calc ‖ε‖ * (t ^ (-ε).re / t) ≤ 1 * (4 * S * (1 + (Real.sqrt m)⁻¹) * m⁻¹) := by
            rw [div_eq_mul_inv]
            gcongr
            linarith
        _ = _ := by ring) ⟨hb, hb'⟩ ⟨ha, ha'⟩
  rwa [Real.norm_eq_abs] at h

/-- **[P5.V.1.X10.d22]** The kinematics at a fixed target leg. -/
structure VKin (d δ X q : ℝ) (ε : ℂ) (u T K h : ℝ) : Prop where
  hX : d ≤ X
  hq : 1 ≤ q
  hu : 0 < u
  hT : 0 ≤ T
  hK : 0 ≤ K
  hh : 0 < h
  eh : h = q - u
  eT : T = 2 * K * h
  h1 : X + K ≤ 1
  e1 : δ ≤ ‖ε‖
  e2 : ‖ε‖ ≤ 1 / 16

/-- **[P5.V.1.X10.h30]** Consequences: `κ = T + 2 (X + K) u` lies between `2 d u` and `4 q⁻`. -/
theorem VKin.facts {d δ X q u T K h : ℝ} {ε : ℂ} (H : VKin d δ X q ε u T K h) (hd : 0 < d) :
    2 * K * h - 2 * (X + K) * (h - q) = T + 2 * (X + K) * u ∧ 2 * d * u ≤ T + 2 * (X + K) * u ∧ T + 2 * (X + K) * u ≤ 4 * q ∧ T ≤ 2 * q ∧
      T ≤ 2 * h ∧ T + 2 * (X + K) * u ≤ 2 * (1 + u + T) ∧ (Real.sqrt (T + 2 * (X + K) * u))⁻¹ ≤ (Real.sqrt (2 * d))⁻¹ * (Real.sqrt u)⁻¹ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, -⟩ := H
  have k1 : K ≤ 1 := by linarith
  have t1 : T ≤ 2 * h := by rw [a8]; nlinarith
  have t2 : d * u ≤ (X + K) * u := by gcongr; linarith
  have t3 : (X + K) * u ≤ 1 * u := by gcongr
  have t4 : 2 * d * u ≤ T + 2 * (X + K) * u := by nlinarith
  refine ⟨by rw [a7, a8, a7]; ring, t4, by linarith, by linarith, t1, by linarith, ?_⟩
  rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt t4)

/-- **[P5.V.1.X10.22] The crude bound at a fixed target leg.** -/
theorem vP_crude {d δ C0 : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X q u T K h : ℝ) (ε : ℂ) (c : Fin 3 → Fin 3 → ℂ) (n : ℂ) (w : ℂ × ℂ), VKin d δ X q ε u T K h → VBd C0 q c n w →
      ‖vP c n w X q ε K h‖ ≤ C * (q ^ (1 / 16 : ℝ) * (q / h) * (1 + (Real.sqrt u)⁻¹)) := by
  obtain ⟨C1, p1, h1⟩ := vW_crude hd hd1 hδ hC
  refine ⟨C1 * (1 + (Real.sqrt (2 * d))⁻¹) / (2 * d ^ 2 * δ), by positivity, fun X q u T K h ε c n w H hB => ?_⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := H.facts hd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2⟩ := H
  have hq : 0 < q := by linarith
  have hX : 0 < X := by linarith
  have hκ : 0 < T + 2 * (X + K) * u := lt_of_lt_of_le (by positivity) f2
  have hW := h1 X q _ T ε c n w a1 (by linarith) a2 hκ f3 a4 f4 b1 b2 hB
  have hD : 2 * h * (d ^ 2 * δ) ≤ ‖2 * (h : ℂ) * ((X : ℂ) + K) ^ 2 * ε‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg a6.le, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity)]
    have : d ≤ X + K := by linarith
    rw [mul_assoc (2 * h)]
    gcongr
  have hD0 : 0 < 2 * h * (d ^ 2 * δ) := by positivity
  have s0 : 0 ≤ (Real.sqrt u)⁻¹ := by positivity
  have s1 : 0 ≤ (Real.sqrt (2 * d))⁻¹ := by positivity
  have hV : 1 + (Real.sqrt (T + 2 * (X + K) * u))⁻¹ ≤ (1 + (Real.sqrt (2 * d))⁻¹) * (1 + (Real.sqrt u)⁻¹) := by nlinarith
  unfold vP
  rw [f1, ← a8, norm_div]
  calc _ ≤ C1 * (q * q ^ (1 / 16 : ℝ) * ((1 + (Real.sqrt (2 * d))⁻¹) * (1 + (Real.sqrt u)⁻¹))) / (2 * h * (d ^ 2 * δ)) := by
        gcongr
        exact hW.trans (by gcongr)
    _ = _ := by field_simp

/-- **[P5.V.1.X10.h31]** The regions are bounded by `S V`, `S = 1 + u + T`, `V = 1 + u^{-1/2}`. -/
theorem vMz_bound {d δ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x X q u T : ℝ) (ε : ℂ), d ≤ x → x ≤ 1 →
    d ≤ X → X ≤ 1 → 1 ≤ q → 0 < u → 0 ≤ T → δ ≤ ‖ε‖ → ‖ε‖ ≤ 1 / 16 →
      ‖vMz x X q ε u T‖ ≤ C * (q ^ (1 / 16 : ℝ) * (1 + u + T) * (1 + (Real.sqrt u)⁻¹)) := by
  refine ⟨2 / δ ^ 2 * (4 * (1 + (Real.sqrt (2 * d))⁻¹)) + 2 / δ ^ 2 * (4 * (1 + (Real.sqrt (2 * d))⁻¹)), by positivity,
    fun x X q u T ε a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩
  have hx : 0 < x := by linarith
  have hX : 0 < X := by linarith
  have hq : 0 < q := by linarith
  have hr : |(-ε).re| ≤ 1 / 16 := by rw [neg_re, abs_neg]; exact (abs_re_le_norm ε).trans a9
  have s0 : 0 ≤ (Real.sqrt u)⁻¹ := by positivity
  have s1 : 0 ≤ (Real.sqrt (2 * d))⁻¹ := by positivity
  have Z1 : 1 ≤ q ^ (1 / 16 : ℝ) := Real.one_le_rpow a5 (by norm_num)
  have S1 : 1 ≤ 1 + u + T := by linarith
  have hκ : 2 * d * u ≤ T + 2 * x * u := by nlinarith [mul_le_mul_of_nonneg_right a1 a6.le]
  have hκ0 : 0 < T + 2 * x * u := lt_of_lt_of_le (by positivity) hκ
  have i1 : (Real.sqrt (T + 2 * x * u))⁻¹ ≤ (Real.sqrt (2 * d))⁻¹ * (Real.sqrt u)⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hκ)
  have i2 : (Real.sqrt (2 * X * q))⁻¹ ≤ (Real.sqrt (2 * d))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt (by nlinarith))
  have hS' : (1 + u + T) ^ (1 / 16 : ℝ) ≤ 1 + u + T := by
    calc (1 + u + T) ^ (1 / 16 : ℝ) ≤ (1 + u + T) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le S1 (by norm_num)
      _ = _ := Real.rpow_one _
  have p1 : ‖((T + 2 * x * u : ℝ) : ℂ) ^ (-ε)‖ ≤ 4 * (1 + (Real.sqrt (2 * d))⁻¹) * (q ^ (1 / 16 : ℝ) * (1 + u + T) * (1 + (Real.sqrt u)⁻¹)) := by
    rw [norm_cpow_eq_rpow_re_of_pos hκ0]
    refine (rpow_sixteenth hκ0 S1 (by nlinarith) hr).trans ?_
    calc _ ≤ 4 * (1 + u + T) * ((1 + (Real.sqrt (2 * d))⁻¹) * (1 + (Real.sqrt u)⁻¹)) := by
          gcongr
          nlinarith
      _ = 4 * (1 + (Real.sqrt (2 * d))⁻¹) * (1 * (1 + u + T) * (1 + (Real.sqrt u)⁻¹)) := by ring
      _ ≤ _ := by gcongr
  have p2 : ‖((2 * X * q : ℝ) : ℂ) ^ (-ε)‖ ≤ 4 * (1 + (Real.sqrt (2 * d))⁻¹) * (q ^ (1 / 16 : ℝ) * (1 + u + T) * (1 + (Real.sqrt u)⁻¹)) := by
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]
    refine (rpow_sixteenth (by positivity) a5 (by nlinarith) hr).trans ?_
    calc _ ≤ 4 * (1 + (Real.sqrt (2 * d))⁻¹) * (q ^ (1 / 16 : ℝ) * 1 * 1) := by
          rw [mul_one, mul_one, mul_right_comm]; gcongr
      _ ≤ _ := by gcongr; linarith
  have n1 : ‖1 - ε‖ ≤ 17 / 16 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hδ2 : δ ^ 2 ≤ ‖ε‖ ^ 2 := by gcongr
  have c1 : ‖(1 - ε) ^ 2 / (2 * ε ^ 2)‖ ≤ 2 / δ ^ 2 := by
    rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_ofNat]
    have : ‖1 - ε‖ ^ 2 ≤ (17 / 16) ^ 2 := by gcongr
    exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith [sq_nonneg ‖ε‖])
  have c2 : ‖(1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2)‖ ≤ 2 / δ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have n2 : ‖2 - ε + 2 * ε ^ 2‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
      have := norm_sub_le (2 : ℂ) ε
      rw [Complex.norm_ofNat] at this
      nlinarith [norm_nonneg ε]
    have : ‖1 - ε‖ * ‖2 - ε + 2 * ε ^ 2‖ ≤ 17 / 16 * 3 := by gcongr
    have p0 : 0 < ‖ε‖ := hδ.trans_le a8
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 17 / 16 * 3 * ‖ε‖ ^ 2 := by gcongr
      _ ≤ _ := by linarith [sq_nonneg ‖ε‖]
  unfold vMz
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul c1 p1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  · exact (mul_le_mul c2 p2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

end DISFact.NonVac
