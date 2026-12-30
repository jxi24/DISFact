import DISFact.Assembly.GenericVertexVirtWt

/-!
# [P5.G.v] The vertex virtual cut minus its regions at a fixed target leg, for a general density

The exact leg has `k⁺ = X + K⁺` with `K⁺ = k_T²/(2 K⁻)`, the region has `k⁺ = x`. For `S = 1 + |k⁻| + k_T² ≤ c q⁻` both lie at a fixed
distance from `0` and `1`, and the clause `holder` of H3 (joint in all components, with decay) controls the shift. For larger `S`
no difference is taken: the decay bound of H3 with `2 N₀ > 3` holds up to `k⁺ = P⁺`. So no Hölder constant near `k⁺ = P⁺` is needed.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 3200000

/-- **[P5.G.v.d12] Hölder continuity in `k⁺` inside the support,** with decay: the clause `holder` of H3 for one quark pair, in units
`P⁺ = m = 1`. Nothing is said about the constant when the margin `δ` goes to `0`. -/
def GenShift (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (β : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, ∀ kp kp' u v, δ ≤ kp → kp ≤ 1 - δ → δ ≤ kp' → kp' ≤ 1 - δ →
    ‖G kp u v - G kp' u v‖ ≤ C * |kp - kp'| ^ β *
      (((1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N)) ^ 2 + ((1 + (|2 * kp' * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N)) ^ 2)

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M β : ℝ}

/-- **[P5.G.v.17]** The decay weight of H3 against the scale `S`, for `k⁺ ≥ d`. -/
theorem decay_gS {d N : ℝ} (hd : 0 < d) (hN : 0 ≤ N) {kp u : ℝ} (v : EuclideanSpace ℝ (Fin 2)) (hk : d ≤ kp) :
    ((1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2)) ^ (-N)) ^ 2 ≤ (1 + 1 / d) ^ (2 * N) * gS u (‖v‖ ^ 2) ^ (-(2 * N)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + (|2 * kp * u - ‖v‖ ^ 2| + ‖v‖ ^ 2) := ⟨_, rfl⟩
  have hT : 0 ≤ ‖v‖ ^ 2 := by positivity
  have w1 : 1 ≤ w := by rw [hw]; linarith [abs_nonneg (2 * kp * u - ‖v‖ ^ 2)]
  have hk0 : 0 < kp := by linarith
  have h1 : 2 * kp * |u| ≤ w := by
    have := abs_sub_abs_le_abs_sub (2 * kp * u) (‖v‖ ^ 2)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * kp), abs_of_nonneg hT] at this
    rw [hw]; linarith
  have h2 : |u| ≤ 1 / d * w := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd]
    nlinarith [abs_nonneg u, mul_le_mul_of_nonneg_right hk (abs_nonneg u)]
  have hS : gS u (‖v‖ ^ 2) ≤ (1 + 1 / d) * w := by
    unfold gS; have : 1 + ‖v‖ ^ 2 ≤ w := by rw [hw]; linarith [abs_nonneg (2 * kp * u - ‖v‖ ^ 2)]
    linarith
  have S0 : 0 < gS u (‖v‖ ^ 2) := by unfold gS; positivity
  have L0 : 0 < 1 + 1 / d := by positivity
  rw [← hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have e : -N * ((2 : ℕ) : ℝ) = -(2 * N) := by push_cast; ring
  rw [e]
  have h3 : w ^ (-(2 * N)) ≤ (gS u (‖v‖ ^ 2) / (1 + 1 / d)) ^ (-(2 * N)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ L0]; linarith) (by linarith)
  refine h3.trans (le_of_eq ?_)
  rw [Real.div_rpow S0.le L0.le, Real.rpow_neg L0.le (2 * N), div_inv_eq_mul, mul_comm]

/-- **[P5.G.v.18] What the bound uses of the density,** in terms of `S`: decay `S^{-3}` up to `k⁺ = 1`, any decay inside, and the shift
in `k⁺` inside. -/
theorem dens_S (hG : GenDens G α M) (hs : GenShift G β) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧
    (∀ kp u v, d ≤ kp → ‖G kp u v‖ ≤ C * gS u (‖v‖ ^ 2) ^ (-3 : ℝ)) ∧
    (∀ kp u v, d ≤ kp → kp ≤ 1 - d → ‖G kp u v‖ ≤ C * gS u (‖v‖ ^ 2) ^ (-5 : ℝ)) ∧
    ∀ kp kp' u v, d ≤ kp → kp ≤ 1 - d → d ≤ kp' → kp' ≤ 1 - d → ‖G kp u v - G kp' u v‖ ≤ C * |kp - kp'| ^ β * gS u (‖v‖ ^ 2) ^ (-5 : ℝ) := by
  obtain ⟨η, N₀, -, h1, h2, hin, A, hA⟩ := hG.decay
  obtain ⟨B, hB⟩ := hin d hd (5 / 2)
  obtain ⟨D, hD⟩ := hs.2.2 d hd (5 / 2)
  have L0 : 0 < 1 + 1 / d := by positivity
  have hpre : ∀ {kp : ℝ} {z : ℝ}, d ≤ kp → 0 ≤ z → z ≤ ((d ^ (1 - η)) ^ 2)⁻¹ * ((kp ^ (1 - η)) ^ 2 * z) := fun {kp z} hk hz => by
    have h3 : d ^ (1 - η) ≤ kp ^ (1 - η) := Real.rpow_le_rpow hd.le hk (by linarith)
    have h4 : 0 < d ^ (1 - η) := Real.rpow_pos_of_pos hd _
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    gcongr
  obtain ⟨P, hP⟩ : ∃ P, P = ((d ^ (1 - η)) ^ 2)⁻¹ := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  have S1 : ∀ (u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), 1 ≤ gS u (‖v‖ ^ 2) := fun u v => by
    unfold gS; nlinarith [abs_nonneg u, sq_nonneg ‖v‖]
  refine ⟨P * (|A| * (1 + 1 / d) ^ (2 * N₀)) + P * (|B| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) + 2 * (|D| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)),
    by positivity, fun kp u v hk => ?_, fun kp u v hk hk1 => ?_, fun kp kp' u v hk hk1 hk' hk1' => ?_⟩
  · have S0 := S1 u v
    have p1 : gS u (‖v‖ ^ 2) ^ (-(2 * N₀)) ≤ gS u (‖v‖ ^ 2) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le S0 (by linarith)
    have w := (decay_gS hd (by linarith : 0 ≤ N₀) (u := u) v hk).trans (mul_le_mul_of_nonneg_left p1 (by positivity))
    have q0 : 0 ≤ gS u (‖v‖ ^ 2) ^ (-3 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc _ ≤ P * ((kp ^ (1 - η)) ^ 2 * ‖G kp u v‖) := by rw [hP]; exact hpre hk (norm_nonneg _)
      _ ≤ P * (|A| * ((1 + 1 / d) ^ (2 * N₀) * gS u (‖v‖ ^ 2) ^ (-3 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ P0
          exact (hA kp u v (by linarith)).trans (mul_le_mul (le_abs_self A) w (by positivity) (abs_nonneg A))
      _ = P * (|A| * (1 + 1 / d) ^ (2 * N₀)) * gS u (‖v‖ ^ 2) ^ (-3 : ℝ) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ q0
          have : 0 ≤ P * (|B| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) + 2 * (|D| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) := by positivity
          linarith
  · have S0 := S1 u v
    have w := decay_gS hd (by norm_num : (0 : ℝ) ≤ 5 / 2) (u := u) v hk
    rw [show (-(2 * (5 / 2)) : ℝ) = -5 by norm_num] at w
    have q0 : 0 ≤ gS u (‖v‖ ^ 2) ^ (-5 : ℝ) := Real.rpow_nonneg (by linarith) _
    calc _ ≤ P * ((kp ^ (1 - η)) ^ 2 * ‖G kp u v‖) := by rw [hP]; exact hpre hk (norm_nonneg _)
      _ ≤ P * (|B| * ((1 + 1 / d) ^ (2 * (5 / 2) : ℝ) * gS u (‖v‖ ^ 2) ^ (-5 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ P0
          exact (hB kp u v (by linarith) hk1).trans (mul_le_mul (le_abs_self B) w (by positivity) (abs_nonneg B))
      _ = P * (|B| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) * gS u (‖v‖ ^ 2) ^ (-5 : ℝ) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ q0
          have : 0 ≤ P * (|A| * (1 + 1 / d) ^ (2 * N₀)) + 2 * (|D| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) := by positivity
          linarith
  · have S0 := S1 u v
    have w := decay_gS hd (by norm_num : (0 : ℝ) ≤ 5 / 2) (u := u) v hk
    have w' := decay_gS hd (by norm_num : (0 : ℝ) ≤ 5 / 2) (u := u) v hk'
    rw [show (-(2 * (5 / 2)) : ℝ) = -5 by norm_num] at w w'
    have q0 : 0 ≤ gS u (‖v‖ ^ 2) ^ (-5 : ℝ) := Real.rpow_nonneg (by linarith) _
    have r0 : 0 ≤ |kp - kp'| ^ β := by positivity
    calc _ ≤ |D| * |kp - kp'| ^ β * ((1 + 1 / d) ^ (2 * (5 / 2) : ℝ) * gS u (‖v‖ ^ 2) ^ (-5 : ℝ) +
          (1 + 1 / d) ^ (2 * (5 / 2) : ℝ) * gS u (‖v‖ ^ 2) ^ (-5 : ℝ)) := by
          refine (hD kp kp' u v hk hk1 hk' hk1').trans (mul_le_mul ?_ (add_le_add w w') (by positivity) (by positivity))
          gcongr; exact le_abs_self D
      _ = 2 * (|D| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) * (|kp - kp'| ^ β * gS u (‖v‖ ^ 2) ^ (-5 : ℝ)) := by ring
      _ ≤ (P * (|A| * (1 + 1 / d) ^ (2 * N₀)) + P * (|B| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) + 2 * (|D| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ))) *
          (|kp - kp'| ^ β * gS u (‖v‖ ^ 2) ^ (-5 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ P * (|A| * (1 + 1 / d) ^ (2 * N₀)) + P * (|B| * (1 + 1 / d) ^ (2 * (5 / 2) : ℝ)) := by positivity
          linarith
      _ = _ := by ring

/-! ### The two regions as functions of the virtuality -/

/-- **[P5.G.v.19]** `gV ≤ 2 gU`, also with an extra factor `κ^{-1/4}`. -/
theorem gV_le {κ : ℝ} (hκ : 0 < κ) : gV κ ≤ 2 * gU κ ∧ gV κ * κ ^ (-(1 / 4) : ℝ) ≤ 2 * gU κ := by
  have e : (Real.sqrt κ)⁻¹ = κ ^ (-(1 / 2) : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hκ.le]
  have p := Real.rpow_nonneg hκ.le (-(3 / 4) : ℝ)
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ 3 / 4 → κ ^ (-a) ≤ 1 + κ ^ (-(3 / 4) : ℝ) := fun a h0 h1 => by
    rcases le_total 1 κ with h | h
    · linarith [Real.rpow_le_one_of_one_le_of_nonpos h (by linarith : -a ≤ 0)]
    · linarith [Real.rpow_le_rpow_of_exponent_ge hκ h (by linarith : (-(3 / 4) : ℝ) ≤ -a)]
  unfold gV gU
  rw [e, ite_eq_left hκ]
  refine ⟨by linarith [key (1 / 2) (by norm_num) (by norm_num)], ?_⟩
  rw [add_mul, one_mul, ← Real.rpow_add hκ, show (-(1 / 2) : ℝ) + -(1 / 4) = -(3 / 4) by norm_num]
  linarith [key (1 / 4) (by norm_num) (by norm_num)]

/-- **[P5.G.v.20] The regions grow at most like `(q⁻)^r`** for `|ε| ≤ r`, with `r` as small as wanted. -/
theorem gM_bound {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q κ S r : ℝ) (ε : ℂ), d ≤ X → X ≤ 1 → 1 ≤ q →
    0 < κ → κ ≤ 4 * S → 1 ≤ S → δ ≤ ‖ε‖ → ‖ε‖ ≤ r → r ≤ 1 / 16 → ‖gM X q ε κ‖ ≤ C * (q ^ r * S * gV κ) := by
  refine ⟨2 / δ ^ 2 * 4 + 2 / δ ^ 2 * (2 + 1 / d), by positivity, fun X q κ S r ε a1 a2 a3 a4 a5 a6 a7 a8 a9 => ?_⟩
  have hX : 0 < X := by linarith
  have hq : 0 < q := by linarith
  have r0 : 0 ≤ r := (norm_nonneg _).trans a8
  have hr : |(-ε).re| ≤ r := by rw [neg_re, abs_neg]; exact (abs_re_le_norm ε).trans a8
  have qr : 1 ≤ q ^ r := Real.one_le_rpow a3 r0
  have V1 : 1 ≤ gV κ := by unfold gV; linarith [inv_nonneg.2 (Real.sqrt_nonneg κ)]
  have hδ2 : δ ^ 2 ≤ ‖ε‖ ^ 2 := by gcongr
  have n1 : ‖1 - ε‖ ≤ 17 / 16 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have c1 : ‖(1 - ε) ^ 2 / (2 * ε ^ 2)‖ ≤ 2 / δ ^ 2 := by
    rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_ofNat]
    have : ‖1 - ε‖ ^ 2 ≤ (17 / 16) ^ 2 := by gcongr
    exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith [sq_nonneg ‖ε‖])
  have c2 : ‖(1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2)‖ ≤ 2 / δ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    have t : ‖2 - ε + 2 * ε ^ 2‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      have t1 := norm_sub_le (2 : ℂ) ε
      rw [Complex.norm_ofNat] at t1
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
      nlinarith [norm_nonneg ε]
    have t' : ‖1 - ε‖ * ‖2 - ε + 2 * ε ^ 2‖ ≤ 17 / 16 * 3 := by gcongr
    refine (div_le_div₀ (c := 4) (d := 2 * δ ^ 2) (by norm_num) (by linarith) (by positivity) (by linarith [sq_nonneg ‖ε‖])).trans
      (le_of_eq ?_)
    field_simp; norm_num
  have p1 : ‖(κ : ℂ) ^ (-ε)‖ ≤ 4 * (q ^ r * S * gV κ) := by
    rw [norm_cpow_eq_rpow_re_of_pos a4]
    refine (rpow_sixteenth a4 a6 a5 (hr.trans a9)).trans ?_
    have hS' : S ^ (1 / 16 : ℝ) ≤ S := by
      calc _ ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le a6 (by norm_num)
        _ = _ := Real.rpow_one _
    rw [← gV]
    calc _ ≤ 4 * S * gV κ := by gcongr
      _ = 4 * (1 * S * gV κ) := by ring
      _ ≤ _ := by gcongr
  have p2 : ‖((2 * X * q : ℝ) : ℂ) ^ (-ε)‖ ≤ (2 + 1 / d) * (q ^ r * S * gV κ) := by
    have h0 : 0 < 2 * X * q := by positivity
    rw [norm_cpow_eq_rpow_re_of_pos h0]
    obtain ⟨b1, b2⟩ := abs_le.1 hr
    have h1 : (2 * X * q) ^ (-ε).re ≤ (2 + 1 / d) * q ^ r := by
      have i1 : 0 < 1 / d := by positivity
      rcases le_total 1 (2 * X * q) with h | h
      · calc _ ≤ (2 * X * q) ^ r := Real.rpow_le_rpow_of_exponent_le h b2
          _ ≤ (2 * q) ^ r := Real.rpow_le_rpow h0.le (by nlinarith) r0
          _ = 2 ^ r * q ^ r := Real.mul_rpow zero_le_two hq.le
          _ ≤ (2 + 1 / d) * q ^ r := by
              gcongr
              calc (2 : ℝ) ^ r ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                _ ≤ _ := by rw [Real.rpow_one]; linarith
      · calc _ ≤ (2 * X * q) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h (by linarith)
          _ = (2 * X * q)⁻¹ := Real.rpow_neg_one _
          _ ≤ d⁻¹ := inv_anti₀ hd (by nlinarith)
          _ = 1 / d * 1 := by rw [one_div, mul_one]
          _ ≤ (2 + 1 / d) * q ^ r := by gcongr; linarith
    refine h1.trans ?_
    calc _ = (2 + 1 / d) * (q ^ r * 1 * 1) := by ring
      _ ≤ _ := by gcongr
  unfold gM
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ 2 / δ ^ 2 * (4 * (q ^ r * S * gV κ)) + 2 / δ ^ 2 * ((2 + 1 / d) * (q ^ r * S * gV κ)) := by gcongr
    _ = _ := by ring

/-- **[P5.G.v.21] The shift of the virtuality,** also when one of the two virtualities is small: a quarter power of the difference, and the
integrable singularity `κ^{-3/4}`. -/
theorem gM_sub {δ : ℝ} (hδ : 0 < δ) (X q : ℝ) {κ κ' S : ℝ} {ε : ℂ} (h0 : 0 < κ) (h0' : 0 < κ') (h1 : κ ≤ 4 * S)
    (h1' : κ' ≤ 4 * S) (hS : 1 ≤ S) (e1 : δ ≤ ‖ε‖) (e2 : ‖ε‖ ≤ 1 / 16) :
    ‖gM X q ε κ - gM X q ε κ'‖ ≤ 32 / δ ^ 2 * (S * |κ - κ'| ^ (1 / 4 : ℝ) * (gU κ + gU κ')) := by
  have hδ2 : δ ^ 2 ≤ ‖ε‖ ^ 2 := by gcongr
  have n1 : ‖1 - ε‖ ≤ 17 / 16 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have c1 : ‖(1 - ε) ^ 2 / (2 * ε ^ 2)‖ ≤ 2 / δ ^ 2 := by
    rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_ofNat]
    have : ‖1 - ε‖ ^ 2 ≤ (17 / 16) ^ 2 := by gcongr
    exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by linarith [sq_nonneg ‖ε‖])
  obtain ⟨m, hm⟩ : ∃ m, m = min κ κ' := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact lt_min h0 h0'
  have mU : gU m ≤ gU κ + gU κ' := by
    have := (gWeights_nonneg.1 κ).1
    have := (gWeights_nonneg.1 κ').1
    rcases min_choice κ κ' with h | h <;> rw [hm, h] <;> linarith
  have hr : |(-ε).re| ≤ 1 / 16 := by rw [neg_re, abs_neg]; exact (abs_re_le_norm ε).trans e2
  have V1 : 1 ≤ gV m := by unfold gV; linarith [inv_nonneg.2 (Real.sqrt_nonneg m)]
  have hS' : S ^ (1 / 16 : ℝ) ≤ S := by
    calc _ ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
      _ = _ := Real.rpow_one _
  have tr : ∀ t, m ≤ t → t ≤ 4 * S → ‖(t : ℂ) ^ (-ε)‖ ≤ 4 * S * gV m := fun t ht ht' => by
    have t0 := m0.trans_le ht
    rw [norm_cpow_eq_rpow_re_of_pos t0]
    refine (rpow_sixteenth t0 hS ht' hr).trans ?_
    have : (Real.sqrt t)⁻¹ ≤ (Real.sqrt m)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 m0) (Real.sqrt_le_sqrt ht)
    unfold gV
    gcongr
  have mκ : m ≤ κ := by rw [hm]; exact min_le_left _ _
  have mκ' : m ≤ κ' := by rw [hm]; exact min_le_right _ _
  have b1 : ‖(κ : ℂ) ^ (-ε) - (κ' : ℂ) ^ (-ε)‖ ≤ 8 * S * gV m :=
    (norm_sub_le _ _).trans (by linarith [tr κ mκ h1, tr κ' mκ' h1'])
  have b2 : ‖(κ : ℂ) ^ (-ε) - (κ' : ℂ) ^ (-ε)‖ ≤ 8 * S * gV m * (m⁻¹ * |κ - κ'|) := by
    refine (cpow_sub_le m0 mκ mκ' hS h1 h1' e2).trans ?_
    rw [← gV]
    have : 0 ≤ m⁻¹ * (4 * S * gV m) * |κ - κ'| := by positivity
    linarith
  have b3 := le_interp (norm_nonneg _) b1 b2 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have B0 : 0 < 8 * S * gV m := by positivity
  have b4 : ‖(κ : ℂ) ^ (-ε) - (κ' : ℂ) ^ (-ε)‖ ≤ 16 * S * |κ - κ'| ^ (1 / 4 : ℝ) * gU m := by
    refine b3.trans ?_
    rw [Real.mul_rpow B0.le (by positivity), ← mul_assoc, ← Real.rpow_add B0, sub_add_cancel, Real.rpow_one,
      Real.mul_rpow (by positivity) (abs_nonneg _), Real.inv_rpow m0.le, ← Real.rpow_neg m0.le]
    have := (gV_le m0).2
    calc _ = 8 * S * |κ - κ'| ^ (1 / 4 : ℝ) * (gV m * m ^ (-(1 / 4) : ℝ)) := by ring
      _ ≤ 8 * S * |κ - κ'| ^ (1 / 4 : ℝ) * (2 * gU m) := by gcongr
      _ = _ := by ring
  have e : gM X q ε κ - gM X q ε κ' = (1 - ε) ^ 2 / (2 * ε ^ 2) * ((κ : ℂ) ^ (-ε) - (κ' : ℂ) ^ (-ε)) := by unfold gM; ring
  rw [e, norm_mul]
  calc _ ≤ 2 / δ ^ 2 * (16 * S * |κ - κ'| ^ (1 / 4 : ℝ) * (gU κ + gU κ')) := by gcongr; exact b4.trans (by gcongr)
    _ = _ := by ring

end DISFact.NonVac
