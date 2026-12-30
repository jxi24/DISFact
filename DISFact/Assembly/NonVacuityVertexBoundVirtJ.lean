import DISFact.Assembly.NonVacuityVertexBoundVirtCoef

/-!
# [P5.V.1.X10] Bounds of the parameter integrals for `δ ≤ |ε| ≤ 1/16`

Every bound holds on both sides of `Re ε = 0`: the closed form [P5.V.1.X10.1] has its only pole at `ε = 0`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 1600000

/-- **[P5.V.1.X10.h27]** Small real powers. -/
theorem rpow_sixteenth {t q a : ℝ} (ht : 0 < t) (hq : 1 ≤ q) (htq : t ≤ 4 * q) (ha : |a| ≤ 1 / 16) :
    t ^ a ≤ 4 * q ^ (1 / 16 : ℝ) * (1 + (Real.sqrt t)⁻¹) := by
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  have hq0 : 0 < q := by linarith
  have q1 : 1 ≤ q ^ (1 / 16 : ℝ) := Real.one_le_rpow hq (by norm_num)
  have s0 : 0 ≤ (Real.sqrt t)⁻¹ := by positivity
  rcases le_total 1 t with h | h
  · have b1 : t ^ a ≤ t ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le h a2
    have b2 : t ^ (1 / 16 : ℝ) ≤ (4 * q) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow ht.le htq (by norm_num)
    have b3 : (4 : ℝ) ^ (1 / 16 : ℝ) ≤ 4 := by
      calc (4 : ℝ) ^ (1 / 16 : ℝ) ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    rw [Real.mul_rpow (by norm_num) hq0.le] at b2
    calc t ^ a ≤ 4 * q ^ (1 / 16 : ℝ) := (b1.trans b2).trans (by gcongr)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  · have b1 : t ^ a ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht h (by linarith)
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow] at b1
    nlinarith

/-- **[P5.V.1.X10.20] The bound of `J₀`, `J₁`, `J₂` and of the powers,** uniform for `δ ≤ |ε| ≤ 1/16`. -/
theorem vJ_bounds {d δ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q κ : ℝ) (ε : ℂ), d ≤ X → X ≤ 1 → 1 ≤ q →
    0 < κ → κ ≤ 4 * q → δ ≤ ‖ε‖ → ‖ε‖ ≤ 1 / 16 →
    (∀ j : Fin 3, ‖vJ κ (2 * X * q) j ε‖ ≤ C * (q ^ (1 / 16 : ℝ) / q * (1 + (Real.sqrt κ)⁻¹))) ∧
    ‖((2 * X * q : ℝ) : ℂ) ^ (-ε)‖ ≤ C * q ^ (1 / 16 : ℝ) := by
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = 4 * (1 + (Real.sqrt d)⁻¹) := ⟨_, rfl⟩
  have c00 : 4 ≤ c0 := by have : 0 ≤ (Real.sqrt d)⁻¹ := by positivity
                          linarith
  obtain ⟨D0, hD0⟩ : ∃ D0, D0 = c0 / d + (c0 + 4) / (d * δ) := ⟨_, rfl⟩
  have D00 : 0 ≤ D0 := by rw [hD0]; positivity
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = D0 + 2 * (c0 + 4 * D0) / d := ⟨_, rfl⟩
  have D10 : 0 ≤ D1 := by rw [hD1]; positivity
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = D0 + 2 * (c0 + 8 * D1) / d := ⟨_, rfl⟩
  have D20 : 0 ≤ D2 := by rw [hD2]; positivity
  refine ⟨D0 + D1 + D2 + c0, by positivity, fun X q κ ε h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  have hq : 0 < q := by linarith
  have hX : 0 < X := by linarith
  have hQ : 0 < 2 * X * q := by positivity
  have ha : |(-ε).re| ≤ 1 / 16 := by rw [neg_re, abs_neg]; exact (abs_re_le_norm ε).trans h7
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + (Real.sqrt κ)⁻¹ := ⟨_, rfl⟩
  have V1 : 1 ≤ V := by have : 0 ≤ (Real.sqrt κ)⁻¹ := by positivity
                        linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have Z1 : 1 ≤ Z := by rw [hZ]; exact Real.one_le_rpow h3 (by norm_num)
  rw [← hZ, ← hV]
  have hdq : d * q ≤ X * q := by gcongr
  have hdq0 : 0 < d * q := by positivity
  have sd : ∀ {t : ℝ}, d ≤ t → (Real.sqrt t)⁻¹ ≤ (Real.sqrt d)⁻¹ := fun {t} h =>
    inv_anti₀ (Real.sqrt_pos.2 hd) (Real.sqrt_le_sqrt h)
  have pQ : ∀ {t : ℝ}, d ≤ t → t ≤ 4 * q → ∀ a : ℝ, |a| ≤ 1 / 16 → t ^ a ≤ c0 * Z := fun {t} h h' a ha => by
    refine (rpow_sixteenth (hd.trans_le h) h3 h' ha).trans ?_
    rw [← hZ, hc0]
    have := sd h
    nlinarith
  have nQ : ‖((2 * X * q : ℝ) : ℂ) ^ (-ε)‖ ≤ c0 * Z := by
    rw [norm_cpow_eq_rpow_re_of_pos hQ]
    exact pQ (by nlinarith) (by nlinarith) _ ha
  have nκ : ‖(κ : ℂ) ^ (-ε)‖ ≤ 4 * Z * V := by
    rw [norm_cpow_eq_rpow_re_of_pos h4, hZ, hV]
    exact rpow_sixteenth h4 h3 h5 ha
  have big : ∀ {D : ℝ}, 0 ≤ D → D ≤ D0 + D1 + D2 + c0 → ∀ {z : ℂ}, ‖z‖ ≤ D * (Z / q * V) → ‖z‖ ≤ (D0 + D1 + D2 + c0) * (Z / q * V) :=
    fun _ h _ h' => h'.trans (by gcongr)
  refine ⟨?_, nQ.trans (by gcongr; linarith)⟩
  have hd0 : c0 / d ≤ D0 := by rw [hD0]; have : 0 ≤ (c0 + 4) / (d * δ) := by positivity
                               linarith
  have triv : 1 * (Z / q) ≤ Z / q * V := by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) V1
  rcases le_total (X * q) κ with hκ | hκ
  · -- large mass
    have hm : d * q ≤ min κ (2 * X * q) := le_min (hdq.trans hκ) (by nlinarith)
    have hs : (-1 - ε).re ≤ 0 := by
      have := (abs_le.1 ha).2; rw [neg_re] at this; simp; linarith
    have J : ∀ j : ℕ, ‖vJ κ (2 * X * q) j ε‖ ≤ D0 * (Z / q * V) := fun j => by
      have b := norm_paramInner_le h4 hQ (g := fun u : ℝ => (u : ℂ) ^ j) (G := 1) (fun v hv => by
        rw [norm_pow, norm_real, Real.norm_of_nonneg hv.1.le]; exact pow_le_one₀ hv.1.le hv.2.le) hs
      refine b.trans ?_
      rw [one_mul]
      refine (Real.rpow_le_rpow_of_nonpos hdq0 hm hs).trans ?_
      rw [show (-1 - ε).re = (-ε).re - 1 by simp; ring, Real.rpow_sub hdq0, Real.rpow_one]
      have b2 := pQ (t := d * q) (by nlinarith) (by nlinarith) _ ha
      calc (d * q) ^ (-ε).re / (d * q) ≤ c0 * Z / (d * q) := by gcongr
        _ = c0 / d * (1 * (Z / q)) := by field_simp
        _ ≤ _ := by gcongr
    intro j
    exact big D00 (by linarith) (J j)
  · -- small mass
    have hD : d * q ≤ 2 * X * q - κ := by nlinarith
    have hDp : 0 < 2 * X * q - κ := by linarith
    have nD : ‖((2 * X * q - κ : ℝ) : ℂ)‖ = 2 * X * q - κ := by rw [norm_real, Real.norm_of_nonneg hDp.le]
    have hdiv : ∀ {z : ℂ} {b : ℝ}, 0 ≤ b → ‖z‖ * (2 * X * q - κ) ≤ b * (Z * V) → ‖z‖ ≤ b / d * (Z / q * V) := fun {z b} hb h => by
      have h' : ‖z‖ * (d * q) ≤ b * (Z * V) := (mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans h
      rw [show b / d * (Z / q * V) = b * (Z * V) / (d * q) by field_simp, le_div_iff₀ hdq0]
      exact h'
    have J0 : ‖vJ κ (2 * X * q) 0 ε‖ ≤ D0 * (Z / q * V) := by
      have e := congrArg norm (vJ_zero h4 hQ ε)
      rw [norm_mul, norm_mul, norm_neg, nD] at e
      have b1 : ‖ε‖ * (2 * X * q - κ) * ‖vJ κ (2 * X * q) 0 ε‖ ≤ (c0 + 4) * (Z * V) := by
        rw [e]
        refine (norm_sub_le _ _).trans ?_
        have : c0 * Z ≤ c0 * (Z * V) := by gcongr; exact le_mul_of_one_le_right (by linarith) V1
        linarith
      have b2 : ‖vJ κ (2 * X * q) 0 ε‖ * (2 * X * q - κ) ≤ (c0 + 4) / δ * (Z * V) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        refine le_trans ?_ b1
        have := mul_le_mul_of_nonneg_left h6 (mul_nonneg (norm_nonneg (vJ κ (2 * X * q) 0 ε)) hDp.le)
        linarith
      refine (hdiv (by positivity) b2).trans ?_
      gcongr
      rw [hD0, div_div, mul_comm δ d]
      have : 0 ≤ c0 / d := by positivity
      linarith
    have step : ∀ (n : ℕ) (B : ℝ), n ≤ 1 → 0 ≤ B → ‖vJ κ (2 * X * q) n ε‖ ≤ B * (Z / q * V) →
        ‖vJ κ (2 * X * q) (n + 1) ε‖ ≤ 2 * (c0 + 4 * (n + 1) * B) / d * (Z / q * V) := fun n B hn hB hb => by
      have e := vJ_succ h4 hQ n ε
      have e' : ((n : ℂ) + 1 - ε) * ((2 * X * q - κ : ℝ) : ℂ) * vJ κ (2 * X * q) (n + 1) ε =
          ((2 * X * q : ℝ) : ℂ) ^ (-ε) - (n + 1) * κ * vJ κ (2 * X * q) n ε := by linear_combination e
      have b0 : (1 / 2 : ℝ) ≤ ‖(n : ℂ) + 1 - ε‖ := by
        have h := abs_re_le_norm ((n : ℂ) + 1 - ε)
        have h' : ((n : ℂ) + 1 - ε).re = n + 1 - ε.re := by simp
        rw [h'] at h
        have := (abs_le.1 ((abs_re_le_norm ε).trans h7)).2
        have h'' := le_abs_self ((n : ℝ) + 1 - ε.re)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have e2 := congrArg norm e'
      rw [norm_mul, norm_mul, nD] at e2
      have b1 : ‖((2 * X * q : ℝ) : ℂ) ^ (-ε) - (n + 1) * κ * vJ κ (2 * X * q) n ε‖ ≤ (c0 + 4 * (n + 1) * B) * (Z * V) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg h4.le, show ‖(n : ℂ) + 1‖ = n + 1 by
          rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]]
        have t1 : c0 * Z ≤ c0 * (Z * V) := by gcongr; exact le_mul_of_one_le_right (by linarith) V1
        have t2 : (n + 1) * κ * ‖vJ κ (2 * X * q) n ε‖ ≤ (n + 1) * (4 * q) * (B * (Z / q * V)) := by gcongr
        have t3 : (n + 1) * (4 * q) * (B * (Z / q * V)) = 4 * (n + 1) * B * (Z * V) := by field_simp
        linarith
      refine hdiv (by positivity) ?_
      have b2 := mul_le_mul_of_nonneg_right b0 (mul_nonneg hDp.le (norm_nonneg (vJ κ (2 * X * q) (n + 1) ε)))
      nlinarith
    have J1 : ‖vJ κ (2 * X * q) 1 ε‖ ≤ D1 * (Z / q * V) := by
      have h := step 0 D0 (by norm_num) D00 J0
      rw [zero_add] at h
      refine h.trans ?_
      gcongr
      rw [hD1]; push_cast
      rw [zero_add, mul_one]; linarith
    have J2 : ‖vJ κ (2 * X * q) 2 ε‖ ≤ D2 * (Z / q * V) := by
      have h := step 1 D1 le_rfl D10 J1
      refine h.trans ?_
      gcongr
      rw [hD2]; push_cast
      rw [show 4 * (1 + 1) * D1 = 8 * D1 by ring]; linarith
    intro j
    fin_cases j
    · exact big D00 (by linarith) J0
    · exact big D10 (by linarith) J1
    · exact big D20 (by linarith) J2

/-- **[P5.V.1.X10.21] The crude bound of the closed form.** -/
theorem vW_crude {d δ C0 : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X q κ T : ℝ) (ε : ℂ) (c : Fin 3 → Fin 3 → ℂ) (n : ℂ) (w : ℂ × ℂ), d ≤ X → X ≤ 1 → 1 ≤ q →
    0 < κ → κ ≤ 4 * q → 0 ≤ T → T ≤ 2 * q → δ ≤ ‖ε‖ → ‖ε‖ ≤ 1 / 16 → VBd C0 q c n w →
    ‖vW c n w ε κ (2 * X * q) T‖ ≤ C * (q * q ^ (1 / 16 : ℝ) * (1 + (Real.sqrt κ)⁻¹)) := by
  obtain ⟨C1, p1, h1⟩ := vJ_bounds hd hd1 hδ
  refine ⟨9 * C0 * C1 + 5 * C0 * C1 + C0 * C1, by positivity, fun X q κ T ε c n w a1 a2 a3 a4 a5 a6 a7 a8 a9 ⟨b1, b2, b3, b4⟩ => ?_⟩
  obtain ⟨hJ, hP⟩ := h1 X q κ ε a1 a2 a3 a4 a5 a8 a9
  have hq : 0 < q := by linarith
  have hX : 0 < X := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + (Real.sqrt κ)⁻¹ := ⟨_, rfl⟩
  have V1 : 1 ≤ V := by have : 0 ≤ (Real.sqrt κ)⁻¹ := by positivity
                        linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have Z1 : 1 ≤ Z := by rw [hZ]; exact Real.one_le_rpow a3 (by norm_num)
  rw [← hZ, ← hV] at hJ ⊢
  rw [← hZ] at hP
  have nT : ‖(T : ℂ) / 4‖ ≤ q / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg a6, Complex.norm_ofNat]; linarith
  have nκ : ‖(κ : ℂ)‖ ≤ 4 * q := by rwa [norm_real, Real.norm_of_nonneg a4.le]
  have nQ : ‖((2 * X * q : ℝ) : ℂ)‖ ≤ 2 * q := by rw [norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith
  have co : ∀ j : Fin 3, ‖-(1 - 2 * ε) * c 0 j + ε * (c 1 j + c 2 j / 2)‖ ≤ 3 * (C0 * q ^ 2) := fun j => by
    have n1 : ‖-(1 - 2 * ε)‖ ≤ 2 := by
      rw [norm_neg]; refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith
    have n2 : ‖c 1 j + c 2 j / 2‖ ≤ 2 * (C0 * q ^ 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, Complex.norm_ofNat]
      linarith [b1 1 j, b1 2 j, norm_nonneg (c 2 j)]
    have e0 : 0 ≤ C0 * q ^ 2 := by positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ 2 * (C0 * q ^ 2) + 1 / 16 * (2 * (C0 * q ^ 2)) := by gcongr; exact b1 0 j
      _ ≤ _ := by linarith
  have t1 : ∀ j : Fin 3, ‖(-(1 - 2 * ε) * c 0 j + ε * (c 1 j + c 2 j / 2)) * vJ κ (2 * X * q) j ε‖ ≤ 3 * (C0 * q ^ 2) * (C1 * (Z / q * V)) :=
    fun j => by rw [norm_mul]; gcongr; exacts [co j, hJ j]
  have t2 : ‖(T : ℂ) / 4 * n * (((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε))‖ ≤
      q / 2 * C0 * (10 * q * (C1 * (Z / q * V))) := by
    rw [norm_mul, norm_mul]
    have j0 := hJ 0
    have j1 := hJ 1
    simp only [Fin.val_zero, Fin.val_one] at j0 j1
    have s : ‖((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε)‖ ≤ 10 * q * (C1 * (Z / q * V)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ 2 * q * (C1 * (Z / q * V)) + 4 * q * (C1 * (Z / q * V) + C1 * (Z / q * V)) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add j0 j1)
        _ = _ := by ring
    gcongr
  have t3 : ‖(w.1 + w.2 / 2) / 2 * ((2 * X * q : ℝ) : ℂ) ^ (-ε)‖ ≤ C0 * q * (C1 * Z) := by
    rw [norm_mul]
    have s : ‖(w.1 + w.2 / 2) / 2‖ ≤ C0 * q := by
      rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg w.2]
    gcongr
  unfold vW
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => t1 j)) t2)) t3).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : 3 * (C0 * q ^ 2) * (C1 * (Z / q * V)) = 3 * C0 * C1 * (q * Z * V) := by field_simp
  have e2 : q / 2 * C0 * (10 * q * (C1 * (Z / q * V))) = 5 * C0 * C1 * (q * Z * V) := by field_simp; ring
  have e3 : C0 * q * (C1 * Z) ≤ C0 * C1 * (q * Z * V) := by
    calc C0 * q * (C1 * Z) = C0 * C1 * (q * Z) * 1 := by ring
      _ ≤ C0 * C1 * (q * Z) * V := by gcongr
      _ = _ := by ring
  rw [e1, e2]
  push_cast
  linarith

end DISFact.NonVac
