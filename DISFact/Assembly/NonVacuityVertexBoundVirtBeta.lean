import DISFact.Assembly.NonVacuityVertexBoundVirtNumB

/-!
# [P5.V.1.X10] The integral over the simplex

The bracket is `a (1 - a) (u Q² + (1 - u) κ)`, so the `a` integral is a Beta function. It contains the jet pole.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory

set_option maxHeartbeats 1600000

/-- **[P5.V.1.X10.d13]** `B(1-ε, 1-ε) = Γ(1-ε)² / Γ(2-2ε)`. -/
noncomputable def vB (ε : ℂ) : ℂ := Gamma (1 - ε) ^ 2 / Gamma (2 - 2 * ε)

/-- **[P5.V.1.X10.h16]** The Beta functions that occur. -/
theorem vB_values {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) (hre : ε.re < 0) :
    betaIntegral (-ε) (1 - ε) = -(1 - 2 * ε) / ε * vB ε ∧ betaIntegral (1 - ε) (1 - ε) = vB ε ∧ betaIntegral (2 - ε) (1 - ε) = vB ε / 2 ∧
      betaIntegral (1 - ε) (2 - ε) = vB ε / 2 := by
  have a1 : 0 < (1 - ε).re := by simp; linarith
  have a2 : 0 < (2 - ε).re := by simp; linarith
  have a0 : 0 < (-ε).re := by simp; linarith
  have g : ∀ {s : ℂ}, 0 < s.re → Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos
  have hn : (1 - 2 * ε : ℂ) ≠ 0 := fun h => by
    have : ε = 1 / 2 := by linear_combination -h / 2
    rw [this] at hre; norm_num at hre
  have hn2 : (1 - ε : ℂ) ≠ 0 := fun h => by rw [h] at a1; simp at a1
  have e1 : Gamma (2 - 2 * ε) = (1 - 2 * ε) * Gamma (1 - 2 * ε) := by
    rw [show (2 - 2 * ε : ℂ) = 1 - 2 * ε + 1 by ring, Gamma_add_one _ hn]
  have e2 : Gamma (3 - 2 * ε) = (2 - 2 * ε) * Gamma (2 - 2 * ε) := by
    rw [show (3 - 2 * ε : ℂ) = 2 - 2 * ε + 1 by ring, Gamma_add_one _ (by rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; simp [hn2])]
  have e3 : Gamma (1 - ε) = -ε * Gamma (-ε) := by rw [show (1 - ε : ℂ) = -ε + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 h0)]
  have e4 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by rw [show (2 - ε : ℂ) = 1 - ε + 1 by ring, Gamma_add_one _ hn2]
  have n1 : Gamma (1 - 2 * ε) ≠ 0 := g (by simp; linarith)
  have n2 : Gamma (2 - 2 * ε) ≠ 0 := g (by simp; linarith)
  have b1 := Gamma_mul_Gamma_eq_betaIntegral a0 a1
  have b2 := Gamma_mul_Gamma_eq_betaIntegral a1 a1
  have b3 := Gamma_mul_Gamma_eq_betaIntegral a2 a1
  have b4 := Gamma_mul_Gamma_eq_betaIntegral a1 a2
  rw [show (-ε + (1 - ε) : ℂ) = 1 - 2 * ε by ring] at b1
  rw [show (1 - ε + (1 - ε) : ℂ) = 2 - 2 * ε by ring] at b2
  rw [show (2 - ε + (1 - ε) : ℂ) = 3 - 2 * ε by ring, e2, e4] at b3
  rw [show (1 - ε + (2 - ε) : ℂ) = 3 - 2 * ε by ring, e2, e4] at b4
  have hb : ∀ {z : ℂ}, (1 - ε) * Gamma (1 - ε) ^ 2 = (2 - 2 * ε) * Gamma (2 - 2 * ε) * z → z = vB ε / 2 := fun {z} h => by
    unfold vB
    rw [div_div, eq_div_iff (mul_ne_zero n2 two_ne_zero)]
    exact mul_left_cancel₀ hn2 (by linear_combination -h)
  refine ⟨?_, ?_, hb (by linear_combination b3), hb (by linear_combination b4)⟩
  · unfold vB
    rw [e1, eq_comm, div_mul_div_comm, div_eq_iff (mul_ne_zero h0 (mul_ne_zero hn n1))]
    rw [e3] at b1 ⊢
    linear_combination ε * (1 - 2 * ε) * b1
  · unfold vB
    rw [eq_div_iff n2]; linear_combination -b2

section
variable {κ Q2 : ℝ}

/-- **[P5.V.1.X10.7]** One monomial of the numerator over the simplex. -/
theorem simplex_monomial (hκ : 0 < κ) (hQ : 0 < Q2) {s : ℂ} (hs : -1 < s.re) (i j : ℕ) :
    IntegrableOn (fun r : ℝ × ℝ => ((1 - r.1 : ℝ) : ℂ) * ((r.1 : ℂ) ^ i * (r.2 : ℂ) ^ j * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ s)) vSq ∧
    ∫ r in vSq, ((1 - r.1 : ℝ) : ℂ) * ((r.1 : ℂ) ^ i * (r.2 : ℂ) ^ j * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ s) =
      betaIntegral (i + 1 + s) (2 + s) * ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ j * ((virtM κ Q2 u : ℝ) : ℂ) ^ s := by
  have hi : 0 < (i + 1 + s : ℂ).re := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp; linarith
  have hc := betaIntegral_convergent hi (v := 2 + s) (by simp; linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hc
  have hv := virtM_int hκ hQ j s
  have e : EqOn (fun r : ℝ × ℝ => ((r.1 : ℂ) ^ ((i + 1 + s : ℂ) - 1) * (1 - (r.1 : ℂ)) ^ ((2 + s : ℂ) - 1)) *
      ((r.2 : ℂ) ^ j * ((virtM κ Q2 r.2 : ℝ) : ℂ) ^ s))
      (fun r => ((1 - r.1 : ℝ) : ℂ) * ((r.1 : ℂ) ^ i * (r.2 : ℂ) ^ j * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ s)) vSq := by
    rintro ⟨y, v⟩ ⟨hy, hu⟩
    have hy1 : 0 < 1 - y := sub_pos.2 hy.2
    have hM := virtM_pos hκ hQ ⟨hu.1.le, hu.2.le⟩
    have e1 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    have e2 : (1 - y : ℂ) ≠ 0 := by exact_mod_cast hy1.ne'
    dsimp only
    rw [virtDelta_eq, ofReal_mul, mul_cpow_ofReal_nonneg (mul_pos hy.1 hy1).le hM.le, ofReal_mul,
      mul_cpow_ofReal_nonneg hy.1.le hy1.le, show (i + 1 + s : ℂ) - 1 = s + i by ring,
      show (2 + s : ℂ) - 1 = s + 1 by ring, cpow_add _ _ e1, cpow_add _ _ e2, cpow_natCast, cpow_one]
    push_cast
    ring
  have hp : IntegrableOn (fun r : ℝ × ℝ => ((r.1 : ℂ) ^ ((i + 1 + s : ℂ) - 1) * (1 - (r.1 : ℂ)) ^ ((2 + s : ℂ) - 1)) *
      ((r.2 : ℂ) ^ j * ((virtM κ Q2 r.2 : ℝ) : ℂ) ^ s)) vSq := by
    unfold IntegrableOn vSq
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod (f := fun y : ℝ => (y : ℂ) ^ ((i + 1 + s : ℂ) - 1) * (1 - (y : ℂ)) ^ ((2 + s : ℂ) - 1))
      (g := fun u : ℝ => (u : ℂ) ^ j * ((virtM κ Q2 u : ℝ) : ℂ) ^ s) hc hv
  refine ⟨(integrableOn_congr_fun e measurableSet_vSq).1 hp, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_vSq e]
  unfold vSq
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun y : ℝ => (y : ℂ) ^ ((i + 1 + s : ℂ) - 1) * (1 - (y : ℂ)) ^ ((2 + s : ℂ) - 1))
    (fun u : ℝ => (u : ℂ) ^ j * ((virtM κ Q2 u : ℝ) : ℂ) ^ s), betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- **[P5.V.1.X10.d14]** The coefficient of `J_j` after the `a` integral, without `B(1-ε, 1-ε)`. -/
noncomputable def vCo (c : Fin 3 → Fin 3 → ℂ) (ε : ℂ) (j : Fin 3) : ℂ := -(1 - 2 * ε) / ε * c 0 j + c 1 j + c 2 j / 2

/-- **[P5.V.1.X10.8] The triple cut over the simplex.** -/
theorem simplex_poly (hκ : 0 < κ) (hQ : 0 < Q2) (c : Fin 3 → Fin 3 → ℂ) {ε : ℂ} (h1 : ‖ε‖ < 1 / 2) (hre : ε.re < 0) :
    IntegrableOn (fun r : ℝ × ℝ => ((1 - r.1 : ℝ) : ℂ) *
      (vPoly c r.1 r.2 * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε))) vSq ∧
    ∫ r in vSq, ((1 - r.1 : ℝ) : ℂ) * (vPoly c r.1 r.2 * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε)) =
      vB ε * ∑ j : Fin 3, vCo c ε j * vJ κ Q2 j ε := by
  have h0 : ε ≠ 0 := fun h => by simp [h] at hre
  have hs : -1 < (-1 - ε).re := by simp; linarith
  have hm := fun i j => simplex_monomial hκ hQ hs i j
  have e : ∀ r : ℝ × ℝ, ((1 - r.1 : ℝ) : ℂ) * (vPoly c r.1 r.2 * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε)) =
      ∑ i : Fin 3, ∑ j : Fin 3, c i j * (((1 - r.1 : ℝ) : ℂ) * ((r.1 : ℂ) ^ (i : ℕ) * (r.2 : ℂ) ^ (j : ℕ) *
        ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε))) := fun r => by
    unfold vPoly
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  have hi : ∀ i j : Fin 3, IntegrableOn (fun r : ℝ × ℝ => c i j * (((1 - r.1 : ℝ) : ℂ) * ((r.1 : ℂ) ^ (i : ℕ) * (r.2 : ℂ) ^ (j : ℕ) *
        ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε)))) vSq := fun i j => (hm i j).1.const_mul _
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  have e2 : ∀ i : Fin 3, ∫ r in vSq, ∑ j : Fin 3, c i j * (((1 - r.1 : ℝ) : ℂ) * ((r.1 : ℂ) ^ (i : ℕ) * (r.2 : ℂ) ^ (j : ℕ) *
        ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε))) =
      ∑ j : Fin 3, c i j * (betaIntegral ((i : ℕ) + 1 + (-1 - ε)) (2 + (-1 - ε)) * vJ κ Q2 j ε) := fun i => by
    rw [integral_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hm i j).2]; rfl
  simp only [e2]
  obtain ⟨b1, b2, b3, -⟩ := vB_values h0 h1 hre
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, vCo]
  rw [show (0 + 1 + (-1 - ε) : ℂ) = -ε by ring, show (1 + 1 + (-1 - ε) : ℂ) = 1 - ε by ring, show (2 + 1 + (-1 - ε) : ℂ) = 2 - ε by ring,
    show (2 + (-1 - ε) : ℂ) = 1 - ε by ring, b1, b2, b3]
  ring

/-- **[P5.V.1.X10.9] The UV pole over the simplex.** -/
theorem simplex_uv (hκ : 0 < κ) (hQ : 0 < Q2) {ε : ℂ} (h1 : ‖ε‖ < 1 / 2) (hre : ε.re < 0) :
    IntegrableOn (fun r : ℝ × ℝ => ((1 - r.1 : ℝ) : ℂ) * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-ε)) vSq ∧
    ∫ r in vSq, ((1 - r.1 : ℝ) : ℂ) * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-ε) =
      vB ε / 2 * (Q2 * vJ κ Q2 1 ε + κ * (vJ κ Q2 0 ε - vJ κ Q2 1 ε)) := by
  have h0 : ε ≠ 0 := fun h => by simp [h] at hre
  have hm := simplex_monomial hκ hQ (s := -ε) (by simp; linarith) 0 0
  simp only [pow_zero, one_mul, Nat.cast_zero] at hm
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [show (0 + 1 + -ε : ℂ) = 1 - ε by ring, show (2 + -ε : ℂ) = 2 - ε by ring, (vB_values h0 h1 hre).2.2.2, vJ_up hκ hQ]

/-- **[P5.V.1.X10.10] The tadpole.** -/
theorem tadpole_int (hQ : 0 < Q2) (w : ℂ × ℂ) {ε : ℂ} (h1 : ‖ε‖ < 1 / 2) (hre : ε.re < 0) :
    IntegrableOn (fun r : ℝ × ℝ => (w.1 + w.2 * r.1) * ((r.1 * (1 - r.1) * Q2 : ℝ) : ℂ) ^ (-ε)) vSq ∧
    ∫ r in vSq, (w.1 + w.2 * r.1) * ((r.1 * (1 - r.1) * Q2 : ℝ) : ℂ) ^ (-ε) = vB ε * (w.1 + w.2 / 2) * (Q2 : ℂ) ^ (-ε) := by
  have h0 : ε ≠ 0 := fun h => by simp [h] at hre
  have a1 : 0 < (1 - ε).re := by simp; linarith
  have a2 : 0 < (2 - ε).re := by simp; linarith
  have c1 := betaIntegral_convergent a1 a1
  have c2 := betaIntegral_convergent a2 a1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at c1 c2
  obtain ⟨-, b2, b3, -⟩ := vB_values h0 h1 hre
  have k1 : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Ioo (0 : ℝ) 1) := integrableOn_const (by simp) (by simp)
  have e : EqOn (fun r : ℝ × ℝ => ((Q2 : ℂ) ^ (-ε) * w.1 * ((r.1 : ℂ) ^ ((1 - ε : ℂ) - 1) * (1 - (r.1 : ℂ)) ^ ((1 - ε : ℂ) - 1)) +
        (Q2 : ℂ) ^ (-ε) * w.2 * ((r.1 : ℂ) ^ ((2 - ε : ℂ) - 1) * (1 - (r.1 : ℂ)) ^ ((1 - ε : ℂ) - 1))) * 1)
      (fun r => (w.1 + w.2 * r.1) * ((r.1 * (1 - r.1) * Q2 : ℝ) : ℂ) ^ (-ε)) vSq := by
    rintro ⟨y, v⟩ ⟨hy, hu⟩
    have hy1 : 0 < 1 - y := sub_pos.2 hy.2
    have e1 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
    dsimp only
    rw [ofReal_mul, mul_cpow_ofReal_nonneg (mul_pos hy.1 hy1).le hQ.le, ofReal_mul,
      mul_cpow_ofReal_nonneg hy.1.le hy1.le, show (1 - ε : ℂ) - 1 = -ε by ring, show (2 - ε : ℂ) - 1 = -ε + 1 by ring, cpow_add _ _ e1, cpow_one]
    push_cast
    ring
  have hc := (Integrable.const_mul c1 ((Q2 : ℂ) ^ (-ε) * w.1)).add (Integrable.const_mul c2 ((Q2 : ℂ) ^ (-ε) * w.2))
  refine ⟨(integrableOn_congr_fun e measurableSet_vSq).1 ?_, ?_⟩
  · unfold IntegrableOn vSq
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hc k1
  rw [← setIntegral_congr_fun measurableSet_vSq e]
  unfold vSq
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun y : ℝ => (Q2 : ℂ) ^ (-ε) * w.1 * ((y : ℂ) ^ ((1 - ε : ℂ) - 1) * (1 - (y : ℂ)) ^ ((1 - ε : ℂ) - 1)) +
        (Q2 : ℂ) ^ (-ε) * w.2 * ((y : ℂ) ^ ((2 - ε : ℂ) - 1) * (1 - (y : ℂ)) ^ ((1 - ε : ℂ) - 1))) (fun _ : ℝ => (1 : ℂ)),
    integral_add (Integrable.const_mul c1 _) (Integrable.const_mul c2 _), integral_const_mul, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  change ((Q2 : ℂ) ^ (-ε) * w.1 * betaIntegral (1 - ε) (1 - ε) + (Q2 : ℂ) ^ (-ε) * w.2 * betaIntegral (2 - ε) (1 - ε)) * _ = _
  rw [b2, b3]
  simp
  ring

end

end DISFact.NonVac
