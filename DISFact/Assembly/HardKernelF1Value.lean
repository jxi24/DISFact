import DISFact.Assembly.HardKernelRealPair
import DISFact.Assembly.HardKernelF1

/-!
# [P4.h14.e0] The real-emission graphs of `F₁`: half of `F₂` minus the regular term

The photon weights of `F₁` are half those of `F₂/x`, except for the `P̂P̂` trace, which only the ladder has. So the
four representatives of [P4.h13] sum for `F₁` to `½ realC2 − L_ε` with the regular term `longKernel` [P4.h14.e2].
-/

namespace DISFact.HardKernelReal

open Complex Set MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

/-- **[P4.h14.e0.a]** Normalization of the profiles [P4.h13.v2] with the sphere factor of [P4.h13.y1]. -/
theorem realNorm_mul_sphere (e μ : ℝ) {ε : ℂ} (h1 : ‖ε‖ < 1) :
    realNorm e μ ε * ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (e : ℂ) ^ 2 *
        (4 / 3 * (msbarFactor ε * (μ : ℂ) ^ (2 * ε) / 4)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : ((2 * Real.pi : ℂ) ^ (4 - 2 * ε)) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hpi))
  rw [← PartonicR.realPS_norm]
  have hc : FR.couplingFactor μ ε 2 = FR.couplingSqFactor μ ε := by
    simp [FR.couplingFactor, FR.couplingSqFactor]
  simp only [realNorm, realPre, hardMeasure, FR.loopFactor, hc]
  generalize (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) = w
  field_simp
  ring

/-- **[P4.h14.e0.b]** The Beta values in [P4.h13.y1]: the coefficient of `y` is half the constant one. -/
theorem gamma_half {ε : ℂ} (h1 : ‖ε‖ < 1) :
    Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) =
      Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) / 2 := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h22 : (2 - 2 * ε : ℂ) ≠ 0 := by
    rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; exact mul_ne_zero two_ne_zero hne
  have g2 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by
    rw [show (2 - ε : ℂ) = (1 - ε) + 1 by ring, Gamma_add_one _ hne]
  have g3 : Gamma (3 - 2 * ε) = (2 - 2 * ε) * Gamma (2 - 2 * ε) := by
    rw [show (3 - 2 * ε : ℂ) = (2 - 2 * ε) + 1 by ring, Gamma_add_one _ h22]
  have hG2 : Gamma (2 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [g2, g3, div_div, div_eq_div_iff (mul_ne_zero h22 hG2) (mul_ne_zero hG2 two_ne_zero)]
  ring

/-- **[P4.h14.e0.c]** The `P̂P̂` part of the ladder is the regular term [P4.h14.e2]. -/
theorem realNorm_yInt_long (e : ℝ) {Q μ z : ℝ} (hQ : 0 < Q) (hμ : 0 < μ) (hz : z ∈ Ioo (0 : ℝ) 1) {ε : ℂ}
    (h1 : ‖ε‖ < 1) :
    realNorm e μ ε * yInt (Q ^ 2) z ε 0 (16 * (1 - ε) * z) (-(16 * (1 - ε) * z)) =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * ((e : ℂ) ^ 2 *
        HardKernel.longKernel μ (Q ^ 2) ε z) := by
  have hN := realNorm_mul_sphere e μ h1
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz.1.ne'
  have hzn : (z : ℂ) ^ (-ε) = ((z : ℂ) ^ ε)⁻¹ := cpow_neg _ _
  have hz0 : (z : ℂ) ^ ε ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hzc)
  simp only [HardKernel.longKernel, HardKernel.longCoef, yInt]
  rw [← HardKernel.powers_eq_exp hμ (pow_pos hQ 2) hz ε, PartonicR.shat_cpow (pow_pos hQ 2).le hz.1 hz.2.le,
    gamma_half h1, FR.CF_eq, hzn, show ((1 - z : ℝ) : ℂ) = 1 - (z : ℂ) by push_cast; ring]
  generalize Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) = B
  generalize Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) = A
  generalize (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) = w at *
  generalize realNorm e μ ε = N at *
  generalize (((Q ^ 2 : ℝ) : ℂ)) ^ (-ε) = q
  generalize (1 - (z : ℂ)) ^ (-ε) = o
  generalize (z : ℂ) ^ ε = t at *
  generalize 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) = F at *
  refine Eq.trans (b := N * w * (q * o * t * (16 * (1 - ε) * z * (B / 2)))) ?_ ?_
  · rw [div_inv_eq_mul]
    ring
  · rw [hN]
    ring

section Four

variable (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q μ : ℝ} (hQ : 0 < Q) (hμ : 0 < μ)
  {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)

include hQ hμ h0 h1

/-- **[P4.h14.e0.d] The real-emission profile of `F₁`:** the four representatives, each with its labelling factor
`1/(5! 12!)`, sum to `e_f²/(5! 12!)` times `½ realC2 − L_ε`. For `F₂/x` the sum is `realC2` [P4.h13.v10]. -/
theorem sum_disOneLoop_plus_F1 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F1 Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F1 Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F1 Q μ ε).plus z +
      (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F1 Q μ ε).plus z =
    1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * ((th.charge f : ℂ) ^ 2 *
      (PartonicR.realC2 μ (Q ^ 2) ε z / 2 - HardKernel.longKernel μ (Q ^ 2) ε z)) := by
  have hF2 := sum_disOneLoop_plus th ct f (μ := μ) hQ hz0 hz1 h0 h1
  have hL := realNorm_yInt_long (th.charge f) hQ hμ ⟨hz0, hz1⟩ h1
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have hre := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h22 : (2 - 2 * ε : ℂ) ≠ 0 := by
    rw [show (2 - 2 * ε : ℂ) = 2 * (1 - ε) by ring]; exact mul_ne_zero two_ne_zero hne
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  -- weights: `F₁` is half of `F₂/x` in the metric part
  have hA : photonA .F1 z ε / (StructFn.F1.weight z : ℂ) = photonA .F2 z ε / (StructFn.F2.weight z : ℂ) / 2 := by
    simp only [photonA, StructFn.weight, ofReal_one]
    field_simp
  have hB : photonB .F1 Q z ε / (StructFn.F1.weight z : ℂ) * (4 * (1 - ε) * Q ^ 2 / z) =
      photonB .F2 Q z ε / (StructFn.F2.weight z : ℂ) * (4 * (1 - ε) * Q ^ 2 / z) / 2 - 16 * (1 - ε) * z := by
    simp only [photonB, StructFn.weight, ofReal_one]
    field_simp
    ring
  rw [disOneLoop_ladder_all th ct f hQ hz0 hz1 h0 h1, disOneLoop_outerLeft_all th ct f hQ hz0 hz1 h0 h1,
    disOneLoop_outerRight_all th ct f hQ hz0 hz1 h0 h1, disOneLoop_struck_all th ct f hQ hz0 hz1 h0 h1] at hF2 ⊢
  rw [show ∀ F e c l : ℂ, F * (e * (c / 2 - l)) = F * (e * c) / 2 - F * (e * l) by intros; ring, ← hF2, ← hL]
  simp only [yInt]
  generalize Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) = G1
  generalize Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε) = G2
  generalize Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε) = G3
  generalize (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) = w
  generalize ((PartonicR.shat (Q ^ 2) z : ℝ) : ℂ) ^ (-ε) = S
  generalize realNorm (th.charge f) μ ε = N
  generalize 8 * (ε - 1) ^ 2 * (1 - (z : ℂ)) = a1
  generalize 8 * (ε - 1) * (z : ℂ) / (z - 1) = a2
  generalize -8 * (ε - 1) * (ε * (z : ℂ) - ε + z) / (z - 1) = a3
  generalize -8 * (ε - 1) ^ 2 / ((z : ℂ) - 1) = a4
  generalize 4 * (1 - ε) * (Q : ℂ) ^ 2 / z = b at hB ⊢
  simp only [div_eq_mul_inv] at hA hB ⊢
  linear_combination (N * w * S * (a1 * G1 + 2 * a2 * G1 + 2 * a3 * G2 + a4 * G3)) * hA +
    (N * w * S * (G2 - G3)) * hB

/-- **[P4.h14.e0] The real-emission part of `F₁` as a distribution.** For `Re ε < 0` the four labelled graphs pair
with a continuous `φ` like `e_f²/(5! 12!)` times half of `realC2Coeff` [G.37.R14], `δ` part included, minus the
regular term [P4.h14.e2]. For `F₂` this is [P4.h13.w8]. -/
theorem sum_pair_oneLoop_F1 (hneg : ε.re < 0) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F1 Q μ ε) φ +
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerLeftG f) .F1 Q μ ε) φ +
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (outerRightG f) .F1 Q μ ε) φ +
      FR.pair (disOneLoop th radialDimReg ct (.quark f) (struckG f) .F1 Q μ ε) φ =
    1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * ((th.charge f : ℂ) ^ 2 *
      (FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) φ / 2 -
        ∫ z in (0 : ℝ)..1, HardKernel.longKernel μ (Q ^ 2) ε z * φ z)) := by
  obtain ⟨P1, P2, P3, P4⟩ := isPoly_real_all th ct f μ hQ h0 h1 .F1
  have d1 := disOneLoop_two_parts_all .F1 th ct f (fun R => route_ladder R) (insertions_ladder f) (e' := 8)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).1 (legs_real f rfl rfl) μ hQ ε
  have d2 := disOneLoop_two_parts_all .F1 th ct f (fun R => route_outerLeft R) (insertions_outerLeft f) (e' := 8)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).2.1 (legs_real f rfl rfl) μ hQ ε
  have d3 := disOneLoop_two_parts_all .F1 th ct f (fun R => route_outerRight R) (insertions_outerRight f) (e' := 11)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).2.2.1 (legs_real f rfl rfl) μ hQ ε
  have d4 := disOneLoop_two_parts_all .F1 th ct f (fun R => route_struck R) (insertions_struck f) (e' := 8)
    (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ])
    (isDIS_real f).2.2.2 (legs_real f rfl rfl) μ hQ ε
  obtain ⟨i1, -, p1⟩ := pair_of_isPoly h1 hneg P1 d1.1 d1.2
  obtain ⟨i2, -, p2⟩ := pair_of_isPoly h1 hneg P2 d2.1 d2.2
  obtain ⟨i3, -, p3⟩ := pair_of_isPoly h1 hneg P3 d3.1 d3.2
  obtain ⟨i4, -, p4⟩ := pair_of_isPoly h1 hneg P4 d4.1 d4.2
  have iC : IntervalIntegrable (fun z => PartonicR.realC2 μ (Q ^ 2) ε z * φ z) volume 0 1 :=
    (PartonicR.realC2_intervalIntegrable μ (pow_pos hQ 2) h0 h1 hneg).mul_continuousOn hφ
  have iL : IntervalIntegrable (fun z => HardKernel.longKernel μ (Q ^ 2) ε z * φ z) volume 0 1 := by
    refine IntervalIntegrable.mul_continuousOn ?_ hφ
    have hre := SE.re_lt_one_of_norm_lt_one h1
    have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
    have hb : IntervalIntegrable (fun z : ℝ => (z : ℂ) ^ (2 + ε - 1) * (1 - (z : ℂ)) ^ (1 - ε - 1)) volume 0 1 :=
      betaIntegral_convergent (by simp; linarith) (by simp; linarith)
    refine (hb.const_mul (FR.CF * msbarFactor ε * ((μ : ℂ) ^ (2 * ε) * ((Q ^ 2 : ℝ) : ℂ) ^ (-ε)) *
      HardKernel.longCoef ε)).congr_uIoo fun z hz => ?_
    rw [uIoo_of_le zero_le_one] at hz
    have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz.1.ne'
    simp only [HardKernel.longKernel]
    rw [← HardKernel.powers_eq_exp hμ (pow_pos hQ 2) hz ε, show (2 + ε - 1 : ℂ) = ε + 1 by ring,
      show (1 - ε - 1 : ℂ) = -ε by ring, cpow_add _ _ hzc, cpow_one]
    ring
  rw [p1 φ hφ, p2 φ hφ, p3 φ hφ, p4 φ hφ, PartonicR.pair_realC2Coeff μ (pow_pos hQ 2) h0 h1 hneg hφ,
    ← intervalIntegral.integral_add (i1.mul_continuousOn hφ) (i2.mul_continuousOn hφ),
    ← intervalIntegral.integral_add ((i1.mul_continuousOn hφ).add (i2.mul_continuousOn hφ))
      (i3.mul_continuousOn hφ),
    ← intervalIntegral.integral_add (((i1.mul_continuousOn hφ).add (i2.mul_continuousOn hφ)).add
      (i3.mul_continuousOn hφ)) (i4.mul_continuousOn hφ),
    ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub (iC.div_const 2) iL,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_uIoo fun z hz => ?_
  rw [uIoo_of_le zero_le_one] at hz
  have h := sum_disOneLoop_plus_F1 th ct f hQ hμ h0 h1 hz.1 hz.2
  linear_combination φ z * h

end Four

end DISFact.HardKernelReal
