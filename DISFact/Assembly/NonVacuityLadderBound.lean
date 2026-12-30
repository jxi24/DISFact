import DISFact.Assembly.NonVacuityLadderBoundTot
import DISFact.Assembly.NonVacuityFamilies

/-!
# [P5.V.1.L10] The ladder limit is power suppressed

`ladLim_isBigO`: the limit `L(Q)` [P5.V.1.L5.d3] of the ladder cut sum is `O((m/Q)^{1/2})`. With `ladder_sum_tendsto` this is the clause
`OrderBound th f .ladder` of `FamilyBound` in Feynman gauge.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Asymptotics _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.DR NonVacuityPdf

variable {nf : ℕ}

/-- **[P5.V.1.L10.8.a] The constants of the exact cut and of the region terms.** -/
theorem ladNorm_eq (e : ℝ) : ladNorm e 0 = ladN e 0 * (2 / Real.pi) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : sphereArea (1 - 2 * 0) = 2 := by
    unfold sphereArea
    rw [mul_zero, sub_zero, Complex.Gamma_one_half_eq, mul_div_assoc, div_self, mul_one]
    exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hpi
  unfold ladNorm ladN struckC wN wL
  rw [hs, sub_zero, cpow_one]
  field_simp
  ring

/-- **[P5.V.1.L10.8.b] The exact cut in terms of the two integrals.** -/
theorem ladE_eq (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) :
    ladE nf f e i x Q = ladNorm e 0 * (cA i x Q * ((∫ t in ladSet (nq x Q), lF1 (nx x Q) (nq x Q) t ∂ladNu : ℝ) : ℂ) +
      2 * cB i x Q 0 * ((∫ t in ladSet (nq x Q), lF2 (nx x Q) (nq x Q) t ∂ladNu : ℝ) : ℂ)) := by
  have n0 := (nx_pos_le (Q := Q) hx).1
  have q0 : 0 < nq x Q := by unfold nq; positivity
  have hP1 : (edgeQuarkTarget nf f).Pplus = 1 := rfl
  have hm : (edgeQuarkTarget nf f).m = 1 := rfl
  have hP : (edgeQuarkTarget nf f).P = ⟨1, 1 / 2, 0⟩ := by simp [TargetSubgraph.P, hP1, hm]
  have hq : photonMom 1 1 x Q = ⟨-nx x Q, nq x Q, 0⟩ := by simp [photonMom, nx, nq]
  have d1 : LC.dot (⟨1, 1 / 2, 0⟩ : LC) ⟨1, 1 / 2, 0⟩ = 1 := by simp [LC.dot]; norm_num
  have d2 : LC.dot (⟨1, 1 / 2, 0⟩ : LC) ⟨-nx x Q, nq x Q, 0⟩ = npq x Q := by
    simp only [LC.dot, npq, inner_zero_left]; ring
  have hpt : ((npt x Q : ℝ) : ℂ) = 1 + (npq x Q : ℂ) ^ 2 / (Q : ℂ) ^ 2 := by unfold npt; push_cast; ring
  have hpt0 : ((npt x Q : ℝ) : ℂ) ≠ 0 := by
    have : 0 < npt x Q := by unfold npt; positivity
    exact_mod_cast this.ne'
  have hc : (photonSplit 4 ⟨1, 1 / 2, 0⟩ ⟨-nx x Q, nq x Q, 0⟩ Q i).1 = cA i x Q ∧
      (photonSplit 4 ⟨1, 1 / 2, 0⟩ ⟨-nx x Q, nq x Q, 0⟩ Q i).2 / 2 = 2 * cB i x Q 0 := by
    cases i <;> simp only [photonSplit, d1, d2, cA, cB, ofReal_one, ← hpt] <;> constructor <;> field_simp <;>
      norm_num <;> ring
  unfold ladE
  simp only [hP1, hm, hP, hq, neg_neg, hc.1, hc.2]
  rw [(exact_split nf f n0 q0).2.2]

/-- **[P5.V.1.L10.8.c] The second region term** in the variables of the exact cut. -/
theorem wF_ladB {x : ℝ} (hx : 0 < x) (Q : ℝ) : wF * ladB x Q 0 = (((∫ z, bW z) * (x * lQ x) : ℝ) : ℂ) := by
  have hw : ∀ z : LF.Momentum, NonVacuityPdf.wG z = 6 * bW z := fun z => by
    unfold NonVacuityPdf.wG bW edgeProf
    rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
  have h1 : wF = ((6 * ∫ z, bW z : ℝ) : ℂ) := by
    unfold wF
    rw [integral_complex_ofReal]
    simp only [hw]
    rw [integral_const_mul]
  have h2 : lQ x = ∫ p in Ioo x 1, gk p / p ^ 2 := by
    unfold lQ
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo,
      ← integral_add_left_eq_self (fun p => (Ioo x 1).indicator (fun p => gk p / p ^ 2) p) x]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only
    by_cases hX : 0 < X
    · rw [indicator_of_mem (mem_Ioi.2 hX)]
      by_cases h : x + X < 1
      · rw [indicator_of_mem (show x + X ∈ Ioo x 1 from ⟨by linarith, h⟩)]
      · rw [indicator_of_notMem (fun h' : x + X ∈ Ioo x 1 => h h'.2), gk_zero (not_lt.1 h), zero_div]
    · rw [indicator_of_notMem (by simpa using hX), indicator_of_notMem fun h' : x + X ∈ Ioo x 1 => hX (by linarith [h'.1])]
  have h3 : ladB x Q 0 = ((x / 6 * lQ x : ℝ) : ℂ) := by
    unfold ladB
    rw [h2, ← integral_const_mul, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
    have p0 : 0 < p := hx.trans hp.1
    have hgk : gk p = 6 * (1 - p) ^ 2 := by unfold gk; rw [ite_eq_left ⟨p0, hp.2.le⟩]
    simp only [neg_zero, cpow_zero, mul_one]
    rw [hgk]
    congr 1
    field_simp
  rw [h1, h3]
  push_cast
  ring

/-- **[P5.V.1.L10.8.d] The momentum coefficient of the exact cut times `q⁻`** tends to the one of the region term. -/
theorem cB_limit (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    ‖2 * cB i x Q 0 * (nq x Q : ℂ) - regCoefB i x 0 * (x : ℂ)‖ ≤ 27 / Q ^ 2 := by
  obtain ⟨n0, n1⟩ := nx_pos_le (Q := Q) hx
  obtain ⟨r1, r2⟩ := nx_rel hx hQ
  have hQ2 : 0 < Q ^ 2 := by positivity
  set n := nx x Q with hn
  have hq : nq x Q = Q ^ 2 / (2 * n) := rfl
  have r3 : x * Q ^ 2 = n * Q ^ 2 + x * n ^ 2 := by field_simp at r1; linarith
  have hS : 0 < 4 * x ^ 2 + Q ^ 2 := by positivity
  have hpt : npt x Q = (4 * x ^ 2 + Q ^ 2) / (4 * x ^ 2) := by unfold npt; rw [r2]; field_simp; ring
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  cases i
  · have e : 2 * cB .F1 x Q 0 * (nq x Q : ℂ) - regCoefB .F1 x 0 * (x : ℂ) = ((x ^ 2 * (n - 4 * x) / (2 * (4 * x ^ 2 + Q ^ 2)) : ℝ) : ℂ) := by
      have h : x ^ 2 * (n - 4 * x) / (2 * (4 * x ^ 2 + Q ^ 2)) = 2 * (1 / 2 * (1 / (4 * npt x Q))) * nq x Q - 1 / 2 * x := by
        rw [hpt, hq]
        field_simp
        linear_combination (-1 : ℝ) * r3
      rw [h]
      simp only [cB, regCoefB]
      push_cast
      ring
    rw [e, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (4 * x ^ 2 + Q ^ 2)), abs_mul,
      abs_of_nonneg (sq_nonneg x), div_le_div_iff₀ (by positivity) hQ2]
    have h1 : |n - 4 * x| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    calc x ^ 2 * |n - 4 * x| * Q ^ 2 ≤ 1 * 4 * Q ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg x]
  · have e : 2 * cB .F2 x Q 0 * (nq x Q : ℂ) - regCoefB .F2 x 0 * (x : ℂ) =
        ((3 * x ^ 2 * (x * n * Q ^ 2 - 16 * x ^ 4 - 8 * x ^ 2 * Q ^ 2) / (4 * x ^ 2 + Q ^ 2) ^ 2 : ℝ) : ℂ) := by
      have h : 3 * x ^ 2 * (x * n * Q ^ 2 - 16 * x ^ 4 - 8 * x ^ 2 * Q ^ 2) / (4 * x ^ 2 + Q ^ 2) ^ 2 =
          2 * (3 / 2 * (npq x Q / (4 * npt x Q ^ 2))) * nq x Q - x * 3 * x := by
        rw [hpt, hq, r2]
        field_simp
        linear_combination (-4 : ℝ) * Q ^ 2 * r3
      rw [h]
      simp only [cB, regCoefB]
      push_cast
      ring
    rw [e, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (4 * x ^ 2 + Q ^ 2) ^ 2), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 3 * x ^ 2), div_le_div_iff₀ (by positivity) hQ2]
    have h1 : |x * n * Q ^ 2 - 16 * x ^ 4 - 8 * x ^ 2 * Q ^ 2| ≤ 9 * (4 * x ^ 2 + Q ^ 2) := by
      have a1 : 0 ≤ x * n * Q ^ 2 ∧ x * n * Q ^ 2 ≤ Q ^ 2 := by
        refine ⟨by positivity, mul_le_of_le_one_left hQ2.le ?_⟩
        nlinarith
      have a2 : 0 ≤ x ^ 4 ∧ x ^ 4 ≤ x ^ 2 := ⟨by positivity, pow_le_pow_of_le_one hx.le hx1.le (by norm_num)⟩
      have a3 : 0 ≤ x ^ 2 * Q ^ 2 ∧ x ^ 2 * Q ^ 2 ≤ Q ^ 2 := ⟨by positivity, mul_le_of_le_one_left hQ2.le x2⟩
      rw [abs_le]
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    calc 3 * x ^ 2 * |x * n * Q ^ 2 - 16 * x ^ 4 - 8 * x ^ 2 * Q ^ 2| * Q ^ 2
        ≤ 3 * 1 * (9 * (4 * x ^ 2 + Q ^ 2)) * (4 * x ^ 2 + Q ^ 2) := by
          gcongr
          linarith [sq_nonneg x]
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L10.8] The ladder limit is power suppressed:** `L(Q) = O((m/Q)^{1/2})` for `m = 1`. -/
theorem ladLim_isBigO (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (fun Q => ladLim nf f e i x Q) =O[atTop] powerScale 1 (1 / 2) 0 := by
  obtain ⟨C₁, hC1, h1⟩ := met_total nf f hx hx1
  obtain ⟨C₂, hC2, h2⟩ := mom_total nf f hx hx1
  obtain ⟨c, hc, h3⟩ := cB_bounds i hx hx1
  set w := ∫ z, bW z with hw
  have d0 : 0 < x / 2 := by positivity
  set d := x / 2
  set C := ‖ladN e 0‖ * (C₁ + 4 * C₁ + 2 * c * C₂ + 27 * |w| * (6 / d ^ 2) + 3 * |w| * (24 / d ^ 3)) with hC
  refine IsBigO.of_bound C ((eventually_ge_atTop 2).mono fun Q hQ => ?_)
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  obtain ⟨n1, n2, n3, n4, n5, -, -⟩ := kin_large hx hx1 hQ
  obtain ⟨a1, a2, a3⟩ := cA_bounds i hx hx1 hQ0
  obtain ⟨m1, m2⟩ := h1 Q hQ
  have m3 := h2 Q hQ
  have b1 := (h3 Q hQ0).1
  have b2 := cB_limit i hx hx1 hQ0
  obtain ⟨-, l1, l2⟩ := lQ_props d0 n1 n2 hx1.le
  set E1 := ∫ t in ladSet (nq x Q), lF1 (nx x Q) (nq x Q) t ∂ladNu
  set E2 := ∫ t in ladSet (nq x Q), lF2 (nx x Q) (nq x Q) t ∂ladNu
  set R := ∫ w, gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖ ∂ladMu1
  set A := cA i x Q
  set B := cB i x Q 0
  set a := regCoef i x
  set b := regCoefB i x 0 with hb
  set q := nq x Q
  set n := nx x Q
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : ladLim nf f e i x Q = ladN e 0 * (A * ((2 / Real.pi * E1 - R : ℝ) : ℂ) + (A - a) * (R : ℂ) +
      4 / Real.pi * B * ((E2 - q * (w * (lQ n * (Real.pi / 2))) : ℝ) : ℂ) + (2 * B * (q : ℂ) - b * (x : ℂ)) * ((w * lQ n : ℝ) : ℂ) +
      -(b * (x : ℂ)) * ((w * (lQ x - lQ n) : ℝ) : ℂ)) := by
    unfold ladLim
    rw [ladE_eq f e i hx hQ0, region_metric hx hQ0, wF_ladB hx, ladNorm_eq]
    push_cast
    field_simp
    ring
  set s := Q ^ (-(1 / 2) : ℝ) with hs
  have s0 : 0 < s := Real.rpow_pos_of_pos hQ0 _
  have hps : ‖powerScale 1 (1 / 2) 0 Q‖ = s := by
    unfold powerScale
    rw [pow_zero, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_div Q, Real.inv_rpow hQ0.le, hs,
      Real.rpow_neg hQ0.le]
  have s1 : Q⁻¹ ≤ s := by
    rw [hs, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
  have s2 : 1 / Q ^ 2 ≤ s := by
    refine le_trans ?_ s1
    rw [one_div]; exact inv_anti₀ hQ0 (by nlinarith)
  have s3 : 1 / Q ^ 2 * Q ^ (3 / 2 : ℝ) = s := by
    rw [one_div, ← Real.rpow_natCast Q 2, ← Real.rpow_neg hQ0.le, ← Real.rpow_add hQ0, hs]; norm_num
  have hbx : ‖b * (x : ℂ)‖ ≤ 3 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx]
    have : ‖b‖ ≤ 3 := by
      rw [hb]
      cases i
      · simp only [regCoefB]; norm_num
      · simp only [regCoefB, mul_zero, sub_zero]
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx]
        norm_num; linarith
    calc ‖b‖ * x ≤ 3 * 1 := by gcongr
      _ = 3 := by norm_num
  have h4pi : ‖(4 / Real.pi : ℂ)‖ ≤ 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_iff₀ Real.pi_pos]
    norm_num; linarith [Real.pi_gt_three]
  have t1 : ‖A * ((2 / Real.pi * E1 - R : ℝ) : ℂ)‖ ≤ C₁ * s := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ 1 * (C₁ * Q⁻¹) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr
  have t2 : ‖(A - a) * (R : ℂ)‖ ≤ 4 * C₁ * s := by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ 4 / Q ^ 2 * (C₁ * Q) := by gcongr
      _ = 4 * C₁ * Q⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have t3 : ‖4 / Real.pi * B * ((E2 - q * (w * (lQ n * (Real.pi / 2))) : ℝ) : ℂ)‖ ≤ 2 * c * C₂ * s := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ 2 * (c / Q ^ 2) * (C₂ * Q ^ (3 / 2 : ℝ)) := by gcongr
      _ = 2 * c * C₂ * (1 / Q ^ 2 * Q ^ (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [s3]
  have t4 : ‖(2 * B * (q : ℂ) - b * (x : ℂ)) * ((w * lQ n : ℝ) : ℂ)‖ ≤ 27 * |w| * (6 / d ^ 2) * s := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul]
    calc _ ≤ 27 / Q ^ 2 * (|w| * (6 / d ^ 2)) := by gcongr
      _ = 27 * |w| * (6 / d ^ 2) * (1 / Q ^ 2) := by ring
      _ ≤ _ := by gcongr
  have t5 : ‖-(b * (x : ℂ)) * ((w * (lQ x - lQ n) : ℝ) : ℂ)‖ ≤ 3 * |w| * (24 / d ^ 3) * s := by
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_mul]
    calc _ ≤ 3 * (|w| * (24 / d ^ 3 * (1 / Q ^ 2))) := by
          gcongr
          exact l2.trans (by gcongr)
      _ = 3 * |w| * (24 / d ^ 3) * (1 / Q ^ 2) := by ring
      _ ≤ _ := by gcongr
  rw [key, hps, norm_mul, hC]
  refine (mul_le_mul_of_nonneg_left (c := (C₁ + 4 * C₁ + 2 * c * C₂ + 27 * |w| * (6 / d ^ 2) + 3 * |w| * (24 / d ^ 3)) * s) ?_
    (norm_nonneg (ladN e 0))).trans_eq (by ring)
  have h5 : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := fun a b c d e => by
    linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
  refine (h5 _ _ _ _ _).trans ?_
  linarith

/-- **[P5.V.1.L10.9] The ladder order satisfies its clause of `FamilyBound`** in Feynman gauge. -/
theorem orderBound_ladder {th : QCDTheory} (hξ : th.gaugeParam = 1) (f : Fin th.nf) : OrderBound th f .ladder := by
  intro i x μr hμ G _ T p q y z H
  have hm : (edgeQuarkTarget th.nf f).m = 1 := rfl
  rcases ladder_sum_tendsto th (nonVacuityScheme th) hξ f H with h | h
  · exact ⟨fun _ => 0, ⟨1 / 2, by norm_num, 0, isBigO_zero _ _⟩, fun Q _ => h i x Q μr⟩
  · refine ⟨fun Q => ladLim th.nf f (th.charge f) i x Q, ⟨1 / 2, by norm_num, 0, ?_⟩, fun Q hQ => h i x Q μr x.2.1 x.2.2 hQ hμ⟩
    rw [hm]
    exact ladLim_isBigO f (th.charge f) i x.2.1 x.2.2

end DISFact.NonVac
