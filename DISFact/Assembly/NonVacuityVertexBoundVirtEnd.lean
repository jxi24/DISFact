import DISFact.Assembly.NonVacuityVertexBoundVirtTot
import DISFact.Assembly.NonVacuityVertexBoundBorn
import DISFact.Assembly.NonVacuityLadderBoundTot

/-!
# [P5.V.1.X10] `EpsSmall` for the exact virtual vertex cut minus its region terms
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.PartonicEval _root_.DISFact.OrderTwo NonVacuityPdf _root_.DISFact.CatEarsResidue

set_option maxHeartbeats 3200000

/-- **[P5.V.1.X10.27]** Integrals with the weight of the witness: a pointwise bound by [P5.V.1.X10.d24] is enough. -/
theorem weight_integral : ∃ E : ℝ, 0 ≤ E ∧ ∀ (q B : ℝ) (F : LF.Momentum → ℂ), 0 < q → 0 ≤ B → Measurable F →
    (∀ z : LF.Momentum, z.1 < 0 → 0 < ‖z.2‖ → ‖F z‖ ≤ B * vS q z) →
      Integrable (fun z : LF.Momentum => (bW z : ℂ) * F z) ∧ ‖∫ z : LF.Momentum, (bW z : ℂ) * F z‖ ≤ B * E := by
  obtain ⟨E, hE, h⟩ := edge_weight
  refine ⟨8 * E, by positivity, fun q B F hq hB hF hb => ?_⟩
  obtain ⟨i1, i2⟩ := h q hq
  have h0 : ∀ᵐ z : LF.Momentum, z.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.2 (measure_singleton (0 : EuclideanSpace ℝ (Fin 2))))
  have H0 : ∀ z, 0 ≤ vHz q z := fun z => by
    unfold vHz; split_ifs with h
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)
    · exact le_rfl
  have D0 : ∀ z : LF.Momentum, 0 ≤ bD z := fun z => by unfold bD; positivity
  have bd : ∀ᵐ z : LF.Momentum, ‖(bW z : ℂ) * F z‖ ≤ B * 8 * (bD z * (1 + vHz q z)) := h0.mono fun z hz => by
    have w0 := (bW_bounds z).1
    have hH := H0 z
    have hD := D0 z
    rcases le_or_gt 0 z.1 with h1 | h1
    · rw [bW_zero h1]; simp; positivity
    · rw [norm_mul, norm_real, Real.norm_of_nonneg w0]
      calc bW z * ‖F z‖ ≤ bW z * (B * vS q z) := by gcongr; exact hb z h1 (norm_pos_iff.2 hz)
        _ = B * (bW z * ((1 + |z.1| + ‖z.2‖ ^ 2) ^ 2 * (1 + (Real.sqrt |z.1|)⁻¹)) * (1 + vHz q z)) := by unfold vS; ring
        _ ≤ B * (8 * bD z * (1 + vHz q z)) := by
            have := mul_le_mul_of_nonneg_right (weight_bounds h1).1 (by linarith : 0 ≤ 1 + vHz q z)
            exact mul_le_mul_of_nonneg_left this hB
        _ = _ := by ring
  have m : Measurable fun z : LF.Momentum => (bW z : ℂ) * F z := (measurable_ofReal.comp bW_integrable.1).mul hF
  refine ⟨(i1.const_mul (B * 8)).mono' m.aestronglyMeasurable bd, ?_⟩
  refine (norm_integral_le_of_norm_le (i1.const_mul (B * 8)) bd).trans ?_
  rw [integral_const_mul]
  calc _ ≤ B * 8 * E := by gcongr
    _ = _ := by ring

/-- **[P5.V.1.X10.h39]** The momenta coefficient is `O(1/Q²)` for all `ε` near `0`. -/
theorem virtEnd_cB_small (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ c, 0 ≤ c ∧ ∀ Q, 0 < Q → ∀ ε : ℂ, ‖ε‖ ≤ 1 / 16 →
    ‖cB i x Q ε‖ ≤ c / Q ^ 2 := by
  obtain ⟨c, hc, h⟩ := cB_bounds i hx hx1
  refine ⟨4 * c, by positivity, fun Q hQ ε hε => ?_⟩
  have n1 : 15 / 16 ≤ ‖1 - ε‖ := by
    have := norm_sub_norm_le (1 : ℂ) ε
    rw [norm_one] at this; linarith
  have h1 : (1 - ε) ≠ 0 := norm_pos_iff.1 (by linarith)
  have key : ∃ s : ℂ, ‖s‖ ≤ 4 ∧ cB i x Q ε = s * cB i x Q 0 := by
    cases i
    · refine ⟨1 / (1 - ε), ?_, ?_⟩
      · rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
      · simp only [cB]; field_simp; ring
    · refine ⟨(3 - 2 * ε) / (3 * (1 - ε)), ?_, ?_⟩
      · rw [norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
        have := norm_sub_le (3 : ℂ) (2 * ε)
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_ofNat] at this
        linarith
      · simp only [cB]; field_simp; ring
  obtain ⟨s, hs, e⟩ := key
  rw [e, norm_mul, mul_div_assoc]
  exact mul_le_mul hs (h Q hQ).1 (norm_nonneg _) (by norm_num)

/-- **[P5.V.1.X10.28]** The integral of the two regions in terms of the constants of the PDF graphs. -/
theorem region_integral {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (X q : ℝ) {ε : ℂ} (hε : ‖ε‖ < 1) :
    ∫ z : LF.Momentum, (bW z : ℂ) * (gk x * vMz x X q ε |z.1| (‖z.2‖ ^ 2)) = ((1 - x) ^ 2 : ℝ) *
      ((1 - ε) ^ 2 / (2 * ε ^ 2) * wI x ε - (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * ((2 * X * q : ℝ) : ℂ) ^ (-ε) * wF) := by
  have dP := dominated_wP_one hx hx1.le
  have i1 : Integrable fun z : LF.Momentum => wP x 1 ε z := dP.integrable (mem_ball_zero_iff.2 hε)
  have i0 : Integrable fun z : LF.Momentum => (wG z : ℂ) := by
    have := dP.integrable (Metric.mem_ball_self one_pos)
    exact this.congr (Eventually.of_forall fun k => wP_zero x 1 k)
  have eg : gk x = 6 * (1 - x) ^ 2 := by unfold gk; rw [ite_eq_left ⟨hx, hx1.le⟩]
  have eW : ∀ z : LF.Momentum, wG z = 6 * bW z := fun z => by
    unfold NonVacuityPdf.wG bW edgeProf
    rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
  have e : ∀ z : LF.Momentum, (bW z : ℂ) * (gk x * vMz x X q ε |z.1| (‖z.2‖ ^ 2)) =
      ((1 - x) ^ 2 : ℝ) * ((1 - ε) ^ 2 / (2 * ε ^ 2)) * wP x 1 ε z -
        ((1 - x) ^ 2 : ℝ) * ((1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * ((2 * X * q : ℝ) : ℂ) ^ (-ε)) * (wG z : ℂ) := fun z => by
    rcases le_or_gt 0 z.1 with h | h
    · have : wG z = 0 := by rw [eW, bW_zero h, mul_zero]
      unfold wP
      rw [this, bW_zero h]; simp
    · have eV : ‖z.2‖ ^ 2 + 2 * x * |z.1| = wV x 1 z := by unfold wV; rw [abs_of_neg h]; ring
      unfold wP vMz
      rw [eV, eg, eW]
      push_cast; ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul]
  unfold wI wF
  ring

/-- **[P5.V.1.X10.d25]** The common factor of the virtual cut. -/
noncomputable def virtEndPre (e : ℝ) (ε : ℂ) : ℂ := virtNrm (virtC e) ε * (Gamma (1 + ε) * vB ε)

/-- **[P5.V.1.X10.29]** The region terms `vtxV + vtxUV` with the factor of the exact cut. -/
theorem region_terms (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {Q X q : ℝ} (hQ : Q ^ 2 = 2 * X * q) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ ≤ 1 / 16) : vtxV e i x Q ε + vtxUV e i x ε = virtEndPre e ε * (regCoef i x / (1 - ε) *
      ∫ z : LF.Momentum, (bW z : ℂ) * (gk x * vMz x X q ε |z.1| (‖z.2‖ ^ 2))) := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans h1)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have n1 : (1 : ℂ) - ε ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have n2 : (1 : ℂ) - 2 * ε ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have g2 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have e1 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by
    rw [show (2 : ℂ) - ε = (1 - ε) + 1 by ring, Gamma_add_one _ n1]
  have e2 : Gamma (2 - 2 * ε) = (1 - 2 * ε) * Gamma (1 - 2 * ε) := by
    rw [show (2 : ℂ) - 2 * ε = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ n2]
  have e3 : Gamma (1 + ε) = ε * Gamma ε := by rw [add_comm, Gamma_add_one _ h0]
  have eN : virtNrm (virtC e) ε = 2 * ladN e ε := by
    unfold virtNrm virtC ladN wN wL
    rw [sub_eq_add_neg, cpow_add _ _ hπ, cpow_one]
    have f1 : (Nat.factorial 5 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 5
    have f2 : (Nat.factorial 12 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 12
    generalize (Nat.factorial 5 : ℂ) = a at *
    generalize (Nat.factorial 12 : ℂ) = b at *
    generalize loopNorm ε = l
    generalize (Real.pi : ℂ) ^ (-ε) = p
    field_simp
    ring
  rw [region_integral hx hx1 X q (by linarith)]
  unfold virtEndPre vtxV vtxUV vB wB
  rw [eN, e1, e2, e3, hQ]
  generalize Gamma (1 - 2 * ε) = G2 at *
  generalize Gamma (1 - ε) = G1 at *
  generalize Gamma ε = G0 at *
  field_simp
  ring

/-- **[P5.V.1.X10.30]** The factor of the virtual cut is continuous near `ε = 0`. -/
theorem virtEndPre_cont (e : ℝ) : ContinuousOn (virtEndPre e) (Metric.closedBall 0 (1 / 16)) := fun ε hε => by
  have h : ‖ε‖ < 1 / 8 := lt_of_le_of_lt (mem_closedBall_zero_iff.1 hε) (by norm_num)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hπ
  obtain ⟨d1, d2⟩ := differentiableAt_vB h
  have c1 : ContinuousAt (fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε)) ε := (continuousAt_const_cpow h2).comp (by fun_prop)
  have c2 : ContinuousAt (fun ε : ℂ => (Real.pi : ℂ) ^ (-ε)) ε := (continuousAt_const_cpow hπ).comp (by fun_prop)
  unfold virtEndPre virtNrm loopNorm
  exact (((((continuousAt_const.mul c1).mul continuousAt_const).mul continuousAt_const).mul (c2.mul continuousAt_const)).mul
    (d2.continuousAt.mul d1.continuousAt)).continuousWithinAt

/-- **[P5.V.1.X10.31] The exact virtual vertex cut minus its region terms is `O(1/Q)`,** uniformly for `δ ≤ ‖ε‖ ≤ 1/16`. -/
theorem vtxDV_bound (th : QCDTheory) (f : Fin th.nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ Q, 2 ≤ Q → ∀ ε : ℂ, δ ≤ ‖ε‖ → ‖ε‖ ≤ 1 / 16 → ‖vtxDV th.nf f e i x Q ε‖ ≤ C * Q ^ (-1 : ℝ) := by
  obtain ⟨d, hdd⟩ : ∃ d, d = min (x / 2) (1 - x) := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hdd]; exact lt_min (by linarith) (by linarith)
  have hdx : d ≤ x / 2 := by rw [hdd]; exact min_le_left _ _
  have hdx1 : d ≤ 1 - x := by rw [hdd]; exact min_le_right _ _
  have hd1 : d ≤ 1 := by linarith
  obtain ⟨Pp, hPp⟩ : ∃ P, P = (edgeQuarkTarget th.nf f).P.plus := ⟨_, rfl⟩
  obtain ⟨Pm, hPm⟩ : ∃ P, P = (edgeQuarkTarget th.nf f).P.minus := ⟨_, rfl⟩
  have hPm' : (Pm : ℂ) ≠ 0 := by
    have : Pm = 1 / 2 := by
      rw [hPm]; change (1 : ℝ) ^ 2 / (2 * 1) = 1 / 2; norm_num
    rw [this]; norm_num
  obtain ⟨CB, pB, hB⟩ := vB_crude Pp Pm
  obtain ⟨CA, pA, hA⟩ := vA_crude
  obtain ⟨C1, p1, h1⟩ := vZ_metric hd hd1 hδ
  obtain ⟨C2, p2, h2⟩ := vZ_crude hd hd1 hδ pB
  obtain ⟨C3, p3, h3⟩ := vZ_crude hd hd1 hδ pA
  obtain ⟨C4, p4, h4⟩ := vMz_bound hd hd1 hδ
  obtain ⟨E, pE, hE⟩ := weight_integral
  obtain ⟨c, pc, hc⟩ := virtEnd_cB_small i hx hx1
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) (1 / 16)).exists_bound_of_continuousOn (virtEndPre_cont e)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp))
  have m0 : 0 < ‖(Pm : ℂ) ^ 2‖ := norm_pos_iff.2 (pow_ne_zero 2 hPm')
  refine ⟨N * (2 * (C1 * 2 * E) + c / ‖(Pm : ℂ) ^ 2‖ * (C2 * (2 / x) * E) + 4 * 2 * (6 * C4 * (2 / x) * E)), fun Q hQ ε e1 e2 => ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hε : ε ≠ 0 := norm_pos_iff.1 (hδ.trans_le e1)
  have hε1 : ε ≠ 1 := fun h => by rw [h, norm_one] at e2; norm_num at e2
  have n1 : 15 / 16 ≤ ‖1 - ε‖ := by
    have := norm_sub_norm_le (1 : ℂ) ε
    rw [norm_one] at this; linarith
  have n0 : (1 : ℂ) - ε ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := kin_large hx hx1 hQ
  have w1 : (vtxW th.nf f i x Q ε).1 = cA i x Q / (1 - ε) := by
    rw [eq_div_iff n0, ← (coef_edge (nonVacuityScheme th).ct f i x Q 1 hε1).1]; rfl
  have w2 : (vtxW th.nf f i x Q ε).2 = cB i x Q ε / (Pm : ℂ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hPm'), ← (coef_edge (nonVacuityScheme th).ct f i x Q 1 hε1).2, hPm]; rfl
  have q1 : -(photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).plus = nx x Q := by
    change - -(nx x Q * 1) = _
    rw [neg_neg, mul_one]
  have q2 : (photonMom (edgeQuarkTarget th.nf f).Pplus (edgeQuarkTarget th.nf f).m x Q).minus = nq x Q := by
    change Q ^ 2 / (2 * nx x Q * 1) = _
    rw [mul_one]; rfl
  obtain ⟨X, hX⟩ : ∃ X, X = nx x Q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = nq x Q := ⟨_, rfl⟩
  rw [← hX] at k1 k2 k4 k5 q1
  rw [← hq] at k3 k4 k6 k7 q2
  have X0 : 0 < X := by linarith
  have q0 : 0 < q := by linarith
  have X1 : X ≤ 1 := by linarith
  have dX : d ≤ X := by linarith
  have aX : |X - x| ≤ 1 / (d * q) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    refine k5.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [k4]; nlinarith
  have eQ : Q ^ (-1 : ℝ) = Q⁻¹ := Real.rpow_neg_one Q
  -- powers of `q⁻`
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; exact Real.rpow_pos_of_pos q0 _
  have Zs : Z ≤ Real.sqrt q := by rw [hZ, Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le k3 (by norm_num)
  have s0 : 0 < Real.sqrt q := Real.sqrt_pos.2 q0
  have Z1 : Z / q ≤ 2 * Q⁻¹ := by
    refine le_trans ?_ k6
    rw [div_le_iff₀ q0]
    refine Zs.trans (le_of_eq ?_)
    nth_rewrite 3 [← Real.mul_self_sqrt q0.le]
    field_simp
  have Z2 : Z ≤ 2 / x * Q := Zs.trans k7
  -- the two modes
  obtain ⟨ccA, cwA, ccB, cwB, cnB⟩ := vcoef_cont Pp Pm X q ε
  obtain ⟨FA, hFA⟩ : ∃ F, F = vZ X q (vE (fun ε K h => vcA ε X q K h) (fun ε _ => vnA ε X) (fun ε K h => vwA ε X q K h) X q ε) := ⟨_, rfl⟩
  obtain ⟨FB, hFB⟩ : ∃ F, F = vZ X q (vE (fun ε K h => vcB Pp Pm ε X q K h) (fun ε K => vnB Pp Pm ε X K)
    (fun ε K h => vwB Pp Pm ε X q K h) X q ε) := ⟨_, rfl⟩
  obtain ⟨FM, hFM⟩ : ∃ F : LF.Momentum → ℂ, F = fun z => gk x * vMz x X q ε |z.1| (‖z.2‖ ^ 2) := ⟨_, rfl⟩
  have mA : Measurable FA := by rw [hFA]; exact measurable_vZ X q (measurable_vE X q ε ccA continuous_const cwA)
  have mB : Measurable FB := by rw [hFB]; exact measurable_vZ X q (measurable_vE X q ε ccB cnB cwB)
  have mM : Measurable FM := by
    rw [hFM]; unfold vMz
    have : Measurable fun z : LF.Momentum => ((‖z.2‖ ^ 2 + 2 * x * |z.1| : ℝ) : ℂ) := by fun_prop
    exact (((this.pow_const (-ε)).const_mul _).sub_const _).const_mul _
  have bA := h3 X q ε (fun ε K h => vcA ε X q K h) (fun ε _ => vnA ε X) (fun ε K h => vwA ε X q K h)
    (fun K h a1 a2 a3 => hA ε X q K h (by linarith) ⟨X0.le, X1⟩ a1 k3 a2 a3) dX X1 k3 e1 e2
  have bB := h2 X q ε (fun ε K h => vcB Pp Pm ε X q K h) (fun ε K => vnB Pp Pm ε X K) (fun ε K h => vwB Pp Pm ε X q K h)
    (fun K h a1 a2 a3 => hB ε X q K h (by linarith) ⟨X0.le, X1⟩ a1 k3 a2 a3) dX X1 k3 e1 e2
  have bAM := h1 x X q ε (by linarith) hdx1 dX k2 aX k3 e1 e2
  simp only [← hFA] at bA bAM
  simp only [← hFB] at bB
  have bM : ∀ z : LF.Momentum, z.1 < 0 → 0 < ‖z.2‖ → ‖FM z‖ ≤ 6 * C4 * Z * vS q z := fun z hz _ => by
    have b := h4 x X q |z.1| (‖z.2‖ ^ 2) ε (by linarith) hx1.le dX X1 k3 (abs_pos.2 hz.ne) (by positivity) e1 e2
    have S1 : 1 ≤ 1 + |z.1| + ‖z.2‖ ^ 2 := by nlinarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
    have H0 : 0 ≤ vHz q z := by
      unfold vHz; split_ifs with h
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg h.le _)
      · exact le_rfl
    have V0 : 0 ≤ 1 + (Real.sqrt |z.1|)⁻¹ := by positivity
    have : (1 + |z.1| + ‖z.2‖ ^ 2) * (1 + (Real.sqrt |z.1|)⁻¹) ≤ vS q z := by
      unfold vS
      calc _ = (1 + |z.1| + ‖z.2‖ ^ 2) * 1 * (1 + (Real.sqrt |z.1|)⁻¹) * 1 := by ring
        _ ≤ (1 + |z.1| + ‖z.2‖ ^ 2) * (1 + |z.1| + ‖z.2‖ ^ 2) * (1 + (Real.sqrt |z.1|)⁻¹) * (1 + vHz q z) := by gcongr; linarith
        _ = _ := by ring
    rw [hFM]
    dsimp only
    rw [norm_mul, norm_real, Real.norm_of_nonneg (gk_props.1 _).1]
    rw [← hZ] at b
    calc _ ≤ 6 * (C4 * (Z * ((1 + |z.1| + ‖z.2‖ ^ 2) * (1 + (Real.sqrt |z.1|)⁻¹)))) := by
          gcongr
          · exact (gk_props.1 _).2
          · exact b.trans (le_of_eq (by ring))
      _ ≤ 6 * (C4 * (Z * vS q z)) := by gcongr
      _ = _ := by ring
  obtain ⟨iA, -⟩ := hE q (C3 * Z) FA q0 (by positivity) mA fun z a b => ((bA z a b).1).trans (le_of_eq (by rw [hZ]; ring))
  obtain ⟨iB, jB⟩ := hE q (C2 * Z) FB q0 (by positivity) mB fun z a b => ((bB z a b).1).trans (le_of_eq (by rw [hZ]; ring))
  obtain ⟨iM, jM⟩ := hE q (6 * C4 * Z) FM q0 (by positivity) mM bM
  obtain ⟨-, jD⟩ := hE q (C1 * (Z / q)) (fun z => FA z - FM z) q0 (by positivity) (mA.sub mM) fun z a b => by
    rw [hFM]; exact (bAM z a b).trans (le_of_eq (by rw [hZ]; ring))
  -- the exact cut
  have hG := struckDens_edge th.nf f
  have pv : ∀ {A B : ℂ} {c' : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℂ → ℝ → ℂ} {w : ℂ → ℝ → ℝ → ℂ × ℂ}, VMode A B Pp Pm X q c' n w →
      Integrable (fun z : LF.Momentum => (bW z : ℂ) * vZ X q (vE c' n w X q ε) z) →
      virtPol (edgeDens th.nf f) A B Pp Pm X q ε = Gamma (1 + ε) * vB ε * ∫ z : LF.Momentum, (bW z : ℂ) * vZ X q (vE c' n w X q ε) z :=
    fun {A B c' n w} hV hi => by
    obtain ⟨g1, g2⟩ := virtPol_closed hG (by norm_num) X0 q0 hV hε (by linarith)
    have g3 : Gamma (1 + ε) * vB ε ≠ 0 := by
      have hr := abs_le.1 ((abs_re_le_norm ε).trans e2)
      refine mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith)) ?_
      unfold vB
      exact div_ne_zero (pow_ne_zero 2 (Gamma_ne_zero_of_re_pos (by simp; linarith))) (Gamma_ne_zero_of_re_pos (by simp; linarith))
    have g4 : ∀ m : LF.Momentum, vDens (edgeDens th.nf f) X q m * (Gamma (1 + ε) * vB ε * vE c' n w X q ε (m.1 - X)
        (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) = Gamma (1 + ε) * vB ε *
          (vDens (edgeDens th.nf f) X q m * vE c' n w X q ε (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X)))) := fun m => by ring
    simp only [g4] at g1 g2
    have g5 := (integrable_const_mul_iff (IsUnit.mk0 _ g3) _).1 g1
    rw [g2, integral_const_mul, target_rep th.nf f X q (vE c' n w X q ε) g5 hi]
  have vA := pv (vMode_metric Pp Pm X q) (by rw [← hFA]; exact iA)
  have vB' := pv (vMode_momenta Pp Pm X q) (by rw [← hFB]; exact iB)
  rw [← hFA] at vA
  rw [← hFB] at vB'
  have key : vtxDV th.nf f e i x Q ε = virtEndPre e ε * (cA i x Q / (1 - ε) * (∫ z : LF.Momentum, (bW z : ℂ) * (FA z - FM z)) +
      cB i x Q ε / (Pm : ℂ) ^ 2 * (∫ z : LF.Momentum, (bW z : ℂ) * FB z) +
      (cA i x Q - regCoef i x) / (1 - ε) * ∫ z : LF.Momentum, (bW z : ℂ) * FM z) := by
    have es : ∫ z : LF.Momentum, (bW z : ℂ) * (FA z - FM z) = (∫ z : LF.Momentum, (bW z : ℂ) * FA z) - ∫ z : LF.Momentum, (bW z : ℂ) * FM z := by
      rw [← integral_sub iA iM]; simp only [mul_sub]
    unfold vtxDV
    rw [region_terms e i hx hx1 k4 hε e2, es]
    unfold vtxLin
    dsimp only
    rw [w1, w2, q1, q2, ← hPp, ← hPm, vA, vB', hFM]
    unfold virtEndPre
    ring
  obtain ⟨a1, -, a3⟩ := cA_bounds i hx hx1 hQ0
  have i1 : ‖(1 - ε)‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have Qi : 0 < Q⁻¹ := by positivity
  have t1 : ‖cA i x Q / (1 - ε) * (∫ z : LF.Momentum, (bW z : ℂ) * (FA z - FM z))‖ ≤ 2 * (C1 * 2 * E) * Q⁻¹ := by
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_inv]
    calc _ ≤ 1 * 2 * (C1 * (2 * Q⁻¹) * E) := by gcongr; exact jD.trans (by gcongr)
      _ = _ := by ring
  have t2 : ‖cB i x Q ε / (Pm : ℂ) ^ 2 * (∫ z : LF.Momentum, (bW z : ℂ) * FB z)‖ ≤ c / ‖(Pm : ℂ) ^ 2‖ * (C2 * (2 / x) * E) * Q⁻¹ := by
    rw [norm_mul, norm_div]
    calc _ ≤ c / Q ^ 2 / ‖(Pm : ℂ) ^ 2‖ * (C2 * (2 / x * Q) * E) := by
          gcongr
          · exact hc Q hQ0 ε e2
          · exact jB.trans (by gcongr)
      _ = _ := by field_simp
  have t3 : ‖(cA i x Q - regCoef i x) / (1 - ε) * ∫ z : LF.Momentum, (bW z : ℂ) * FM z‖ ≤ 4 * 2 * (6 * C4 * (2 / x) * E) * Q⁻¹ := by
    rw [norm_mul, div_eq_mul_inv, norm_mul, norm_inv]
    calc _ ≤ 4 / Q ^ 2 * 2 * (6 * C4 * (2 / x * Q) * E) := by gcongr; exact jM.trans (by gcongr)
      _ = _ := by field_simp
  rw [key, norm_mul, eQ, mul_assoc N, add_mul, add_mul]
  have hNe := hN ε (mem_closedBall_zero_iff.2 e2)
  gcongr
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)

/-- **[P5.V.1.X10.32] The virtual vertex cut minus its region terms is small at `ε ≠ 0`,** for both structure functions. -/
theorem epsSmall_vtxDV (th : QCDTheory) (f : Fin th.nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    EpsSmall (vtxDV th.nf f e i x) := by
  refine ⟨1 / 16, by norm_num, -1, 1, one_pos, fun δ hδ => ?_, fun δ hδ => ?_⟩ <;>
    obtain ⟨C, hC⟩ := vtxDV_bound th f e i hx hx1 hδ
  · exact ⟨C, (eventually_ge_atTop 2).mono fun Q hQ ε h1 h2 => hC Q hQ ε h1 h2⟩
  · refine ⟨C, (eventually_ge_atTop 2).mono fun Q hQ ε h1 h2 => hC Q hQ ε ?_ h2⟩
    have := abs_re_le_norm ε
    rwa [h1, abs_neg, abs_of_pos hδ] at this

end DISFact.NonVac
