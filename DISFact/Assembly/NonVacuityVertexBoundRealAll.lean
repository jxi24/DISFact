import DISFact.Assembly.NonVacuityLadderBoundTot
import DISFact.Assembly.NonVacuityVertexBoundRealGrow
import DISFact.Assembly.NonVacuityVertexBoundRealLim
import DISFact.Assembly.NonVacuityVertexBoundRealMom
import DISFact.Assembly.NonVacuityVertexBoundRealReg

/-!
# [P5.V.1.X11] The exact real vertex cut minus its region terms is `EpsSmall`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE NonVacuityPdf

/-- **[P5.V.1.X11.h39]** The real cut splits into the metric mode and the momenta mode. -/
theorem real_modes (nf : ℕ) (f : Fin nf) {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (A B : ℂ) {ε : ℂ} (hε : ‖ε‖ < 1 / 8) (c : ℂ) :
    c * realRes (edgeDens nf f) (realNum 1 (1 / 2) x q A B ε) x q ε + realRest (edgeDens nf f) (realNum 1 (1 / 2) x q A B ε) x q ε =
      (c * realRes (edgeDens nf f) (realNum 1 (1 / 2) x q A 0 ε) x q ε + realRest (edgeDens nf f) (realNum 1 (1 / 2) x q A 0 ε) x q ε) +
      (c * realRes (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q ε + realRest (edgeDens nf f) (realNum 1 (1 / 2) x q 0 B ε) x q ε) := by
  have h := fun A B : ℂ => real_linear (Pp := 1) (Pm := 1 / 2) (struckDens_edge nf f) (by norm_num) (quadDens_edge nf f) (by norm_num) hx hq A B ε hε
  have hc : ∀ i, realCoef A B ε i = realCoef A 0 ε i + realCoef 0 B ε i := fun i => by
    fin_cases i <;> simp [realCoef]
  rw [(h A B).1, (h A B).2, (h A 0).1, (h A 0).2, (h 0 B).1, (h 0 B).2]
  simp only [hc, add_mul, Finset.sum_add_distrib]
  ring

/-- **[P5.V.1.X11.h40]** The limit of the metric mode minus the region terms, written with the two differences. -/
theorem region_diff (e : ℝ) (i : StructFn) {x Q q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hq : 0 < q) (cA' : ℂ) {ε : ℂ} (hε : ε.re < 0)
    (hε1 : ‖ε‖ ≤ 1 / 4) (Z : ℂ) (hZ : Z = (∫ z, (bW z : ℂ)) * limH x ε - 2 * x * (Gamma ε * Gamma (1 - ε)) * ((q⁻¹ : ℝ) : ℂ) ^ (-ε) * limU x ε) :
    genNorm (virtC e) ε * ((4 : ℂ) ^ ε * sinInt ε * (metC0 (cA' / (1 - ε)) ε q * Z)) - (vtxT e i x Q ε + vtxUR e i x ε) =
      genNorm (virtC e) ε * sinInt ε * (-(cA' - regCoef i x) / 4) * (((2 * q : ℝ) : ℂ) ^ (-ε) * ((∫ z, (bW z : ℂ)) * limH x ε) -
        2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * limU x ε) +
      genNorm (virtC e) ε * sinInt ε * (-(regCoef i x) / 4) * ((((2 * q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)) * ((∫ z, (bW z : ℂ)) * limH x ε)) := by
  have h1 : (1 - ε : ℂ) ≠ 0 := fun h => by
    have : ε = 1 := by linear_combination -h
    rw [this, norm_one] at hε1; norm_num at hε1
  have h4 : (4 : ℂ) ^ ε * (4 : ℂ) ^ (-ε) = 1 := by rw [← cpow_add _ _ (by norm_num), add_neg_cancel, cpow_zero]
  have h2 : ((2 * q : ℝ) : ℂ) ^ (-ε) * ((q⁻¹ : ℝ) : ℂ) ^ (-ε) = (2 : ℂ) ^ (-ε) := by
    rw [← mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← ofReal_mul, mul_inv_cancel_right₀ hq.ne']; norm_num
  rw [← limH_eq e i hx hx1 hQ hε hε1, ← limU_eq e i hx hx1 hε hε1, ← real_norm e hε1, hZ]
  unfold metC0
  rw [div_mul_cancel₀ _ h1]
  obtain ⟨P, hP⟩ : ∃ P, P = ((2 * q : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ((q⁻¹ : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (4 : ℂ) ^ ε := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = (4 : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Gamma ε * Gamma (1 - ε) := ⟨_, rfl⟩
  rw [← hP, ← hR] at h2
  rw [← hS, ← hS'] at h4
  rw [← hP, ← hR, ← hS, ← hS', ← hG, ← h2]
  linear_combination (genNorm (virtC e) ε * sinInt ε * (-cA' / 4) * P * ((∫ z, (bW z : ℂ)) * limH x ε - 2 * x * G * R * limU x ε)) * h4

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X11.29] The exact real cut minus the region terms falls like `Q^{-1/2}`** on every line `Re ε = -δ` near `0`. -/
theorem vtxDR_decay (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ᶠ Q in atTop, ∀ ε : ℂ, ε.re = -δ → ‖ε‖ ≤ r → ‖vtxDR nf f e i x Q ε‖ ≤ C * Q ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨r1, hr1, N, hN, hNb⟩ := bdd_near (analyticAt_genNorm (virtC e)).continuousAt
  obtain ⟨r2, hr2, S, hS, hSb⟩ := bdd_near analyticAt_sinInt.1.continuousAt
  refine ⟨min (min r1 r2) (1 / 16), by positivity, fun δ hδ => ?_⟩
  by_cases hδ1 : δ ≤ 1 / 16
  swap
  · refine ⟨0, Eventually.of_forall fun Q ε h1 h2 => absurd ?_ hδ1⟩
    have h3 := (abs_le.1 (abs_re_le_norm ε)).1
    have h4 := h2.trans (min_le_right _ _)
    linarith
  obtain ⟨C1, hC1, k1⟩ := metric_near nf f hx hx1 hδ (by linarith) 1 (1 / 2)
  obtain ⟨C2, hC2, k2⟩ := mom_bound nf f hδ (by linarith)
  obtain ⟨C3, hC3, k3⟩ := lim_total hx hx1 hδ (by linarith)
  obtain ⟨C4, hC4, k4⟩ := line_const hδ (by linarith)
  obtain ⟨b, hb⟩ : ∃ b, b = ‖∫ z, (bW z : ℂ)‖ := ⟨_, rfl⟩
  have b0 : 0 ≤ b := hb ▸ norm_nonneg _
  obtain ⟨K, hK⟩ : ∃ K, K = N * (S * (2 * C1 * 2)) + N * (C2 * 32) + N * S * 1 * (b * C3 + 2 * C4 * 2 * C3) + N * S * 1 * (1 / δ * (b * C3)) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K * (2 / x), ?_⟩
  filter_upwards [eventually_ge_atTop (2 / x)] with Q hQ ε hεδ hεr
  have hxi : 2 ≤ 2 / x := by rw [le_div_iff₀ hx]; linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have e1 : ‖ε‖ ≤ r1 := hεr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ‖ε‖ ≤ r2 := hεr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ‖ε‖ ≤ 1 / 16 := hεr.trans (min_le_right _ _)
  have e4 : ‖ε‖ ≤ 1 / 4 := by linarith
  have hneg : ε.re < 0 := by linarith
  have hne : ε ≠ 1 := fun h => by rw [h, norm_one] at e3; norm_num at e3
  obtain ⟨n1, n2, q1, q2, n3, q3, -⟩ := kin_large hx hx1 (hxi.trans hQ)
  have q0 : 0 < nq x Q := by linarith
  have n0 : 0 < nx x Q := by linarith
  have hQ2 : 0 < Q ^ 2 := by positivity
  -- the exact cut
  have hP1 : (edgeQuarkTarget nf f).Pplus = 1 := rfl
  have hm : (edgeQuarkTarget nf f).m = 1 := rfl
  have p1 : -(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus = nx x Q := by simp [photonMom, nx, hP1, hm]
  have p2 : (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus = nq x Q := by simp [photonMom, nq, nx, hP1, hm]
  have p3 : (edgeQuarkTarget nf f).P.plus = 1 := by simp [TargetSubgraph.P, hP1]
  have p4 : (edgeQuarkTarget nf f).P.minus = 1 / 2 := by simp [TargetSubgraph.P, hP1, hm]
  obtain ⟨w1, w2⟩ := photon_edge nf f i x (Q := Q) hne
  have hex := real_final_form nf f e i hx hQ0 (show ‖ε‖ < 1 / 8 by linarith)
  dsimp only at hex
  have w1' : (photonSplit (4 - 2 * ε) (edgeQuarkTarget nf f).P (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i).1 =
    cA i x Q / (1 - ε) := w1
  have w2' : (photonSplit (4 - 2 * ε) (edgeQuarkTarget nf f).P (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i).2 =
    4 * cB i x Q ε := w2
  rw [w1', w2', p1, p2, p3, p4, real_modes nf f n0 q0 _ _ (by linarith)] at hex
  unfold vtxDR
  rw [hex]
  obtain ⟨EA, hEA⟩ : ∃ EA, EA = -((nq x Q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes (edgeDens nf f) (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) 0 ε)
    (nx x Q) (nq x Q) ε + realRest (edgeDens nf f) (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) 0 ε) (nx x Q) (nq x Q) ε := ⟨_, rfl⟩
  obtain ⟨EB, hEB⟩ : ∃ EB, EB = -((nq x Q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes (edgeDens nf f) (realNum 1 (1 / 2) (nx x Q) (nq x Q) 0 (4 * cB i x Q ε) ε)
    (nx x Q) (nq x Q) ε + realRest (edgeDens nf f) (realNum 1 (1 / 2) (nx x Q) (nq x Q) 0 (4 * cB i x Q ε) ε) (nx x Q) (nq x Q) ε := ⟨_, rfl⟩
  rw [← hEA, ← hEB]
  obtain ⟨a1, a2, a3⟩ := cA_bounds i hx hx1 hQ0
  have qi : x - nx x Q ≤ (nq x Q)⁻¹ := by
    have h1 : (nq x Q)⁻¹ = 2 * nx x Q / Q ^ 2 := by rw [q2]; field_simp
    rw [(nx_rel hx hQ0).1, h1]
    refine div_le_div_of_nonneg_right ?_ hQ2.le
    nlinarith [mul_pos hx n0]
  have hA : ‖cA i x Q / (1 - ε)‖ ≤ 2 := by
    have : 1 / 2 ≤ ‖(1 - ε : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ε
      rw [norm_one] at this; linarith
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have g1 := k1 (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) ε q1 (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact qi) n1 (by linarith) e4 hεδ
  have g2 := k2 (nx x Q) (nq x Q) (4 * cB i x Q ε) ε n0 q1 e4 hεδ
  rw [← hEA] at g1
  rw [← hEB] at g2
  obtain ⟨l1, l2, l3⟩ := k3 ε e4 hεδ
  obtain ⟨-, l4⟩ := l3 (nq x Q)⁻¹ (inv_pos.2 q0) (inv_le_one_of_one_le₀ q1)
  obtain ⟨-, -, g4⟩ := k4 ε hεδ
  have hreg := region_diff e i hx hx1 hQ0 q0 (cA i x Q) hneg e4 _ l4
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (4 : ℂ) ^ ε * sinInt ε * (metC0 (cA i x Q / (1 - ε)) ε (nq x Q) * ∫ z, limZ x (nq x Q)⁻¹ ε z) := ⟨_, rfl⟩
  rw [← hZ] at g1 hreg
  -- sizes
  obtain ⟨P, hP⟩ : ∃ P, P = (2 * nq x Q) ^ δ := ⟨_, rfl⟩
  have P1 : 1 ≤ P := by rw [hP]; exact Real.one_le_rpow (by linarith) hδ.le
  have hi : 1 / Q ^ 2 ≤ 1 / Q := one_div_le_one_div_of_le hQ0 (by nlinarith)
  have qi0 : 0 < 1 / Q := by positivity
  have hsq : Real.sqrt (nq x Q)⁻¹ ≤ 2 * (1 / Q) := by rw [Real.sqrt_inv, one_div]; exact q3
  have hNε := hNb ε e1
  have hSε := hSb ε e2
  rw [← hP] at g1
  have t1 : ‖genNorm (virtC e) ε * (EA - Z)‖ ≤ N * (S * (2 * C1 * 2)) * (P * (1 / Q)) := by
    rw [norm_mul]
    calc _ ≤ N * (S * (2 * C1 * P * (2 * (1 / Q)))) := by
          refine mul_le_mul hNε (g1.trans ?_) (norm_nonneg _) hN
          gcongr
      _ = _ := by ring
  have t2 : ‖genNorm (virtC e) ε * EB‖ ≤ N * (C2 * 32) * (P * (1 / Q)) := by
    have hB : ‖4 * cB i x Q ε‖ ≤ 32 * (1 / Q) := by
      rw [norm_mul, Complex.norm_ofNat]
      have := cB_small i hx hx1 hQ0 (show ‖ε‖ ≤ 1 / 8 by linarith)
      rw [div_eq_mul_one_div] at this
      linarith
    have hqq : nq x Q * nq x Q ^ (δ - 1) ≤ P := by
      rw [Real.rpow_sub_one q0.ne', mul_div_cancel₀ _ q0.ne', hP]
      exact Real.rpow_le_rpow q0.le (by linarith) hδ.le
    have qq0 : 0 ≤ nq x Q * nq x Q ^ (δ - 1) := by positivity
    rw [norm_mul]
    calc _ ≤ N * (C2 * (32 * (1 / Q)) * P) := by
          refine mul_le_mul hNε (g2.trans ?_) (norm_nonneg _) hN
          rw [mul_assoc _ (nq x Q)]
          gcongr
      _ = _ := by ring
  have hbH : ‖(∫ z, (bW z : ℂ)) * limH x ε‖ ≤ b * C3 := by rw [norm_mul, ← hb]; exact mul_le_mul_of_nonneg_left l1 b0
  have n4 : ‖((2 * nq x Q : ℝ) : ℂ) ^ (-ε)‖ = P := by rw [norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, hεδ, neg_neg, hP]
  have hNS : ‖genNorm (virtC e) ε * sinInt ε‖ ≤ N * S := by rw [norm_mul]; exact mul_le_mul hNε hSε (norm_nonneg _) hN
  have two : ‖(2 : ℂ) ^ (-ε)‖ ≤ 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re, hεδ, neg_neg]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)
  have t3 : ‖genNorm (virtC e) ε * sinInt ε * (-(cA i x Q - regCoef i x) / 4) * (((2 * nq x Q : ℝ) : ℂ) ^ (-ε) * ((∫ z, (bW z : ℂ)) * limH x ε) -
      2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * limU x ε)‖ ≤ N * S * 1 * (b * C3 + 2 * C4 * 2 * C3) * (P * (1 / Q)) := by
    have m1 : ‖(-(cA i x Q - regCoef i x) / 4 : ℂ)‖ ≤ 1 / Q := by
      rw [norm_div, norm_neg, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
      have : 4 / Q ^ 2 = 4 * (1 / Q ^ 2) := by ring
      linarith
    have m2 : ‖(2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * limU x ε : ℂ)‖ ≤ 2 * C4 * 2 * C3 := by
      have : ‖(2 * x : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_ofNat]; linarith
      rw [norm_mul, norm_mul, norm_mul (2 * x : ℂ)]
      gcongr
    have m3 : ‖((2 * nq x Q : ℝ) : ℂ) ^ (-ε) * ((∫ z, (bW z : ℂ)) * limH x ε) - 2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * limU x ε‖ ≤
        P * (b * C3 + 2 * C4 * 2 * C3) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul (((2 * nq x Q : ℝ) : ℂ) ^ (-ε)), n4, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_left hbH (by linarith)) (m2.trans ?_)
      exact le_mul_of_one_le_left (by positivity) P1
    rw [norm_mul, norm_mul]
    calc _ ≤ N * S * (1 / Q) * (P * (b * C3 + 2 * C4 * 2 * C3)) :=
          mul_le_mul (mul_le_mul hNS m1 (norm_nonneg _) (by positivity)) m3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t4 : ‖genNorm (virtC e) ε * sinInt ε * (-(regCoef i x) / 4) * ((((2 * nq x Q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)) *
      ((∫ z, (bW z : ℂ)) * limH x ε))‖ ≤ N * S * 1 * (1 / δ * (b * C3)) * (P * (1 / Q)) := by
    have m1 : ‖(-(regCoef i x) / 4 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_neg, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]; linarith
    have qx : 0 < Q ^ 2 / x := by positivity
    have r0 : 0 < x / nx x Q := by positivity
    have er : 2 * nq x Q = Q ^ 2 / x * (x / nx x Q) := by rw [q2]; field_simp
    have m2 : ‖((2 * nq x Q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)‖ ≤ P * (1 / δ * (1 / Q)) := by
      have h1 := cpow_sub_one_le r0 (w := -ε) (by rw [neg_re, hεδ, neg_neg]; exact hδ) (by rw [neg_re, hεδ, neg_neg]; linarith)
      have h2 : |x / nx x Q - 1| ≤ 1 / Q := by
        have h3 := (nx_rel hx hQ0).1
        have h4 : x / nx x Q - 1 = x * nx x Q * (1 / Q ^ 2) := by
          have : x / nx x Q - 1 = (x - nx x Q) / nx x Q := by field_simp
          rw [this, h3]; field_simp
        rw [h4, abs_of_pos (by positivity)]
        have : x * nx x Q ≤ 1 := by nlinarith
        exact (mul_le_of_le_one_left (by positivity) this).trans hi
      have h5 : ((2 * nq x Q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) = ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * (((x / nx x Q : ℝ) : ℂ) ^ (-ε) - 1) := by
        rw [er, ofReal_mul (Q ^ 2 / x), mul_cpow_ofReal_nonneg qx.le r0.le]; ring
      have h6 : ‖((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)‖ ≤ P := by
        rw [norm_cpow_eq_rpow_re_of_pos qx, neg_re, hεδ, neg_neg, hP]
        refine Real.rpow_le_rpow qx.le ?_ hδ.le
        rw [er]; exact le_mul_of_one_le_right qx.le (by rw [one_le_div n0]; exact n2)
      rw [h5, norm_mul]
      refine mul_le_mul h6 (h1.trans ?_) (norm_nonneg _) (by linarith)
      rw [neg_re, hεδ, neg_neg, norm_neg]
      exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hδ.le) h2 (abs_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, norm_mul (_ - _)]
    calc _ ≤ N * S * 1 * (P * (1 / δ * (1 / Q)) * (b * C3)) :=
          mul_le_mul (mul_le_mul hNS m1 (norm_nonneg _) (by positivity)) (mul_le_mul m2 hbH (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  -- the sum
  have hsum : genNorm (virtC e) ε * (EA + EB) - (vtxT e i x Q ε + vtxUR e i x ε) =
      genNorm (virtC e) ε * (EA - Z) + genNorm (virtC e) ε * EB + (genNorm (virtC e) ε * Z - (vtxT e i x Q ε + vtxUR e i x ε)) := by ring
  have hPQ : P * (1 / Q) ≤ 2 / x * Q ^ (-(1 / 2 : ℝ)) := by
    have h1 : 2 * nq x Q ≤ 2 / x * Q ^ 2 := by
      have : 2 / x * Q ^ 2 = 2 / x * nx x Q * (2 * nq x Q) := by rw [q2]; ring
      rw [this]
      refine le_mul_of_one_le_left (by linarith) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hx]; linarith
    have h2 : P ≤ 2 / x * Q ^ (1 / 2 : ℝ) := by
      calc P ≤ (2 / x * Q ^ 2) ^ δ := by rw [hP]; exact Real.rpow_le_rpow (by linarith) h1 hδ.le
        _ = (2 / x) ^ δ * Q ^ (2 * δ) := by rw [Real.mul_rpow (by positivity) hQ2.le, ← Real.rpow_two, ← Real.rpow_mul hQ0.le]
        _ ≤ _ := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) (by positivity) (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)
    have h3 : Q ^ (1 / 2 : ℝ) * (1 / Q) = Q ^ (-(1 / 2 : ℝ)) := by
      rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub_one hQ0.ne', mul_one_div]
    calc _ ≤ 2 / x * Q ^ (1 / 2 : ℝ) * (1 / Q) := mul_le_mul_of_nonneg_right h2 qi0.le
      _ = _ := by rw [mul_assoc, h3]
  rw [hsum, hreg]
  calc _ ≤ K * (P * (1 / Q)) := by
        refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) ((norm_add_le _ _).trans (add_le_add t3 t4))).trans
          (le_of_eq ?_))
        rw [hK]; ring
    _ ≤ K * (2 / x * Q ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hPQ K0
    _ = _ := by ring

/-- **[P5.V.1.X11] The exact real vertex cut minus its region terms is `EpsSmall`**, for both structure functions and `0 < x < 1`. -/
theorem epsSmall_vtxDR (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : EpsSmall (vtxDR nf f e i x) := by
  obtain ⟨r1, hr1, M, h1⟩ := vtxDR_grow nf f e i hx hx1
  obtain ⟨r2, hr2, h2⟩ := vtxDR_decay nf f e i hx hx1
  refine ⟨min r1 r2, by positivity, M, 1 / 2, by norm_num, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨C, hC⟩ := h1 δ hδ
    exact ⟨C, hC.mono fun Q h ε a b => h ε a (b.trans (min_le_left _ _))⟩
  · obtain ⟨C, hC⟩ := h2 δ hδ
    exact ⟨C, hC.mono fun Q h ε a b => h ε a (b.trans (min_le_right _ _))⟩

end DISFact.NonVac
