import DISFact.Assembly.NonVacuityVertexVirtPole

/-!
# [P5.V.1.X6] Analytic coefficients of the poles of the exact virtual vertex cut: bounds
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

set_option maxHeartbeats 1600000

/-- **[P5.V.1.X6.h40]** Norm of a product. -/
theorem norm_mul_le_of {a b : ℂ} {a' b' : ℝ} (ha : ‖a‖ ≤ a') (hb : ‖b‖ ≤ b') : ‖a * b‖ ≤ a' * b' :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- **[P5.V.1.X6.h41]** Norms of powers of a positive bracket for `|ε| ≤ 1/8`. -/
theorem norm_cpow_pos {Δ D : ℝ} (hΔ : 0 < Δ) (hD : Δ ≤ D) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 8) :
    ‖(Δ : ℂ) ^ (-1 - ε)‖ ≤ Δ ^ (-(1 + ε.re)) ∧ ‖(Δ : ℂ) ^ (-ε)‖ ≤ (D + 1) * Δ ^ (-(1 / 8) : ℝ) := by
  rw [norm_cpow_eq_rpow_re_of_pos hΔ, norm_cpow_eq_rpow_re_of_pos hΔ]
  refine ⟨le_of_eq (by congr 1; simp; ring), ?_⟩
  exact rpow_small hΔ hD ((Complex.abs_re_le_norm ε).trans hε)

/-- **[P5.V.1.X6.h42]** The prefactors on the support. -/
theorem pref_le {X qm p T y : ℝ} (h : VirtSupp X qm p T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ‖((y * p⁻¹ / 2 : ℝ) : ℂ)‖ ≤ X⁻¹ * y ∧ ‖((X / (p - X) : ℝ) : ℂ)‖ ≤ (p - X)⁻¹ ∧ ‖((p⁻¹ / (4 * X) : ℝ) : ℂ)‖ ≤ X⁻¹ * X⁻¹ ∧
      ‖((T : ℝ) : ℂ) / 2‖ ≤ qm := by
  obtain ⟨hp, hX1, -, hi2, -, -, -, -, -, hT⟩ := h.facts
  have hK := h.K0
  have h1 := h.X0
  have hy0 := hy.1
  have i0 : 0 < p⁻¹ := inv_pos.2 hp
  have x0 : 0 < X⁻¹ := inv_pos.2 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left hi2.le hy0.le
    have : 0 ≤ y * p⁻¹ := by positivity
    linarith
  · rw [norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hK.le) hX1.le
  · rw [norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_inv]
    refine mul_le_mul hi2.le ?_ (by positivity) x0.le
    linarith
  · rw [norm_div, norm_real, Real.norm_of_nonneg h.T0]
    simp only [Complex.norm_ofNat]
    linarith

/-- **[P5.V.1.X6.h43]** The first region against the density, for every `0 ≤ τ < 1`. -/
theorem low_dens {X qm p T g L y τ e e' : ℝ} (h : VirtSupp X qm p T) (hL : 0 ≤ L) (hg : g ≤ L * (qm - T / (2 * (p - X))))
    (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ico (0 : ℝ) 1) (he0 : 0 ≤ e) (he1 : e ≤ 9 / 8) (hf0 : 0 ≤ e') (hf1 : e' ≤ 11 / 8) :
    g * (y * (((p - X) * y * p⁻¹) ^ (-e) *
        virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ ^ (-e'))) ≤
      L * VirtSupp.bC X qm * ((p - X) ^ (-(13 / 8) : ℝ) * virtOm (15 / 16) y) * (1 - τ) ^ (-(15 / 16) : ℝ) := by
  have b := h.bound_low hy hτ he0 he1 hf0 hf1 (β := 15 / 16) le_rfl
  obtain ⟨b1, -, -⟩ := h.BL hy hτ
  obtain ⟨hp, -, -, -, -, -, ha, -, -, -⟩ := h.facts
  have hy0 := hy.1
  have hK := h.K0
  have h1 := h.X0
  set a := qm - T / (2 * (p - X))
  set b' := virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ
  have hb' : 0 < b' := lt_of_lt_of_le (by positivity) b1
  have n1 : 0 ≤ ((p - X) * y * p⁻¹) ^ (-e) := Real.rpow_nonneg (by positivity) _
  have n2 : 0 ≤ b' ^ (-e') := Real.rpow_nonneg hb'.le _
  calc _ ≤ (L * a) * (y * (((p - X) * y * p⁻¹) ^ (-e) * b' ^ (-e'))) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = L * (y * ((p - X) * y * p⁻¹) ^ (-e) * b' ^ (-e') * a) := by ring
    _ ≤ L * _ := mul_le_mul_of_nonneg_left b hL
    _ = _ := by ring

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ}

/-- **[P5.V.1.X6.h44]** Support alternative for [P5.V.1.X6.d32]. -/
theorem vDens_supp (hG : StruckDens G M L) (hX : 0 < X) (hq : 0 < qm) (m : LF.Momentum) :
    (VirtSupp X qm m.1 (‖m.2‖ ^ 2) ∧ outDom X qm (13 / 8) m = (m.1 - X) ^ (-(13 / 8) : ℝ) ∧
      ‖vDens G X qm m‖ ≤ L * (qm - ‖m.2‖ ^ 2 / (2 * (m.1 - X)))) ∨ (vDens G X qm m = 0 ∧ outDom X qm (13 / 8) m = 0) := by
  rcases dens_supp hG hX hq m with ⟨h, ho, hd⟩ | ⟨hd, ho⟩
  · left
    refine ⟨h, ho, ?_⟩
    unfold vDens; rw [ite_eq_left h.K0]; exact hd
  · right
    refine ⟨?_, ho⟩
    unfold vDens
    split_ifs with hK
    exacts [hd hK, rfl]

/-- **[P5.V.1.X6.h45] The jet coefficient is dominated,** uniformly for `|ε| ≤ 1/8`. -/
theorem famJ_bound (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ m : LF.Momentum, ∀ y ∈ Ioo (0 : ℝ) 1,
      ‖famJ G A B Pp Pm X qm ε m y‖ ≤ C * (outDom X qm (13 / 8) m * virtOm (15 / 16) y) := by
  obtain ⟨N, hN0, hN⟩ := exists_numBound A B Pp Pm X qm
  have hbC : 0 ≤ VirtSupp.bC X qm := by unfold VirtSupp.bC; positivity
  refine ⟨X⁻¹ * N * (L * VirtSupp.bC X qm), by positivity, fun ε hε m y hy => ?_⟩
  rcases vDens_supp hG hX hq m with ⟨h, ho, hd⟩ | ⟨hd, ho⟩
  swap
  · unfold famJ; rw [hd, ho]; simp
  have hr := abs_le.1 ((Complex.abs_re_le_norm ε).trans hε)
  obtain ⟨cc, -⟩ := centre_le h (Ioo_subset_Icc_self hy) (τ := 0) ⟨le_rfl, zero_le_one⟩
  rw [show (0 * ((m.1 - X) * y * m.1⁻¹) + (1 - 0) * y) * ‖m.2‖ ^ 2 = y * ‖m.2‖ ^ 2 by ring] at cc
  have a1 := (hN ε (by linarith) h y (Ioo_subset_Icc_self hy) _ cc).1
  obtain ⟨b1, -, b3⟩ := h.BL hy (τ := 0) ⟨le_rfl, zero_lt_one⟩
  obtain ⟨hp, -, -, -, -, -, ha, -, -, -⟩ := h.facts
  have hK := h.K0
  have hy0 := hy.1
  have l := low_dens h hL hd hy (τ := 0) ⟨le_rfl, zero_lt_one⟩ (e := 1 + ε.re) (e' := 1 + ε.re) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [sub_zero, Real.one_rpow, mul_one] at l
  have u1 := (norm_cpow_pos (Δ := (m.1 - X) * y * m.1⁻¹) (by positivity) le_rfl hε).1
  have u2 := (norm_cpow_pos (lt_of_lt_of_le (by positivity) b1) le_rfl hε).1
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) (norm_mul_le_of (pref_le h hy).1 (norm_mul_le_of u1 (norm_mul_le_of a1 u2)))
  rw [ho]
  refine e.trans ?_
  refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left l (show 0 ≤ X⁻¹ * N by positivity)).trans_eq (by ring))

/-- **[P5.V.1.X6.h46] The second region is dominated,** uniformly for `|ε| ≤ 1/8`. -/
theorem famH_bound (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ q : LF.Momentum × (ℝ × ℝ), q.2.1 ∈ Ioo (0 : ℝ) 1 → q.2.2 ∈ Ioo (0 : ℝ) 1 →
      ‖famH G A B Pp Pm X qm ε q.1 q.2.1 q.2.2‖ ≤ C * virtWt X qm (15 / 16) q := by
  obtain ⟨N, hN0, hN⟩ := exists_numBound A B Pp Pm X qm
  refine ⟨X⁻¹ * N * (L * VirtSupp.bC X qm), fun ε hε q hy hτ => ?_⟩
  obtain ⟨m, y, τ⟩ := q
  dsimp only at hy hτ ⊢
  unfold virtWt
  dsimp only
  rcases vDens_supp hG hX hq m with ⟨h, ho, hd⟩ | ⟨hd, ho⟩
  swap
  · unfold famH; rw [hd, ho]; simp
  have hr := abs_le.1 ((Complex.abs_re_le_norm ε).trans hε)
  obtain ⟨-, cc⟩ := centre_le h (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hτ)
  obtain ⟨-, -, -, a4, -, -, -, -⟩ := hN ε (by linarith) h y (Ioo_subset_Icc_self hy) _ cc
  obtain ⟨-, t2, -, -⟩ := h.terms hL hd hy hτ (β := 15 / 16) le_rfl (e := 1 + ε.re) (by linarith) (by linarith)
  obtain ⟨-, bH, -⟩ := h.brackets hy hτ
  have u := (norm_cpow_pos bH.1 bH.2 hε).1
  obtain ⟨r1, r2, -, -⟩ := pref_le h hy
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) (norm_mul_le_of r2 (norm_mul_le_of r1 (norm_mul_le_of a4 u)))
  have hX' : 0 ≤ X⁻¹ * N := by positivity
  rw [ho]
  refine e.trans ?_
  refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left t2 hX').trans_eq (by unfold VirtSupp.wt; ring))

/-- **[P5.V.1.X6.h47] The UV coefficient is dominated,** uniformly for `|ε| ≤ 1/8`. -/
theorem famU_bound (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ q : LF.Momentum × (ℝ × ℝ), q.2.1 ∈ Ioo (0 : ℝ) 1 → q.2.2 ∈ Ioo (0 : ℝ) 1 →
      ‖famU G A B Pp Pm X qm ε q.1 q.2.1 q.2.2‖ ≤ C * virtWt X qm (15 / 16) q := by
  obtain ⟨N, hN0, hN⟩ := exists_numBound A B Pp Pm X qm
  set D := 6 * qm + 1 with hD
  refine ⟨X⁻¹ * qm * N * D * (L * VirtSupp.bC X qm) + X⁻¹ * qm * N * D * (L * VirtSupp.bC X qm) +
    X⁻¹ * X⁻¹ * N * D * (L * qm * (1 + (2 * X * qm)⁻¹)), fun ε hε q hy hτ => ?_⟩
  obtain ⟨m, y, τ⟩ := q
  dsimp only at hy hτ ⊢
  unfold virtWt
  dsimp only
  rcases vDens_supp hG hX hq m with ⟨h, ho, hd⟩ | ⟨hd, ho⟩
  swap
  · unfold famU; rw [hd, ho]; simp
  have hε1 : ‖ε‖ ≤ 1 := by linarith
  obtain ⟨-, a2, -, -, a5, a6, -, -⟩ := hN ε hε1 h y (Ioo_subset_Icc_self hy) 0 (by rw [abs_zero]; linarith)
  obtain ⟨t1, t2, -, t4⟩ := h.terms hL hd hy hτ (β := 15 / 16) le_rfl (e := 1 / 8) (by norm_num) (by norm_num)
  have t1 := t1 (by norm_num)
  have t4 := t4 (by norm_num) (by norm_num)
  obtain ⟨bL, bH, bT⟩ := h.brackets hy hτ
  have uL := (norm_cpow_pos bL.1 bL.2 hε).2
  have uH := (norm_cpow_pos bH.1 bH.2 hε).2
  have uT := (norm_cpow_pos bT.1 bT.2 hε).2
  obtain ⟨r1, r2, r3, r4⟩ := pref_le h hy
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of r1 (norm_mul_le_of (norm_mul_le_of r4 a2) uL))
    (norm_mul_le_of r2 ((norm_sub_le _ _).trans (add_le_add (norm_mul_le_of r1 (norm_mul_le_of (norm_mul_le_of r4 a5) uH))
      (norm_mul_le_of (norm_mul_le_of r3 a6) uT))))))
  have k1 : 0 ≤ X⁻¹ * qm * N * D := by positivity
  have k2 : 0 ≤ X⁻¹ * X⁻¹ * N * D := by positivity
  rw [ho]
  refine e.trans ?_
  refine (le_of_eq (by rw [hD]; ring)).trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 k1) (mul_le_mul_of_nonneg_left t2 k1))
    (mul_le_mul_of_nonneg_left t4 k2)).trans_eq (by unfold VirtSupp.wt; ring))

/-- **[P5.V.1.X6.h48] The rest of the first region is dominated,** uniformly for `|ε| ≤ 1/8`: the difference to `τ = 0` is `O(τ^{1/4})`. -/
theorem famR_bound (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) :
    ∃ C : ℝ, ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 → ∀ q : LF.Momentum × (ℝ × ℝ), q.2.1 ∈ Ioo (0 : ℝ) 1 → q.2.2 ∈ Ioo (0 : ℝ) 1 →
      ‖famR G A B Pp Pm X qm ε q.1 q.2.1 q.2.2‖ ≤ C * virtWt X qm (15 / 16) q := by
  obtain ⟨N, hN0, hN⟩ := exists_numBound A B Pp Pm X qm
  have hbC : 0 ≤ VirtSupp.bC X qm := by unfold VirtSupp.bC; positivity
  set c1 := 2 * qm * (N + N * (4 * qm)) with hc1
  set c2 := N * (2 * (6 * qm) ^ (1 / 4 : ℝ)) with hc2
  have c10 : 0 ≤ c1 := by positivity
  have c20 : 0 ≤ c2 := by positivity
  refine ⟨X⁻¹ * (c1 + c2 + c2) * (L * VirtSupp.bC X qm), fun ε hε q hy hτ => ?_⟩
  obtain ⟨m, y, τ⟩ := q
  dsimp only at hy hτ ⊢
  unfold virtWt
  dsimp only
  rcases vDens_supp hG hX hq m with ⟨h, ho, hd⟩ | ⟨hd, ho⟩
  swap
  · unfold famR; rw [hd, ho]; simp
  have hr := abs_le.1 ((Complex.abs_re_le_norm ε).trans hε)
  have hε1 : ‖ε‖ ≤ 1 := by linarith
  have yI := Ioo_subset_Icc_self hy
  have τI := Ioo_subset_Icc_self hτ
  have τJ : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have oI : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨cc0, -⟩ := centre_le h yI (τ := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨cc, -⟩ := centre_le h yI τI
  rw [show (0 * ((m.1 - X) * y * m.1⁻¹) + (1 - 0) * y) * ‖m.2‖ ^ 2 = y * ‖m.2‖ ^ 2 by ring] at cc0
  have a0 := (hN ε hε1 h y yI _ cc0).1
  obtain ⟨-, a2, -, -, -, -, -, a8⟩ := hN ε hε1 h y yI _ cc
  obtain ⟨b1, -, b3⟩ := h.BL hy τJ
  obtain ⟨d1, -, d3⟩ := h.BL hy oI
  obtain ⟨hp, hX1, hi, -, hs, -, ha, hκ, hκ', hT⟩ := h.facts
  have hK := h.K0
  have hy0 := hy.1
  have hτ0 := hτ.1
  have hT0 := h.T0
  have i0 : 0 < m.1⁻¹ := inv_pos.2 hp
  have l1 := low_dens h hL hd hy τJ (e := 1 + ε.re) (e' := 1 + ε.re) (by linarith) (by linarith) (by linarith) (by linarith)
  have l2 := low_dens h hL hd hy τJ (e := 1 + ε.re) (e' := 1 + ε.re + 1 / 4) (by linarith) (by linarith) (by linarith) (by linarith)
  have l3 := low_dens h hL hd hy oI (e := 1 + ε.re) (e' := 1 + ε.re + 1 / 4) (by linarith) (by linarith) (by linarith) (by linarith)
  have hu0 : 0 < (m.1 - X) * y * m.1⁻¹ := by positivity
  have hu1 : (m.1 - X) * y * m.1⁻¹ ≤ 1 := by
    have e : (m.1 - X) * y * m.1⁻¹ = (m.1 - X) * m.1⁻¹ * y := by ring
    have e' : (m.1 - X) * m.1⁻¹ ≤ 1 := by linarith [mul_pos hX i0]
    rw [e]; nlinarith [mul_pos hK i0, hy.2]
  have u1 := (norm_cpow_pos hu0 le_rfl hε).1
  have uτ := (norm_cpow_pos hτ0 le_rfl hε).1
  have hBτ := lt_of_lt_of_le (show 0 < 2 * X ^ 2 * (qm - ‖m.2‖ ^ 2 / (2 * (m.1 - X))) by positivity) b1
  have hB0 := lt_of_lt_of_le (show 0 < 2 * X ^ 2 * (qm - ‖m.2‖ ^ 2 / (2 * (m.1 - X))) by positivity) d1
  have hdiff : |virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ - virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0| ≤
      τ * (6 * qm) := by
    have hk0 : 0 ≤ vKap X qm m := le_trans (by positivity) hκ
    have hk1 : vKap X qm m ≤ 4 * qm := hκ'
    have e : virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ - virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 =
        τ * ((y - (m.1 - X) * y * m.1⁻¹) * vKap X qm m - y * (2 * X * qm)) := by unfold virtBL; ring
    rw [e, abs_mul, abs_of_pos hτ0]
    refine mul_le_mul_of_nonneg_left ?_ hτ0.le
    have f1 : |(y - (m.1 - X) * y * m.1⁻¹) * vKap X qm m| ≤ 1 * (4 * qm) := by
      rw [abs_mul, abs_of_nonneg hk0]
      exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith [hy.2]⟩) hk1 hk0 zero_le_one
    have f2 : |y * (2 * X * qm)| ≤ 1 * (2 * 1 * qm) := by
      rw [abs_of_nonneg (by positivity)]
      have := hy.2.le
      gcongr
    refine (abs_sub _ _).trans ?_
    linarith
  have τ4 : τ ≤ τ ^ (1 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one τ]; exact Real.rpow_le_rpow_of_exponent_ge hτ0 hτ.2.le (by norm_num)
  have hτ4 : 0 ≤ τ ^ (1 / 4 : ℝ) := Real.rpow_nonneg hτ0.le _
  have nN : ‖virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y
        (((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ) -
      virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ)‖ ≤ τ ^ (1 / 4 : ℝ) * c1 := by
    rw [virtNL_sub]
    have f1 : ‖(((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ) - ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ)‖ ≤ τ ^ (1 / 4 : ℝ) * (2 * qm) := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, show (τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 - y * ‖m.2‖ ^ 2 =
        τ * (((m.1 - X) * y * m.1⁻¹ - y) * ‖m.2‖ ^ 2) by ring, abs_mul, abs_of_pos hτ0, abs_mul, abs_of_nonneg hT0]
      have g1 : |(m.1 - X) * y * m.1⁻¹ - y| ≤ 1 := abs_le.2 ⟨by linarith [hy.2], by linarith⟩
      calc τ * (|(m.1 - X) * y * m.1⁻¹ - y| * ‖m.2‖ ^ 2) ≤ τ ^ (1 / 4 : ℝ) * (1 * (2 * qm)) := by gcongr
        _ = _ := by ring
    have f2 : ‖(((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ) + ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ)‖ ≤ 4 * qm := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    refine (norm_mul_le_of f1 ((norm_add_le _ _).trans (add_le_add a8 (norm_mul_le_of a2 f2)))).trans_eq ?_
    rw [hc1]; ring
  have hs1 : ‖-1 - ε‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_one]; linarith
  have hsr : (-1 - ε).re = -(1 + ε.re) := by simp; ring
  have nB := norm_cpow_sub_cpow_le hBτ hB0 hs1 (by rw [hsr]; linarith)
  rw [hsr, show -(1 + ε.re) - 1 / 4 = -(1 + ε.re + 1 / 4) by ring] at nB
  have uB := (norm_cpow_pos hBτ le_rfl hε).1
  have hd4 : |virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ - virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0| ^ (1 / 4 : ℝ) ≤
      τ ^ (1 / 4 : ℝ) * (6 * qm) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow hτ0.le (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) hdiff (by norm_num)
  set PB := virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ ^ (-(1 + ε.re)) with hPB
  set PC := virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ ^ (-(1 + ε.re + 1 / 4)) with hPC
  set PD := virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 ^ (-(1 + ε.re + 1 / 4)) with hPD
  have pc0 : 0 ≤ PC := Real.rpow_nonneg hBτ.le _
  have pd0 : 0 ≤ PD := Real.rpow_nonneg hB0.le _
  have nB' : ‖((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ : ℝ) : ℂ) ^ (-1 - ε) -
      ((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 : ℝ) : ℂ) ^ (-1 - ε)‖ ≤
        τ ^ (1 / 4 : ℝ) * ((2 * (6 * qm) ^ (1 / 4 : ℝ)) * (PC + PD)) :=
    nB.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 zero_le_two) (add_nonneg pc0 pd0)).trans_eq (by ring))
  have key : ∀ n n0 x x0 : ℂ, ‖n - n0‖ ≤ τ ^ (1 / 4 : ℝ) * c1 → ‖n0‖ ≤ N → ‖x‖ ≤ PB →
      ‖x - x0‖ ≤ τ ^ (1 / 4 : ℝ) * ((2 * (6 * qm) ^ (1 / 4 : ℝ)) * (PC + PD)) →
      ‖n * x - n0 * x0‖ ≤ τ ^ (1 / 4 : ℝ) * (c1 * PB + c2 * PC + c2 * PD) := fun n n0 x x0 h1 h2 h3 h4 => by
    rw [show n * x - n0 * x0 = (n - n0) * x + n0 * (x - x0) by ring]
    refine ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of h1 h3) (norm_mul_le_of h2 h4))).trans_eq ?_
    rw [hc2]; ring
  have e := norm_mul_le_of (le_refl ‖vDens G X qm m‖) (norm_mul_le_of (pref_le h hy).1 (norm_mul_le_of u1 (norm_mul_le_of uτ
    (key _ _ _ _ nN a0 uB nB'))))
  have t1 : τ ^ (-(1 + ε.re)) * τ ^ (1 / 4 : ℝ) * (1 - τ) ^ (-(15 / 16) : ℝ) ≤ virtOm (15 / 16) τ := by
    rw [← Real.rpow_add hτ0, show -(1 + ε.re) + 1 / 4 = -(1 + ε.re - 1 / 4) by ring]
    exact le_virtOm hτ (by linarith) le_rfl
  have t2 : τ ^ (-(1 + ε.re)) * τ ^ (1 / 4 : ℝ) ≤ virtOm (15 / 16) τ := by
    refine le_trans ?_ t1
    refine le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hτ0.le _) hτ4) ?_
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.2 hτ.2) (by linarith) (by norm_num)
  rw [sub_zero, Real.one_rpow, mul_one] at l3
  rw [ho]
  set Y := L * VirtSupp.bC X qm * ((m.1 - X) ^ (-(13 / 8) : ℝ) * virtOm (15 / 16) y) with hY
  have hY0 : 0 ≤ Y := by
    have := one_le_virtOm hy (show (0 : ℝ) ≤ 15 / 16 by norm_num)
    have := Real.rpow_nonneg hK.le (-(13 / 8))
    positivity
  set Q := τ ^ (-(1 + ε.re)) * τ ^ (1 / 4 : ℝ) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hτ0.le _) hτ4
  have x0 : 0 ≤ X⁻¹ := (inv_pos.2 hX).le
  have m1 := mul_le_mul_of_nonneg_left l1 (mul_nonneg (mul_nonneg x0 c10) hQ0)
  have m2 := mul_le_mul_of_nonneg_left l2 (mul_nonneg (mul_nonneg x0 c20) hQ0)
  have m3 := mul_le_mul_of_nonneg_left l3 (mul_nonneg (mul_nonneg x0 c20) hQ0)
  have n1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg (mul_nonneg x0 (add_nonneg c10 c20)) hY0)
  have n2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg (mul_nonneg x0 c20) hY0)
  refine e.trans ((le_of_eq ?_).trans ((add_le_add (add_le_add m1 m2) m3).trans ((le_of_eq ?_).trans ((add_le_add n1 n2).trans_eq ?_))))
  · rw [hQ, hPB, hPC, hPD]; unfold vKap; ring
  · ring
  · rw [hY]; ring

end DISFact.NonVac
