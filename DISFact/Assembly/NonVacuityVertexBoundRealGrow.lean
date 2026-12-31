import DISFact.Assembly.NonVacuityVertexBoundRealAmp

/-!
# [P5.V.1.X11] Growth: the exact real vertex cut is at most a power of `q⁻` near `ε = 0`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE

/-- **[P5.V.1.X11.h6]** The integral of the outer weight is at most linear in `q⁻`, uniformly in `x`. -/
theorem outDom_grow {s : ℝ} (hs : s < 2) : ∃ J : ℝ, 0 ≤ J ∧ ∀ x q, 0 < x → 0 < q → ∫ p, outDom x q s p ≤ J * q := by
  refine ⟨∫ p, outDom 0 1 s p, integral_nonneg fun p => outDom_nonneg _ _, fun x q hx hq => ?_⟩
  have hinv : (volume : Measure LF.Momentum).IsAddRightInvariant :=
    have h : ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).IsAddLeftInvariant := inferInstance
    IsAddLeftInvariant.isAddRightInvariant (μ := (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  have i0 : ∀ q, 0 < q → Integrable (outDom 0 q s) := fun q hq => integrable_outDom hq hs
  have h1 : ∫ p, outDom x q s p ≤ ∫ p : LF.Momentum, outDom 0 q s (p - (x, 0)) := by
    refine integral_mono (integrable_outDom hq hs) ((i0 q hq).comp_sub_right _) fun p => ?_
    change _ ≤ outDom 0 q s (p.1 - x, p.2 - 0)
    unfold outDom
    simp only [sub_zero]
    split_ifs with h h' h'
    · exact le_rfl
    · exact absurd ⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩ h'
    · exact Real.rpow_nonneg h'.1.1.le _
    · exact le_rfl
  have h2 : ∫ p : LF.Momentum, outDom 0 q s (p - (x, 0)) = ∫ p, outDom 0 q s p := integral_sub_right_eq_self _ _
  have h3 : ∫ p, outDom 0 q s p = (∫ p, outDom 0 1 s p) * q := by
    have j1 := i0 q hq
    have j2 := i0 1 one_pos
    rw [Measure.volume_eq_prod] at j1 j2
    rw [Measure.volume_eq_prod, integral_prod _ j1, integral_prod _ j2, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    beta_reduce
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    have e : ∀ v : EuclideanSpace ℝ (Fin 2), outDom 0 q s (X, v) = outDom 0 1 s (X, (Real.sqrt q)⁻¹ • v) := fun v => by
      have : ‖(Real.sqrt q)⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / q := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hq.le]; ring
      unfold outDom
      dsimp only
      simp only [this, mul_one, div_lt_iff₀ hq]
    simp only [e]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun v => outDom 0 1 s (X, v)) hsq.le]
    simp [Real.sq_sqrt hq.le, mul_comm]
  exact h1.trans (h2.trans h3).le

/-- **[P5.V.1.X11.h7]** The bound of the weight in `σ` and its integral. -/
theorem sigma_grow {q : ℝ} (hq : 1 ≤ q) :
    Integrable ((Ioo (0 : ℝ) q).indicator fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) (volume.restrict (Ioi (0 : ℝ))) ∧
      ∫ σ in Ioi (0 : ℝ), (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) σ ≤ 5 * q := by
  have q0 : 0 ≤ q := by linarith
  obtain ⟨a1, a2⟩ := integral_edge_pow (s := 5 / 8) q0 (by norm_num)
  obtain ⟨b1, b2⟩ := integral_edge_pow (s := 3 / 8) q0 (by norm_num)
  simp only [sub_zero] at a1 a2 b1 b2
  have e : (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) = fun σ =>
      (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ)) σ + (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(3 / 8) : ℝ)) σ := by
    funext σ; by_cases h : σ ∈ Ioo (0 : ℝ) q <;> simp [h]
  have r1 : q ^ (1 - 5 / 8 : ℝ) ≤ q := (Real.rpow_le_rpow_of_exponent_le hq (by norm_num)).trans_eq (Real.rpow_one q)
  have r2 : q ^ (1 - 3 / 8 : ℝ) ≤ q := (Real.rpow_le_rpow_of_exponent_le hq (by norm_num)).trans_eq (Real.rpow_one q)
  rw [e]
  refine ⟨(a1.add b1).integrableOn, ?_⟩
  have h0 : ∀ σ : ℝ, σ ∉ Ioi (0 : ℝ) → (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ)) σ +
      (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(3 / 8) : ℝ)) σ = 0 := fun σ h => by
    have h1 : σ ∉ Ioo (0 : ℝ) q := fun h' => h h'.1
    rw [indicator_of_notMem h1, indicator_of_notMem h1, add_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0, integral_add a1 b1, a2, b2]
  norm_num at r1 r2 ⊢
  linarith

/-- **[P5.V.1.X11.h8]** The weight of the subtracted integral. -/
theorem polS_grow {q : ℝ} {ε : ℂ} (hε : |ε.re| ≤ 1 / 8) (σ : ℝ) : ‖polS q ε σ‖ * Real.sqrt σ ≤
    (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) σ := by
  obtain ⟨e1, e2⟩ := abs_le.1 hε
  unfold polS
  by_cases h : σ ∈ Ioo (0 : ℝ) q
  swap
  · simp [h]
  rw [indicator_of_mem h, indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos h.1, Real.sqrt_eq_rpow, ← Real.rpow_add h.1]
  have hr : (-ε - 1).re = -ε.re - 1 := by simp
  rw [hr]
  rcases le_total σ 1 with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_ge h.1 h1 (by linarith)).trans (le_add_of_nonneg_right (Real.rpow_nonneg h.1.le _))
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans (le_add_of_nonneg_left (Real.rpow_nonneg h.1.le _))

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X11.5] Both integrals of the real cut are at most a power of `q⁻`**, uniformly for `|ε| ≤ 1/8` and `x ≥ x₀`. -/
theorem realInt_grow (nf : ℕ) (f : Fin nf) (Pp Pm : ℝ) {x₀ : ℝ} (hx₀ : 0 < x₀) (i : Fin 6) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
    ∀ x q, x₀ ≤ x → x ≤ 1 → 1 ≤ q → ∀ ε : ℂ, ‖ε‖ ≤ 1 / 8 →
      ‖realRes (edgeDens nf f) (fun z => (realN Pp Pm x q i z : ℂ)) x q ε‖ ≤ C * q ^ k ∧
      ‖realRest (edgeDens nf f) (fun z => (realN Pp Pm x q i z : ℂ)) x q ε‖ ≤ C * q ^ k := by
  obtain ⟨C, k, hC, h⟩ := polA_grow nf f Pp Pm hx₀ i
  obtain ⟨J, hJ, hJb⟩ := outDom_grow (s := 9 / 8) (by norm_num)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ y in Ioo (0 : ℝ) 1, ladBy y := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∫ θ in Ioo (0 : ℝ) Real.pi, ladBy (θ / Real.pi) := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := hY ▸ setIntegral_nonneg measurableSet_Ioo fun y hy => ladBy_nonneg hy
  have T0 : 0 ≤ T := hT ▸ setIntegral_nonneg measurableSet_Ioo fun θ hθ =>
    ladBy_nonneg ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
  have hG := struckDens_edge nf f
  refine ⟨C * J * Y + C * J * Y * 5 * T, k + 2, by positivity, fun x q hx hx1 hq ε hε => ?_⟩
  have x0 : 0 < x := hx₀.trans_le hx
  have q0 : 0 < q := by linarith
  have hε' : |ε.re| ≤ 1 / 8 := (abs_re_le_norm ε).trans hε
  have hJq := hJb x q x0 q0
  have hJ0 : 0 ≤ ∫ p, outDom x q (9 / 8) p := integral_nonneg fun p => outDom_nonneg _ _
  constructor
  · have hae : ∀ᵐ z : LF.Momentum × ℝ ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))), z.2 ∈ Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℝ => y ∈ Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo)
    unfold realRes
    have hi : Integrable (fun z : LF.Momentum × ℝ => C * q ^ k * (outDom x q (9 / 8) z.1 * ladBy z.2))
        ((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      ((integrable_outDom q0 (by norm_num)).mul_prod integrable_ladBy).const_mul (C * q ^ k)
    have hb : ∀ᵐ z : LF.Momentum × ℝ ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))),
        ‖polX x ε z.1 * (((z.2 * (1 - z.2) : ℝ) : ℂ) ^ (-ε) * polA (edgeDens nf f) (fun z => (realN Pp Pm x q i z : ℂ)) x q z.1 z.2 0 0)‖ ≤
          C * q ^ k * (outDom x q (9 / 8) z.1 * ladBy z.2) := by
      filter_upwards [hae] with z hy
      have b1 := ladBy_nonneg hy
      have b3 := outDom_nonneg (x := x) (qm := q) (9 / 8) z.1
      have h0 : 0 ≤ C * q ^ k * (outDom x q (9 / 8) z.1 * ladBy z.2) := by positivity
      by_cases hX : 0 < z.1.1 - x
      swap
      · unfold polX; rw [ite_eq_right hX, zero_mul, norm_zero]; exact h0
      by_cases h' : z.1.1 < 1 ∧ polU x q z.1 0 < 0
      swap
      · rw [polA_zero hG hX h' le_rfl, mul_zero, mul_zero, norm_zero]; exact h0
      rw [norm_mul, norm_mul]
      calc _ ≤ outDom x q (9 / 8) z.1 * (ladBy z.2 * (C * q ^ k)) := mul_le_mul (polX_bound hε' hX h'.1 x0 h'.2)
            (mul_le_mul (norm_ypow_le (hε'.trans (by norm_num)) hy) (h x q hx hx1 hq z.1 z.2 0 0 hX hy le_rfl).1 (norm_nonneg _) b1)
            (by positivity) b3
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le hi hb).trans ?_
    · rw [integral_const_mul, integral_prod_mul (fun p : LF.Momentum => outDom x q (9 / 8) p) (fun y : ℝ => ladBy y), ← hY]
      calc _ ≤ C * q ^ k * (J * q * Y) := by gcongr
        _ = C * J * Y * q ^ (k + 1) := by ring
        _ ≤ _ := pow_mono_bound (by positivity) hq (le_add_of_nonneg_right (by positivity)) (by omega)
  · obtain ⟨s1, s2⟩ := sigma_grow hq
    unfold realRest
    refine (norm_integral_le_of_norm_le (integrable_polB (x := x) q0 (C * q ^ k) s1) (polMu_ae.mono fun v hv => ?_)).trans ?_
    · obtain ⟨hy, hσ, hθ⟩ := hv
      have hθ' : v.2.2.2 / Real.pi ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
      have b1 := ladBy_nonneg hy
      have b2 := ladBy_nonneg hθ'
      have b3 := outDom_nonneg (x := x) (qm := q) (9 / 8) v.1
      have b4 := polS_grow (q := q) hε' v.2.2.1
      have b0 := (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans b4
      have h0 : 0 ≤ C * q ^ k * (outDom x q (9 / 8) v.1 * (ladBy v.2.1 * ((Ioo (0 : ℝ) q).indicator
        (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) v.2.2.1 * ladBy (v.2.2.2 / Real.pi)))) := by positivity
      by_cases hX : 0 < v.1.1 - x
      swap
      · unfold polW polX; rw [ite_eq_right hX, zero_mul, zero_mul, norm_zero]; exact h0
      by_cases h' : v.1.1 < 1 ∧ polU x q v.1 0 < 0
      swap
      · rw [polA_zero hG hX h' hσ.le, polA_zero hG hX h' le_rfl, sub_zero, mul_zero, norm_zero]; exact h0
      by_cases hσq : v.2.2.1 ∈ Ioo (0 : ℝ) q
      swap
      · unfold polW polS; rw [indicator_of_notMem hσq]; simpa using h0
      have hA := (h x q hx hx1 hq v.1 v.2.1 v.2.2.1 v.2.2.2 hX hy hσ.le).2 hσq.2.le
      rw [polA_zero_theta v.1 v.2.1 v.2.2.2] at hA
      unfold polW
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc _ ≤ outDom x q (9 / 8) v.1 * (ladBy v.2.1 * (‖polS q ε v.2.2.1‖ * ladBy (v.2.2.2 / Real.pi))) *
            (C * q ^ k * Real.sqrt v.2.2.1) :=
          mul_le_mul (mul_le_mul (polX_bound hε' hX h'.1 x0 h'.2) (mul_le_mul (norm_ypow_le (hε'.trans (by norm_num)) hy)
            (mul_le_mul_of_nonneg_left (sin_pow_bound.2 ε hε' _ hθ) (norm_nonneg _)) (by positivity) b1) (by positivity) b3) hA
            (norm_nonneg _) (by positivity)
        _ = C * q ^ k * (outDom x q (9 / 8) v.1 * (ladBy v.2.1 * (‖polS q ε v.2.2.1‖ * Real.sqrt v.2.2.1 * ladBy (v.2.2.2 / Real.pi)))) := by
          ring
        _ ≤ _ := by gcongr
    · unfold polMu
      rw [integral_const_mul, integral_prod_mul (fun p : LF.Momentum => outDom x q (9 / 8) p) (fun w : ℝ × (ℝ × ℝ) => ladBy w.1 *
          ((Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) w.2.1 * ladBy (w.2.2 / Real.pi))),
        integral_prod_mul (fun y : ℝ => ladBy y) (fun w : ℝ × ℝ => (Ioo (0 : ℝ) q).indicator
          (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) w.1 * ladBy (w.2 / Real.pi)),
        integral_prod_mul (fun σ : ℝ => (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) σ)
          (fun θ : ℝ => ladBy (θ / Real.pi)), ← hY, ← hT]
      have s0 : 0 ≤ ∫ σ in Ioi (0 : ℝ), (Ioo (0 : ℝ) q).indicator (fun σ => σ ^ (-(5 / 8) : ℝ) + σ ^ (-(3 / 8) : ℝ)) σ :=
        integral_nonneg fun σ => (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans (polS_grow (q := q) hε' σ)
      calc _ ≤ C * q ^ k * (J * q * (Y * (5 * q * T))) := by gcongr
        _ = C * J * Y * 5 * T * q ^ (k + 2) := by ring
        _ ≤ _ := pow_mono_bound (by positivity) hq (le_add_of_nonneg_left (by positivity)) le_rfl

/-- **[P5.V.1.X11.h9]** The photon weights of the witness in terms of the coefficients of the struck-quark graph. -/
theorem photon_edge (nf : ℕ) (f : Fin nf) (i : StructFn) (x : ℝ) {Q : ℝ} {ε : ℂ} (hε : ε ≠ 1) :
    (vtxW nf f i x Q ε).1 = cA i x Q / (1 - ε) ∧ (vtxW nf f i x Q ε).2 = 4 * cB i x Q ε := by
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
  have h1 : (1 - ε : ℂ) ≠ 0 := sub_ne_zero.2 (Ne.symm hε)
  have h2 : (4 - 2 * ε - 2 : ℂ) = 2 * (1 - ε) := by ring
  have h3 : (4 - 2 * ε - 1 : ℂ) = 3 - 2 * ε := by ring
  unfold vtxW
  dsimp only
  rw [hP1, hm, hP, hq]
  cases i <;> simp only [photonSplit, d1, d2, cA, cB, ofReal_one, ← hpt, h2, h3] <;> constructor <;> field_simp <;> norm_num

/-- **[P5.V.1.X11.h10]** The momenta coefficient is `O(1/Q²)` for `|ε| ≤ 1/8`. -/
theorem cB_small (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 8) :
    ‖cB i x Q ε‖ ≤ 8 / Q ^ 2 := by
  have ht : npt x Q = 1 + Q ^ 2 / (4 * x ^ 2) := by unfold npt; rw [(nx_rel hx hQ).2]; field_simp; ring
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have x3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have hQ2 : 0 < Q ^ 2 := by positivity
  have h1 : 7 / 8 ≤ ‖(1 - ε : ℂ)‖ := by
    have := norm_sub_norm_le (1 : ℂ) ε
    rw [norm_one] at this; linarith
  have h2 : ‖(3 - 2 * ε : ℂ)‖ ≤ 13 / 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]; norm_num; linarith
  have h3 : ‖(2 * (1 - ε) : ℂ)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [norm_mul]; norm_num; linarith)
  cases i
  · have e : cB .F1 x Q ε = (2 * (1 - ε))⁻¹ * ((x ^ 2 / (4 * x ^ 2 + Q ^ 2) : ℝ) : ℂ) := by
      have : 1 / (4 * npt x Q) = x ^ 2 / (4 * x ^ 2 + Q ^ 2) := by rw [ht]; field_simp
      rw [← this]; simp only [cB]; push_cast; ring
    rw [e, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 * (8 / Q ^ 2) := mul_le_mul h3 (div_le_div₀ (by norm_num) (by linarith) hQ2 (by nlinarith [sq_nonneg x])) (by positivity) zero_le_one
      _ = _ := one_mul _
  · have e : cB .F2 x Q ε = (3 - 2 * ε) * (2 * (1 - ε))⁻¹ * ((2 * x ^ 3 * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) ^ 2 : ℝ) : ℂ) := by
      have : npq x Q / (4 * npt x Q ^ 2) = 2 * x ^ 3 * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) ^ 2 := by
        rw [ht, (nx_rel hx hQ).2]; field_simp; ring
      rw [← this]; simp only [cB]; push_cast; ring
    have b : 2 * x ^ 3 * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) ^ 2 ≤ 2 / Q ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hQ2]
      have h1 : (Q ^ 2) ^ 2 ≤ (4 * x ^ 2 + Q ^ 2) ^ 2 := by gcongr; nlinarith [sq_nonneg x]
      nlinarith [mul_le_mul_of_nonneg_right x3 (sq_nonneg (Q ^ 2))]
    rw [e, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ 13 / 4 * 1 * (2 / Q ^ 2) := by gcongr
      _ ≤ _ := by rw [mul_div_assoc', div_le_div_iff_of_pos_right hQ2]; norm_num

/-- **[P5.V.1.X11.h11]** A function that is continuous at `0` is bounded near `0`. -/
theorem bdd_near {F : ℂ → ℂ} (h : ContinuousAt F 0) : ∃ r > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℂ, ‖ε‖ ≤ r → ‖F ε‖ ≤ C := by
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.1 h 1 one_pos
  refine ⟨r / 2, half_pos hr, ‖F 0‖ + 1, by positivity, fun ε hε => ?_⟩
  have h1 := hb (x := ε) (by rw [dist_zero_right]; linarith)
  rw [dist_eq_norm] at h1
  have := norm_sub_norm_le (F ε) (F 0)
  linarith

/-- **[P5.V.1.X11.6]** The two functions of the exact real cut are at most a power of `Q` near `ε = 0`. -/
theorem real_grow (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ C : ℝ, ∃ k : ℕ,
    0 ≤ C ∧ ∀ᶠ Q in atTop, ∀ ε : ℂ, ‖ε‖ ≤ r → ‖realJet nf f e i x Q ε‖ ≤ C * Q ^ k ∧ ‖realReg nf f e i x Q ε‖ ≤ C * Q ^ k := by
  have hP1 : (edgeQuarkTarget nf f).Pplus = 1 := rfl
  have hm : (edgeQuarkTarget nf f).m = 1 := rfl
  choose C k hC h using fun m => realInt_grow nf f (edgeQuarkTarget nf f).P.plus (edgeQuarkTarget nf f).P.minus (half_pos hx) m
  obtain ⟨r1, hr1, N, hN, h1⟩ := bdd_near (analyticAt_genNorm (virtC e)).continuousAt
  obtain ⟨r2, hr2, T, hT, h2⟩ := bdd_near analyticAt_sinInt.1.continuousAt
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ m, C m := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = ∑ m, k m := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Finset.sum_nonneg fun m _ => hC m
  have hCD : ∀ m, C m ≤ D := fun m => hD ▸ Finset.single_le_sum (fun m _ => hC m) (Finset.mem_univ m)
  have hkl : ∀ m, k m ≤ l := fun m => hl ▸ Finset.single_le_sum (fun m _ => Nat.zero_le _) (Finset.mem_univ m)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 / x + 1 := ⟨_, rfl⟩
  have hA0 : 1 ≤ A := by rw [hA]; have : 0 < 1 / x := by positivity
                         linarith
  refine ⟨min (min r1 r2) (1 / 8), by positivity, N * ((T + 1) * (240 * (D * A ^ (l + 1)))), 2 * (l + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 / x)] with Q hQ ε hε
  have hxi : 2 ≤ 2 / x := by rw [le_div_iff₀ hx]; linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ1
  have e1 : ‖ε‖ ≤ r1 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ‖ε‖ ≤ r2 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ‖ε‖ ≤ 1 / 8 := hε.trans (min_le_right _ _)
  have q1 : -(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus = nx x Q := by simp [photonMom, nx, hP1, hm]
  have q2 : (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus = nq x Q := by simp [photonMom, nq, nx, hP1, hm]
  obtain ⟨n0, n1⟩ := nx_pos_le (Q := Q) hx
  obtain ⟨c1, c2, -⟩ := cutoff_bounds hx hx1 hQ1
  have n2 : x / 2 ≤ nx x Q := by
    have h3 := (nx_rel hx hQ0).1
    have h4 : x * nx x Q ^ 2 / Q ^ 2 ≤ x / 2 := by
      have : nx x Q ^ 2 ≤ 1 := pow_le_one₀ n0.le (by linarith)
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [mul_le_mul_of_nonneg_left this hx.le, mul_le_mul hQ1 hQ1 zero_le_one hQ0.le,
        (by nlinarith : (2 : ℝ) ≤ Q ^ 2)]
    linarith
  have q3 : 1 ≤ nq x Q := by nlinarith [(by nlinarith : (2 : ℝ) ≤ Q ^ 2)]
  have q4 : nq x Q ≤ A * Q ^ 2 := by rw [hA]; nlinarith [nq x Q]
  have hb := fun m => h m (nx x Q) (nq x Q) n2 (n1.trans hx1.le) q3 ε e3
  have hpow : ∀ m, C m * nq x Q ^ k m ≤ D * nq x Q ^ l := fun m => pow_mono_bound (hC m) q3 (hCD m) (hkl m)
  have hpq : ‖(nq x Q : ℂ) ^ (-ε)‖ ≤ nq x Q := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
    refine (Real.rpow_le_rpow_of_exponent_le q3 ?_).trans_eq (Real.rpow_one _)
    have := (abs_le.1 (abs_re_le_norm ε)).1
    rw [neg_re]; linarith
  have hfin : D * nq x Q ^ l * nq x Q ≤ D * A ^ (l + 1) * Q ^ (2 * (l + 1)) := by
    have : nq x Q ^ (l + 1) ≤ (A * Q ^ 2) ^ (l + 1) := pow_le_pow_left₀ (by linarith) q4 _
    calc _ = D * nq x Q ^ (l + 1) := by ring
      _ ≤ D * (A * Q ^ 2) ^ (l + 1) := mul_le_mul_of_nonneg_left this hD0
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  have hc : ∀ m, ‖realC nf f i x Q ε m‖ ≤ 40 := by
    have hne : ε ≠ 1 := fun h => by rw [h, norm_one] at e3; norm_num at e3
    obtain ⟨w1, w2⟩ := photon_edge nf f i x (Q := Q) hne
    have b0 : ‖(1 - ε : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have b1 : ‖(1 + ε : ℂ)‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have b2 : ‖(2 + ε : ℂ)‖ ≤ 3 := (norm_add_le _ _).trans (by norm_num; linarith)
    have hA1 : ‖(vtxW nf f i x Q ε).1 * (1 - ε)‖ ≤ 1 := by
      rw [w1, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hne))]; exact (cA_bounds i hx hx1 hQ0).1
    have hB1 : ‖(vtxW nf f i x Q ε).2‖ ≤ 32 / Q ^ 2 := by
      rw [w2, norm_mul]; have := cB_small i hx hx1 hQ0 e3
      norm_num; calc _ ≤ 4 * (8 / Q ^ 2) := by gcongr
        _ = _ := by ring
    have hB2 : ‖(vtxW nf f i x Q ε).2‖ ≤ 8 := hB1.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    have hp : ∀ {a b : ℂ} {s t : ℝ}, 0 ≤ s → ‖a‖ ≤ s → ‖b‖ ≤ t → ‖a * b‖ ≤ s * t := fun h0 h1 h2 => by
      rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) h0
    intro m
    change ‖realCoef (vtxW nf f i x Q ε).1 (vtxW nf f i x Q ε).2 ε m‖ ≤ 40
    fin_cases m
    · exact (hp zero_le_one hA1 e3).trans (by norm_num)
    · change ‖-(_ * (2 + ε))‖ ≤ 40
      rw [norm_neg]; exact (hp zero_le_one hA1 b2).trans (by norm_num)
    · change ‖-(_ * (1 - ε))‖ ≤ 40
      rw [norm_neg]; exact (hp (by norm_num) hB2 b0).trans (by norm_num)
    · change ‖-(_ * ε)‖ ≤ 40
      rw [norm_neg]; exact (hp (by norm_num) hB2 e3).trans (by norm_num)
    · exact hB2.trans (by norm_num)
    · refine (hp (t := 1) (by norm_num) hB2 ?_).trans (by norm_num)
      rw [norm_div]; norm_num; linarith
  have hq0 : 0 ≤ D * nq x Q ^ l := by have : 0 ≤ nq x Q := by linarith
                                      positivity
  have hsum : ∀ F : Fin 6 → ℂ, (∀ m, ‖F m‖ ≤ D * nq x Q ^ l) → ‖∑ m, realC nf f i x Q ε m * F m‖ ≤ 240 * (D * nq x Q ^ l) := fun F hF => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (40 * (D * nq x Q ^ l)) fun m _ => ?_).trans ?_)
    · rw [norm_mul]; exact mul_le_mul (hc m) (hF m) (norm_nonneg _) (by norm_num)
    · simp; linarith
  constructor
  · unfold realJet
    dsimp only
    rw [q1, q2, norm_mul, norm_mul, norm_mul]
    calc _ ≤ N * (nq x Q * T * (240 * (D * nq x Q ^ l))) := by
          have := hsum _ fun m => (hb m).1.trans (hpow m)
          have t1 := h1 ε e1
          have t2 := h2 ε e2
          have : (0 : ℝ) ≤ nq x Q := by linarith
          gcongr
      _ = N * (T * (240 * (D * nq x Q ^ l * nq x Q))) := by ring
      _ ≤ N * ((T + 1) * (240 * (D * A ^ (l + 1) * Q ^ (2 * (l + 1))))) := by gcongr; linarith
      _ = _ := by ring
  · unfold realReg
    dsimp only
    rw [q1, q2, norm_mul]
    calc _ ≤ N * (240 * (D * nq x Q ^ l)) := by
          have := hsum _ fun m => (hb m).2.trans (hpow m)
          have t1 := h1 ε e1
          gcongr
      _ ≤ N * (1 * (240 * (D * nq x Q ^ l * nq x Q))) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hq0 q3) (by norm_num)) hN
      _ ≤ N * ((T + 1) * (240 * (D * A ^ (l + 1) * Q ^ (2 * (l + 1))))) := by gcongr; linarith
      _ = _ := by ring

end DISFact.NonVac
