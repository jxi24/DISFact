import DISFact.Assembly.NonVacuityVertexBoundVirtRep

/-!
# [P5.V.1.X10] Bounds of the coefficients of the virtual vertex cut

The coefficients are homogeneous in `(K⁻, q⁻)`, so on `0 ≤ K⁻ ≤ q⁻`, `0 ≤ X, K⁺ ≤ 1` they are bounded by powers of `q⁻`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 3200000

/-- **[P5.V.1.X10.h25]** A homogeneous continuous function is bounded by a power of `q`. -/
theorem homog_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : ℂ → ℝ → ℝ → ℝ → ℝ → E) (k : ℕ)
    (hc : Continuous fun p : ℂ × ℝ × ℝ × ℝ => G p.1 p.2.1 1 p.2.2.1 p.2.2.2)
    (hh : ∀ ε X q K η, G ε X q K (q * η) = ((q : ℂ) ^ k) • G ε X 1 K η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q → 0 ≤ h → h ≤ q →
      ‖G ε X q K h‖ ≤ C * q ^ k := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|, abs_nonneg C, fun ε X q K h h1 h2 h3 h4 h5 h6 => ?_⟩
  have hq : 0 < q := by linarith
  have e : h = q * (h / q) := by field_simp
  have b := hC (ε, X, K, h / q) ⟨mem_closedBall_zero_iff.2 h1, h2, h3, div_nonneg h5 hq.le, (div_le_one hq).2 h6⟩
  rw [e, hh, norm_smul, norm_pow, norm_real, Real.norm_of_nonneg hq.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (b.trans (le_abs_self C)) (by positivity)

/-- **[P5.V.1.X10.h28]** The matrix [P5.V.1.X10.d3] of holomorphic functions is holomorphic. -/
theorem vCof_diff {d0 d1 d2 d3 d4 d5 : ℂ → ℂ} (h0 : Differentiable ℂ d0) (h1 : Differentiable ℂ d1) (h2 : Differentiable ℂ d2)
    (h3 : Differentiable ℂ d3) (h4 : Differentiable ℂ d4) (h5 : Differentiable ℂ d5) (i j : Fin 3) :
    Differentiable ℂ fun ε => vCof (d0 ε) (d1 ε) (d2 ε) (d3 ε) (d4 ε) (d5 ε) i j := by
  unfold vCof
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- **[P5.V.1.X10.h32]** An affine function is holomorphic. -/
theorem diff_of_affine {f : ℂ → ℂ} (h : ∀ ε, f ε = f 0 + ε * (f 1 - f 0)) : Differentiable ℂ f := by
  rw [funext h]
  fun_prop

/-- **[P5.V.1.X10.15] The coefficients of the metric mode** as a photon mode [P5.V.1.X10.d17]. -/
theorem vMode_metric (Pp Pm X q : ℝ) :
    VMode 1 0 Pp Pm X q (fun ε K h => vcA ε X q K h) (fun ε _ => vnA ε X) (fun ε K h => vwA ε X q K h) := by
  refine ⟨fun ε K h hp => by
    beta_reduce
    exact vNum_metric (X := X) (q := q) (K := K) (h := h) Pp Pm ε hp, fun K h i j => ?_, fun K => ?_, fun K h => ?_⟩
  · unfold vcA vCof
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · unfold vnA; fun_prop
  · unfold vwA; constructor <;> fun_prop

/-- **[P5.V.1.X10.16] The coefficients of the momenta mode** as a photon mode. -/
theorem vMode_momenta (Pp Pm X q : ℝ) :
    VMode 0 1 Pp Pm X q (fun ε K h => vcB Pp Pm ε X q K h) (fun ε K => vnB Pp Pm ε X K) (fun ε K h => vwB Pp Pm ε X q K h) := by
  refine ⟨fun ε K h hp => by
    beta_reduce
    exact vNum_momenta (X := X) (q := q) (K := K) (h := h) Pp Pm ε hp, fun K h i j => ?_, fun K => ?_, fun K h => ?_⟩
  · unfold vcB
    refine vCof_diff ?_ ?_ ?_ ?_ ?_ ?_ i j <;> exact diff_of_affine fun ε => by beta_reduce; ring
  · unfold vnB; fun_prop
  · unfold vwB; constructor <;> fun_prop

/-- **[P5.V.1.X10.h35]** The matrix [P5.V.1.X10.d3] of continuous functions is continuous. -/
theorem vCof_cont {α : Type*} [TopologicalSpace α] {d0 d1 d2 d3 d4 d5 : α → ℂ} (h0 : Continuous d0) (h1 : Continuous d1)
    (h2 : Continuous d2) (h3 : Continuous d3) (h4 : Continuous d4) (h5 : Continuous d5) (i j : Fin 3) :
    Continuous fun v => vCof (d0 v) (d1 v) (d2 v) (d3 v) (d4 v) (d5 v) i j := by
  unfold vCof
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- **[P5.V.1.X10.h26]** The coefficients are continuous in `(K⁺, K⁻)`. -/
theorem vcoef_cont (Pp Pm X q : ℝ) (ε : ℂ) :
    (∀ i j, Continuous fun v : ℝ × ℝ => vcA ε X q v.1 v.2 i j) ∧ (Continuous fun v : ℝ × ℝ => vwA ε X q v.1 v.2) ∧
    (∀ i j, Continuous fun v : ℝ × ℝ => vcB Pp Pm ε X q v.1 v.2 i j) ∧ (Continuous fun v : ℝ × ℝ => vwB Pp Pm ε X q v.1 v.2) ∧
    Continuous fun K : ℝ => vnB Pp Pm ε X K := by
  have hK : Continuous fun v : ℝ × ℝ => ((v.1 : ℝ) : ℂ) := by fun_prop
  have hh : Continuous fun v : ℝ × ℝ => ((v.2 : ℝ) : ℂ) := by fun_prop
  refine ⟨fun i j => ?_, ?_, fun i j => ?_, ?_, ?_⟩
  · unfold vcA
    refine vCof_cont ?_ ?_ ?_ ?_ ?_ ?_ i j <;> repeat' first
      | exact hK | exact hh | with_reducible_and_instances exact continuous_const
      | with_reducible_and_instances refine Continuous.add ?_ ?_ | with_reducible_and_instances refine Continuous.sub ?_ ?_
      | with_reducible_and_instances refine Continuous.mul ?_ ?_ | with_reducible_and_instances refine Continuous.neg ?_ | with_reducible_and_instances refine Continuous.pow ?_ _
  · unfold vwA; fun_prop
  · unfold vcB
    refine vCof_cont ?_ ?_ ?_ ?_ ?_ ?_ i j <;> repeat' first
      | exact hK | exact hh | with_reducible_and_instances exact continuous_const
      | with_reducible_and_instances refine Continuous.add ?_ ?_ | with_reducible_and_instances refine Continuous.sub ?_ ?_
      | with_reducible_and_instances refine Continuous.mul ?_ ?_ | with_reducible_and_instances refine Continuous.neg ?_ | with_reducible_and_instances refine Continuous.pow ?_ _
  · unfold vwB; fun_prop
  · unfold vnB; fun_prop

/-- **[P5.V.1.X10.d19] Crude bounds of the coefficients.** -/
def VBd (C : ℝ) (q : ℝ) (c : Fin 3 → Fin 3 → ℂ) (n : ℂ) (w : ℂ × ℂ) : Prop :=
  (∀ i j, ‖c i j‖ ≤ C * q ^ 2) ∧ ‖n‖ ≤ C ∧ ‖w.1‖ ≤ C * q ∧ ‖w.2‖ ≤ C * q

/-- **[P5.V.1.X10.17]** Crude bounds of the metric mode. -/
theorem vA_crude : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q → 0 ≤ h → h ≤ q →
    VBd C q (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) := by
  obtain ⟨C1, p1, h1⟩ := homog_bound vcA 2 (by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold vcA vCof
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop) (fun ε X q K η => by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold vcA vCof
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  obtain ⟨C2, p2, h2⟩ := homog_bound (fun ε X _ _ _ => vnA ε X) 0 (by unfold vnA; fun_prop) (fun ε X q K η => by simp)
  obtain ⟨C3, p3, h3⟩ := homog_bound vwA 1 (by unfold vwA; fun_prop) (fun ε X q K η => by
    unfold vwA; ext <;> simp <;> ring)
  refine ⟨C1 + C2 + C3, by positivity, fun ε X q K h a1 a2 a3 a4 a5 a6 => ⟨fun i j => ?_, ?_, ?_, ?_⟩⟩
  · refine (((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans (h1 ε X q K h a1 a2 a3 a4 a5 a6)).trans ?_
    gcongr; linarith
  · have := h2 ε X q K h a1 a2 a3 a4 a5 a6
    simp only [pow_zero, mul_one] at this; linarith
  · refine ((norm_fst_le _).trans (h3 ε X q K h a1 a2 a3 a4 a5 a6)).trans ?_
    rw [pow_one]; gcongr; linarith
  · refine ((norm_snd_le _).trans (h3 ε X q K h a1 a2 a3 a4 a5 a6)).trans ?_
    rw [pow_one]; gcongr; linarith

/-- **[P5.V.1.X10.18]** Crude bounds of the momenta mode. -/
theorem vB_crude (Pp Pm : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q →
    0 ≤ h → h ≤ q → VBd C q (vcB Pp Pm ε X q K h) (vnB Pp Pm ε X K) (vwB Pp Pm ε X q K h) := by
  have cc : ∀ Pp : ℝ, Continuous fun p : ℂ × ℝ × ℝ × ℝ => vcB Pp Pm p.1 p.2.1 1 p.2.2.1 p.2.2.2 := fun Pp => by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold vcB vCof
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have cw : ∀ Pp : ℝ, Continuous fun p : ℂ × ℝ × ℝ × ℝ => vwB Pp Pm p.1 p.2.1 1 p.2.2.1 p.2.2.2 := fun Pp => by unfold vwB; fun_prop
  obtain ⟨C1, p1, h1⟩ := homog_bound (fun ε X q K h => vcB 0 Pm ε X q K h) 1 (cc 0) (fun ε X q K η => by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold vcB vCof
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  obtain ⟨C2, p2, h2⟩ := homog_bound (fun ε X q K h => vcB Pp Pm ε X q K h - vcB 0 Pm ε X q K h) 2 ((cc Pp).sub (cc 0)) (fun ε X q K η => by
    funext i j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    unfold vcB vCof
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  obtain ⟨C3, p3, h3⟩ := homog_bound (fun ε X q K h => vwB 0 Pm ε X q K h) 0 (cw 0) (fun ε X q K η => by
    unfold vwB; ext <;> simp)
  obtain ⟨C4, p4, h4⟩ := homog_bound (fun ε X q K h => vwB Pp Pm ε X q K h - vwB 0 Pm ε X q K h) 1 ((cw Pp).sub (cw 0)) (fun ε X q K η => by
    unfold vwB; ext <;> simp <;> ring)
  obtain ⟨C5, p5, h5⟩ := homog_bound (fun ε X _ K _ => vnB Pp Pm ε X K) 0 (by unfold vnB; fun_prop) (fun ε X q K η => by simp)
  refine ⟨C1 + C2 + C3 + C4 + C5, by positivity, fun ε X q K h a1 a2 a3 a4 a5 a6 => ?_⟩
  have q1 : 1 ≤ q ^ 2 := one_le_pow₀ a4
  have hc : ‖vcB Pp Pm ε X q K h‖ ≤ (C1 + C2) * q ^ 2 := by
    have hs := norm_add_le (vcB 0 Pm ε X q K h) (vcB Pp Pm ε X q K h - vcB 0 Pm ε X q K h)
    rw [add_sub_cancel] at hs
    have b1 := h1 ε X q K h a1 a2 a3 a4 a5 a6
    have b2 := h2 ε X q K h a1 a2 a3 a4 a5 a6
    have b3 : C1 * q ^ 1 ≤ C1 * q ^ 2 := by gcongr <;> linarith
    linarith
  have hw : ‖vwB Pp Pm ε X q K h‖ ≤ (C3 + C4) * q := by
    have hs := norm_add_le (vwB 0 Pm ε X q K h) (vwB Pp Pm ε X q K h - vwB 0 Pm ε X q K h)
    rw [add_sub_cancel] at hs
    have b1 := h3 ε X q K h a1 a2 a3 a4 a5 a6
    have b2 := h4 ε X q K h a1 a2 a3 a4 a5 a6
    nlinarith
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · refine (((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans hc).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have := h5 ε X q K h a1 a2 a3 a4 a5 a6
    simp only [pow_zero, mul_one] at this; linarith
  · refine ((norm_fst_le _).trans hw).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine ((norm_snd_le _).trans hw).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **[P5.V.1.X10.19] The metric mode near the collinear limit** `K⁺ → 0`, `K⁻ → q⁻`: errors linear in `K⁺` and `q⁻ - K⁻`. -/
theorem vA_fine : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q → 0 ≤ h → h ≤ q →
    (∀ i, ‖vcA ε X q K h i 1‖ ≤ C * (K * q ^ 2) ∧ ‖vcA ε X q K h i 2‖ ≤ C * (K * q ^ 2)) ∧
    ‖-(1 - 2 * ε) * vcA ε X q K h 0 0 + ε * (vcA ε X q K h 1 0 + vcA ε X q K h 2 0 / 2) - 2 * (1 - ε) ^ 2 * X ^ 3 * q ^ 2‖ ≤
      C * (K * q ^ 2 + (q - h) * q) ∧
    ‖((vwA ε X q K h).1 + (vwA ε X q K h).2 / 2) / 2 - (1 - ε) * X ^ 2 * q * (ε + 1 / 2)‖ ≤ C * (K * q + (q - h)) := by
  obtain ⟨g1, e1⟩ : ∃ g : ℂ → ℝ → ℝ → ℝ → ℝ → ℂ, g = fun (ε : ℂ) (X q K h : ℝ) => -2*(ε - 1)*(-K^2*ε*h*q + K^2*h*q + K^2*q^2 + K*X*ε*h^2 - K*X*ε*h*q -
    K*X*h^2 - K*X*h*q + K*X*q^2 + X^2*ε*h^2 + X^2*h^2) := ⟨_, rfl⟩
  obtain ⟨g2, e2⟩ : ∃ g : ℂ → ℝ → ℝ → ℝ → ℝ → ℂ, g = fun (ε : ℂ) (X q K h : ℝ) => 4*(ε - 1)*(K^2*h*q + K^2*q^2 - K*X*h^2 - K*X*h*q + K*X*q^2 +
    X^2*h^2) := ⟨_, rfl⟩
  obtain ⟨g3, e3⟩ : ∃ g : ℂ → ℝ → ℝ → ℝ → ℝ → ℂ, g = fun (ε : ℂ) (X q K h : ℝ) => 2*K*(ε - 1)*(h + q)*(K*q - X*h) := ⟨_, rfl⟩
  obtain ⟨R1, e4⟩ : ∃ g : ℂ → ℝ → ℝ → ℝ → ℝ → ℂ, g = fun (ε : ℂ) (X q K h : ℝ) => -(ε - 1)*(2*K^2*ε^2*h*q - K^2*ε*h*q + K^2*ε*q^2 - 2*K*X*ε^2*h^2 +
    6*K*X*ε^2*h*q + K*X*ε*h^2 - 3*K*X*ε*h*q + 2*K*X*ε*q^2 - 4*X^2*ε^2*h^2 + 6*X^2*ε^2*h*q - 3*X^2*ε*h*q + X^2*ε*q^2 + 2*X^2*h^2 +
    2*X^2*h*q) := ⟨_, rfl⟩
  obtain ⟨R2, e5⟩ : ∃ g : ℂ → ℝ → ℝ → ℝ → ℝ → ℂ, g = fun (ε : ℂ) (X q _ h : ℝ) => X^3*(ε - 1)*(2*ε^2*h + ε*h + 2*ε*q - 2*q) := ⟨_, rfl⟩
  obtain ⟨W1, e6⟩ : ∃ g : ℂ → ℝ → ℝ → ℝ → ℝ → ℂ, g = fun (ε : ℂ) (X q K h : ℝ) => (ε - 1)*(K*q - 2*X*ε*h - 2*X*h)/2 := ⟨_, rfl⟩
  obtain ⟨W2, e7⟩ : ∃ g : ℂ → ℝ → ℝ → ℝ → ℝ → ℂ, g = fun (ε : ℂ) (X _ _ _ : ℝ) => -X^2*(ε - 1)*(2*ε + 1)/2 := ⟨_, rfl⟩
  obtain ⟨C1, p1, h1⟩ := homog_bound g1 2 (by rw [e1]; fun_prop) (fun ε X q K η => by rw [e1]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C2, p2, h2⟩ := homog_bound g2 2 (by rw [e2]; fun_prop) (fun ε X q K η => by rw [e2]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C3, p3, h3⟩ := homog_bound g3 2 (by rw [e3]; fun_prop) (fun ε X q K η => by rw [e3]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C4, p4, h4⟩ := homog_bound R1 2 (by rw [e4]; fun_prop) (fun ε X q K η => by rw [e4]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C5, p5, h5⟩ := homog_bound R2 1 (by rw [e5]; fun_prop) (fun ε X q K η => by rw [e5]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C6, p6, h6⟩ := homog_bound W1 1 (by rw [e6]; fun_prop) (fun ε X q K η => by rw [e6]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C7, p7, h7⟩ := homog_bound W2 0 (by rw [e7]; fun_prop) (fun ε X q K η => by rw [e7]; simp)
  refine ⟨C1 + C2 + 2 * C3 + C4 + C5 + C6 + C7, by positivity, fun ε X q K h a1 a2 a3 a4 a5 a6 => ?_⟩
  have b1 := h1 ε X q K h a1 a2 a3 a4 a5 a6
  have b2 := h2 ε X q K h a1 a2 a3 a4 a5 a6
  have b3 := h3 ε X q K h a1 a2 a3 a4 a5 a6
  have b4 := h4 ε X q K h a1 a2 a3 a4 a5 a6
  have b5 := h5 ε X q K h a1 a2 a3 a4 a5 a6
  have b6 := h6 ε X q K h a1 a2 a3 a4 a5 a6
  have b7 := h7 ε X q K h a1 a2 a3 a4 a5 a6
  have hK := a3.1
  have hq : 0 < q := by linarith
  have hh : 0 ≤ q - h := by linarith
  have q2 : 0 ≤ q ^ 2 := by positivity
  have nK : ‖(K : ℂ)‖ = K := by rw [norm_real, Real.norm_of_nonneg hK]
  have nh : ‖((h - q : ℝ) : ℂ)‖ = q - h := by rw [norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hh]
  have key : ∀ {z g : ℂ} {D C : ℝ}, z = K * g → ‖g‖ ≤ D * q ^ 2 → D ≤ C → ‖z‖ ≤ C * (K * q ^ 2) := fun {z g D C} h1 h2 h3 => by
    rw [h1, norm_mul, nK]
    calc K * ‖g‖ ≤ K * (C * q ^ 2) := by gcongr; exact h2.trans (by gcongr)
      _ = _ := by ring
  have s1 : ‖g2 ε X q K h - g1 ε X q K h‖ ≤ (C1 + C2) * q ^ 2 := (norm_sub_le _ _).trans (by linarith)
  have s2 : ‖-g2 ε X q K h‖ ≤ C2 * q ^ 2 := by rwa [norm_neg]
  have s3 : ‖-2 * g3 ε X q K h‖ ≤ (2 * C3) * q ^ 2 := by rw [norm_mul, norm_neg, Complex.norm_ofNat]; linarith
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨key (g := g1 ε X q K h) (by rw [e1]; simp [vcA, vCof]; ring) b1 (by linarith),
        key (g := g3 ε X q K h) (by rw [e3]; simp [vcA, vCof]; ring) b3 (by linarith)⟩
    · exact ⟨key (g := g2 ε X q K h - g1 ε X q K h) (by rw [e1, e2]; simp [vcA, vCof]; ring) s1 (by linarith),
        key (g := -2 * g3 ε X q K h) (by rw [e3]; simp [vcA, vCof]; ring) s3 (by linarith)⟩
    · exact ⟨key (g := -g2 ε X q K h) (by rw [e2]; simp [vcA, vCof]; ring) s2 (by linarith),
        key (g := g3 ε X q K h) (by rw [e3]; simp [vcA, vCof]; ring) b3 (by linarith)⟩
  · have e : -(1 - 2 * ε) * vcA ε X q K h 0 0 + ε * (vcA ε X q K h 1 0 + vcA ε X q K h 2 0 / 2) - 2 * (1 - ε) ^ 2 * X ^ 3 * q ^ 2 =
        K * R1 ε X q K h + ((h - q : ℝ) : ℂ) * R2 ε X q K h := by
      rw [e4, e5]; simp [vcA, vCof]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, nK, nh]
    rw [pow_one] at b5
    have t1 : K * ‖R1 ε X q K h‖ ≤ K * (C4 * q ^ 2) := by gcongr
    have t2 : (q - h) * ‖R2 ε X q K h‖ ≤ (q - h) * (C5 * q) := by gcongr
    have t3 : 0 ≤ (C1 + C2 + 2 * C3 + C5 + C6 + C7) * (K * q ^ 2) := by positivity
    have t4 : 0 ≤ (C1 + C2 + 2 * C3 + C4 + C6 + C7) * ((q - h) * q) := by positivity
    linarith
  · have e : ((vwA ε X q K h).1 + (vwA ε X q K h).2 / 2) / 2 - (1 - ε) * X ^ 2 * q * (ε + 1 / 2) =
        K * W1 ε X q K h + ((h - q : ℝ) : ℂ) * W2 ε X q K h := by
      rw [e6, e7]; simp [vwA]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, nK, nh]
    rw [pow_one] at b6
    rw [pow_zero] at b7
    have t1 : K * ‖W1 ε X q K h‖ ≤ K * (C6 * q) := by gcongr
    have t2 : (q - h) * ‖W2 ε X q K h‖ ≤ (q - h) * (C7 * 1) := by gcongr
    have t3 : 0 ≤ (C1 + C2 + 2 * C3 + C4 + C5 + C7) * (K * q) := by positivity
    have t4 : 0 ≤ (C1 + C2 + 2 * C3 + C4 + C5 + C6) * (q - h) := by positivity
    linarith

end DISFact.NonVac
