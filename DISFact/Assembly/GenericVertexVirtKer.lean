import DISFact.Assembly.NonVacuityVertexBoundVirtFine

/-!
# [P5.G.v] The kernel of the vertex virtual cut for a general target density

The bounds [P5.V.1.X10.17]–[P5.V.1.X10.23] hold for `k⁻ < 0`. A general density vanishes only for `k² ≥ 0` (H3 `spacelike`), so
`k⁻ = K⁻ - q⁻` can be positive. Here the same bounds are proved on `κ = -k² > 0`, with the singular factor in `κ` and not in `k⁻`.
The profile in `k⁺` is not part of the kernel.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology

set_option maxHeartbeats 12800000

/-- **[P5.G.v.1]** A homogeneous continuous function is bounded by a power of `q`, for `K⁻ ≤ L q⁻`. -/
theorem homog_bound_gen {L : ℝ} (_hL : 0 < L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : ℂ → ℝ → ℝ → ℝ → ℝ → E) (k : ℕ)
    (hc : Continuous fun p : ℂ × ℝ × ℝ × ℝ => G p.1 p.2.1 1 p.2.2.1 p.2.2.2)
    (hh : ∀ ε X q K η, G ε X q K (q * η) = ((q : ℂ) ^ k) • G ε X 1 K η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q → 0 ≤ h → h ≤ L * q →
      ‖G ε X q K h‖ ≤ C * q ^ k := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) L))) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|, abs_nonneg C, fun ε X q K h h1 h2 h3 h4 h5 h6 => ?_⟩
  have hq : 0 < q := by linarith
  have e : h = q * (h / q) := by field_simp
  have b := hC (ε, X, K, h / q) ⟨mem_closedBall_zero_iff.2 h1, h2, h3, div_nonneg h5 hq.le, (div_le_iff₀ hq).2 h6⟩
  rw [e, hh, norm_smul, norm_pow, norm_real, Real.norm_of_nonneg hq.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (b.trans (le_abs_self C)) (by positivity)

/-- **[P5.G.v.2]** Crude bounds of the metric mode for `K⁻ ≤ L q⁻`. -/
theorem vA_crude_gen {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q → 0 ≤ h → h ≤ L * q →
    VBd C q (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) := by
  obtain ⟨C1, p1, h1⟩ := homog_bound_gen hL vcA 2 (by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold vcA vCof
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop) (fun ε X q K η => by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold vcA vCof
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  obtain ⟨C2, p2, h2⟩ := homog_bound_gen hL (fun ε X _ _ _ => vnA ε X) 0 (by unfold vnA; fun_prop) (fun ε X q K η => by simp)
  obtain ⟨C3, p3, h3⟩ := homog_bound_gen hL vwA 1 (by unfold vwA; fun_prop) (fun ε X q K η => by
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

/-- **[P5.G.v.3]** Crude bounds of the momenta mode for `K⁻ ≤ L q⁻`. -/
theorem vB_crude_gen {L : ℝ} (hL : 0 < L) (Pp Pm : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q →
    0 ≤ h → h ≤ L * q → VBd C q (vcB Pp Pm ε X q K h) (vnB Pp Pm ε X K) (vwB Pp Pm ε X q K h) := by
  have cc : ∀ Pp : ℝ, Continuous fun p : ℂ × ℝ × ℝ × ℝ => vcB Pp Pm p.1 p.2.1 1 p.2.2.1 p.2.2.2 := fun Pp => by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    unfold vcB vCof
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have cw : ∀ Pp : ℝ, Continuous fun p : ℂ × ℝ × ℝ × ℝ => vwB Pp Pm p.1 p.2.1 1 p.2.2.1 p.2.2.2 := fun Pp => by unfold vwB; fun_prop
  obtain ⟨C1, p1, h1⟩ := homog_bound_gen hL (fun ε X q K h => vcB 0 Pm ε X q K h) 1 (cc 0) (fun ε X q K η => by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold vcB vCof
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  obtain ⟨C2, p2, h2⟩ := homog_bound_gen hL (fun ε X q K h => vcB Pp Pm ε X q K h - vcB 0 Pm ε X q K h) 2 ((cc Pp).sub (cc 0)) (fun ε X q K η => by
    funext i j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    unfold vcB vCof
    fin_cases i <;> fin_cases j <;> simp <;> ring)
  obtain ⟨C3, p3, h3⟩ := homog_bound_gen hL (fun ε X q K h => vwB 0 Pm ε X q K h) 0 (cw 0) (fun ε X q K η => by
    unfold vwB; ext <;> simp)
  obtain ⟨C4, p4, h4⟩ := homog_bound_gen hL (fun ε X q K h => vwB Pp Pm ε X q K h - vwB 0 Pm ε X q K h) 1 ((cw Pp).sub (cw 0)) (fun ε X q K η => by
    unfold vwB; ext <;> simp <;> ring)
  obtain ⟨C5, p5, h5⟩ := homog_bound_gen hL (fun ε X _ K _ => vnB Pp Pm ε X K) 0 (by unfold vnB; fun_prop) (fun ε X q K η => by simp)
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

/-- **[P5.G.v.4]** The metric mode near the collinear limit, for both signs of `k⁻ = K⁻ - q⁻`. -/
theorem vA_fine_gen {L : ℝ} (hL : 0 < L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℂ) (X q K h : ℝ), ‖ε‖ ≤ 1 → X ∈ Icc (0 : ℝ) 1 → K ∈ Icc (0 : ℝ) 1 → 1 ≤ q → 0 ≤ h → h ≤ L * q →
    (∀ i, ‖vcA ε X q K h i 1‖ ≤ C * (K * q ^ 2) ∧ ‖vcA ε X q K h i 2‖ ≤ C * (K * q ^ 2)) ∧
    ‖-(1 - 2 * ε) * vcA ε X q K h 0 0 + ε * (vcA ε X q K h 1 0 + vcA ε X q K h 2 0 / 2) - 2 * (1 - ε) ^ 2 * X ^ 3 * q ^ 2‖ ≤
      C * (K * q ^ 2 + |q - h| * q) ∧
    ‖((vwA ε X q K h).1 + (vwA ε X q K h).2 / 2) / 2 - (1 - ε) * X ^ 2 * q * (ε + 1 / 2)‖ ≤ C * (K * q + |q - h|) := by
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
  obtain ⟨C1, p1, h1⟩ := homog_bound_gen hL g1 2 (by rw [e1]; fun_prop) (fun ε X q K η => by rw [e1]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C2, p2, h2⟩ := homog_bound_gen hL g2 2 (by rw [e2]; fun_prop) (fun ε X q K η => by rw [e2]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C3, p3, h3⟩ := homog_bound_gen hL g3 2 (by rw [e3]; fun_prop) (fun ε X q K η => by rw [e3]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C4, p4, h4⟩ := homog_bound_gen hL R1 2 (by rw [e4]; fun_prop) (fun ε X q K η => by rw [e4]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C5, p5, h5⟩ := homog_bound_gen hL R2 1 (by rw [e5]; fun_prop) (fun ε X q K η => by rw [e5]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C6, p6, h6⟩ := homog_bound_gen hL W1 1 (by rw [e6]; fun_prop) (fun ε X q K η => by rw [e6]; push_cast; simp only [smul_eq_mul]; ring)
  obtain ⟨C7, p7, h7⟩ := homog_bound_gen hL W2 0 (by rw [e7]; fun_prop) (fun ε X q K η => by rw [e7]; simp)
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
  have hh : 0 ≤ |q - h| := abs_nonneg _
  have q2 : 0 ≤ q ^ 2 := by positivity
  have nK : ‖(K : ℂ)‖ = K := by rw [norm_real, Real.norm_of_nonneg hK]
  have nh : ‖((h - q : ℝ) : ℂ)‖ = |q - h| := by rw [norm_real, Real.norm_eq_abs, abs_sub_comm]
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
    have t2 : |q - h| * ‖R2 ε X q K h‖ ≤ |q - h| * (C5 * q) := by gcongr
    have t3 : 0 ≤ (C1 + C2 + 2 * C3 + C5 + C6 + C7) * (K * q ^ 2) := by positivity
    have t4 : 0 ≤ (C1 + C2 + 2 * C3 + C4 + C6 + C7) * (|q - h| * q) := by positivity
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
    have t2 : |q - h| * ‖W2 ε X q K h‖ ≤ |q - h| * (C7 * 1) := by gcongr
    have t3 : 0 ≤ (C1 + C2 + 2 * C3 + C4 + C5 + C7) * (K * q) := by positivity
    have t4 : 0 ≤ (C1 + C2 + 2 * C3 + C4 + C5 + C6) * |q - h| := by positivity
    linarith

/-- **[P5.G.v.d1]** The virtuality `κ = -k²` of the target leg as a function of `K⁺`, `K⁻`. -/
def gKap (X q K h : ℝ) : ℝ := 2 * K * h - 2 * (X + K) * (h - q)

/-- **[P5.G.v.d2]** The singular factor `1 + κ^{-1/2}`. -/
noncomputable def gV (κ : ℝ) : ℝ := 1 + (Real.sqrt κ)⁻¹

/-- **[P5.G.v.d3]** The scale `S = 1 + |k⁻| + k_T²` of the target leg. -/
def gS (u T : ℝ) : ℝ := 1 + |u| + T

/-- **[P5.G.v.d4]** The two regions as a function of the virtuality, without `Γ(1+ε) B(1-ε, 1-ε)`. -/
noncomputable def gM (X q : ℝ) (ε : ℂ) (κ : ℝ) : ℂ :=
  (1 - ε) ^ 2 / (2 * ε ^ 2) * (κ : ℂ) ^ (-ε) - (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * ((2 * X * q : ℝ) : ℂ) ^ (-ε)

/-- **[P5.G.v.d5]** The kinematics at a fixed target leg with `k² < 0`. The sign of `k⁻` is free. -/
structure GKin (d δ X q : ℝ) (ε : ℂ) (K h : ℝ) : Prop where
  hX : d ≤ X
  hq : 1 ≤ q
  hK : 0 ≤ K
  hh : 0 < h
  h1 : X + K ≤ 1
  kap : 0 < gKap X q K h
  e1 : δ ≤ ‖ε‖
  e2 : ‖ε‖ ≤ 1 / 16

/-- **[P5.G.v.5]** Consequences. -/
theorem GKin.facts {d δ X q K h : ℝ} {ε : ℂ} (H : GKin d δ X q ε K h) (hd : 0 < d) :
    gKap X q K h ≤ 2 * q ∧ h ≤ 1 / d * q ∧ 2 * K * h ≤ 2 * (1 / d) * q ∧ gKap X q K h ≤ 2 * gS (h - q) (2 * K * h) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -⟩ := H
  have e : gKap X q K h = 2 * (X + K) * q - 2 * X * h := by unfold gKap; ring
  have hX : 0 < X := by linarith
  have hq : 0 < q := by linarith
  have k1 : (X + K) * q ≤ 1 * q := by gcongr
  have k2 : d * h ≤ X * h := by gcongr
  have k3 : h ≤ 1 / d * q := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hd]
    rw [e] at a6; nlinarith
  refine ⟨by rw [e]; nlinarith [mul_pos hX a4], k3, ?_, ?_⟩
  · have : K * h ≤ 1 * h := by gcongr; linarith
    calc 2 * K * h = 2 * (K * h) := by ring
      _ ≤ 2 * (1 * h) := by gcongr
      _ ≤ 2 * (1 / d * q) := by linarith
      _ = _ := by ring
  · unfold gKap gS
    have t1 : -((X + K) * (h - q)) ≤ |h - q| := by
      calc _ ≤ |(X + K) * (h - q)| := neg_le_abs _
        _ = (X + K) * |h - q| := by rw [abs_mul, abs_of_nonneg (by linarith)]
        _ ≤ 1 * |h - q| := by gcongr
        _ = _ := one_mul _
    have t2 : 0 ≤ K * h := by positivity
    nlinarith

/-- **[P5.G.v.6] The crude bound at a fixed target leg.** -/
theorem gP_crude {d δ C0 : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) (hC : 0 ≤ C0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X q K h : ℝ) (ε : ℂ) (c : Fin 3 → Fin 3 → ℂ) (n : ℂ) (w : ℂ × ℂ), GKin d δ X q ε K h → VBd C0 q c n w →
      ‖vP c n w X q ε K h‖ ≤ C * (q ^ (1 / 16 : ℝ) * (q / h) * gV (gKap X q K h)) := by
  obtain ⟨C1, p1, h1⟩ := vW_crude hd hd1 hδ (by positivity : 0 ≤ C0 / d)
  refine ⟨C1 / (2 * d ^ 2 * δ), by positivity, fun X q K h ε c n w H hB => ?_⟩
  obtain ⟨f1, f2, f3, -⟩ := H.facts hd
  obtain ⟨a1, a2, a5, a6, a9, aκ, b1, b2⟩ := H
  have hq : 0 < q := by linarith
  have hX : 0 < X := by linarith
  have hB' : VBd (C0 / d) q c (((1 / d : ℝ) : ℂ) * n) w := by
    obtain ⟨g1, g2, g3, g4⟩ := hB
    have hle : C0 ≤ C0 / d := by rw [le_div_iff₀ hd]; nlinarith
    refine ⟨fun i j => (g1 i j).trans (by gcongr), ?_, g3.trans (by gcongr), g4.trans (by gcongr)⟩
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc 1 / d * ‖n‖ ≤ 1 / d * C0 := by gcongr
      _ = _ := by ring
  have hW := h1 X q (gKap X q K h) (d * (2 * K * h)) ε c _ w a1 (by linarith) a2 aκ (by linarith) (by positivity)
    (by calc d * (2 * K * h) ≤ d * (2 * (1 / d) * q) := by gcongr
          _ = 2 * q := by field_simp) b1 b2 hB'
  have eW : vW c (((1 / d : ℝ) : ℂ) * n) w ε (gKap X q K h) (2 * X * q) (d * (2 * K * h)) = vW c n w ε (gKap X q K h) (2 * X * q) (2 * K * h) := by
    unfold vW
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have e : ((d * (2 * K * h) : ℝ) : ℂ) / 4 * (((1 / d : ℝ) : ℂ) * n) = ((2 * K * h : ℝ) : ℂ) / 4 * n := by
      push_cast; field_simp
    rw [e]
  rw [eW] at hW
  have hD : 2 * h * (d ^ 2 * δ) ≤ ‖2 * (h : ℂ) * ((X : ℂ) + K) ^ 2 * ε‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg a6.le, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity)]
    have : d ≤ X + K := by linarith
    rw [mul_assoc (2 * h)]
    gcongr
  have hD0 : 0 < 2 * h * (d ^ 2 * δ) := by positivity
  have s0 : 0 ≤ (Real.sqrt (gKap X q K h))⁻¹ := by positivity
  unfold vP
  rw [← gKap, norm_div]
  unfold gV
  calc _ ≤ C1 * (q * q ^ (1 / 16 : ℝ) * (1 + (Real.sqrt (gKap X q K h))⁻¹)) / (2 * h * (d ^ 2 * δ)) := by gcongr
    _ = _ := by field_simp

/-- **[P5.G.v.7] The metric mode is the sum of the two regions at the same virtuality up to `O(1/q⁻)`,** for `S` small against `q⁻`,
without a profile in `k⁺` and for both signs of `k⁻`. -/
theorem gP_fine {d δ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q K h : ℝ) (ε : ℂ), GKin d δ X q ε K h →
    2 * gS (h - q) (2 * K * h) ≤ d * q →
      ‖vP (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) X q ε K h - gM X q ε (gKap X q K h)‖ ≤
        C * (q ^ (1 / 16 : ℝ) / q * gS (h - q) (2 * K * h) * gV (gKap X q K h)) := by
  obtain ⟨C1, p1, h1⟩ := vJ_bounds hd hd1 hδ
  obtain ⟨C2, p2, h2⟩ := vA_fine_gen two_pos
  obtain ⟨C3, p3, h3⟩ := vA_crude_gen two_pos
  obtain ⟨E1, hE1⟩ : ∃ E, E = 2 * C2 * C1 + 8 * C1 + 6 * C2 * C1 + 5 * C3 * C1 + 2 * C2 * C1 := ⟨_, rfl⟩
  have E10 : 0 ≤ E1 := by rw [hE1]; positivity
  refine ⟨E1 / (d ^ 2 * δ) + 3 / d ^ 4 / δ * (6 * C1), by positivity, fun X q K h ε H hS => ?_⟩
  obtain ⟨f1, f2, f3, f6⟩ := H.facts hd
  obtain ⟨a1, a2, a5, a6, a9, hκ0, b1, b2⟩ := H
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * K * h := ⟨_, rfl⟩
  have a4 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = gKap X q K h := ⟨_, rfl⟩
  have eP : vP (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) X q ε K h =
      vW (vcA ε X q K h) (vnA ε X) (vwA ε X q K h) ε κ (2 * X * q) T / (2 * h * ((X : ℂ) + K) ^ 2 * ε) := by
    rw [hκ, hT]; rfl
  rw [eP]
  rw [← hκ] at f1 f6 hκ0 ⊢
  rw [← hT] at hS f6 ⊢
  have hq : 0 < q := by linarith
  have hX : 0 < X := by linarith
  have X1 : X ≤ 1 := by linarith
  have K1 : K ≤ 1 := by linarith
  have hε : ε ≠ 0 := norm_pos_iff.1 (hδ.trans_le b1)
  obtain ⟨S, hSd⟩ : ∃ S, S = gS (h - q) T := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = q ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = gV κ := ⟨_, rfl⟩
  have V1 : 1 ≤ V := by rw [hV]; unfold gV; linarith [inv_nonneg.2 (Real.sqrt_nonneg κ)]
  have uS : |h - q| ≤ S := by rw [hSd]; unfold gS; linarith
  have S1 : 1 ≤ S := by rw [hSd]; unfold gS; linarith [abs_nonneg (h - q)]
  have Z1 : 1 ≤ Z := by rw [hZ]; exact Real.one_le_rpow a2 (by norm_num)
  have hdq : d * q ≤ q := by nlinarith
  have TS : T ≤ S := by rw [hSd]; unfold gS; linarith [abs_nonneg (h - q)]
  rw [← hSd] at hS f6 ⊢
  have uh := abs_le.1 uS
  have h2h : q ≤ 2 * h := by linarith
  have Kq : K * q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left h2h a5]
  obtain ⟨hJ, hP⟩ := h1 X q κ ε a1 X1 a2 hκ0 (by linarith) b1 b2
  obtain ⟨g1, g2, g3⟩ := h2 ε X q K h (by linarith) ⟨hX.le, X1⟩ ⟨a5, K1⟩ a2 a6.le (by linarith)
  obtain ⟨-, g4, -, -⟩ := h3 ε X q K h (by linarith) ⟨hX.le, X1⟩ ⟨a5, K1⟩ a2 a6.le (by linarith)
  rw [← hZ] at hJ hP
  have hJ' : ∀ j : Fin 3, ‖vJ κ (2 * X * q) j ε‖ ≤ C1 * (Z / q * V) := fun j => (hJ j).trans (by rw [← gV, ← hV])
  have eJ := vJ_zero hκ0 (by positivity : 0 < 2 * X * q) ε
  have j0 := hJ' 0
  have j1 := hJ' 1
  have j2 := hJ' 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at j0 j1 j2
  obtain ⟨J, hJe⟩ : ∃ J, J = Z / q * V := ⟨_, rfl⟩
  have qJ : q * J = Z * V := by rw [hJe]; field_simp
  have J00 : 0 ≤ J := by rw [hJe]; positivity
  rw [← hJe] at j0 j1 j2
  have ZDV : Z ≤ Z * V := le_mul_of_one_le_right (by linarith) (V1)
  have ZDV0 : 0 ≤ Z * V := by positivity
  obtain ⟨P, hPe⟩ : ∃ P, P = ((2 * X * q : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = vcA ε X q K h := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = vnA ε X := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = vwA ε X q K h := ⟨_, rfl⟩
  rw [← hc] at g1 g2
  rw [← hw] at g3
  rw [← hn] at g4
  rw [← hPe] at hP eJ
  rw [← hc, ← hn, ← hw]
  obtain ⟨es, hes⟩ : ∃ z : ℂ, z = 2 * (1 - ε) ^ 2 * X ^ 3 * q ^ 2 := ⟨_, rfl⟩
  obtain ⟨ws, hws⟩ : ∃ z : ℂ, z = (1 - ε) * X ^ 2 * q * (ε + 1 / 2) := ⟨_, rfl⟩
  rw [← hes] at g2
  rw [← hws] at g3
  have Kq2 : K * q ^ 2 ≤ S * q := by nlinarith
  have uq : |q - h| * q ≤ S * q := by rw [abs_sub_comm]; gcongr
  have n1 : ‖1 - ε‖ ≤ 17 / 16 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have nX : ‖(X : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_of_nonneg hX.le]
  have nq : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg hq.le]
  have nT : ‖(T : ℂ) / 4‖ ≤ S / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg a4, Complex.norm_ofNat]; linarith
  have nκ : ‖(κ : ℂ)‖ ≤ 4 * q := by rw [norm_real, Real.norm_of_nonneg hκ0.le]; linarith
  have nQ : ‖((2 * X * q : ℝ) : ℂ)‖ ≤ 2 * q := by rw [norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith
  have nes : ‖es‖ ≤ 4 * q ^ 2 * ‖(X : ℂ)‖ := by
    rw [hes, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_ofNat, nq]
    have t1 : ‖1 - ε‖ ^ 2 ≤ 2 := by
      calc _ ≤ (17 / 16 : ℝ) ^ 2 := by gcongr
        _ ≤ 2 := by norm_num
    have t2 : ‖(X : ℂ)‖ ^ 3 ≤ ‖(X : ℂ)‖ := by
      calc ‖(X : ℂ)‖ ^ 3 = ‖(X : ℂ)‖ ^ 2 * ‖(X : ℂ)‖ := by ring
        _ ≤ 1 * ‖(X : ℂ)‖ := by gcongr; exact pow_le_one₀ (norm_nonneg _) nX
        _ = _ := one_mul _
    calc _ ≤ 2 * 2 * ‖(X : ℂ)‖ * q ^ 2 := by gcongr
      _ = _ := by ring
  have nws : ‖ws‖ ≤ 2 * q := by
    rw [hws, norm_mul, norm_mul, norm_mul, norm_pow, nq]
    have t1 : ‖ε + 1 / 2‖ ≤ 1 := (norm_add_le _ _).trans (by norm_num; linarith)
    have t2 : ‖(X : ℂ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nX
    calc _ ≤ 17 / 16 * 1 * q * 1 := by gcongr
      _ ≤ _ := by linarith
  -- the collinear and the hard part
  obtain ⟨Vs, hVs⟩ : ∃ z : ℂ, z = es * ((2 * X * q - κ) / (2 * X * q) * vJ κ (2 * X * q) 0 ε) - ws * P := ⟨_, rfl⟩
  have cX : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have cq : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have reg : Vs / (2 * q * X ^ 2 * ε) = (1 - ε) ^ 2 / (2 * ε ^ 2) * (κ : ℂ) ^ (-ε) - (1 - ε) * (2 - ε + 2 * ε ^ 2) / (4 * ε ^ 2) * P := by
    rw [hVs, hes, hws]
    exact region_algebra cX cq hε (by rw [← eJ]; push_cast; ring)
  have bW1 : ‖vW c n w ε κ (2 * X * q) T - Vs‖ ≤ E1 * (S * Z * V) := by
    have e : vW c n w ε κ (2 * X * q) T - Vs =
        (-(1 - 2 * ε) * c 0 0 + ε * (c 1 0 + c 2 0 / 2) - es) * vJ κ (2 * X * q) 0 ε + es * (κ / (2 * X * q)) * vJ κ (2 * X * q) 0 ε +
        ((-(1 - 2 * ε) * c 0 1 + ε * (c 1 1 + c 2 1 / 2)) * vJ κ (2 * X * q) 1 ε +
          (-(1 - 2 * ε) * c 0 2 + ε * (c 1 2 + c 2 2 / 2)) * vJ κ (2 * X * q) 2 ε) +
        T / 4 * n * (((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε)) -
        ((w.1 + w.2 / 2) / 2 - ws) * P := by
      rw [hVs, hPe]; unfold vW
      simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast
      field_simp
      ring
    have co : ∀ j : Fin 3, (∀ i, ‖c i j‖ ≤ C2 * (K * q ^ 2)) → ‖-(1 - 2 * ε) * c 0 j + ε * (c 1 j + c 2 j / 2)‖ ≤ 3 * (C2 * (S * q)) :=
      fun j hj => by
      have n1 : ‖-(1 - 2 * ε)‖ ≤ 2 := by
        rw [norm_neg]; refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith
      have hj' : ∀ i, ‖c i j‖ ≤ C2 * (S * q) := fun i => (hj i).trans (by gcongr)
      have n2 : ‖c 1 j + c 2 j / 2‖ ≤ 2 * (C2 * (S * q)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, Complex.norm_ofNat]
        linarith [hj' 1, hj' 2, norm_nonneg (c 2 j)]
      have e0 : 0 ≤ C2 * (S * q) := by positivity
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ 2 * (C2 * (S * q)) + 1 / 16 * (2 * (C2 * (S * q))) := by gcongr; exact hj' 0
        _ ≤ _ := by linarith
    have t1 : ‖(-(1 - 2 * ε) * c 0 0 + ε * (c 1 0 + c 2 0 / 2) - es) * vJ κ (2 * X * q) 0 ε‖ ≤ C2 * (S * q + S * q) * (C1 * J) := by
      rw [norm_mul]; gcongr; exact g2.trans (by gcongr)
    have t2 : ‖es * (κ / (2 * X * q)) * vJ κ (2 * X * q) 0 ε‖ ≤ 8 * (S * q) * (C1 * J) := by
      rw [norm_mul, norm_mul, norm_div, norm_mul, norm_mul, nq, Complex.norm_ofNat]
      have nκ' : ‖(κ : ℂ)‖ ≤ 2 * S := by rw [norm_real, Real.norm_of_nonneg hκ0.le]; exact f6
      have hXn : 0 < ‖(X : ℂ)‖ := norm_pos_iff.2 cX
      have : ‖es‖ * (‖(κ : ℂ)‖ / (2 * ‖(X : ℂ)‖ * q)) ≤ 8 * (S * q) := by
        calc _ ≤ 4 * q ^ 2 * ‖(X : ℂ)‖ * (2 * S / (2 * ‖(X : ℂ)‖ * q)) := by gcongr
          _ = 4 * (S * q) := by field_simp
          _ ≤ _ := by gcongr; norm_num
      gcongr
    have t3 : ‖(-(1 - 2 * ε) * c 0 1 + ε * (c 1 1 + c 2 1 / 2)) * vJ κ (2 * X * q) 1 ε +
          (-(1 - 2 * ε) * c 0 2 + ε * (c 1 2 + c 2 2 / 2)) * vJ κ (2 * X * q) 2 ε‖ ≤ 6 * (C2 * (S * q)) * (C1 * J) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ 3 * (C2 * (S * q)) * (C1 * J) + 3 * (C2 * (S * q)) * (C1 * J) := by
            gcongr
            exacts [co 1 fun i => (g1 i).1, co 2 fun i => (g1 i).2]
        _ = _ := by ring
    have t4 : ‖(T : ℂ) / 4 * n * (((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε))‖ ≤
        S / 2 * C3 * (10 * q * (C1 * J)) := by
      rw [norm_mul, norm_mul]
      have s : ‖((2 * X * q : ℝ) : ℂ) * vJ κ (2 * X * q) 1 ε + κ * (vJ κ (2 * X * q) 0 ε - vJ κ (2 * X * q) 1 ε)‖ ≤ 10 * q * (C1 * J) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        calc _ ≤ 2 * q * (C1 * J) + 4 * q * (C1 * J + C1 * J) := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add j0 j1)
          _ = _ := by ring
      gcongr
    have t5 : ‖((w.1 + w.2 / 2) / 2 - ws) * P‖ ≤ C2 * (S + S) * (C1 * Z) := by
      rw [norm_mul]; gcongr
      refine g3.trans ?_
      have : |q - h| ≤ S := by rw [abs_sub_comm]; exact uS
      gcongr
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5).trans ?_)
    have r1 : C2 * (S + S) * (C1 * Z) ≤ 2 * C2 * C1 * S * (Z * V) := by
      calc _ = 2 * C2 * C1 * S * Z := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (2 * C2 * C1 + 8 * C1 + 6 * C2 * C1 + 5 * C3 * C1) * S * (q * J) + 2 * C2 * C1 * S * (Z * V) := by linarith
      _ = _ := by rw [qJ, hE1]; ring
  have bVs : ‖Vs‖ ≤ 6 * C1 * (q * Z * V) := by
    have r0 : ‖((2 * (X : ℂ) * q - κ) / (2 * X * q))‖ ≤ 1 := by
      rw [show (2 * (X : ℂ) * q - κ) / (2 * X * q) = (((2 * X * q - κ) / (2 * X * q) : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_eq_abs,
        abs_of_nonneg, div_le_one (by positivity)]
      · linarith
      · have : κ ≤ 2 * X * q := by
          have : d * q ≤ X * q := by gcongr
          nlinarith
        exact div_nonneg (by linarith) (by positivity)
    have q2 : 0 ≤ q ^ 2 := by positivity
    have nes' : ‖es‖ ≤ 4 * q ^ 2 := nes.trans (by nlinarith)
    rw [hVs]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    calc _ ≤ 4 * q ^ 2 * (1 * (C1 * J)) + 2 * q * (C1 * Z) := by gcongr
      _ ≤ 4 * q * C1 * (q * J) + 2 * q * C1 * (Z * V) := by
          have : 2 * q * C1 * Z ≤ 2 * q * C1 * (Z * V) := by gcongr
          nlinarith
      _ = _ := by rw [qJ]; ring
  have cp : (X : ℂ) + K ≠ 0 := by rw [← ofReal_add]; exact_mod_cast (by linarith : X + K ≠ 0)
  have ch : (h : ℂ) ≠ 0 := by exact_mod_cast a6.ne'
  have hp : d ≤ X + K := by linarith
  have cs : |1 / (2 * h * (X + K) ^ 2) - 1 / (2 * q * X ^ 2)| ≤ 3 / d ^ 4 * (S / q ^ 2) := by
    have e : 1 / (2 * h * (X + K) ^ 2) - 1 / (2 * q * X ^ 2) =
        (X ^ 2 * (q - h) - h * K * (2 * X + K)) / (2 * h * (X + K) ^ 2 * (q * X ^ 2)) := by
      have : X + K ≠ 0 := by linarith
      field_simp
      ring
    have n : |X ^ 2 * (q - h) - h * K * (2 * X + K)| ≤ 3 * S := by
      have x2 : X ^ 2 ≤ 1 := pow_le_one₀ hX.le X1
      have t2 : |X ^ 2 * (q - h)| ≤ 1 * S := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg X), abs_sub_comm]; gcongr
      have t3 : 0 ≤ h * K * (2 * X + K) := by positivity
      have t4 : h * K * (2 * X + K) ≤ h * K * 3 := by gcongr; linarith
      have t5 : h * K = T / 2 := by rw [hT]; ring
      have t6 := abs_le.1 t2
      rw [abs_le]; constructor <;> linarith [t6.1, t6.2]
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * h * (X + K) ^ 2 * (q * X ^ 2))]
    calc _ ≤ 3 * S / (q * d ^ 2 * (q * d ^ 2)) := by gcongr
      _ = _ := by field_simp
  have fin : vW c n w ε κ (2 * X * q) T / (2 * h * ((X : ℂ) + K) ^ 2 * ε) - gM X q ε κ =
      (vW c n w ε κ (2 * X * q) T - Vs) / (2 * h * ((X : ℂ) + K) ^ 2 * ε) +
      ((1 / (2 * h * (X + K) ^ 2) - 1 / (2 * q * X ^ 2) : ℝ) : ℂ) * (Vs / ε) := by
    have e : gM X q ε κ = Vs / (2 * q * X ^ 2 * ε) := by
      rw [reg, hPe]; rfl
    rw [e]
    push_cast
    field_simp
    ring
  have r1 : ‖(vW c n w ε κ (2 * X * q) T - Vs) / (2 * h * ((X : ℂ) + K) ^ 2 * ε)‖ ≤ E1 / (d ^ 2 * δ) * (Z / q * S * V) := by
    have hDn : q * (d ^ 2 * δ) ≤ ‖2 * (h : ℂ) * ((X : ℂ) + K) ^ 2 * ε‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg a6.le, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)]
      rw [mul_assoc (2 * h)]
      gcongr
    rw [norm_div]
    calc _ ≤ E1 * (S * Z * V) / (q * (d ^ 2 * δ)) := by gcongr
      _ = _ := by field_simp
  have r2 : ‖((1 / (2 * h * (X + K) ^ 2) - 1 / (2 * q * X ^ 2) : ℝ) : ℂ) * (Vs / ε)‖ ≤ 3 / d ^ 4 / δ * (6 * C1) * (Z / q * S * V) := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_div]
    calc _ ≤ 3 / d ^ 4 * (S / q ^ 2) * (6 * C1 * (q * Z * V) / δ) := by gcongr
      _ = _ := by field_simp
  rw [fin]
  refine ((norm_add_le _ _).trans (add_le_add r1 r2)).trans ?_
  rw [← hZ, ← hV, ← add_mul]

end DISFact.NonVac
