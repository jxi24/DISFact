import DISFact.Assembly.GenericVertexDiracNum

/-!
# [P5.G.d-v] Size of the closed form for the components other than `γ⁻`

For a Dirac matrix without `γ⁻` component the coefficients of the closed form are smaller by one power of `q⁻` and grow like `|k_T|`.
The axial part has the same bound.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.RegionReal

set_option maxHeartbeats 3200000

/-! ### The coefficients as polynomials -/

/-- **[P5.G.d-v.d14]** The coefficients of the metric mode on `K² = 0`; `y = k·K`, `tK`, `tk` the vector components along `K`, `k`. -/
noncomputable def pB1 (e y κ Q tK tk : ℂ) : Fin 3 → ℂ :=
  covB (vCof (-2 * (1 - e) * y * tK) (-((1 - e) * (-2 * y * tk - e * κ * tK)) - -2 * (1 - e) * y * tK) (-0 - -2 * (1 - e) * y * tK)
    ((1 - e) * (-2 * y * tk - e * κ * tK)) (-2 * (1 - e) * y * tK + 2 * e * (1 - e) * y * tK) 0) (-2 * (1 - e) ^ 3 * tK) e κ Q

/-- **[P5.G.d-v.d15]** `B k K` of the momentum mode; `a = P·K`, `b = P·k`, `M = P²`, `tX` the axial component along `P, K, k`. -/
noncomputable def pkK (e y a b M tK tk tP tX : ℂ) : ℂ :=
  (1 - e) * (y * (a * tP - M / 2 * tK) + a * b * tK) + e * (a * b * tK + y * a * tP) - a ^ 2 * tk - (1 + e) / 2 * M * y * tK - a * tX

/-- **[P5.G.d-v.d16]** `B k k` of the momentum mode. -/
noncomputable def pkk (e y κ a b M tK tk tP tX : ℂ) : ℂ :=
  (1 - e) * (-κ * (a * tP - M / 2 * tK) + b ^ 2 * tK) - (1 - e) * (a * b * tk + y * b * tP) - (1 - e) * b * tX

/-- **[P5.G.d-v.d17]** `B K k` of the momentum mode. -/
noncomputable def pKk (e y a b M tK tk tP tX : ℂ) : ℂ :=
  (1 - e) * (y * (a * tP - M / 2 * tK) + a * b * tK) + e * a ^ 2 * tk - (a * b * tK + y * a * tP) + (1 + e) / 2 * M * y * tK + e * a * tX

/-- **[P5.G.d-v.d18]** The coefficients of the momentum mode on `K² = 0`. -/
noncomputable def pB2 (e y κ Q a b M tK tk tP tX : ℂ) : Fin 3 → ℂ :=
  covB (vCof (pkK e y a b M tK tk tP tX) (-pkk e y κ a b M tK tk tP tX - pkK e y a b M tK tk tP tX) (-0 - pkK e y a b M tK tk tP tX)
    (pkk e y κ a b M tK tk tP tX) (pkK e y a b M tK tk tP tX + pKk e y a b M tK tk tP tX) 0) ((1 - e) ^ 2 * (2 * a * tP - M * tK)) e κ Q

/-- **[P5.G.d-v.23]** The coefficients of both modes on `K² = 0`, for every Dirac matrix. -/
theorem cof_eq (e : ℂ) (κ : ℝ) (Q : ℂ) (P K k : LC) (Φ : Matrix (Fin 4) (Fin 4) ℂ) (hK : LC.dot K K = 0) (hk : LC.dot k k = -κ) :
    covB (shiftC (dB1 e K Φ) k K) (ctr1 e K Φ) e κ Q = pB1 e (LC.dot k K : ℝ) κ Q (dirDot Φ (cvec K)) (dirDot Φ (cvec k)) ∧
    covB (shiftC (dB2 e P K Φ) k K) (ctr2 e P K Φ) e κ Q = pB2 e (LC.dot k K : ℝ) κ Q (LC.dot P K : ℝ) (LC.dot P k : ℝ) (LC.dot P P : ℝ)
      (dirDot Φ (cvec K)) (dirDot Φ (cvec k)) (dirDot Φ (cvec P)) (axDot Φ (cvec P) (cvec K) (cvec k)) := by
  have sy : ∀ v w, LC.dot v w = LC.dot w v := fun v w => by simp only [LC.dot, real_inner_comm]; ring
  have z : ∀ a b, axDot Φ a a b = 0 ∧ axDot Φ a b b = 0 ∧ axDot Φ a b a = 0 := fun a b => by
    obtain ⟨h1, h2, h3, -, -⟩ := axM_alt a b b
    obtain ⟨h4, -, -, -, -⟩ := axM_alt a b b
    unfold axDot; rw [h4, h2, (axM_alt a b 0).2.2.1]; simp
  have x1 : axDot Φ (cvec P) (cvec k) (cvec K) = -axDot Φ (cvec P) (cvec K) (cvec k) := by
    unfold axDot; rw [(axM_alt _ _ _).2.2.2.2, neg_mul, Matrix.trace_neg]; ring
  constructor
  · have v1 : dB1 e K Φ k K = -2 * (1 - e) * (LC.dot k K : ℝ) * dirDot Φ (cvec K) := by
      simp only [dB1, diracN1, hK, (z _ _).1, sy K k]; push_cast; ring
    have v2 : dB1 e K Φ k k = (1 - e) * (-2 * (LC.dot k K : ℝ) * dirDot Φ (cvec k) - e * κ * dirDot Φ (cvec K)) := by
      simp only [dB1, diracN1, hk, (z _ _).2.1, sy K k]; push_cast; ring
    have v3 : dB1 e K Φ K K = 0 := by simp only [dB1, diracN1, hK, (z _ _).1]; push_cast; ring
    have v4 : dB1 e K Φ K k = 2 * e * (1 - e) * (LC.dot k K : ℝ) * dirDot Φ (cvec K) := by
      simp only [dB1, diracN1, hK, (z _ _).2.2, sy K k]; push_cast; ring
    unfold shiftC
    rw [v1, v2, v3, v4]; rfl
  · have v1 : dB2 e P K Φ k K = pkK e (LC.dot k K : ℝ) (LC.dot P K : ℝ) (LC.dot P k : ℝ) (LC.dot P P : ℝ)
        (dirDot Φ (cvec K)) (dirDot Φ (cvec k)) (dirDot Φ (cvec P)) (axDot Φ (cvec P) (cvec K) (cvec k)) := by
      simp only [dB2, diracN2, hK, (z _ _).1, (z _ _).2.1, sy K k, sy K P, x1, pkK]; push_cast; ring
    have v2 : dB2 e P K Φ k k = pkk e (LC.dot k K : ℝ) κ (LC.dot P K : ℝ) (LC.dot P k : ℝ) (LC.dot P P : ℝ)
        (dirDot Φ (cvec K)) (dirDot Φ (cvec k)) (dirDot Φ (cvec P)) (axDot Φ (cvec P) (cvec K) (cvec k)) := by
      simp only [dB2, diracN2, hk, (z _ _).2.1, sy K k, sy K P, pkk]; push_cast; ring
    have v3 : dB2 e P K Φ K K = 0 := by
      simp only [dB2, diracN2, hK, (z _ _).1, (z _ _).2.1, sy K P]; push_cast; ring
    have v4 : dB2 e P K Φ K k = pKk e (LC.dot k K : ℝ) (LC.dot P K : ℝ) (LC.dot P k : ℝ) (LC.dot P P : ℝ)
        (dirDot Φ (cvec K)) (dirDot Φ (cvec k)) (dirDot Φ (cvec P)) (axDot Φ (cvec P) (cvec K) (cvec k)) := by
      simp only [dB2, diracN2, hK, (z _ _).2.1, (z _ _).2.2, sy K k, sy K P, pKk]; push_cast; ring
    unfold shiftC ctr2
    rw [v1, v2, v3, v4, sy K P]; rfl

/-- **[P5.G.d-v.24]** Bound of the metric coefficients: one power of `q⁻` and one of the size `θ` of the components. -/
theorem pB1_le {L : ℝ} (hL : 1 ≤ L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (e y κ Q tK tk : ℂ) (q θ : ℝ), 0 < q → 0 < θ → ‖e‖ ≤ 1 → ‖y‖ ≤ L * q →
    ‖κ‖ ≤ L * q → ‖Q‖ ≤ L * q → ‖tK‖ ≤ L * θ → ‖tk‖ ≤ L * θ → ∀ j, ‖pB1 e y κ Q tK tk j‖ ≤ C * (q * θ) := by
  have hc : Continuous fun v : Fin 6 → ℂ => pB1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp only [pB1, covB, vCof, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 6 → ℂ) L).exists_bound_of_continuousOn hc.continuousOn
  have L0 : 0 ≤ L := by linarith
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp [L0])), fun e y κ Q tK tk q θ hq hθ h0 h1 h2 h3 h4 h5 j => ?_⟩
  have s : ∀ {t : ℂ} {c : ℝ}, 0 < c → ‖t‖ ≤ L * c → ‖t / c‖ ≤ L := fun {t c} hc h => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hc.le, div_le_iff₀ hc]; exact h
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have t0 : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  have b := hC ![e, y / q, κ / q, Q / q, tK / θ, tk / θ] (by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg L0]
    intro i
    fin_cases i
    · exact h0.trans hL
    · exact s hq h1
    · exact s hq h2
    · exact s hq h3
    · exact s hθ h4
    · exact s hθ h5)
  have hom : pB1 e y κ Q tK tk j = (q * θ : ℝ) * pB1 e (y / q) (κ / q) (Q / q) (tK / θ) (tk / θ) j := by
    fin_cases j <;> simp only [pB1, covB, vCof, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> push_cast <;> first | (field_simp; done) | (field_simp; ring)
  rw [hom, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  gcongr
  exact (norm_le_pi_norm _ j).trans b

/-- **[P5.G.d-v.25]** Bound of the momentum coefficients. -/
theorem pB2_le {L : ℝ} (hL : 1 ≤ L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (e y κ Q a b M tK tk tP tX : ℂ) (q θ : ℝ), 0 < q → 0 < θ → ‖e‖ ≤ 1 → ‖y‖ ≤ L * q →
    ‖κ‖ ≤ L * q → ‖Q‖ ≤ L * q → ‖a‖ ≤ L * q → ‖b‖ ≤ L * q → ‖M‖ ≤ L * q → ‖tK‖ ≤ L * θ → ‖tk‖ ≤ L * θ → ‖tP‖ ≤ L * θ →
      ‖tX‖ ≤ L * (q * θ) → ∀ j, ‖pB2 e y κ Q a b M tK tk tP tX j‖ ≤ C * (q ^ 2 * θ) := by
  have hc : Continuous fun v : Fin 11 → ℂ => pB2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> simp only [pB2, pkK, pkk, pKk, covB, vCof, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 11 → ℂ) L).exists_bound_of_continuousOn hc.continuousOn
  have L0 : 0 ≤ L := by linarith
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp [L0])), fun e y κ Q a b M tK tk tP tX q θ hq hθ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 j => ?_⟩
  have s : ∀ {t : ℂ} {c : ℝ}, 0 < c → ‖t‖ ≤ L * c → ‖t / c‖ ≤ L := fun {t c} hc h => by
    rw [norm_div, norm_real, Real.norm_of_nonneg hc.le, div_le_iff₀ hc]; exact h
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have t0 : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  have b := hC ![e, y / q, κ / q, Q / q, a / q, b / q, M / q, tK / θ, tk / θ, tP / θ, tX / (q * θ : ℝ)] (by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg L0]
    intro i
    fin_cases i
    · exact h0.trans hL
    · exact s hq h1
    · exact s hq h2
    · exact s hq h3
    · exact s hq h4
    · exact s hq h5
    · exact s hq h6
    · exact s hθ h7
    · exact s hθ h8
    · exact s hθ h9
    · exact s (by positivity) h10)
  have hom : ∀ b' : ℂ, pB2 e y κ Q a b' M tK tk tP tX j = (q ^ 2 * θ : ℝ) *
      pB2 e (y / q) (κ / q) (Q / q) (a / q) (b' / q) (M / q) (tK / θ) (tk / θ) (tP / θ) (tX / (q * θ : ℝ)) j := fun b' => by
    fin_cases j <;> simp only [pB2, pkK, pkk, pKk, covB, vCof, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> push_cast <;> first | (field_simp; done) | (field_simp; ring)
  rw [hom, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  gcongr
  exact (norm_le_pi_norm _ j).trans b

/-! ### The components -/

/-- **[P5.G.d-v.26]** Without `γ⁻` component the vector components see only `p⁺` and `p_T`. -/
theorem dirDot_le {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : dirDot A (cvec ⟨0, 1, 0⟩) = 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p m : ℝ) (v : EuclideanSpace ℝ (Fin 2)), ‖dirDot A (cvec ⟨p, m, v⟩)‖ ≤ C * (|p| + ‖v‖) := by
  have l := trace_gamma_dirDot A
  obtain ⟨a, ha⟩ : ∃ a, a = dirDot A (cvec ⟨1, 0, 0⟩) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = dirDot A (cvec ⟨0, 0, EuclideanSpace.single 0 1⟩) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ a, a = dirDot A (cvec ⟨0, 0, EuclideanSpace.single 1 1⟩) := ⟨_, rfl⟩
  refine ⟨‖a‖ + ‖b‖ + ‖c‖, by positivity, fun p m v => ?_⟩
  rw [cvec_split]
  simp only [(l _ _ 0).2.1, (l _ 0 _).2.2.2, hA, ← ha, ← hb, ← hc]
  have v0 : ‖((v 0 : ℝ) : ℂ)‖ ≤ ‖v‖ := by rw [norm_real]; exact PiLp.norm_apply_le v 0
  have v1 : ‖((v 1 : ℝ) : ℂ)‖ ≤ ‖v‖ := by rw [norm_real]; exact PiLp.norm_apply_le v 1
  have hp : ‖(p : ℂ)‖ = |p| := by rw [norm_real, Real.norm_eq_abs]
  have np := abs_nonneg p
  calc _ ≤ ‖(p : ℂ) * a‖ + ‖((v 0 : ℝ) : ℂ) * b‖ + ‖((v 1 : ℝ) : ℂ) * c‖ := by
        rw [mul_zero, add_zero, ← add_assoc]; exact norm_add₃_le
    _ ≤ |p| * ‖a‖ + ‖v‖ * ‖b‖ + ‖v‖ * ‖c‖ := by rw [norm_mul, norm_mul, norm_mul, hp]; gcongr
    _ ≤ _ := by nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg v, mul_nonneg np (norm_nonneg b),
          mul_nonneg np (norm_nonneg c), mul_nonneg (norm_nonneg v) (norm_nonneg a)]

/-- **[P5.G.d-v.27] The axial component along `P, K, k`** needs a transverse momentum: `P` and `q = K - k` are longitudinal. -/
theorem axDot_le (A : Matrix (Fin 4) (Fin 4) ℂ) (Pp Pm : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (X q K h : ℝ) (v : EuclideanSpace ℝ (Fin 2)), 0 ≤ X → X ≤ 1 → 1 ≤ q →
    ‖axDot A (cvec ⟨Pp, Pm, 0⟩) (cvec ⟨K, h, v⟩) (cvec ⟨X + K, h - q, v⟩)‖ ≤ C * (q * ‖v‖) := by
  obtain ⟨p, hp⟩ : ∃ p, p = cvec ⟨1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ p, p = cvec ⟨0, 1, 0⟩ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ p, p = cvec ⟨0, 0, EuclideanSpace.single 0 1⟩ := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ p, p = cvec ⟨0, 0, EuclideanSpace.single 1 1⟩ := ⟨_, rfl⟩
  have l1 : ∀ (x y b c : Fin 4 → ℂ) (α β : ℂ), axM (α • x + β • y) b c = α • axM x b c + β • axM y b c := fun x y b c α β => by
    unfold axM; simp only [map_add, map_smul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
  have sp : ∀ (p' m' : ℝ) (v : EuclideanSpace ℝ (Fin 2)), cvec ⟨p', m', v⟩ = (p' : ℂ) • p + (m' : ℂ) • m +
      (((v 0 : ℝ) : ℂ) • e + ((v 1 : ℝ) : ℂ) • e') := fun p' m' v => by rw [hp, hm, he, he']; exact cvec_split p' m' v
  have a1 : ∀ a b, axM a a b = 0 := fun a b => (axM_alt a b b).1
  have a2 : ∀ a b, axM a b b = 0 := fun a b => (axM_alt a b b).2.1
  have a3 : ∀ a b, axM a b a = 0 := fun a b => (axM_alt a b b).2.2.1
  have l2 : ∀ a x y c : Fin 4 → ℂ, axM a (x + y) c = axM a x c + axM a y c := fun a x y c => by
    unfold axM; simp only [map_add, mul_add, add_mul]; module
  have l2s : ∀ (a x c : Fin 4 → ℂ) (α : ℂ), axM a (α • x) c = α • axM a x c := fun a x c α => by
    unfold axM; simp only [map_smul, smul_mul_assoc, mul_smul_comm]; module
  have key : ∀ (X q K h : ℝ) (v : EuclideanSpace ℝ (Fin 2)), axM (cvec ⟨Pp, Pm, 0⟩) (cvec ⟨K, h, v⟩) (cvec ⟨X + K, h - q, v⟩) =
      (X * Pm : ℂ) • (((v 0 : ℝ) : ℂ) • axM m e p + ((v 1 : ℝ) : ℂ) • axM m e' p) -
        (q * Pp : ℂ) • (((v 0 : ℝ) : ℂ) • axM p e m + ((v 1 : ℝ) : ℂ) • axM p e' m) := fun X q K h v => by
    have hk : cvec ⟨X + K, h - q, v⟩ = (1 : ℂ) • cvec ⟨K, h, v⟩ + (1 : ℂ) • ((X : ℂ) • p + (-q : ℂ) • m) := by
      rw [sp, sp]; push_cast; module
    have hP : cvec ⟨Pp, Pm, 0⟩ = (Pp : ℂ) • p + (Pm : ℂ) • m := by rw [sp]; simp
    have hK : cvec ⟨K, h, v⟩ = (K : ℂ) • p + (h : ℂ) • m + (((v 0 : ℝ) : ℂ) • e + ((v 1 : ℝ) : ℂ) • e') := sp K h v
    rw [hk, (axM_lin _ _ 0 _ _ _ _).1, a2, (axM_lin _ _ 0 _ _ _ _).1, hP, l1, l1, a3, a3, hK]
    simp only [l2, l2s, a1, a2, a3, smul_zero, zero_add, add_zero, one_smul]
    module
  obtain ⟨c1, h1⟩ : ∃ c, c = axDot A m e p := ⟨_, rfl⟩
  obtain ⟨c2, h2⟩ : ∃ c, c = axDot A m e' p := ⟨_, rfl⟩
  obtain ⟨c3, h3⟩ : ∃ c, c = axDot A p e m := ⟨_, rfl⟩
  obtain ⟨c4, h4⟩ : ∃ c, c = axDot A p e' m := ⟨_, rfl⟩
  refine ⟨‖(Pm : ℂ)‖ * (‖c1‖ + ‖c2‖) + ‖(Pp : ℂ)‖ * (‖c3‖ + ‖c4‖), by positivity, fun X q K h v x0 x1 q1 => ?_⟩
  have ev : axDot A (cvec ⟨Pp, Pm, 0⟩) (cvec ⟨K, h, v⟩) (cvec ⟨X + K, h - q, v⟩) =
      X * Pm * ((v 0 : ℝ) * c1 + (v 1 : ℝ) * c2) - q * Pp * ((v 0 : ℝ) * c3 + (v 1 : ℝ) * c4) := by
    rw [h1, h2, h3, h4]
    unfold axDot
    rw [key]
    simp only [sub_mul, add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have v0 : ‖((v 0 : ℝ) : ℂ)‖ ≤ ‖v‖ := by rw [norm_real]; exact PiLp.norm_apply_le v 0
  have v1 : ‖((v 1 : ℝ) : ℂ)‖ ≤ ‖v‖ := by rw [norm_real]; exact PiLp.norm_apply_le v 1
  have hX : ‖(X : ℂ)‖ ≤ q := by rw [norm_real, Real.norm_of_nonneg x0]; linarith
  have hq : ‖(q : ℂ)‖ = q := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
  have q0 : 0 ≤ q := by linarith
  have two : ∀ a b : ℂ, ‖((v 0 : ℝ) : ℂ) * a + ((v 1 : ℝ) : ℂ) * b‖ ≤ ‖v‖ * (‖a‖ + ‖b‖) := fun a b => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]; gcongr
  rw [ev]
  calc _ ≤ ‖(X : ℂ)‖ * ‖(Pm : ℂ)‖ * (‖v‖ * (‖c1‖ + ‖c2‖)) + ‖(q : ℂ)‖ * ‖(Pp : ℂ)‖ * (‖v‖ * (‖c3‖ + ‖c4‖)) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul (_ * _), norm_mul (q : ℂ)]
        gcongr <;> exact two _ _
    _ ≤ q * ‖(Pm : ℂ)‖ * (‖v‖ * (‖c1‖ + ‖c2‖)) + q * ‖(Pp : ℂ)‖ * (‖v‖ * (‖c3‖ + ‖c4‖)) := by rw [hq]; gcongr
    _ = _ := by ring

end DISFact.NonVac
