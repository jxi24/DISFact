import DISFact.DimReg.SplitPolar

/-!
# Chapter 2 — The UV piece of the massless hard loop (P0.G4 helpers)

The UV pieces `Λ(s) = ∫_{|v| ≥ R} |v|^k q(v̂) J_b(s − r + a; μ(v))` of the hard loop with masses in
`complexMassDomain` (massless lines allowed) converge on a left half-plane and satisfy the
Euler-operator recurrence ([P0.G4.h31]) `(s + a + k − 2Σb) Λ = −(boundary) + 2c Σⱼ (…)` whose
right-hand side has degree one higher; by [P0.G4.h21] they continue meromorphically to `ℂ`
([P0.G4], issue #46).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {n : ℕ}

/-- **[P0.G4.h32] Norm bound for the Feynman-parameter integral on a scaled annulus.** If
`‖Σ xᵢ Mᵢ‖ ∈ [lo λ, hi λ]` with `λ ≥ 1`, and `Re(z/2 − Σb) ∈ [t₁, t₂]`, `|Im(z/2 − Σb)| ≤ T`, then
`‖J_b(z; M)‖ ≤ ∫‖w_b‖ · (lo^{t₁} + lo^{t₂} + hi^{t₁} + hi^{t₂}) λ^{t₂} e^{πT}`. -/
theorem norm_feynMassIntegralC_le_scaled {M : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {lo hi lam : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hlam : 1 ≤ lam)
    (hM : ∀ᵐ x ∂simplexMeasure n, ‖feynMassC M x‖ ∈ Icc (lo * lam) (hi * lam))
    {t₁ t₂ T : ℝ} {z : ℂ} (hw : (z / 2 - ∑ i, b i).re ∈ Icc t₁ t₂)
    (hT : |(z / 2 - ∑ i, b i).im| ≤ T) :
    ‖feynMassIntegralC z M b‖ ≤ (∫ x, ‖feynWeight b x‖ ∂simplexMeasure n) *
      ((lo ^ t₁ + lo ^ t₂ + hi ^ t₁ + hi ^ t₂) * lam ^ t₂ * Real.exp (Real.pi * T)) := by
  have hlam0 : 0 < lam := one_pos.trans_le hlam
  have ht : t₁ ≤ t₂ := hw.1.trans hw.2
  rw [feynMassIntegralC, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrable_feynWeight hb).norm.mul_const _) ?_
  filter_upwards [hM] with x hx
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  set w := z / 2 - ∑ i, b i
  have h1 := norm_cpow_neg_le (feynMassC M x) (-w)
  simp only [neg_neg, neg_re, neg_im, abs_neg] at h1
  refine h1.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT
    Real.pi_pos.le)) (Real.exp_pos _).le (by positivity))
  refine (rpow_le_of_mem_Icc (by positivity) hx hw).trans ?_
  rw [Real.mul_rpow hlo.le hlam0.le, Real.mul_rpow hlo.le hlam0.le, Real.mul_rpow hhi.le hlam0.le,
    Real.mul_rpow hhi.le hlam0.le]
  have e : lam ^ t₁ ≤ lam ^ t₂ := Real.rpow_le_rpow_of_exponent_le hlam ht
  have := Real.rpow_nonneg hlo.le t₁
  have := Real.rpow_nonneg hhi.le t₁
  have := Real.rpow_nonneg hlo.le t₂
  have := Real.rpow_nonneg hhi.le t₂
  nlinarith

/-- **[P0.G4.h33] A common rotation for masses in `complexMassDomain`:** `ω = 1 + iL` with
`Re(ω μⱼ) ≥ 0` for all `j`. -/
theorem exists_rotation_cmd {μ : Fin (n + 1) → ℂ} (hμ : ∀ j, μ j ∈ complexMassDomain) :
    ∃ ω : ℂ, ω.re = 1 ∧ ∀ j, 0 ≤ (ω * μ j).re := by
  set μ' : Fin (n + 1) → ℂ := fun j => if μ j = 0 then 1 else μ j
  have hμ' : ∀ j, μ' j ∈ lowerSlit := fun j => by
    by_cases h : μ j = 0
    · simp only [μ', h, ite_true]; right; simp
    · simp only [μ', h, ite_false]; exact mem_lowerSlit_of_mem_complexMassDomain (hμ j) h
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ'
  refine ⟨ω, hωr, fun j => ?_⟩
  by_cases h : μ j = 0
  · simp [h]
  · have := hmμ j
    simp only [μ', h, ite_false] at this
    linarith

/-- **[P0.G4.h34]** A mass `t + μ` with `t > 0` real and `μ ∈ complexMassDomain` is in
`lowerSlit`. -/
theorem ofReal_pos_add_mem_lowerSlit {μ : ℂ} (hμ : μ ∈ complexMassDomain) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) + μ ∈ lowerSlit := by
  by_cases h : μ = 0
  · subst h; right; simp [ht]
  · exact ofReal_add_mem_lowerSlit (mem_lowerSlit_of_mem_complexMassDomain hμ h) ht.le

variable {r : ℕ}

/-- **[P0.G4.h35] UV mass bounds.** If `R ≥ 2‖pⱼ‖ + 1` for all `j` and the masses are in
`complexMassDomain`, then for `‖v‖ ≥ R` all `μⱼ(v)` are in `lowerSlit` and
`‖Σ xⱼ μⱼ(v)‖ ∈ [lo ‖v‖², hi ‖v‖²]` on the simplex, with `lo, hi > 0` independent of `v`. -/
theorem uv_mass_bounds (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ j, μ j ∈ complexMassDomain) {R : ℝ} (hR : ∀ j, 2 * ‖p j‖ + 1 ≤ R) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ v : EuclideanSpace ℝ (Fin r), R ≤ ‖v‖ →
      (∀ j, massAt p μ v j ∈ lowerSlit) ∧
      ∀ᵐ x ∂simplexMeasure n, ‖feynMassC (massAt p μ v) x‖ ∈ Icc (lo * ‖v‖ ^ 2) (hi * ‖v‖ ^ 2) := by
  obtain ⟨ω, hωr, hωμ⟩ := exists_rotation_cmd hμ
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  refine ⟨1 / (4 * ‖ω‖), ∑ j, (4 + ‖μ j‖), by positivity,
    Finset.sum_pos (fun j _ => by positivity) Finset.univ_nonempty, fun v hv => ?_⟩
  have hR1 : 1 ≤ R := le_trans (by linarith [norm_nonneg (p 0)]) (hR 0)
  have hv1 : 1 ≤ ‖v‖ := hR1.trans hv
  have hvp : ∀ j, ‖v‖ / 2 ≤ ‖v + p j‖ := fun j => by
    have := norm_sub_norm_le v (-p j)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hR j]
  have hvp0 : ∀ j, 0 < ‖v + p j‖ := fun j => by linarith [hvp j]
  refine ⟨fun j => ofReal_pos_add_mem_lowerSlit (hμ j) (pow_pos (hvp0 j) 2), ?_⟩
  have hlow : ∀ j, ‖v‖ ^ 2 / 4 ≤ (ω * massAt p μ v j).re := fun j => by
    simp only [massAt]
    rw [mul_add, add_re, mul_comm ω, re_ofReal_mul, hωr, mul_one]
    have := hvp j
    nlinarith [hωμ j, norm_nonneg v]
  filter_upwards [ae_simplexMeasure n] with x hx
  have h := norm_feynMassC_mem_Icc hωr hlow hx
  refine ⟨le_of_eq_of_le (by field_simp) h.1, h.2.trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [massAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖v + p j‖ ≤ 2 * ‖v‖ := (norm_add_le _ _).trans (by linarith [hR j])
  have h2 : ‖v + p j‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by nlinarith [norm_nonneg (v + p j)]
  have h3 : ‖μ j‖ ≤ ‖μ j‖ * ‖v‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hv1) (norm_nonneg (μ j))
    linarith
  nlinarith

/-- **[P0.G4.d5] Radial family term** `|v|^k q(v̂) J_b(s − r + a; μ(v))`. -/
noncomputable def radTerm (r : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) (b : Fin (n + 1) → ℂ) (s : ℂ)
    (v : EuclideanSpace ℝ (Fin r)) : ℂ :=
  ((‖v‖ ^ k : ℝ) : ℂ) * q (‖v‖⁻¹ • v) * feynMassIntegralC (s - r + a) (massAt p μ v) b

/-- **[P0.G4.h36]** A continuous `q` is bounded on directions `‖v‖⁻¹ v`. -/
theorem exists_bound_dir {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin r), ‖q (‖v‖⁻¹ • v)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin r)) 1).exists_bound_of_continuousOn
    hq.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun v => (hC _ ?_).trans (le_max_left _ _)⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_norm]
  rcases eq_or_ne ‖v‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- **[P0.G4.h37] UV bound for the family term.** For `Re(w) ∈ [t₁, t₂]`, `|Im w| ≤ T` with
`w = (s − r + a)/2 − Σb`, and `‖v‖ ≥ R`: `‖term‖ ≤ K ‖v‖^{k + 2t₂}`. -/
theorem radTerm_uv_bound (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ j, μ j ∈ complexMassDomain) {R : ℝ} (hR : ∀ j, 2 * ‖p j‖ + 1 ≤ R)
    {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (k a : ℕ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (t₁ t₂ T : ℝ) :
    ∃ K : ℝ, ∀ s : ℂ, ((s - r + a) / 2 - ∑ i, b i).re ∈ Icc t₁ t₂ →
      |((s - r + a) / 2 - ∑ i, b i).im| ≤ T → ∀ v : EuclideanSpace ℝ (Fin r), R ≤ ‖v‖ →
        ‖radTerm r p μ q k a b s v‖ ≤ K * ‖v‖ ^ ((k : ℝ) + 2 * t₂) := by
  obtain ⟨lo, hi, hlo, hhi, hM⟩ := uv_mass_bounds p hμ hR
  obtain ⟨Cq, hCq0, hCq⟩ := exists_bound_dir hq
  refine ⟨Cq * ((∫ x, ‖feynWeight b x‖ ∂simplexMeasure n) *
      ((lo ^ t₁ + lo ^ t₂ + hi ^ t₁ + hi ^ t₂) * Real.exp (Real.pi * T))),
    fun s hw hT v hv => ?_⟩
  have hR1 : 1 ≤ R := le_trans (by linarith [norm_nonneg (p 0)]) (hR 0)
  have hv1 : 1 ≤ ‖v‖ := hR1.trans hv
  have hv0 : 0 < ‖v‖ := one_pos.trans_le hv1
  have hJ := norm_feynMassIntegralC_le_scaled hb hlo hhi (one_le_pow₀ hv1) (hM v hv).2
    (z := s - r + a) hw hT
  have hpow : ‖v‖ ^ ((k : ℝ) + 2 * t₂) = ‖v‖ ^ k * (‖v‖ ^ 2) ^ t₂ := by
    rw [Real.rpow_add hv0, Real.rpow_natCast, Real.rpow_mul hv0.le]
    norm_num
  rw [hpow, radTerm, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have hW : 0 ≤ ∫ x, ‖feynWeight b x‖ ∂simplexMeasure n := integral_nonneg fun _ => norm_nonneg _
  have hP : 0 ≤ (lo ^ t₁ + lo ^ t₂ + hi ^ t₁ + hi ^ t₂) := by positivity
  calc ‖v‖ ^ k * ‖q (‖v‖⁻¹ • v)‖ * ‖feynMassIntegralC (s - r + a) (massAt p μ v) b‖
      ≤ ‖v‖ ^ k * Cq * ((∫ x, ‖feynWeight b x‖ ∂simplexMeasure n) *
          ((lo ^ t₁ + lo ^ t₂ + hi ^ t₁ + hi ^ t₂) * (‖v‖ ^ 2) ^ t₂ *
            Real.exp (Real.pi * T))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hCq _) (by positivity)) hJ (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- **[P0.G4.h38]** `‖v‖^α` is integrable outside a ball of radius `R ≥ 1` when `α < −r`. -/
theorem integrableOn_compl_ball_rpow (hr : 1 ≤ r) {R : ℝ} (hR : 1 ≤ R) {α : ℝ}
    (hα : α < -(r : ℝ)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin r) => ‖v‖ ^ α) (Metric.ball 0 R)ᶜ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hint := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin r)) (μ := volume) (r := -α)
    (by rw [finrank_euclideanSpace_fin]; linarith)
  refine (hint.const_mul ((1 / 2 : ℝ) ^ α)).integrableOn.mono'
    (continuous_norm.measurable.pow_const α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.compl)] with v hv
  simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hv
  have hv1 : 1 ≤ ‖v‖ := hR.trans hv
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), neg_neg,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- **[P0.G4.h39]** The family term is measurable in `v`. -/
theorem measurable_radTerm (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (k a : ℕ) (b : Fin (n + 1) → ℂ)
    (s : ℂ) : Measurable (radTerm r p μ q k a b s) := by
  unfold radTerm
  refine Measurable.mul ?_ (measurable_feynMassIntegralC_massAt _ p μ b)
  exact (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin r) => ((‖v‖ ^ k : ℝ) : ℂ)).mul
    (hq.measurable.comp (by fun_prop))

/-- **[P0.G4.d6] The UV family** `Λ(s) = ∫_{|v| ≥ R} |v|^k q(v̂) J_b(s − r + a; μ(v))`. -/
noncomputable def uvFam (r : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (R : ℝ) (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) (b : Fin (n + 1) → ℂ) (s : ℂ) : ℂ :=
  ∫ v in (Metric.ball 0 R)ᶜ, radTerm r p μ q k a b s v

/-- **[P0.G4.d7] UV degree** `2 Σ Re b − a − k`: the UV family converges for `Re s` below it. -/
noncomputable def uvDeg (k a : ℕ) (b : Fin (n + 1) → ℂ) : ℝ := 2 * ∑ i, (b i).re - a - k

/-- **[P0.G4.h40] Convergence and holomorphy of the UV family** on `Re s < uvDeg`. -/
theorem uvFam_holo (hr : 1 ≤ r) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ j, μ j ∈ complexMassDomain) {R : ℝ}
    (hR : ∀ j, 2 * ‖p j‖ + 1 ≤ R) {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q)
    (k a : ℕ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) {s₀ : ℂ}
    (hs₀ : s₀.re < uvDeg k a b) :
    IntegrableOn (radTerm r p μ q k a b s₀) (Metric.ball 0 R)ᶜ ∧
      DifferentiableAt ℂ (uvFam r p μ R q k a b) s₀ := by
  have hR1 : 1 ≤ R := le_trans (by linarith [norm_nonneg (p 0)]) (hR 0)
  set w₀ := (s₀ - r + a) / 2 - ∑ i, b i
  have hw₀ : w₀.re = (s₀.re - r + a) / 2 - ∑ i, (b i).re := by
    simp [w₀, re_sum]
  set ε := min 1 ((uvDeg k a b - s₀.re) / 2)
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (uvDeg k a b - s₀.re) / 2 := min_le_right _ _
  obtain ⟨K, hK⟩ := radTerm_uv_bound p hμ hR hq k a hb (w₀.re - 1) (w₀.re + ε / 2)
    (|w₀.im| + 1)
  have hloc : ∀ s ∈ Metric.ball s₀ ε, ∀ v : EuclideanSpace ℝ (Fin r), R ≤ ‖v‖ →
      ‖radTerm r p μ q k a b s v‖ ≤ K * ‖v‖ ^ ((k : ℝ) + 2 * (w₀.re + ε / 2)) := by
    intro s hs v hv
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hd : (s - r + a) / 2 - ∑ i, b i - w₀ = (s - s₀) / 2 := by simp only [w₀]; ring
    have h1 : |((s - r + a) / 2 - ∑ i, b i).re - w₀.re| ≤ ε / 2 := by
      rw [← sub_re, hd]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_div]; simp; linarith
    have h2 : |((s - r + a) / 2 - ∑ i, b i).im - w₀.im| ≤ ε / 2 := by
      rw [← sub_im, hd]
      refine (abs_im_le_norm _).trans ?_
      rw [norm_div]; simp; linarith
    refine hK s ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩ ?_ v hv
    have := abs_sub_abs_le_abs_sub ((s - r + a) / 2 - ∑ i, b i).im w₀.im
    linarith
  have hexp : (k : ℝ) + 2 * (w₀.re + ε / 2) < -(r : ℝ) := by
    rw [hw₀]; simp only [uvDeg] at hε2; linarith
  have hgint := integrableOn_compl_ball_rpow hr hR1 hexp
  have hmem : ∀ᵐ v ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)ᶜ), R ≤ ‖v‖ := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.compl)] with v hv
    simpa using hv
  refine ⟨?_, ?_⟩
  · refine (hgint.const_mul K).mono' (measurable_radTerm p μ hq k a b s₀).aestronglyMeasurable ?_
    filter_upwards [hmem] with v hv
    exact hloc s₀ (Metric.mem_ball_self hε) v hv
  · refine differentiableAt_integral_of_holo hε (hgint.const_mul K)
      (fun s _ => (measurable_radTerm p μ hq k a b s).aestronglyMeasurable) ?_ ?_
    · filter_upwards [hmem] with v hv
      obtain ⟨lo, hi, -, -, hM⟩ := uv_mass_bounds p hμ hR
      have hd := ((differentiable_feynMassIntegralC (hM v hv).1 hb).comp
        (f := fun s : ℂ => s - r + a) (by fun_prop)).const_mul
          (((‖v‖ ^ k : ℝ) : ℂ) * q (‖v‖⁻¹ • v))
      exact hd.differentiableOn
    · filter_upwards [hmem] with v hv s hs
      exact hloc s hs v hv

/-- **[P0.G4.h41] Derivative of `J` along a line.** If on `|t' − t| < ε` the masses
`μⱼ(t' ω)` stay in a rotated half-plane `Re(ω̃ μⱼ) ≥ m > 0`, then
`d/dt J_b(z; μ(tω)) = (z/2 − Σb) Σⱼ 2⟨tω + pⱼ, ω⟩ J_{b+eⱼ}(z; μ(tω))`. -/
theorem hasDerivAt_ray (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (ω : EuclideanSpace ℝ (Fin r)) {t ε m : ℝ} (hε : 0 < ε) (hm : 0 < m) {ω' : ℂ}
    (hω' : ω'.re = 1)
    (hlow : ∀ t' ∈ Metric.ball t ε, ∀ j, m ≤ (ω' * massAt p μ (t' • ω) j).re)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (z : ℂ) :
    HasDerivAt (fun t => feynMassIntegralC z (massAt p μ (t • ω)) b)
      ((z / 2 - ∑ i, b i) * ∑ j, ((2 * inner ℝ (t • ω + p j) ω : ℝ) : ℂ) *
        feynMassIntegralC z (massAt p μ (t • ω)) (b + Pi.single j 1)) t := by
  have hball : ∀ t' ∈ Metric.ball t ε, |t'| ≤ |t| + ε := fun t' ht' => by
    rw [Metric.mem_ball, Real.dist_eq] at ht'
    have := abs_sub_abs_le_abs_sub t' t
    linarith
  refine hasDerivAt_feynMassIntegralC (M := fun t => massAt p μ (t • ω))
    (M' := fun t j => ((2 * inner ℝ (t • ω + p j) ω : ℝ) : ℂ)) hε ?_ hω' hm hlow
    (hi := ∑ j, (((|t| + ε) * ‖ω‖ + ‖p j‖) ^ 2 + ‖μ j‖)) ?_
    (C := ∑ j, 2 * (((|t| + ε) * ‖ω‖ + ‖p j‖) * ‖ω‖)) ?_ hb z
  · intro t' _ j
    have h1 : HasDerivAt (fun t : ℝ => t • ω + p j) ω t' := by
      simpa using ((hasDerivAt_id t').smul_const ω).add_const (p j)
    have h2 := (h1.norm_sq).ofReal_comp.add_const (μ j)
    simpa [massAt] using h2
  · intro t' ht' j
    have hn : ‖t' • ω + p j‖ ≤ (|t| + ε) * ‖ω‖ + ‖p j‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right (hball t' ht') (norm_nonneg ω)
      linarith
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => (((|t| + ε) * ‖ω‖ + ‖p j‖) ^ 2 +
      ‖μ j‖)) (fun j _ => by positivity) (Finset.mem_univ j))
    simp only [massAt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith
  · intro t' ht' j
    have hn : ‖t' • ω + p j‖ ≤ (|t| + ε) * ‖ω‖ + ‖p j‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_right (hball t' ht') (norm_nonneg ω)
      linarith
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => 2 * (((|t| + ε) * ‖ω‖ + ‖p j‖) *
      ‖ω‖)) (fun j _ => by positivity) (Finset.mem_univ j))
    rw [norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    have := abs_real_inner_le_norm (t' • ω + p j) ω
    have := mul_le_mul_of_nonneg_right hn (norm_nonneg ω)
    nlinarith

/-- **[P0.G4.h42]** The common UV rotation: `Re(ω μⱼ(v)) ≥ ‖v‖²/4` for `‖v‖ ≥ R`. -/
theorem uv_rotation (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ j, μ j ∈ complexMassDomain) {R : ℝ} (hR : ∀ j, 2 * ‖p j‖ + 1 ≤ R) :
    ∃ ω : ℂ, ω.re = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin r), R ≤ ‖v‖ → ∀ j,
      ‖v‖ ^ 2 / 4 ≤ (ω * massAt p μ v j).re := by
  obtain ⟨ω, hωr, hωμ⟩ := exists_rotation_cmd hμ
  refine ⟨ω, hωr, fun v hv j => ?_⟩
  have hvp : ‖v‖ / 2 ≤ ‖v + p j‖ := by
    have := norm_sub_norm_le v (-p j)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hR j]
  simp only [massAt]
  rw [mul_add, add_re, mul_comm ω, re_ofReal_mul, hωr, mul_one]
  nlinarith [hωμ j, norm_nonneg v]

/-- **[P0.G4.h43]** The family term on a ray: `term(tω) = t^k q(ω) J_b(s − r + a; μ(tω))`. -/
theorem radTerm_smul (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) (b : Fin (n + 1) → ℂ) (s : ℂ)
    {ω : EuclideanSpace ℝ (Fin r)} (hω : ‖ω‖ = 1) {t : ℝ} (ht : 0 < t) :
    radTerm r p μ q k a b s (t • ω) =
      (t : ℂ) ^ k * q ω * feynMassIntegralC (s - r + a) (massAt p μ (t • ω)) b := by
  have hn : ‖t • ω‖ = t := by rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht.le]
  rw [radTerm, hn, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  push_cast; ring

/-- **[P0.G4.h44]** Along a unit ray, `t · 2⟨tω + p, ω⟩ = 2‖tω + p‖² − 2(t⟨ω, p⟩ + ‖p‖²)`. -/
theorem ray_inner_identity {ω : EuclideanSpace ℝ (Fin r)} (hω : ‖ω‖ = 1) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin r)) :
    t * (2 * inner ℝ (t • ω + p) ω) =
      2 * ‖t • ω + p‖ ^ 2 - 2 * (t * inner ℝ ω p + ‖p‖ ^ 2) := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hω, inner_add_left, inner_smul_left,
    inner_smul_left, real_inner_self_eq_norm_sq, hω, real_inner_comm p ω]
  simp only [RCLike.conj_to_real]
  have := sq_abs t
  nlinarith

/-- **[P0.G4.d8] UV Euler integrand**
`(s + a + k − 2Σb) term − 2c Σⱼ (term[q⟨·, pⱼ⟩, k+1, b+eⱼ] + (‖pⱼ‖² + μⱼ) term[q, k, b+eⱼ])`. -/
noncomputable def uvEuler (r : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) (b : Fin (n + 1) → ℂ) (s : ℂ)
    (v : EuclideanSpace ℝ (Fin r)) : ℂ :=
  (s + a + k - 2 * ∑ i, b i) * radTerm r p μ q k a b s v -
    2 * ((s - r + a) / 2 - ∑ i, b i) * ∑ j,
      (radTerm r p μ (fun u => q u * (inner ℝ u (p j) : ℂ)) (k + 1) a (b + Pi.single j 1) s v +
        (((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) * radTerm r p μ q k a (b + Pi.single j 1) s v)

/-- **[P0.G4.h45] UV ray identity:** for `t > 0` with the masses in a rotated half-plane near
`t`, `d/dt (t^r term(tω)) = t^{r−1} uvEuler(tω)`. -/
theorem hasDerivAt_uvRay (hr : 1 ≤ r) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    (μ : Fin (n + 1) → ℂ) (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (s : ℂ) {ω : EuclideanSpace ℝ (Fin r)} (hω : ‖ω‖ = 1)
    {t ε m : ℝ} (ht : 0 < t) (hε : 0 < ε) (hm : 0 < m) {ω' : ℂ} (hω' : ω'.re = 1)
    (hlow : ∀ t' ∈ Metric.ball t ε, ∀ j, m ≤ (ω' * massAt p μ (t' • ω) j).re)
    (hslit : ∀ j, massAt p μ (t • ω) j ∈ lowerSlit) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ r * radTerm r p μ q k a b s (t • ω))
      ((t : ℂ) ^ (r - 1) * uvEuler r p μ q k a b s (t • ω)) t := by
  set z := s - r + a
  set c := z / 2 - ∑ i, b i
  set G := fun t : ℝ => feynMassIntegralC z (massAt p μ (t • ω)) b
  have hG := hasDerivAt_ray p μ ω hε hm hω' hlow hb z
  have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (r + k)) ((r + k : ℕ) * (t : ℂ) ^ (r + k - 1)) t :=
    (hasDerivAt_pow (r + k) (t : ℂ)).comp_ofReal
  have hmain := (hpow.mul hG).const_mul (q ω)
  have hev : (fun t : ℝ => (t : ℂ) ^ r * radTerm r p μ q k a b s (t • ω)) =ᶠ[𝓝 t]
      fun t : ℝ => q ω * ((t : ℂ) ^ (r + k) * G t) := by
    filter_upwards [lt_mem_nhds ht] with t' ht'
    rw [radTerm_smul p μ q k a b s hω ht', pow_add]
    simp only [G, z]; ring
  refine (hmain.congr_of_eventuallyEq hev).congr_deriv ?_
  -- algebra
  have hrt : ∀ {k' : ℕ} {q' : EuclideanSpace ℝ (Fin r) → ℂ} {b' : Fin (n + 1) → ℂ},
      radTerm r p μ q' k' a b' s (t • ω) =
        (t : ℂ) ^ k' * q' ω * feynMassIntegralC z (massAt p μ (t • ω)) b' :=
    fun {k' q' b'} => radTerm_smul p μ q' k' a b' s hω ht
  simp only [uvEuler, hrt]
  set M := massAt p μ (t • ω)
  set J := fun j => feynMassIntegralC z M (b + Pi.single j 1)
  have hmass := sum_mass_mul_feynMassIntegralC hslit hb z
  have hkey : ∀ j, (t : ℂ) * ((2 * inner ℝ (t • ω + p j) ω : ℝ) : ℂ) =
      2 * M j - 2 * (((t * inner ℝ ω (p j) : ℝ) : ℂ) + ((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) := fun j => by
    have h := ray_inner_identity hω t (p j)
    simp only [M, massAt]
    have h' : ((t * (2 * inner ℝ (t • ω + p j) ω) : ℝ) : ℂ) =
        ((2 * ‖t • ω + p j‖ ^ 2 - 2 * (t * inner ℝ ω (p j) + ‖p j‖ ^ 2) : ℝ) : ℂ) := by rw [h]
    push_cast at h' ⊢
    linear_combination h'
  have hsum : (t : ℂ) * ∑ j, ((2 * inner ℝ (t • ω + p j) ω : ℝ) : ℂ) * J j =
      2 * feynMassIntegralC z M b -
        2 * ∑ j, (((t * inner ℝ ω (p j) : ℝ) : ℂ) + ((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) * J j := by
    rw [← hmass, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination J j * hkey j
  have hE : ∑ j, ((t : ℂ) ^ (k + 1) * (q ω * (inner ℝ ω (p j) : ℂ)) * J j +
      (((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) * ((t : ℂ) ^ k * q ω * J j)) =
      (t : ℂ) ^ k * q ω *
        ∑ j, (((t * inner ℝ ω (p j) : ℝ) : ℂ) + ((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) * J j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hr1 : (t : ℂ) ^ (r + k - 1) = (t : ℂ) ^ (r - 1) * (t : ℂ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hr2 : (t : ℂ) ^ (r + k) = (t : ℂ) ^ (r - 1) * (t : ℂ) ^ k * t := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [hE, hr1, hr2, Nat.cast_add]
  linear_combination (q ω * (t : ℂ) ^ (r - 1) * (t : ℂ) ^ k * c) * hsum

/-- **[P0.G4.h46]** Degrees of the UV recurrence terms. -/
theorem uvDeg_add_single (k a : ℕ) (b : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    uvDeg k a (b + Pi.single j 1) = uvDeg k a b + 2 ∧
      uvDeg (k + 1) a (b + Pi.single j 1) = uvDeg k a b + 1 := by
  have h : ∑ i, ((b + Pi.single j 1 : Fin (n + 1) → ℂ) i).re = ∑ i, (b i).re + 1 := by
    rw [← re_sum, sum_add_single, add_re, re_sum, one_re]
  simp only [uvDeg, h]; push_cast; constructor <;> ring

/-- **[P0.G4.h47] The UV recurrence.** For `R ≥ 2(2‖pⱼ‖ + 1)` and `Re s < uvDeg`:
`(s + a + k − 2Σb) Λ_{q,k,a,b}(s) = −R^r ∫_S term(Rω) dσ
  + 2c Σⱼ (Λ_{q⟨·,pⱼ⟩, k+1, a, b+eⱼ}(s) + (‖pⱼ‖² + μⱼ) Λ_{q,k,a,b+eⱼ}(s))`. -/
theorem uvFam_recurrence (hr : 1 ≤ r) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ j, μ j ∈ complexMassDomain) {R : ℝ}
    (hR : ∀ j, 2 * ‖p j‖ + 1 ≤ R / 2) {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q)
    (k a : ℕ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (hs : s.re < uvDeg k a b) :
    (s + a + k - 2 * ∑ i, b i) * uvFam r p μ R q k a b s =
      -((R : ℂ) ^ r * ∫ ω, radTerm r p μ q k a b s (R • (ω : EuclideanSpace ℝ (Fin r)))
          ∂(sphereMeas r)) +
        2 * ((s - r + a) / 2 - ∑ i, b i) * ∑ j,
          (uvFam r p μ R (fun u => q u * (inner ℝ u (p j) : ℂ)) (k + 1) a (b + Pi.single j 1) s +
            (((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) * uvFam r p μ R q k a (b + Pi.single j 1) s) := by
  have hR' : ∀ j, 2 * ‖p j‖ + 1 ≤ R := fun j => by
    have := hR j; linarith [norm_nonneg (p j)]
  have hR0 : 0 < R := by linarith [hR' 0, norm_nonneg (p 0)]
  have hqj : ∀ j, Continuous fun u : EuclideanSpace ℝ (Fin r) => q u * (inner ℝ u (p j) : ℂ) :=
    fun j => hq.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
  have hI0 := (uvFam_holo hr p hμ hR' hq k a hb hs).1
  have hI1 : ∀ j, IntegrableOn (radTerm r p μ (fun u => q u * (inner ℝ u (p j) : ℂ)) (k + 1) a
      (b + Pi.single j 1) s) (Metric.ball 0 R)ᶜ := fun j =>
    (uvFam_holo hr p hμ hR' (hqj j) (k + 1) a (re_add_single_pos hb j)
      (by rw [(uvDeg_add_single k a b j).2]; linarith)).1
  have hI2 : ∀ j, IntegrableOn (radTerm r p μ q k a (b + Pi.single j 1) s) (Metric.ball 0 R)ᶜ :=
    fun j => (uvFam_holo hr p hμ hR' hq k a (re_add_single_pos hb j)
      (by rw [(uvDeg_add_single k a b j).1]; linarith)).1
  have hIj : ∀ j, IntegrableOn (fun v => radTerm r p μ (fun u => q u * (inner ℝ u (p j) : ℂ))
      (k + 1) a (b + Pi.single j 1) s v + (((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) *
        radTerm r p μ q k a (b + Pi.single j 1) s v) (Metric.ball 0 R)ᶜ :=
    fun j => (hI1 j).add ((hI2 j).const_mul _)
  -- rotation on |v| ≥ R/2
  obtain ⟨ω', hω'r, hω'⟩ := uv_rotation p hμ hR
  obtain ⟨lo, hi, -, -, hM⟩ := uv_mass_bounds p hμ hR'
  have hray : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, ∀ t, R ≤ t →
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ r * radTerm r p μ q k a b s (t • (ω : _)))
        ((t : ℂ) ^ (r - 1) * uvEuler r p μ q k a b s (t • (ω : _))) t := by
    intro ω t ht
    have hω : ‖(ω : EuclideanSpace ℝ (Fin r))‖ = 1 := by simp
    have hn : ∀ t' : ℝ, 0 < t' → ‖t' • (ω : EuclideanSpace ℝ (Fin r))‖ = t' := fun t' h => by
      rw [norm_smul, hω, mul_one, Real.norm_of_nonneg h.le]
    refine hasDerivAt_uvRay hr p μ q k a hb s hω (by linarith) (half_pos (by linarith : 0 < t))
      (m := (R / 2) ^ 2 / 4) (by positivity) hω'r (fun t' ht' j => ?_)
      (fun j => (hM _ (by rw [hn t (by linarith)]; exact ht)).1 j)
    rw [Metric.mem_ball, Real.dist_eq] at ht'
    have ht'0 : R / 2 ≤ t' := by linarith [(abs_lt.mp ht').1]
    have := hω' (t' • (ω : _)) (by rw [hn t' (by linarith)]; exact ht'0) j
    rw [hn t' (by linarith)] at this
    have : (R / 2) ^ 2 ≤ t' ^ 2 := pow_le_pow_left₀ (by linarith) ht'0 2
    linarith
  -- decay at infinity
  have hdecay : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      Tendsto (fun t : ℝ => (t : ℂ) ^ r * radTerm r p μ q k a b s (t • (ω : _))) atTop (𝓝 0) := by
    intro ω
    have hω : ‖(ω : EuclideanSpace ℝ (Fin r))‖ = 1 := by simp
    set w := (s - r + a) / 2 - ∑ i, b i
    obtain ⟨K, hK⟩ := radTerm_uv_bound p hμ hR' hq k a hb w.re w.re |w.im|
    have hexp : 0 < -((r : ℝ) + ((k : ℝ) + 2 * w.re)) := by
      have : w.re = (s.re - r + a) / 2 - ∑ i, (b i).re := by simp [w, re_sum]
      rw [this]; simp only [uvDeg] at hs; linarith
    have hlim0 : Tendsto (fun t : ℝ => K * t ^ (-(-((r : ℝ) + ((k : ℝ) + 2 * w.re))))) atTop
        (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop hexp).const_mul K
    refine squeeze_zero_norm' ?_ hlim0
    · filter_upwards [eventually_ge_atTop R] with t ht
      have ht0 : 0 < t := by linarith
      have hn : ‖t • (ω : EuclideanSpace ℝ (Fin r))‖ = t := by
        rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht0.le]
      have hb' := hK s ⟨le_rfl, le_rfl⟩ le_rfl (t • (ω : _)) (by rw [hn]; exact ht)
      rw [hn] at hb'
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht0.le, neg_neg,
        Real.rpow_add ht0, Real.rpow_natCast]
      have := pow_pos ht0 r
      nlinarith [norm_nonneg (radTerm r p μ q k a b s (t • (ω : _)))]
  have hEuler := integral_compl_ball_euler hr hR0 (Fn := radTerm r p μ q k a b s)
    (H := uvEuler r p μ q k a b s) ?_ (fun ω t ht => hray ω t (le_of_lt ht))
    (fun ω => (hray ω R le_rfl).continuousAt.continuousWithinAt) hdecay
  · -- expand the left-hand side
    have hsplit : ∫ v in (Metric.ball 0 R)ᶜ, uvEuler r p μ q k a b s v =
        (s + a + k - 2 * ∑ i, b i) * uvFam r p μ R q k a b s -
          2 * ((s - r + a) / 2 - ∑ i, b i) * ∑ j,
            (uvFam r p μ R (fun u => q u * (inner ℝ u (p j) : ℂ)) (k + 1) a (b + Pi.single j 1) s +
              (((‖p j‖ ^ 2 : ℝ) : ℂ) + μ j) * uvFam r p μ R q k a (b + Pi.single j 1) s) := by
      unfold uvEuler uvFam
      rw [integral_sub (hI0.const_mul _) ((integrable_finsetSum _ fun j _ => hIj j).const_mul _),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hIj j]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_add (hI1 j) ((hI2 j).const_mul _), integral_const_mul]
    rw [hsplit] at hEuler
    linear_combination hEuler
  · unfold uvEuler
    exact (hI0.const_mul _).sub ((integrable_finsetSum _ fun j _ => hIj j).const_mul _)

/-- **[P0.G4.h48] Sphere boundary terms are entire.** If on the sphere of radius `c` all masses are
in `lowerSlit` and the Feynman mass stays in a fixed annulus, then
`s ↦ ∫_S term(s, cω) dσ` is entire. -/
theorem differentiable_sphere_bd (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (k a : ℕ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (c : ℝ) {lo hi : ℝ} (hlo : 0 < lo)
    (hM : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      (∀ j, massAt p μ (c • (ω : EuclideanSpace ℝ (Fin r))) j ∈ lowerSlit) ∧
      ∀ᵐ x ∂simplexMeasure n, ‖feynMassC (massAt p μ (c • (ω : EuclideanSpace ℝ (Fin r)))) x‖ ∈
        Icc lo hi) :
    Differentiable ℂ fun s => ∫ ω, radTerm r p μ q k a b s (c • (ω : EuclideanSpace ℝ (Fin r)))
      ∂(sphereMeas r) := by
  intro s₀
  obtain ⟨Cq, hCq0, hCq⟩ := exists_bound_dir hq
  obtain ⟨Bd, hbd⟩ : ∃ Bd : ℝ, ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      ∀ s ∈ Metric.ball s₀ 1,
        ‖radTerm r p μ q k a b s (c • (ω : EuclideanSpace ℝ (Fin r)))‖ ≤ Bd := by
    refine ⟨|c| ^ k * Cq * ((∫ x, ‖feynWeight b x‖ ∂simplexMeasure n) *
      cpowBound lo hi ((s₀ - r + a) / 2 - ∑ i, b i)), fun ω s hs => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hs
    have hω : ‖(ω : EuclideanSpace ℝ (Fin r))‖ = 1 := by simp
    have hJ := norm_feynMassIntegralC_le hb hlo (hM ω).2 (z₀ := s₀ - r + a) (z := s - r + a)
      (by rw [show s - r + a - (s₀ - r + a) = s - s₀ by ring]; linarith)
    have hn : ‖c • (ω : EuclideanSpace ℝ (Fin r))‖ = |c| := by
      rw [norm_smul, hω, mul_one, Real.norm_eq_abs]
    have hq' := hCq (c • (ω : EuclideanSpace ℝ (Fin r)))
    rw [hn] at hq'
    unfold radTerm
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), hn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq' (pow_nonneg (abs_nonneg c) k)) hJ
      (norm_nonneg _) (mul_nonneg (pow_nonneg (abs_nonneg c) k) hCq0)
  refine differentiableAt_integral_of_holo one_pos (bound := fun _ => Bd)
    (integrable_const _) (fun s _ => ((measurable_radTerm p μ hq k a b s).comp
      (measurable_subtype_coe.const_smul c)).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω s hs => hbd ω s hs)
  have hd := ((differentiable_feynMassIntegralC (hM ω).1 hb).comp
    (f := fun s : ℂ => s - r + a) (by fun_prop)).const_mul
      (((‖c • (ω : EuclideanSpace ℝ (Fin r))‖ ^ k : ℝ) : ℂ) *
        q (‖c • (ω : EuclideanSpace ℝ (Fin r))‖⁻¹ • c • (ω : EuclideanSpace ℝ (Fin r))))
  exact hd.differentiableOn

/-- **[P0.G4.h49] Meromorphic continuation of the UV family.** For `R ≥ 2(2‖pⱼ‖ + 1)`, every UV
family member `Λ_{q,k,a,b}` (`q` continuous, `Re b > 0`) agrees on `Re s < uvDeg` with a function
meromorphic on `ℂ`. -/
theorem uvFam_continues (hr : 1 ≤ r) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r))
    {μ : Fin (n + 1) → ℂ} (hμ : ∀ j, μ j ∈ complexMassDomain) {R : ℝ}
    (hR : ∀ j, 2 * ‖p j‖ + 1 ≤ R / 2) (a : ℕ) {q : EuclideanSpace ℝ (Fin r) → ℂ}
    (hq : Continuous q) (k : ℕ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) :
    ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧
      ∀ s : ℂ, s.re < uvDeg k a b → G s = uvFam r p μ R q k a b s := by
  have hR' : ∀ j, 2 * ‖p j‖ + 1 ≤ R := fun j => by
    have := hR j; linarith [norm_nonneg (p j)]
  have hR0 : 0 < R := by linarith [hR' 0, norm_nonneg (p 0)]
  obtain ⟨lo, hi, hlo, -, hM⟩ := uv_mass_bounds p hμ hR'
  have hMS : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      (∀ j, massAt p μ (R • (ω : EuclideanSpace ℝ (Fin r))) j ∈ lowerSlit) ∧
      ∀ᵐ x ∂simplexMeasure n, ‖feynMassC (massAt p μ (R • (ω : EuclideanSpace ℝ (Fin r)))) x‖ ∈
        Icc (lo * R ^ 2) (hi * R ^ 2) := fun ω => by
    have hn : ‖R • (ω : EuclideanSpace ℝ (Fin r))‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR0.le]; simp
    have h := hM (R • (ω : _)) (by rw [hn])
    rw [hn] at h
    exact h
  let ι := {x : (EuclideanSpace ℝ (Fin r) → ℂ) × ℕ × (Fin (n + 1) → ℂ) //
    Continuous x.1 ∧ ∀ i, 0 < (x.2.2 i).re}
  let κ : ι → ℝ := fun x => uvDeg x.1.2.1 a x.1.2.2
  let L : ι → ℂ → ℂ := fun x s => uvFam r p μ R x.1.1 x.1.2.1 a x.1.2.2 (-s)
  let e := (finProdFinEquiv (m := 2) (n := n + 1)).symm
  have D : ∀ x : ι, DegreeRecurrence κ L x := by
    intro x
    obtain ⟨⟨q, k, b⟩, hq, hb⟩ := x
    let qj : Fin (n + 1) → EuclideanSpace ℝ (Fin r) → ℂ :=
      fun j u => q u * (inner ℝ u (p j) : ℂ)
    have hqj : ∀ j, Continuous (qj j) :=
      fun j => hq.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
    let c : ℂ → ℂ := fun s => 2 * ((-s - r + a) / 2 - ∑ i, b i)
    exact {
      m := 2 * (n + 1)
      idx := fun m => if (e m).1 = 0 then
          ⟨(qj (e m).2, k + 1, b + Pi.single (e m).2 1), hqj _, re_add_single_pos hb _⟩
        else ⟨(q, k, b + Pi.single (e m).2 1), hq, re_add_single_pos hb _⟩
      coef := fun m s => if (e m).1 = 0 then c s
        else c s * (((‖p (e m).2‖ ^ 2 : ℝ) : ℂ) + μ (e m).2)
      A := fun s => (-s + a + k - 2 * ∑ i, b i)⁻¹
      B := fun s => -((R : ℂ) ^ r * ∫ ω, radTerm r p μ q k a b (-s)
        (R • (ω : EuclideanSpace ℝ (Fin r))) ∂(sphereMeas r))
      mer_coef := fun m s _ => by
        by_cases h : (e m).1 = 0
        · simp only [h, ite_true, c]; fun_prop
        · simp only [h, ite_false, c]
          exact (by fun_prop : AnalyticAt ℂ (fun s : ℂ => 2 * ((-s - r + a) / 2 - ∑ i, b i) *
            (((‖p (e m).2‖ ^ 2 : ℝ) : ℂ) + μ (e m).2)) s).meromorphicAt
      mer_A := fun s _ => (by fun_prop : AnalyticAt ℂ (fun s : ℂ => -s + a + k - 2 * ∑ i, b i)
        s).meromorphicAt.inv
      mer_B := fun s _ => by
        have hd := differentiable_sphere_bd p μ hq k a hb R (by positivity : 0 < lo * R ^ 2) hMS
        exact (((hd.comp (f := fun s : ℂ => -s) (by fun_prop)).const_mul
          (-(R : ℂ) ^ r)).analyticAt s).meromorphicAt.congr (Eventually.of_forall fun s => by
            simp only [Function.comp_apply]; ring)
      deg := fun m => by
        by_cases h : (e m).1 = 0
        · simp only [h, ite_true, κ, (uvDeg_add_single k a b _).2]; linarith
        · simp only [h, ite_false, κ, (uvDeg_add_single k a b _).1]; linarith
      eq := fun s hs => by
        have hs' : (-s).re < uvDeg k a b := by simp only [κ] at hs; rw [neg_re]; linarith
        have hrec := uvFam_recurrence hr p hμ hR hq k a hb hs'
        have hne : (-s + a + k - 2 * ∑ i, b i) ≠ 0 := by
          intro h0
          have := congrArg re h0
          simp only [add_re, sub_re, neg_re, natCast_re, mul_re, re_sum, zero_re] at this
          simp [uvDeg] at hs'
          norm_num at this
          linarith
        simp only [L]
        rw [eq_inv_mul_iff_mul_eq₀ hne, hrec]
        congr 1
        rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Equiv.apply_symm_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
          c, qj]
        ring }
  have hL : ∀ x : ι, ∀ s : ℂ, -κ x < s.re → MeromorphicAt (L x) s := by
    intro x s hs
    obtain ⟨⟨q, k, b⟩, hq, hb⟩ := x
    have hopen : IsOpen {s : ℂ | s.re < uvDeg k a b} := isOpen_lt continuous_re continuous_const
    have hdiff : DifferentiableOn ℂ (uvFam r p μ R q k a b) {s : ℂ | s.re < uvDeg k a b} :=
      fun s hs => (uvFam_holo hr p hμ hR' hq k a hb hs).2.differentiableWithinAt
    have hs' : (-s).re < uvDeg k a b := by simp only [κ] at hs; rw [neg_re]; linarith
    have ha := hdiff.analyticAt (hopen.mem_nhds (show -s ∈ {s : ℂ | s.re < uvDeg k a b} from hs'))
    exact (ha.comp (f := fun s : ℂ => -s) (by fun_prop)).meromorphicAt
  obtain ⟨G, hG, hGL⟩ := exists_meromorphic_of_degreeRecurrence D hL ⟨(q, k, b), hq, hb⟩
  refine ⟨fun s => G (-s), fun s _ => (hG (-s) trivial).comp_analyticAt (by fun_prop),
    fun s hs => ?_⟩
  have := hGL (-s) (by simp only [κ, neg_re]; linarith)
  simpa [L] using this

end DISFact.DR
