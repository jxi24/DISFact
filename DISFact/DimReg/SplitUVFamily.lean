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

end DISFact.DR
