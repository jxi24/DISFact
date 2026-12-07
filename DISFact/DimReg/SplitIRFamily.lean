import DISFact.DimReg.SplitIRBound

/-!
# Chapter 2 — The IR piece near a massless point (P0.G4 helpers)

Near a massless point, put at the origin with the massless line as line `0`, the IR family
`Λ(s) = ∫_{|v| < δ} |v|^k q(v̂) J_b(s − r + a; μ(v))` converges on the right half-plane
`Re s > 2 Re b₀ − a − k` and satisfies the Euler-operator recurrence ([P0.G4.h30])
`(s + a + k − 2b₀) Λ = δ^r (boundary) + (terms of degree one or two higher)`; by [P0.G4.h21] it
continues meromorphically to `ℂ` ([P0.G4], issue #46).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {n r : ℕ}

/-- **[P0.G4.d9] IR setting.** Line `0` is massless at the origin (`p₀ = 0`, `μ₀ = 0`), and on the
closed ball `|v| ≤ δ` the other masses are in `lowerSlit` and in the rotated half-plane
`Re(ω' μⱼ(v)) ≥ m > 0`. -/
structure IRSetting (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ) (δ : ℝ)
    (ω' : ℂ) (m : ℝ) : Prop where
  p0 : p 0 = 0
  μ0 : μ 0 = 0
  δpos : 0 < δ
  ωre : ω'.re = 1
  mpos : 0 < m
  slit : ∀ v : EuclideanSpace ℝ (Fin r), ‖v‖ ≤ δ → ∀ j, j ≠ 0 → massAt p μ v j ∈ lowerSlit
  low : ∀ v : EuclideanSpace ℝ (Fin r), ‖v‖ ≤ δ → ∀ j, j ≠ 0 → m ≤ (ω' * massAt p μ v j).re

/-- **[P0.G4.h59]** In the IR setting the massless mass is `μ₀(v) = ‖v‖²`. -/
theorem IRSetting.massAt_zero {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)} {μ : Fin (n + 1) → ℂ}
    {δ : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ ω' m) (v : EuclideanSpace ℝ (Fin r)) :
    massAt p μ v 0 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  simp [massAt, hS.p0, hS.μ0]

/-- **[P0.G4.h60]** In the IR setting all masses at `v ≠ 0`, `|v| ≤ δ`, are in `lowerSlit`. -/
theorem IRSetting.slit_all {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)} {μ : Fin (n + 1) → ℂ}
    {δ : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ ω' m) {v : EuclideanSpace ℝ (Fin r)}
    (hv0 : v ≠ 0) (hv : ‖v‖ ≤ δ) (j : Fin (n + 1)) : massAt p μ v j ∈ lowerSlit := by
  by_cases hj : j = 0
  · subst hj
    rw [hS.massAt_zero]
    exact Or.inr ⟨ofReal_im _, by rw [ofReal_re]; positivity⟩
  · exact hS.slit v hv j hj

/-- **[P0.G4.h61]** Masses on the closed ball `|v| ≤ δ` are bounded. -/
theorem norm_massAt_le_sum (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    {δ : ℝ} {v : EuclideanSpace ℝ (Fin r)} (hv : ‖v‖ ≤ δ) (j : Fin (n + 1)) :
    ‖massAt p μ v j‖ ≤ ∑ i, ((δ + ‖p i‖) ^ 2 + ‖μ i‖) := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (δ + ‖p i‖) ^ 2 + ‖μ i‖)
    (fun i _ => by positivity) (Finset.mem_univ j))
  simp only [massAt]
  refine (norm_add_le _ _).trans ?_
  rw [norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖v + p j‖ ≤ δ + ‖p j‖ := (norm_add_le _ _).trans (by linarith)
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

/-- **[P0.G4.d10] The IR family** `Λ(s) = ∫_{|v| < δ} |v|^k q(v̂) J_b(s − r + a; μ(v))`. -/
noncomputable def irFam (r : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (δ : ℝ) (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) (b : Fin (n + 1) → ℂ) (s : ℂ) : ℂ :=
  ∫ v in Metric.ball 0 δ, radTerm r p μ q k a b s v

/-- **[P0.G4.d11] IR degree** `a + k − 2 Re b₀`: the IR family converges for `Re s > −irDeg`. -/
noncomputable def irDeg (k a : ℕ) (b : Fin (n + 1) → ℂ) : ℝ := a + k - 2 * (b 0).re

/-- **[P0.G4.h62]** Almost every point of `ℝʳ` (`r ≥ 1`) is nonzero. -/
theorem ae_ne_zero_euclidean (hr : 1 ≤ r) :
    ∀ᵐ v ∂(volume : Measure (EuclideanSpace ℝ (Fin r))), v ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin r)) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]; omega
  rw [ae_iff]
  simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
  exact measure_singleton 0

/-- **[P0.G4.h63]** For `0 < t ≤ δ` and `λ ≥ 0`:
`t^k (1 + t^{−λ}) ≤ (δ^λ + 1) t^{−(λ − k)}`. -/
theorem pow_mul_one_add_le {t δ lam : ℝ} (ht : 0 < t) (htδ : t ≤ δ) (hl : 0 ≤ lam) (k : ℕ) :
    t ^ k * (1 + t ^ (-lam)) ≤ (δ ^ lam + 1) * t ^ (-(lam - k)) := by
  have e1 : t ^ k = t ^ lam * t ^ (-(lam - k)) := by
    rw [← Real.rpow_add ht, ← Real.rpow_natCast]; ring_nf
  have e2 : t ^ k * t ^ (-lam) = t ^ (-(lam - k)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]; ring_nf
  have h3 : t ^ lam ≤ δ ^ lam := Real.rpow_le_rpow ht.le htδ hl
  have h4 : 0 ≤ t ^ (-(lam - k)) := Real.rpow_nonneg ht.le _
  rw [mul_add, mul_one, e2, e1]
  nlinarith

/-- **[P0.G4.h67] IR bound for the family term, uniform near `s₀`.** For `Re s₀ > −irDeg` there
are `ε > 0`, `C ≥ 0` and `λ < r + k` with `‖term(s, v)‖ ≤ C |v|^{−(λ − k)}` for `|s − s₀| < ε`,
`0 < |v| ≤ δ`. -/
theorem radTerm_ir_bound (hr : 1 ≤ r) {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)}
    {μ : Fin (n + 1) → ℂ} {δ : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ ω' m)
    {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (k a : ℕ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {s₀ : ℂ} (hs₀ : -irDeg k a b < s₀.re) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C lam : ℝ, 0 ≤ C ∧ 0 ≤ lam ∧ lam < r + k ∧
      ∀ s ∈ Metric.ball s₀ ε, ∀ v : EuclideanSpace ℝ (Fin r), v ≠ 0 → ‖v‖ ≤ δ →
        ‖radTerm r p μ q k a b s v‖ ≤ C * ‖v‖ ^ (-(lam - k)) := by
  set Cm := ∑ i, ((δ + ‖p i‖) ^ 2 + ‖μ i‖)
  have hN : (0 : ℝ) < r + k := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    positivity
  have hz₀ : 0 < (s₀ - r + a).re - 2 * (b 0).re + (r + k) := by
    simp only [irDeg] at hs₀
    simp only [sub_re, add_re, natCast_re]
    linarith
  obtain ⟨ε, hε, K, lam, hl0, hlN, hJ⟩ := ir_J_local_bound hb hS.ωre hS.mpos (Cm := Cm)
    (δ := δ) hN hz₀
  obtain ⟨Cq, hCq0, hCq⟩ := exists_bound_dir hq
  set K' := max K 0
  have hδ := hS.δpos
  refine ⟨ε, hε, Cq * K' * (δ ^ lam + 1), lam, by positivity, hl0, hlN, ?_⟩
  intro s hs v hv0 hvδ
  have ht : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hz : s - r + a ∈ Metric.ball (s₀ - r + a) ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hs ⊢
    rwa [show s - r + a - (s₀ - r + a) = s - s₀ by ring]
  have h1 := hJ _ hz ‖v‖ ht hvδ (massAt p μ v) (hS.massAt_zero v)
    (fun j hj => hS.low v hvδ j hj) (fun j => norm_massAt_le_sum p μ hvδ j)
  have h1' : ‖feynMassIntegralC (s - r + a) (massAt p μ v) b‖ ≤ K' * (1 + ‖v‖ ^ (-lam)) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h2 := pow_mul_one_add_le ht hvδ hl0 k
  rw [radTerm, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖v‖ ^ k * ‖q (‖v‖⁻¹ • v)‖ * ‖feynMassIntegralC (s - r + a) (massAt p μ v) b‖
      ≤ ‖v‖ ^ k * Cq * (K' * (1 + ‖v‖ ^ (-lam))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hCq _) (by positivity)) h1' (norm_nonneg _)
          (by positivity)
    _ = Cq * K' * (‖v‖ ^ k * (1 + ‖v‖ ^ (-lam))) := by ring
    _ ≤ Cq * K' * ((δ ^ lam + 1) * ‖v‖ ^ (-(lam - k))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **[P0.G4.h64] Convergence and holomorphy of the IR family** on `Re s > −irDeg`. -/
theorem irFam_holo (hr : 1 ≤ r) {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)}
    {μ : Fin (n + 1) → ℂ} {δ : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ ω' m)
    {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (k a : ℕ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {s₀ : ℂ} (hs₀ : -irDeg k a b < s₀.re) :
    IntegrableOn (radTerm r p μ q k a b s₀) (Metric.ball 0 δ) ∧
      DifferentiableAt ℂ (irFam r p μ δ q k a b) s₀ := by
  obtain ⟨ε, hε, C, lam, hC0, -, hlN, hJ'⟩ := radTerm_ir_bound hr hS hq k a hb hs₀
  have hgint : IntegrableOn (fun v : EuclideanSpace ℝ (Fin r) => C * ‖v‖ ^ (-(lam - k)))
      (Metric.ball 0 δ) := by
    refine integrableOn_ball_of_norm_le_rpow (by rw [finrank_euclideanSpace_fin]; exact hr)
      (C := C) (α := lam - k) (by rw [finrank_euclideanSpace_fin]; linarith)
      (Eventually.of_forall fun v => (Real.norm_of_nonneg (by positivity)).le) ?_
    exact (measurable_const.mul (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
  have hmem : ∀ᵐ v ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) δ)),
      v ≠ 0 ∧ ‖v‖ < δ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
      ae_restrict_of_ae (ae_ne_zero_euclidean hr)] with v hv hv0
    exact ⟨hv0, by simpa using hv⟩
  refine ⟨?_, ?_⟩
  · refine hgint.mono' (measurable_radTerm p μ hq k a b s₀).aestronglyMeasurable ?_
    filter_upwards [hmem] with v hv
    exact hJ' s₀ (Metric.mem_ball_self hε) v hv.1 hv.2.le
  · refine differentiableAt_integral_of_holo hε hgint
      (fun s _ => (measurable_radTerm p μ hq k a b s).aestronglyMeasurable) ?_ ?_
    · filter_upwards [hmem] with v hv
      have hd := ((differentiable_feynMassIntegralC (fun j => hS.slit_all hv.1 hv.2.le j) hb).comp
        (f := fun s : ℂ => s - r + a) (by fun_prop)).const_mul
          (((‖v‖ ^ k : ℝ) : ℂ) * q (‖v‖⁻¹ • v))
      exact hd.differentiableOn
    · filter_upwards [hmem] with v hv s hs
      exact hJ' s hs v hv.1 hv.2.le

/-- **[P0.G4.d12] IR Euler integrand**
`(s + a + k − 2b₀) term − z Σ_{j≠0} term[a+2, b+eⱼ]
  + 2c Σ_{j≠0} (term[k+2, b+eⱼ] + term[q⟨·, pⱼ⟩, k+1, b+eⱼ])`, with `z = s − r + a`,
`c = z/2 − Σb`. -/
noncomputable def irEuler (r : ℕ) (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) (μ : Fin (n + 1) → ℂ)
    (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) (b : Fin (n + 1) → ℂ) (s : ℂ)
    (v : EuclideanSpace ℝ (Fin r)) : ℂ :=
  (s + a + k - 2 * b 0) * radTerm r p μ q k a b s v -
    (s - r + a) * ∑ j : Fin n, radTerm r p μ q k (a + 2) (b + Pi.single j.succ 1) s v +
    2 * ((s - r + a) / 2 - ∑ i, b i) * ∑ j : Fin n,
      (radTerm r p μ q (k + 2) a (b + Pi.single j.succ 1) s v +
        radTerm r p μ (fun u => q u * (inner ℝ u (p j.succ) : ℂ)) (k + 1) a
          (b + Pi.single j.succ 1) s v)

/-- **[P0.G4.h65]** Along a unit ray, `t · 2⟨tω + p, ω⟩ = 2t² + 2t⟨ω, p⟩`. -/
theorem ray_inner_ir {ω : EuclideanSpace ℝ (Fin r)} (hω : ‖ω‖ = 1) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin r)) :
    t * (2 * inner ℝ (t • ω + p) ω) = 2 * t ^ 2 + 2 * (t * inner ℝ ω p) := by
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hω, real_inner_comm p ω]
  simp only [RCLike.conj_to_real]
  ring

/-- **[P0.G4.h66] IR ray identity:** for `0 < t < δ`,
`d/dt (t^r term(tω)) = t^{r−1} irEuler(tω)`. -/
theorem hasDerivAt_irRay {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)} {μ : Fin (n + 1) → ℂ}
    {δ : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ ω' m) (hr : 1 ≤ r)
    (q : EuclideanSpace ℝ (Fin r) → ℂ) (k a : ℕ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) (s : ℂ) {ω : EuclideanSpace ℝ (Fin r)} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) (htδ : t < δ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ r * radTerm r p μ q k a b s (t • ω))
      ((t : ℂ) ^ (r - 1) * irEuler r p μ q k a b s (t • ω)) t := by
  have hn : ∀ t' : ℝ, 0 < t' → ‖t' • ω‖ = t' := fun t' h => by
    rw [norm_smul, hω, mul_one, Real.norm_of_nonneg h.le]
  set ε := min (t / 2) (δ - t)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hlow : ∀ t' ∈ Metric.ball t ε, ∀ j, min m ((t / 2) ^ 2) ≤
      (ω' * massAt p μ (t' • ω) j).re := by
    intro t' ht' j
    rw [Metric.mem_ball, Real.dist_eq] at ht'
    have h1 : t / 2 < t' := by
      have := (abs_lt.mp ht').1; have := min_le_left (t / 2) (δ - t); linarith
    have h2 : t' < δ := by
      have := (abs_lt.mp ht').2; have := min_le_right (t / 2) (δ - t); linarith
    have ht'0 : 0 < t' := by linarith
    by_cases hj : j = 0
    · subst hj
      rw [hS.massAt_zero, re_mul_ofReal, hS.ωre, one_mul, hn t' ht'0]
      refine (min_le_right _ _).trans ?_
      exact pow_le_pow_left₀ (by linarith) h1.le 2
    · exact (min_le_left _ _).trans (hS.low _ (by rw [hn t' ht'0]; exact h2.le) j hj)
  have hslit : ∀ j, massAt p μ (t • ω) j ∈ lowerSlit := fun j =>
    hS.slit_all (fun h => by have := hn t ht; rw [h, norm_zero] at this; linarith)
      (by rw [hn t ht]; exact htδ.le) j
  have hG := hasDerivAt_ray p μ ω hε (lt_min hS.mpos (by positivity)) hS.ωre hlow hb (s - r + a)
  have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (r + k)) ((r + k : ℕ) * (t : ℂ) ^ (r + k - 1)) t :=
    (hasDerivAt_pow (r + k) (t : ℂ)).comp_ofReal
  have hmain := (hpow.mul hG).const_mul (q ω)
  have hev : (fun t : ℝ => (t : ℂ) ^ r * radTerm r p μ q k a b s (t • ω)) =ᶠ[𝓝 t]
      fun t : ℝ => q ω * ((t : ℂ) ^ (r + k) *
        feynMassIntegralC (s - r + a) (massAt p μ (t • ω)) b) := by
    filter_upwards [lt_mem_nhds ht] with t' ht'
    rw [radTerm_smul p μ q k a b s hω ht', pow_add]
    ring
  refine (hmain.congr_of_eventuallyEq hev).congr_deriv ?_
  have hrt : ∀ {k' a' : ℕ} {q' : EuclideanSpace ℝ (Fin r) → ℂ} {b' : Fin (n + 1) → ℂ},
      radTerm r p μ q' k' a' b' s (t • ω) =
        (t : ℂ) ^ k' * q' ω * feynMassIntegralC (s - r + a') (massAt p μ (t • ω)) b' :=
    fun {k' a' q' b'} => radTerm_smul p μ q' k' a' b' s hω ht
  simp only [irEuler, hrt]
  have hz2 : s - r + ((a + 2 : ℕ) : ℂ) = s - r + a + 2 := by push_cast; ring
  rw [hz2]
  set M := massAt p μ (t • ω)
  have hraise := feynMassIntegralC_raise hslit hb 0 (s - r + a)
  have hshift := sum_feynMassIntegralC_add_two hslit hb (s - r + a)
  rw [Fin.sum_univ_succ] at hshift
  have hM0 : M 0 = ((t ^ 2 : ℝ) : ℂ) := by
    simp only [M]; rw [hS.massAt_zero, hn t ht]
  rw [hM0] at hraise
  have hp0 : (2 * inner ℝ (t • ω + p 0) ω : ℝ) = 2 * t := by
    rw [hS.p0, add_zero, inner_smul_left, real_inner_self_eq_norm_sq, hω]
    simp
  have hD : ∑ j, ((2 * inner ℝ (t • ω + p j) ω : ℝ) : ℂ) *
      feynMassIntegralC (s - r + a) M (b + Pi.single j 1) =
      ((2 * t : ℝ) : ℂ) * feynMassIntegralC (s - r + a) M (b + Pi.single 0 1) +
        ∑ j : Fin n, ((2 * inner ℝ (t • ω + p j.succ) ω : ℝ) : ℂ) *
          feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1) := by
    rw [Fin.sum_univ_succ, hp0]
  rw [hD]
  have hkey : ∀ j : Fin n, (t : ℂ) * ((2 * inner ℝ (t • ω + p j.succ) ω : ℝ) : ℂ) =
      2 * (t : ℂ) ^ 2 + 2 * ((t : ℂ) * (inner ℝ ω (p j.succ) : ℂ)) := fun j => by
    have h := ray_inner_ir hω t (p j.succ)
    have h' : ((t * (2 * inner ℝ (t • ω + p j.succ) ω) : ℝ) : ℂ) =
        ((2 * t ^ 2 + 2 * (t * inner ℝ ω (p j.succ)) : ℝ) : ℂ) := by rw [h]
    push_cast at h' ⊢
    exact h'
  have hsum : (t : ℂ) * ∑ j : Fin n, ((2 * inner ℝ (t • ω + p j.succ) ω : ℝ) : ℂ) *
      feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1) =
      2 * ∑ j : Fin n, ((t : ℂ) ^ 2 * feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1) +
        (t : ℂ) * (inner ℝ ω (p j.succ) : ℂ) *
          feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1) * hkey j
  have hE1 : ∑ j : Fin n, (t : ℂ) ^ k * q ω *
      feynMassIntegralC (s - r + a + 2) M (b + Pi.single j.succ 1) =
      (t : ℂ) ^ k * q ω * ∑ j : Fin n, feynMassIntegralC (s - r + a + 2) M (b + Pi.single j.succ 1) := by
    rw [Finset.mul_sum]
  have hE2 : ∑ j : Fin n, ((t : ℂ) ^ (k + 2) * q ω *
      feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1) +
      (t : ℂ) ^ (k + 1) * (q ω * (inner ℝ ω (p j.succ) : ℂ)) *
        feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1)) =
      (t : ℂ) ^ k * q ω * ∑ j : Fin n, ((t : ℂ) ^ 2 *
        feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1) +
        (t : ℂ) * (inner ℝ ω (p j.succ) : ℂ) *
          feynMassIntegralC (s - r + a) M (b + Pi.single j.succ 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hE1, hE2]
  have hr1 : (t : ℂ) ^ (r + k - 1) = (t : ℂ) ^ (r - 1) * (t : ℂ) ^ k := by
    rw [← pow_add]; congr 1; omega
  have hr2 : (t : ℂ) ^ (r + k) = (t : ℂ) ^ (r - 1) * (t : ℂ) ^ k * t := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [hr1, hr2]
  push_cast at hraise hsum hshift ⊢
  linear_combination (q ω * (t : ℂ) ^ (r - 1) * (t : ℂ) ^ k) *
    ((s - r + a) * hshift + ((s - r + a) / 2 - ∑ i, b i) * hsum + hraise)

/-- **[P0.G4.h68]** The IR setting passes to smaller radii. -/
theorem IRSetting.mono {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)} {μ : Fin (n + 1) → ℂ}
    {δ δ' : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ' ω' m) (hδ : 0 < δ) (hδδ' : δ ≤ δ') :
    IRSetting p μ δ ω' m :=
  ⟨hS.p0, hS.μ0, hδ, hS.ωre, hS.mpos, fun v hv => hS.slit v (hv.trans hδδ'),
    fun v hv => hS.low v (hv.trans hδδ')⟩

/-- **[P0.G4.h69]** Degrees of the IR recurrence terms. -/
theorem irDeg_add_single (k a : ℕ) (b : Fin (n + 1) → ℂ) (j : Fin n) :
    irDeg k (a + 2) (b + Pi.single j.succ 1) = irDeg k a b + 2 ∧
      irDeg (k + 2) a (b + Pi.single j.succ 1) = irDeg k a b + 2 ∧
        irDeg (k + 1) a (b + Pi.single j.succ 1) = irDeg k a b + 1 := by
  have h : (b + Pi.single j.succ 1 : Fin (n + 1) → ℂ) 0 = b 0 := by
    simp [(Fin.succ_ne_zero j).symm]
  simp only [irDeg, h]; push_cast
  refine ⟨by ring, by ring, by ring⟩

/-- **[P0.G4.h70]** `t ↦ t^r term(tω)` is continuous on `[0, δ]` (it tends to `0` at `0`). -/
theorem continuousOn_irRay (hr : 1 ≤ r) {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)}
    {μ : Fin (n + 1) → ℂ} {δ δ' : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ' ω' m)
    (hδ : 0 < δ) (hδδ' : δ < δ') {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q)
    (k a : ℕ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) {s : ℂ} (hs : -irDeg k a b < s.re)
    {ω : EuclideanSpace ℝ (Fin r)} (hω : ‖ω‖ = 1) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ r * radTerm r p μ q k a b s (t • ω)) (Icc 0 δ) := by
  have hn : ∀ t' : ℝ, 0 < t' → ‖t' • ω‖ = t' := fun t' h => by
    rw [norm_smul, hω, mul_one, Real.norm_of_nonneg h.le]
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    obtain ⟨ε, hε, C, lam, hC0, -, hlN, hJ⟩ := radTerm_ir_bound hr (hS.mono hδ hδδ'.le) hq k a hb hs
    have he : 0 < (r : ℝ) + k - lam := by linarith
    have hg : Tendsto (fun t : ℝ => C * t ^ ((r : ℝ) + k - lam)) (𝓝 0) (𝓝 0) := by
      have := ((continuous_id.rpow_const (fun _ => Or.inr he.le)).const_mul C).tendsto 0
      simpa [Real.zero_rpow he.ne'] using this
    have hf0 : ((0 : ℝ) : ℂ) ^ r * radTerm r p μ q k a b s ((0 : ℝ) • ω) = 0 := by
      simp [zero_pow (show r ≠ 0 by omega)]
    rw [ContinuousWithinAt, hf0]
    refine squeeze_zero_norm' ?_ (hg.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rcases eq_or_lt_of_le ht'.1 with h | h
    · subst h
      simp [zero_pow (show r ≠ 0 by omega), Real.zero_rpow he.ne']
    · have hb' := hJ s (Metric.mem_ball_self hε) (t • ω)
        (fun h' => by have := hn t h; rw [h', norm_zero] at this; linarith)
        (by rw [hn t h]; exact ht'.2)
      rw [hn t h] at hb'
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg h.le]
      have e : t ^ ((r : ℝ) + k - lam) = t ^ r * t ^ (-(lam - k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add h]; ring_nf
      rw [e]
      calc t ^ r * ‖radTerm r p μ q k a b s (t • ω)‖ ≤ t ^ r * (C * t ^ (-(lam - k))) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = _ := by ring
  · have hd := hasDerivAt_irRay hS hr q k a hb s hω h0 (ht.2.trans_lt hδδ')
    exact hd.continuousAt.continuousWithinAt

/-- **[P0.G4.h71] The IR recurrence.** If the IR setting holds up to `δ' > δ` and
`Re s > −irDeg`:
`(s + a + k − 2b₀) Λ_{q,k,a,b}(s) = δ^r ∫_S term(δω) dσ + z Σ_{j≠0} Λ_{q,k,a+2,b+eⱼ}(s)
  − 2c Σ_{j≠0} (Λ_{q,k+2,a,b+eⱼ}(s) + Λ_{q⟨·,pⱼ⟩,k+1,a,b+eⱼ}(s))`. -/
theorem irFam_recurrence (hr : 1 ≤ r) {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)}
    {μ : Fin (n + 1) → ℂ} {δ δ' : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ' ω' m)
    (hδ : 0 < δ) (hδδ' : δ < δ') {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q)
    (k a : ℕ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (hs : -irDeg k a b < s.re) :
    (s + a + k - 2 * b 0) * irFam r p μ δ q k a b s =
      (δ : ℂ) ^ r * ∫ ω, radTerm r p μ q k a b s (δ • (ω : EuclideanSpace ℝ (Fin r)))
          ∂(sphereMeas r) +
        (s - r + a) * ∑ j : Fin n, irFam r p μ δ q k (a + 2) (b + Pi.single j.succ 1) s -
        2 * ((s - r + a) / 2 - ∑ i, b i) * ∑ j : Fin n,
          (irFam r p μ δ q (k + 2) a (b + Pi.single j.succ 1) s +
            irFam r p μ δ (fun u => q u * (inner ℝ u (p j.succ) : ℂ)) (k + 1) a
              (b + Pi.single j.succ 1) s) := by
  have hS0 := hS.mono hδ hδδ'.le
  have hqj : ∀ j : Fin n, Continuous fun u : EuclideanSpace ℝ (Fin r) =>
      q u * (inner ℝ u (p j.succ) : ℂ) :=
    fun j => hq.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
  have hI0 := (irFam_holo hr hS0 hq k a hb hs).1
  have hI1 : ∀ j : Fin n, IntegrableOn (radTerm r p μ q k (a + 2) (b + Pi.single j.succ 1) s)
      (Metric.ball 0 δ) := fun j =>
    (irFam_holo hr hS0 hq k (a + 2) (re_add_single_pos hb _)
      (by rw [(irDeg_add_single k a b j).1]; linarith)).1
  have hI2 : ∀ j : Fin n, IntegrableOn (radTerm r p μ q (k + 2) a (b + Pi.single j.succ 1) s)
      (Metric.ball 0 δ) := fun j =>
    (irFam_holo hr hS0 hq (k + 2) a (re_add_single_pos hb _)
      (by rw [(irDeg_add_single k a b j).2.1]; linarith)).1
  have hI3 : ∀ j : Fin n, IntegrableOn (radTerm r p μ (fun u => q u * (inner ℝ u (p j.succ) : ℂ))
      (k + 1) a (b + Pi.single j.succ 1) s) (Metric.ball 0 δ) := fun j =>
    (irFam_holo hr hS0 (hqj j) (k + 1) a (re_add_single_pos hb _)
      (by rw [(irDeg_add_single k a b j).2.2]; linarith)).1
  have hIj : ∀ j : Fin n, IntegrableOn (fun v => radTerm r p μ q (k + 2) a
      (b + Pi.single j.succ 1) s v + radTerm r p μ (fun u => q u * (inner ℝ u (p j.succ) : ℂ))
        (k + 1) a (b + Pi.single j.succ 1) s v) (Metric.ball 0 δ) :=
    fun j => (hI2 j).add (hI3 j)
  have hH : IntegrableOn (irEuler r p μ q k a b s) (Metric.ball 0 δ) := by
    unfold irEuler
    exact ((hI0.const_mul _).sub ((integrable_finsetSum _ fun j _ => hI1 j).const_mul _)).add
      ((integrable_finsetSum _ fun j _ => hIj j).const_mul _)
  have hEuler := integral_ball_euler hr hδ (Fn := radTerm r p μ q k a b s)
    (H := irEuler r p μ q k a b s) hH
    (fun ω t ht => hasDerivAt_irRay hS hr q k a hb s (by simp) ht.1 (ht.2.trans hδδ'))
    (fun ω => continuousOn_irRay hr hS hδ hδδ' hq k a hb hs (by simp))
  have hsplit : ∫ v in Metric.ball 0 δ, irEuler r p μ q k a b s v =
      (s + a + k - 2 * b 0) * irFam r p μ δ q k a b s -
        (s - r + a) * ∑ j : Fin n, irFam r p μ δ q k (a + 2) (b + Pi.single j.succ 1) s +
        2 * ((s - r + a) / 2 - ∑ i, b i) * ∑ j : Fin n,
          (irFam r p μ δ q (k + 2) a (b + Pi.single j.succ 1) s +
            irFam r p μ δ (fun u => q u * (inner ℝ u (p j.succ) : ℂ)) (k + 1) a
              (b + Pi.single j.succ 1) s) := by
    unfold irEuler irFam
    have hA : IntegrableOn (fun v => (s + a + k - 2 * b 0) * radTerm r p μ q k a b s v -
        (s - r + a) * ∑ j : Fin n, radTerm r p μ q k (a + 2) (b + Pi.single j.succ 1) s v)
        (Metric.ball 0 δ) :=
      (hI0.const_mul _).sub ((integrable_finsetSum _ fun j _ => hI1 j).const_mul _)
    rw [integral_add hA ((integrable_finsetSum _ fun j _ => hIj j).const_mul _),
      integral_sub (hI0.const_mul _) ((integrable_finsetSum _ fun j _ => hI1 j).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun j _ => hI1 j, integral_finsetSum _ fun j _ => hIj j]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (hI2 j) (hI3 j)]
  rw [hsplit] at hEuler
  linear_combination hEuler

/-- **[P0.G4.h72]** The IR sphere boundary term `s ↦ ∫_S term(s, δω) dσ` is entire. -/
theorem differentiable_irSphere {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)} {μ : Fin (n + 1) → ℂ}
    {δ : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ ω' m) {q : EuclideanSpace ℝ (Fin r) → ℂ}
    (hq : Continuous q) (k a : ℕ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) :
    Differentiable ℂ fun s => ∫ ω, radTerm r p μ q k a b s (δ • (ω : EuclideanSpace ℝ (Fin r)))
      ∂(sphereMeas r) := by
  have hδ := hS.δpos
  have hω' : 0 < ‖ω'‖ := norm_pos_iff.mpr fun h => by have := hS.ωre; simp [h] at this
  refine differentiable_sphere_bd p μ hq k a hb δ (lo := min m (δ ^ 2) / ‖ω'‖)
    (hi := ∑ _i : Fin (n + 1), ∑ i, ((δ + ‖p i‖) ^ 2 + ‖μ i‖))
    (div_pos (lt_min hS.mpos (by positivity)) hω') fun ω => ?_
  have hn : ‖δ • (ω : EuclideanSpace ℝ (Fin r))‖ = δ := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]; simp
  have hv0 : δ • (ω : EuclideanSpace ℝ (Fin r)) ≠ 0 := fun h => by
    rw [h, norm_zero] at hn; linarith
  refine ⟨fun j => hS.slit_all hv0 hn.le j, ?_⟩
  have hlow : ∀ j, min m (δ ^ 2) ≤ (ω' * massAt p μ (δ • (ω : EuclideanSpace ℝ (Fin r))) j).re := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [hS.massAt_zero, re_mul_ofReal, hS.ωre, one_mul, hn]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hS.low _ hn.le j hj)
  filter_upwards [ae_simplexMeasure n] with x hx
  have h := norm_feynMassC_mem_Icc hS.ωre hlow hx
  exact ⟨h.1, h.2.trans (Finset.sum_le_sum fun j _ => norm_massAt_le_sum p μ hn.le j)⟩

/-- **[P0.G4.h73] Meromorphic continuation of the IR family.** If the IR setting holds up to
`δ' > δ > 0`, every IR family member `Λ_{q,k,a,b}` (`q` continuous, `Re b > 0`) agrees on
`Re s > −irDeg` with a function meromorphic on `ℂ`. -/
theorem irFam_continues (hr : 1 ≤ r) {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)}
    {μ : Fin (n + 1) → ℂ} {δ δ' : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ' ω' m)
    (hδ : 0 < δ) (hδδ' : δ < δ') {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q)
    (k a : ℕ) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) :
    ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧
      ∀ s : ℂ, -irDeg k a b < s.re → G s = irFam r p μ δ q k a b s := by
  have hS0 := hS.mono hδ hδδ'.le
  let ι := {x : (EuclideanSpace ℝ (Fin r) → ℂ) × ℕ × ℕ × (Fin (n + 1) → ℂ) //
    Continuous x.1 ∧ ∀ i, 0 < (x.2.2.2 i).re}
  let κ : ι → ℝ := fun x => irDeg x.1.2.1 x.1.2.2.1 x.1.2.2.2
  let L : ι → ℂ → ℂ := fun x s => irFam r p μ δ x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 s
  let e := (finProdFinEquiv (m := 3) (n := n)).symm
  have D : ∀ x : ι, DegreeRecurrence κ L x := by
    intro x
    obtain ⟨⟨q, k, a, b⟩, hq, hb⟩ := x
    let qj : Fin n → EuclideanSpace ℝ (Fin r) → ℂ :=
      fun j u => q u * (inner ℝ u (p j.succ) : ℂ)
    have hqj : ∀ j, Continuous (qj j) :=
      fun j => hq.mul (continuous_ofReal.comp (continuous_id.inner continuous_const))
    let c : ℂ → ℂ := fun s => 2 * ((s - r + a) / 2 - ∑ i, b i)
    exact {
      m := 3 * n
      idx := fun m => if (e m).1 = 0 then
          ⟨(q, k, a + 2, b + Pi.single (e m).2.succ 1), hq, re_add_single_pos hb _⟩
        else if (e m).1 = 1 then
          ⟨(q, k + 2, a, b + Pi.single (e m).2.succ 1), hq, re_add_single_pos hb _⟩
        else ⟨(qj (e m).2, k + 1, a, b + Pi.single (e m).2.succ 1), hqj _, re_add_single_pos hb _⟩
      coef := fun m s => if (e m).1 = 0 then s - r + a else -c s
      A := fun s => (s + a + k - 2 * b 0)⁻¹
      B := fun s => (δ : ℂ) ^ r * ∫ ω, radTerm r p μ q k a b s
        (δ • (ω : EuclideanSpace ℝ (Fin r))) ∂(sphereMeas r)
      mer_coef := fun m s _ => by
        by_cases h : (e m).1 = 0
        · simp only [h, ite_true]; fun_prop
        · simp only [h, ite_false, c]; fun_prop
      mer_A := fun s _ => (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s + a + k - 2 * b 0)
        s).meromorphicAt.inv
      mer_B := fun s _ =>
        (((differentiable_irSphere hS0 hq k a hb).const_mul ((δ : ℂ) ^ r)).analyticAt
          s).meromorphicAt
      deg := fun m => by
        by_cases h0 : (e m).1 = 0
        · simp only [ite_eq_left h0, κ, (irDeg_add_single k a b _).1]; linarith
        · by_cases h1 : (e m).1 = 1
          · simp only [ite_eq_right h0, ite_eq_left h1, κ, (irDeg_add_single k a b _).2.1]; linarith
          · simp only [ite_eq_right h0, ite_eq_right h1, κ, (irDeg_add_single k a b _).2.2]; linarith
      eq := fun s hs => by
        have hs' : -irDeg k a b < s.re := hs
        have hrec := irFam_recurrence hr hS hδ hδδ' hq k a hb hs'
        have hne : (s + a + k - 2 * b 0) ≠ 0 := by
          intro h0
          have := congrArg re h0
          simp only [add_re, sub_re, natCast_re, mul_re, zero_re] at this
          simp [irDeg] at hs'
          norm_num at this
          linarith
        simp only [L]
        rw [eq_inv_mul_iff_mul_eq₀ hne, hrec]
        rw [← e.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three]
        simp only [Equiv.apply_symm_apply, ite_true, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false, c, qj]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
        ring }
  have hL : ∀ x : ι, ∀ s : ℂ, -κ x < s.re → MeromorphicAt (L x) s := by
    intro x s hs
    obtain ⟨⟨q, k, a, b⟩, hq, hb⟩ := x
    have hopen : IsOpen {s : ℂ | -irDeg k a b < s.re} := isOpen_lt continuous_const continuous_re
    have hdiff : DifferentiableOn ℂ (irFam r p μ δ q k a b) {s : ℂ | -irDeg k a b < s.re} :=
      fun s hs => (irFam_holo hr hS0 hq k a hb hs).2.differentiableWithinAt
    exact (hdiff.analyticAt (hopen.mem_nhds hs)).meromorphicAt
  obtain ⟨G, hG, hGL⟩ := exists_meromorphic_of_degreeRecurrence D hL ⟨(q, k, a, b), hq, hb⟩
  exact ⟨G, hG, fun s hs => hGL s hs⟩

end DISFact.DR
