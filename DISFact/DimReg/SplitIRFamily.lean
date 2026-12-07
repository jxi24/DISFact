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

/-- **[P0.G4.h64] Convergence and holomorphy of the IR family** on `Re s > −irDeg`. -/
theorem irFam_holo (hr : 1 ≤ r) {p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)}
    {μ : Fin (n + 1) → ℂ} {δ : ℝ} {ω' : ℂ} {m : ℝ} (hS : IRSetting p μ δ ω' m)
    {q : EuclideanSpace ℝ (Fin r) → ℂ} (hq : Continuous q) (k a : ℕ) {b : Fin (n + 1) → ℂ}
    (hb : ∀ i, 0 < (b i).re) {s₀ : ℂ} (hs₀ : -irDeg k a b < s₀.re) :
    IntegrableOn (radTerm r p μ q k a b s₀) (Metric.ball 0 δ) ∧
      DifferentiableAt ℂ (irFam r p μ δ q k a b) s₀ := by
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
  have hJ' : ∀ s ∈ Metric.ball s₀ ε, ∀ v : EuclideanSpace ℝ (Fin r), v ≠ 0 → ‖v‖ < δ →
      ‖radTerm r p μ q k a b s v‖ ≤ Cq * K' * (δ ^ lam + 1) * ‖v‖ ^ (-(lam - k)) := by
    intro s hs v hv0 hvδ
    have ht : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hz : s - r + a ∈ Metric.ball (s₀ - r + a) ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hs ⊢
      rwa [show s - r + a - (s₀ - r + a) = s - s₀ by ring]
    have h1 := hJ _ hz ‖v‖ ht hvδ.le (massAt p μ v) (hS.massAt_zero v)
      (fun j hj => hS.low v hvδ.le j hj) (fun j => norm_massAt_le_sum p μ hvδ.le j)
    have h1' : ‖feynMassIntegralC (s - r + a) (massAt p μ v) b‖ ≤ K' * (1 + ‖v‖ ^ (-lam)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h2 := pow_mul_one_add_le ht hvδ.le hl0 k
    rw [radTerm, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖v‖ ^ k * ‖q (‖v‖⁻¹ • v)‖ * ‖feynMassIntegralC (s - r + a) (massAt p μ v) b‖
        ≤ ‖v‖ ^ k * Cq * (K' * (1 + ‖v‖ ^ (-lam))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hCq _) (by positivity)) h1' (norm_nonneg _)
            (by positivity)
      _ = Cq * K' * (‖v‖ ^ k * (1 + ‖v‖ ^ (-lam))) := by ring
      _ ≤ Cq * K' * ((δ ^ lam + 1) * ‖v‖ ^ (-(lam - k))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  set C := Cq * K' * (δ ^ lam + 1)
  have hC0 : 0 ≤ C := by positivity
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
    exact hJ' s₀ (Metric.mem_ball_self hε) v hv.1 hv.2
  · refine differentiableAt_integral_of_holo hε hgint
      (fun s _ => (measurable_radTerm p μ hq k a b s).aestronglyMeasurable) ?_ ?_
    · filter_upwards [hmem] with v hv
      have hd := ((differentiable_feynMassIntegralC (fun j => hS.slit_all hv.1 hv.2.le j) hb).comp
        (f := fun s : ℂ => s - r + a) (by fun_prop)).const_mul
          (((‖v‖ ^ k : ℝ) : ℂ) * q (‖v‖⁻¹ • v))
      exact hd.differentiableOn
    · filter_upwards [hmem] with v hv s hs
      exact hJ' s hs v hv.1 hv.2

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

end DISFact.DR
