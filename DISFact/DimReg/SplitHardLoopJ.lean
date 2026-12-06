import DISFact.DimReg.SplitRecurrence

/-!
# Chapter 2 — Feynman-parameter identities for the massless hard loop (P0.G4 helpers)

Identities and bounds for the simplex integral
`J_b(z; M) = ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Mᵢ)^{z/2 − Σb}` ([P0.FP.Ed4]) used by the Euler-operator
recurrences of [P0.G4] (issue #46). Raising one power `bᵢ ↦ bᵢ + 1` multiplies the weight by `xᵢ`,
so
* `Σᵢ Mᵢ J_{b+eᵢ}(z) = J_b(z)` ([P0.G4.h24]) and `Σᵢ J_{b+eᵢ}(z + 2) = J_b(z)` ([P0.G4.h25]);
* the derivative along a family of masses is `(z/2 − Σb) Σᵢ Mᵢ' J_{b+eᵢ}(z)` ([P0.G4.h27]).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {n : ℕ}

/-- **[P0.G4.h22]** Raising the power `bᵢ` by one multiplies the Feynman weight by `xᵢ`
(for `xᵢ > 0`). -/
theorem feynWeight_add_single (b : Fin (n + 1) → ℂ) (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ}
    (hx : 0 < x i) : feynWeight (b + Pi.single i 1) x = (x i : ℂ) * feynWeight b x := by
  unfold feynWeight
  calc ∏ j, (x j : ℂ) ^ ((b + Pi.single i 1 : Fin (n + 1) → ℂ) j - 1)
      = ∏ j, ((if j = i then (x i : ℂ) else 1) * (x j : ℂ) ^ (b j - 1)) :=
        Finset.prod_congr rfl fun j _ => by
          by_cases h : j = i
          · subst h
            simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
            rw [show b j + 1 - 1 = (b j - 1) + 1 by ring,
              cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one]
            ring
          · simp [h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]; simp

/-- **[P0.G4.h23]** `Σ (b + eᵢ) = Σ b + 1`, and raised powers keep `Re > 0`. -/
theorem sum_add_single (b : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∑ j, (b + Pi.single i 1 : Fin (n + 1) → ℂ) j = ∑ j, b j + 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]

/-- **[P0.G4.h23a]** Raised powers keep `Re > 0`. -/
theorem re_add_single_pos {b : Fin (n + 1) → ℂ} (hb : ∀ j, 0 < (b j).re) (i : Fin (n + 1)) :
    ∀ j, 0 < ((b + Pi.single i 1 : Fin (n + 1) → ℂ) j).re := by
  intro j
  by_cases h : j = i
  · subst h; simp only [Pi.add_apply, Pi.single_eq_same, add_re, one_re]; linarith [hb j]
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]; exact hb j

/-- **[P0.G4.h23b]** Annulus bounds for the Feynman mass when every `Mᵢ ∈ lowerSlit`. -/
theorem exists_feynMassC_bounds {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ᵐ x ∂simplexMeasure n,
      feynMassC M x ≠ 0 ∧ ‖feynMassC M x‖ ∈ Icc lo hi := by
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hM
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  refine ⟨m / ‖ω‖, ∑ i, ‖M i‖, div_pos hm hω, ?_⟩
  filter_upwards [ae_simplexMeasure n] with x hx
  exact ⟨ne_zero_of_mem_lowerSlit (sum_mem_lowerSlit hM hx.1),
    norm_feynMassC_mem_Icc hωr hmμ hx⟩

/-- **[P0.G4.h23c]** The Feynman integrand is integrable when every `Mᵢ ∈ lowerSlit`. -/
theorem integrable_feynMassIntegrandC {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (w : ℂ) :
    Integrable (fun x => feynWeight b x * feynMassC M x ^ w) (simplexMeasure n) := by
  obtain ⟨lo, hi, hlo, hB⟩ := exists_feynMassC_bounds hM
  have h := integrable_simplexPow hb (φ := fun _ => 1) (M := feynMassC M) measurable_const
    (by unfold feynMassC; fun_prop) hlo (Cφ := 1) (Eventually.of_forall fun _ => by simp) hB w
  simpa using h

/-- **[P0.G4.h24] Mass identity:** `Σᵢ Mᵢ J_{b+eᵢ}(z) = J_b(z)`. -/
theorem sum_mass_mul_feynMassIntegralC {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (z : ℂ) :
    ∑ i, M i * feynMassIntegralC z M (b + Pi.single i 1) = feynMassIntegralC z M b := by
  simp only [feynMassIntegralC, sum_add_single]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => ((integrable_feynMassIntegrandC hM
      (re_add_single_pos hb i) _).const_mul (M i))]
  refine integral_congr_ae ?_
  obtain ⟨lo, hi, -, hB⟩ := exists_feynMassC_bounds hM (n := n)
  filter_upwards [ae_simplexMeasure n, hB] with x hx hQ
  simp only [feynWeight_add_single b _ (hx.1 _)]
  have e : ∀ i, M i * ((x i : ℂ) * feynWeight b x *
      feynMassC M x ^ (z / 2 - (∑ j, b j + 1))) =
      feynWeight b x * feynMassC M x ^ (z / 2 - (∑ j, b j + 1)) * ((x i : ℂ) * M i) :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
  change _ * feynMassC M x = _
  rw [mul_assoc, show z / 2 - (∑ j, b j + 1) = z / 2 - ∑ j, b j - 1 by ring,
    cpow_sub _ _ hQ.1, cpow_one, div_mul_cancel₀ _ hQ.1]

/-- **[P0.G4.h25] Shift identity:** `Σᵢ J_{b+eᵢ}(z + 2) = J_b(z)` (since `Σ xᵢ = 1`). -/
theorem sum_feynMassIntegralC_add_two {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (z : ℂ) :
    ∑ i, feynMassIntegralC (z + 2) M (b + Pi.single i 1) = feynMassIntegralC z M b := by
  simp only [feynMassIntegralC, sum_add_single]
  rw [← integral_finsetSum _ fun i _ => integrable_feynMassIntegrandC hM
      (re_add_single_pos hb i) _]
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexMeasure n] with x hx
  simp only [feynWeight_add_single b _ (hx.1 _)]
  rw [show (z + 2) / 2 - (∑ j, b j + 1) = z / 2 - ∑ j, b j by ring, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have : ∑ i, (x i : ℂ) = 1 := by exact_mod_cast hx.2
  rw [this, one_mul]

/-- **[P0.G4.h26]** If `Re(ω Q) > 0` with `Re ω = 1`, then `Q` is in the slit plane. -/
theorem mem_slitPlane_of_re_mul_pos {ω Q : ℂ} (hωr : ω.re = 1) (h : 0 < (ω * Q).re) :
    Q ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : Q.im = 0
  · left; rw [mul_re, hωr, him] at h; simpa using h
  · right; exact him

/-- **[P0.G4.h27] Derivative along a family of masses.** If the masses `M(t)` are differentiable
near `t₀`, stay in a rotated half-plane `Re(ω Mⱼ(t)) ≥ m > 0`, and `M, M'` are bounded there, then
`d/dt J_b(z; M(t)) = (z/2 − Σb) Σⱼ Mⱼ'(t₀) J_{b+eⱼ}(z; M(t₀))`. -/
theorem hasDerivAt_feynMassIntegralC {M M' : ℝ → Fin (n + 1) → ℂ} {t₀ ε : ℝ} (hε : 0 < ε)
    (hd : ∀ t ∈ Metric.ball t₀ ε, ∀ j, HasDerivAt (fun t => M t j) (M' t j) t)
    {ω : ℂ} (hωr : ω.re = 1) {m hi C : ℝ} (hm : 0 < m)
    (hlow : ∀ t ∈ Metric.ball t₀ ε, ∀ j, m ≤ (ω * M t j).re)
    (hhi : ∀ t ∈ Metric.ball t₀ ε, ∀ j, ‖M t j‖ ≤ hi)
    (hC : ∀ t ∈ Metric.ball t₀ ε, ∀ j, ‖M' t j‖ ≤ C)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (z : ℂ) :
    HasDerivAt (fun t => feynMassIntegralC z (M t) b)
      ((z / 2 - ∑ i, b i) * ∑ j, M' t₀ j * feynMassIntegralC z (M t₀) (b + Pi.single j 1)) t₀ := by
  set c := z / 2 - ∑ i, b i
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  set lo := m / ‖ω‖
  have hlo : 0 < lo := div_pos hm hω
  set F : ℝ → (Fin (n + 1) → ℝ) → ℂ := fun t x => feynWeight b x * feynMassC (M t) x ^ c
  set F' : ℝ → (Fin (n + 1) → ℝ) → ℂ := fun t x =>
    feynWeight b x * (c * feynMassC (M t) x ^ (c - 1) * ∑ j, (x j : ℂ) * M' t j)
  have hQ : ∀ t ∈ Metric.ball t₀ ε, ∀ x : Fin (n + 1) → ℝ, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 →
      feynMassC (M t) x ∈ slitPlane ∧ ‖feynMassC (M t) x‖ ∈ Icc lo (∑ _j : Fin (n + 1), hi) := by
    intro t ht x hx
    have h1 := le_re_mul_feynMassC (hlow t ht) hx
    refine ⟨mem_slitPlane_of_re_mul_pos hωr (hm.trans_le h1), ?_⟩
    have h := norm_feynMassC_mem_Icc hωr (hlow t ht) hx
    exact ⟨h.1, h.2.trans (Finset.sum_le_sum fun j _ => hhi t ht j)⟩
  have hball : Metric.ball t₀ ε ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hε
  have hMcont : ∀ t ∈ Metric.ball t₀ ε, ∀ j, ContinuousAt (fun t => M t j) t :=
    fun t ht j => (hd t ht j).continuousAt
  have hmeasF : ∀ t, AEStronglyMeasurable (F t) (simplexMeasure n) := fun t => by
    refine Measurable.aestronglyMeasurable ?_
    simp only [F, feynWeight, feynMassC]; fun_prop
  have hFint : Integrable (F t₀) (simplexMeasure n) := by
    obtain ⟨lo', hi', hlo', hB⟩ : ∃ lo hi : ℝ, 0 < lo ∧ ∀ᵐ x ∂simplexMeasure n,
        feynMassC (M t₀) x ≠ 0 ∧ ‖feynMassC (M t₀) x‖ ∈ Icc lo hi := by
      refine ⟨lo, ∑ _j : Fin (n + 1), hi, hlo, ?_⟩
      filter_upwards [ae_simplexMeasure n] with x hx
      have h := hQ t₀ (Metric.mem_ball_self hε) x hx
      exact ⟨slitPlane_ne_zero h.1, h.2⟩
    have h := integrable_simplexPow hb (φ := fun _ => 1) (M := feynMassC (M t₀)) measurable_const
      (by unfold feynMassC; fun_prop) hlo' (Cφ := 1) (Eventually.of_forall fun _ => by simp) hB c
    simpa [F] using h
  have hmeasF' : AEStronglyMeasurable (F' t₀) (simplexMeasure n) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [F', feynWeight, feynMassC]; fun_prop
  set K := ‖c‖ * cpowBound lo (∑ _j : Fin (n + 1), hi) (c - 1) * ((n + 1 : ℕ) * C)
  have hbound : ∀ᵐ x ∂simplexMeasure n, ∀ t ∈ Metric.ball t₀ ε,
      ‖F' t x‖ ≤ ‖feynWeight b x‖ * K := by
    filter_upwards [ae_simplexMeasure n] with x hx t ht
    have hq := hQ t ht x hx
    simp only [F', norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t ht 0)
    have hs : ‖∑ j, (x j : ℂ) * M' t j‖ ≤ (n + 1 : ℕ) * C := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ j, ‖(x j : ℂ) * M' t j‖ ≤ C := fun j => by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (hx.1 j).le]
        have : x j ≤ 1 := hx.2 ▸ Finset.single_le_sum (fun i _ => (hx.1 i).le) (Finset.mem_univ j)
        nlinarith [hC t ht j, norm_nonneg (M' t j)]
      refine (Finset.sum_le_sum fun j _ => this j).trans ?_
      simp
    refine mul_le_mul (mul_le_mul_of_nonneg_left (norm_cpow_le_cpowBound hlo hq.2 (by simp))
      (norm_nonneg _)) hs (norm_nonneg _) (mul_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (norm_cpow_le_cpowBound hlo hq.2 (w := c - 1) (by simp))))
  have hdiff : ∀ᵐ x ∂simplexMeasure n, ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (fun t => F t x) (F' t x) t := by
    filter_upwards [ae_simplexMeasure n] with x hx t ht
    have hq := hQ t ht x hx
    have hQd : HasDerivAt (fun t => feynMassC (M t) x) (∑ j, (x j : ℂ) * M' t j) t := by
      simp only [feynMassC]
      exact HasDerivAt.fun_sum fun j _ => (hd t ht j).const_mul _
    have h1 : HasDerivAt (fun t => feynMassC (M t) x ^ c)
        (c * feynMassC (M t) x ^ (c - 1) * ∑ j, (x j : ℂ) * M' t j) t :=
      HasDerivAt.comp (h₂ := fun w : ℂ => w ^ c) t
        (Complex.hasStrictDerivAt_cpow_const (c := c) hq.1).hasDerivAt hQd
    exact h1.const_mul (feynWeight b x)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Eventually.of_forall hmeasF) hFint hmeasF' hbound ((integrable_feynWeight hb).norm.mul_const K)
    hdiff
  refine (hmain.2.congr_deriv ?_)
  -- evaluate the derivative integral
  have hint : ∀ j, Integrable (fun x => feynWeight (b + Pi.single j 1) x *
      feynMassC (M t₀) x ^ (z / 2 - ∑ i, (b + Pi.single j 1 : Fin (n + 1) → ℂ) i))
      (simplexMeasure n) := by
    intro j
    obtain ⟨lo', hi', hlo', hB⟩ : ∃ lo hi : ℝ, 0 < lo ∧ ∀ᵐ x ∂simplexMeasure n,
        feynMassC (M t₀) x ≠ 0 ∧ ‖feynMassC (M t₀) x‖ ∈ Icc lo hi := by
      refine ⟨lo, ∑ _j : Fin (n + 1), hi, hlo, ?_⟩
      filter_upwards [ae_simplexMeasure n] with x hx
      have h := hQ t₀ (Metric.mem_ball_self hε) x hx
      exact ⟨slitPlane_ne_zero h.1, h.2⟩
    have h := integrable_simplexPow (re_add_single_pos hb j) (φ := fun _ => 1)
      (M := feynMassC (M t₀)) measurable_const
      (by unfold feynMassC; fun_prop) hlo' (Cφ := 1) (Eventually.of_forall fun _ => by simp) hB
      (z / 2 - ∑ i, (b + Pi.single j 1 : Fin (n + 1) → ℂ) i)
    simpa using h
  simp only [feynMassIntegralC]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (hint j).const_mul _, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexMeasure n] with x hx
  simp only [F', feynWeight_add_single b _ (hx.1 _), sum_add_single]
  rw [show z / 2 - (∑ i, b i + 1) = c - 1 by simp only [c]; ring, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- **[P0.G4.h28a]** `∏ Γ(b + eᵢ) = bᵢ ∏ Γ(b)`. -/
theorem prod_Gamma_add_single {b : Fin (n + 1) → ℂ} (hb : ∀ j, 0 < (b j).re) (i : Fin (n + 1)) :
    ∏ j, Gamma ((b + Pi.single i 1 : Fin (n + 1) → ℂ) j) = b i * ∏ j, Gamma (b j) := by
  calc ∏ j, Gamma ((b + Pi.single i 1 : Fin (n + 1) → ℂ) j)
      = ∏ j, ((if j = i then b i else 1) * Gamma (b j)) :=
        Finset.prod_congr rfl fun j _ => by
          by_cases h : j = i
          · subst h
            simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
            exact Gamma_add_one _ (fun h0 => by simpa [h0] using hb j)
          · simp [h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]; simp

/-- **[P0.G4.h28b]** Raising one propagator power at the level of radial profiles (for `ρ > 0`):
`∏ (ρ² + Mⱼ)^{−bⱼ} = Mᵢ ∏ (ρ² + Mⱼ)^{−(b+eᵢ)ⱼ} + ρ² ∏ (ρ² + Mⱼ)^{−(b+eᵢ)ⱼ}`. -/
theorem radialProductC_split {M : Fin (n + 1) → ℂ} (hM : ∀ j, M j ∈ lowerSlit)
    (b : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    EqOn (radialProductC 0 M b)
      (fun ρ => M i * radialProductC 0 M (b + Pi.single i 1) ρ +
        radialProductC ((2 : ℕ) : ℂ) M (b + Pi.single i 1) ρ) (Ioi 0) := by
  intro ρ hρ
  have hρ' : (0 : ℝ) < ρ := hρ
  have hne : ∀ j, ((ρ : ℂ) ^ 2 + M j) ≠ 0 := fun j => ne_zero_of_mem_lowerSlit (by
    rw [show (ρ : ℂ) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_add_mem_lowerSlit (hM j) (sq_nonneg ρ))
  have hprod : ∏ j, ((ρ : ℂ) ^ 2 + M j) ^ (-(b + Pi.single i 1 : Fin (n + 1) → ℂ) j) =
      ((ρ : ℂ) ^ 2 + M i)⁻¹ * ∏ j, ((ρ : ℂ) ^ 2 + M j) ^ (-b j) := by
    calc ∏ j, ((ρ : ℂ) ^ 2 + M j) ^ (-(b + Pi.single i 1 : Fin (n + 1) → ℂ) j)
        = ∏ j, ((if j = i then ((ρ : ℂ) ^ 2 + M i)⁻¹ else 1) *
            ((ρ : ℂ) ^ 2 + M j) ^ (-b j)) :=
          Finset.prod_congr rfl fun j _ => by
            by_cases h : j = i
            · subst h
              simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
              rw [show -(b j + 1) = -b j + (-1) by ring, cpow_add _ _ (hne j), cpow_neg_one]
              ring
            · simp [h]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]; simp
  simp only [radialProductC, hprod, cpow_zero, cpow_natCast, one_mul]
  field_simp [hne i]
  ring

/-- **[P0.G4.h28] Raising identity:** for every `z`,
`2bᵢ J_b(z) = z J_{b+eᵢ}(z + 2) − 2(z/2 − Σb) Mᵢ J_{b+eᵢ}(z)`. Proof: the profile identity
[P0.G4.h28b], the closed forms of the transverse continuations and the functional equation of `Γ`
on the strip `0 < Re z < 2 Re Σb`; then the identity theorem in `z`. -/
theorem feynMassIntegralC_raise {M : Fin (n + 1) → ℂ} (hM : ∀ j, M j ∈ lowerSlit)
    {b : Fin (n + 1) → ℂ} (hb : ∀ j, 0 < (b j).re) (i : Fin (n + 1)) (z : ℂ) :
    2 * b i * feynMassIntegralC z M b =
      z * feynMassIntegralC (z + 2) M (b + Pi.single i 1) -
        2 * (z / 2 - ∑ j, b j) * M i * feynMassIntegralC z M (b + Pi.single i 1) := by
  set b' : Fin (n + 1) → ℂ := b + Pi.single i 1
  have hb' : ∀ j, 0 < (b' j).re := re_add_single_pos hb i
  set B := ∑ j, b j
  have hB' : ∑ j, b' j = B + 1 := sum_add_single b i
  have hBre : 0 < B.re := by
    simp only [B, re_sum]; exact Finset.sum_pos (fun j _ => hb j) Finset.univ_nonempty
  have hbi : b i ≠ 0 := fun h => by simpa [h] using hb i
  -- the identity on the strip
  have strip : ∀ d : ℂ, 0 < d.re → d.re < 2 * B.re →
      2 * b i * feynMassIntegralC d M b =
        d * feynMassIntegralC (d + 2) M b' -
          2 * (d / 2 - B) * M i * feynMassIntegralC d M b' := by
    intro d h1 h2
    have hd2 : 0 < (d / 2).re := by simp; linarith
    have hBd : 0 < (B - d / 2).re := by simp [sub_re]; linarith
    have hnp1 : d ∉ propagatorPoles 0 (∑ j, b j) := by
      simp only [propagatorPoles, mem_ofPred_eq, not_or, add_zero]
      exact ⟨Gamma_ne_zero_of_re_pos hd2, Gamma_ne_zero_of_re_pos hBd⟩
    have hnp2 : d ∉ propagatorPoles ((2 : ℕ) : ℂ) (∑ j, b' j) := by
      simp only [propagatorPoles, mem_ofPred_eq, not_or, hB']
      push_cast
      refine ⟨Gamma_ne_zero_of_re_pos (by simp; linarith), Gamma_ne_zero_of_re_pos ?_⟩
      rw [show B + 1 - (d + 2) / 2 = B - d / 2 by ring]; exact hBd
    have hnp3 : d ∉ propagatorPoles 0 (∑ j, b' j) := by
      simp only [propagatorPoles, mem_ofPred_eq, not_or, hB', add_zero]
      refine ⟨Gamma_ne_zero_of_re_pos hd2, Gamma_ne_zero_of_re_pos ?_⟩
      simp [sub_re]; linarith
    have E := congrArg (fun F => sphereArea d * F d) (radialDRAny_congr (radialProductC_split hM b i))
    rw [radialDRAny_add_smul (nonempty_radialAdmissible_radialProductC _ hM _)
      (nonempty_radialAdmissible_radialProductC _ hM _), mul_add, mul_left_comm,
      sphereArea_mul_radialDRAny_radialProductC 0 hM hb hnp1,
      sphereArea_mul_radialDRAny_radialProductC 0 hM hb' hnp3,
      sphereArea_mul_radialDRAny_radialProductC _ hM hb' hnp2, hB',
      prod_Gamma_add_single hb i] at E
    have g1 : Gamma ((d + ((2 : ℕ) : ℂ)) / 2) = d / 2 * Gamma (d / 2) := by
      rw [show (d + ((2 : ℕ) : ℂ)) / 2 = d / 2 + 1 by push_cast; ring]
      exact Gamma_add_one _ (fun h => by simp [h] at hd2)
    have g2 : Gamma (B + 1 - (d + ((2 : ℕ) : ℂ)) / 2) = Gamma (B - d / 2) := by
      congr 1; push_cast; ring
    have g3 : Gamma (B + 1 - (d + 0) / 2) = (B - d / 2) * Gamma (B - d / 2) := by
      rw [show B + 1 - (d + 0) / 2 = (B - d / 2) + 1 by ring]
      exact Gamma_add_one _ (fun h => by simp [h] at hBd)
    rw [g1, g2, g3] at E
    simp only [add_zero] at E
    have hG1 : Gamma (d / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hd2
    have hG2 : Gamma (B - d / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hBd
    have hpi : (Real.pi : ℂ) ^ (d / 2) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hP : ∏ j, Gamma (b j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Gamma_ne_zero_of_re_pos (hb j)
    have hBB : ∑ j, b j = B := rfl
    rw [hBB] at E
    push_cast at E
    generalize Gamma (d / 2) = G1 at E hG1
    generalize Gamma (B - d / 2) = G2 at E hG2
    generalize ∏ j, Gamma (b j) = P at E hP
    generalize (Real.pi : ℂ) ^ (d / 2) = pi at E hpi
    linear_combination (norm := skip) (2 * b i * P / (pi * G2)) * E
    field_simp
    ring
  -- identity theorem
  have hJ0 := differentiable_feynMassIntegralC hM hb
  have hJ1 := differentiable_feynMassIntegralC hM hb'
  have hJ2 : Differentiable ℂ fun z : ℂ => feynMassIntegralC (z + 2) M b' :=
    hJ1.comp (f := fun z : ℂ => z + 2) (by fun_prop)
  have hDL : Differentiable ℂ fun z : ℂ => 2 * b i * feynMassIntegralC z M b :=
    hJ0.const_mul _
  have hDR : Differentiable ℂ fun z : ℂ => z * feynMassIntegralC (z + 2) M b' -
      2 * (z / 2 - B) * M i * feynMassIntegralC z M b' := by
    have h3 : Differentiable ℂ fun z : ℂ => 2 * (z / 2 - B) * M i := by fun_prop
    exact (differentiable_id.mul hJ2).sub (h3.mul hJ1)
  have hU : IsOpen ({d : ℂ | 0 < d.re} ∩ {d : ℂ | d.re < 2 * B.re}) :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hz₀ : ((B.re : ℝ) : ℂ) ∈ {d : ℂ | 0 < d.re} ∩ {d : ℂ | d.re < 2 * B.re} := by
    refine ⟨?_, ?_⟩
    · show 0 < ((B.re : ℝ) : ℂ).re
      rw [ofReal_re]; exact hBre
    · show ((B.re : ℝ) : ℂ).re < 2 * B.re
      rw [ofReal_re]; linarith
  have hEq : (fun z : ℂ => 2 * b i * feynMassIntegralC z M b) =ᶠ[𝓝 ((B.re : ℝ) : ℂ)]
      (fun z : ℂ => z * feynMassIntegralC (z + 2) M b' -
        2 * (z / 2 - B) * M i * feynMassIntegralC z M b') := by
    filter_upwards [hU.mem_nhds hz₀] with d hd
    exact strip d hd.1 hd.2
  have hAL : AnalyticOnNhd ℂ (fun z : ℂ => 2 * b i * feynMassIntegralC z M b) univ :=
    fun w _ => hDL.analyticAt w
  have hAR : AnalyticOnNhd ℂ (fun z : ℂ => z * feynMassIntegralC (z + 2) M b' -
      2 * (z / 2 - B) * M i * feynMassIntegralC z M b') univ := fun w _ => hDR.analyticAt w
  exact hAL.eqOn_of_preconnected_of_eventuallyEq hAR
    isPreconnected_univ (mem_univ _) hEq (mem_univ z)

end DISFact.DR
