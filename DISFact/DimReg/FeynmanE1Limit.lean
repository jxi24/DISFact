import DISFact.DimReg.FeynmanE1

/-!
# Chapter 2 — Dimensional regularization: E1 products, numerators, massless lines and the `i0`
limit (P0.FP.E)

* [P0.FP.E14], [P0.FP.E15]: numerators `(l²)^k` and massless lines `(l²)^{−c}` with E1 masses.
* [P0.FP.E16]: the E1 product formula holds at every `s` off the poles of `Γ((s+a)/2)` and
  `Γ(Σb − (s+a)/2)`, a set independent of the masses (the regulated value is in meromorphic normal
  form, [P0.FP.E16a]).
* [P0.FP.E18]: the `i0` boundary value (E1(b)) for `μᵢ = Bᵢ − iη`, `η → 0⁺`, at every such `s`,
  when the real parts `Bᵢ` all have the same sign (`Σ xᵢBᵢ` does not vanish on the simplex).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-! ### Numerators and massless lines with E1 masses -/

/-- **[P0.FP.E14] Numerators `(l²)^k` with E1 masses.** For `μᵢ ∈ complexMassDomain`, `μᵢ ≠ 0`,
`Re bᵢ > 0`, `k : ℕ`, off a discrete set of `s`:
`∫ dˢl (l²)^k ∏ᵢ (l² + μᵢ)^{−bᵢ} = π^{s/2} Γ(s/2 + k)/Γ(s/2) · Γ(Σb − s/2 − k)/∏Γ(bᵢ)
  · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{s/2 + k − Σb}`. -/
theorem radialDimReg_numeratorC {n : ℕ} (k : ℕ) {μ : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ complexMassDomain ∧ μ i ≠ 0) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ k * ∏ i, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 + k) / Gamma (s / 2) *
        Gamma ((∑ i, b i) - s / 2 - k) / (∏ i, Gamma (b i)) *
          feynMassIntegralC (s + 2 * k) μ b := by
  have hcongr : EqOn ((fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ k * ∏ i, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i) :
      DRIntegrand 0) 0) ((fun _ ρ => radialProductC (2 * k) μ b ρ : DRIntegrand 0) 0)
      (Ioi 0) := by
    intro ρ (hρ : 0 < ρ)
    simp only [radialProductC]
    rw [← sq_cpow_ofReal hρ.le, cpow_natCast, ofReal_pow]
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ k * ∏ i, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i))
      (g := fun _ ρ => radialProductC (2 * k) μ b ρ) hcongr,
      radialDimReg_radialProductC (2 * k) hμ hb] with s h1 h2
  rw [h1, h2, show (s + 2 * k) / 2 = s / 2 + k by ring,
    show (∑ i, b i) - (s / 2 + k) = (∑ i, b i) - s / 2 - k by ring]

/-- **[P0.FP.E15] Massless lines with E1 masses.** At `r = 0` massless lines combine into
`(l²)^{−c}`. For `μᵢ ∈ complexMassDomain`, `μᵢ ≠ 0`, `Re bᵢ > 0`, off a discrete set of `s`:
`∫ dˢl (l²)^{−c} ∏ᵢ (l² + μᵢ)^{−bᵢ} = π^{s/2} Γ(s/2 − c)/Γ(s/2) · Γ(c + Σb − s/2)/∏Γ(bᵢ)
  · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{s/2 − c − Σb}`. -/
theorem radialDimReg_masslessC {n : ℕ} (c : ℂ) {μ : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ complexMassDomain ∧ μ i ≠ 0) (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-c) * ∏ i, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i)))
      =ᶠ[codiscrete ℂ] fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 - c) / Gamma (s / 2) *
        Gamma (c + (∑ i, b i) - s / 2) / (∏ i, Gamma (b i)) *
          feynMassIntegralC (s - 2 * c) μ b := by
  have hcongr : EqOn ((fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-c) *
      ∏ i, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i) : DRIntegrand 0) 0)
      ((fun _ ρ => radialProductC (-2 * c) μ b ρ : DRIntegrand 0) 0) (Ioi 0) := by
    intro ρ (hρ : 0 < ρ)
    simp only [radialProductC]
    rw [ofReal_pow, sq_cpow_ofReal hρ.le, show 2 * -c = -2 * c by ring]
  filter_upwards [radialDimReg_zero_congr
      (f := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-c) * ∏ i, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i))
      (g := fun _ ρ => radialProductC (-2 * c) μ b ρ) hcongr,
      radialDimReg_radialProductC (-2 * c) hμ hb] with s h1 h2
  rw [h1, h2, show s + -2 * c = s - 2 * c by ring, show (s - 2 * c) / 2 = s / 2 - c by ring,
    show (∑ i, b i) - (s / 2 - c) = c + (∑ i, b i) - s / 2 by ring]

/-! ### Pointwise values off a mass-independent set -/

/-- **[P0.FP.E16a]** The regulated value is in meromorphic normal form in `s`. -/
theorem meromorphicNFOn_radialDimReg (r : ℕ) (f : DRIntegrand r) :
    MeromorphicNFOn (fun s => radialDimReg.integral s r f) univ := by
  change MeromorphicNFOn (merContinuation (splitIntegral · r f) (splitConvergence r f)) univ
  unfold merContinuation
  split_ifs with h
  · exact meromorphicNFOn_toMeromorphicNFOn _ _
  · exact fun z _ => (analyticAt_const (v := (0 : ℂ))).meromorphicNFAt

/-- **[P0.FP.E16b]** A function in meromorphic normal form that agrees off a discrete set with a
function analytic at `s` agrees with it at `s`. -/
theorem eq_of_codiscrete_of_analyticAt {F G : ℂ → ℂ} {s : ℂ} (hF : MeromorphicNFOn F univ)
    (hG : AnalyticAt ℂ G s) (h : F =ᶠ[codiscrete ℂ] G) : F s = G s :=
  (((hF (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hG.meromorphicNFAt).mp
    (mem_codiscrete_iff_forall_mem_nhdsNE.mp h s)).eq_of_nhds

/-- **[P0.FP.E16] The E1 product formula pointwise.** For `μᵢ ∈ complexMassDomain`, `μᵢ ≠ 0`,
`Re bᵢ > 0` and every `s` with `Γ((s+a)/2) ≠ 0` and `Γ(Σb − (s+a)/2) ≠ 0` (Lean's `Γ` vanishes
exactly at its poles; this set does not depend on the masses):
`radialDimReg.integral s 0 (ρ^a ∏ (ρ² + μᵢ)^{−bᵢ})
  = π^{s/2} Γ((s+a)/2)/Γ(s/2) · Γ(Σb − (s+a)/2)/∏Γ(bᵢ)
    · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{(s+a)/2−Σb}`. -/
theorem radialDimReg_radialProductC_apply {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain ∧ μ i ≠ 0)
    (hb : ∀ i, 0 < (b i).re) {s : ℂ} (h1 : Gamma ((s + a) / 2) ≠ 0)
    (h2 : Gamma ((∑ i, b i) - (s + a) / 2) ≠ 0) :
    radialDimReg.integral s 0 (fun _ ρ => radialProductC a μ b ρ) =
      (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) *
          feynMassIntegralC (s + a) μ b := by
  have hμ' : ∀ i, μ i ∈ lowerSlit := fun i =>
    mem_lowerSlit_of_mem_complexMassDomain (hμ i).1 (hμ i).2
  refine eq_of_codiscrete_of_analyticAt (meromorphicNFOn_radialDimReg 0 _) ?_
    (radialDimReg_radialProductC a hμ hb)
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s :=
    (differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)).analyticAt s
  have hF : AnalyticAt ℂ (fun s => feynMassIntegralC (s + a) μ b) s :=
    ((differentiable_feynMassIntegralC hμ' hb).comp (f := fun s : ℂ => s + a)
      (by fun_prop)).analyticAt s
  have hG1 : AnalyticAt ℂ (fun s : ℂ => Gamma ((s + a) / 2)) s :=
    analyticAt_Gamma_comp (g := fun s : ℂ => (s + a) / 2) (by fun_prop) h1
  have hG2 : AnalyticAt ℂ (fun s : ℂ => Gamma ((∑ i, b i) - (s + a) / 2)) s :=
    analyticAt_Gamma_comp (g := fun s : ℂ => (∑ i, b i) - (s + a) / 2) (by fun_prop) h2
  have e : (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
      Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegralC (s + a) μ b) =
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) * (Gamma (s / 2))⁻¹ *
        Gamma ((∑ i, b i) - (s + a) / 2) * (∏ i, Gamma (b i))⁻¹ *
          feynMassIntegralC (s + a) μ b := by
    funext s; simp only [div_eq_mul_inv]
  rw [e]
  exact ((((hpi.mul hG1).mul hinv).mul hG2).mul analyticAt_const).mul hF

/-! ### The `i0` boundary value (E1(b)) -/

/-- **[P0.FP.Ed5] Boundary value from below** of `Δ^w` for real `Δ ≠ 0`: `Δ^w` for `Δ > 0`, and
`|Δ|^w e^{−iπw}` for `Δ < 0` (the principal branch reached from below, E1(c)). -/
noncomputable def boundaryPow (Δ : ℝ) (w : ℂ) : ℂ :=
  if 0 < Δ then (Δ : ℂ) ^ w else ((|Δ| : ℝ) : ℂ) ^ w * exp (-(Real.pi : ℂ) * I * w)

/-- **[P0.FP.E17a]** `(Δ − iη)^w → boundaryPow Δ w` as `η → 0⁺`, for real `Δ ≠ 0`. -/
theorem tendsto_cpow_boundaryPow {Δ : ℝ} (hΔ : Δ ≠ 0) (w : ℂ) :
    Tendsto (fun η : ℝ => ((Δ : ℂ) - η * I) ^ w) (𝓝[>] 0) (𝓝 (boundaryPow Δ w)) := by
  rcases hΔ.lt_or_gt with h | h
  · rw [boundaryPow, ite_eq_right (not_lt.mpr h.le)]
    exact tendsto_cpow_sub_mul_I h w
  · rw [boundaryPow, ite_eq_left h]
    have hz : Tendsto (fun η : ℝ => (Δ : ℂ) - η * I) (𝓝[>] 0) (𝓝 (Δ : ℂ)) := by
      have : Continuous fun η : ℝ => (Δ : ℂ) - η * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ((differentiableAt_id.cpow_const (c := w) (ofReal_mem_slitPlane.mpr h)).continuousAt
      |>.tendsto).comp hz

/-- **[P0.FP.Ed6] Boundary-value Feynman-parameter integral:**
`∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢBᵢ − i0)^{z/2 − Σb}`. -/
noncomputable def feynMassIntegralBV {n : ℕ} (z : ℂ) (B : Fin (n + 1) → ℝ)
    (b : Fin (n + 1) → ℂ) : ℂ :=
  ∫ x, feynWeight b x * boundaryPow (feynMass B x) (z / 2 - ∑ i, b i) ∂simplexMeasure n

/-- **[P0.FP.E17b]** If the `Bᵢ` all have the same sign, `|Σ xᵢBᵢ|` lies in `[m, M]`, `m > 0`,
a.e. on the simplex. -/
theorem ae_abs_feynMass_mem_Icc {n : ℕ} {B : Fin (n + 1) → ℝ}
    (hB : (∀ i, 0 < B i) ∨ (∀ i, B i < 0)) :
    ∃ m M : ℝ, 0 < m ∧ ∀ᵐ x ∂simplexMeasure n, |feynMass B x| ∈ Icc m M := by
  rcases hB with hB | hB
  · obtain ⟨m, M, hm, h⟩ := ae_feynMass_mem_Icc hB
    refine ⟨m, M, hm, ?_⟩
    filter_upwards [h] with x hx
    rwa [abs_of_pos (hm.trans_le hx.1)]
  · obtain ⟨m, M, hm, h⟩ := ae_feynMass_mem_Icc (μ := fun i => -B i) (fun i => by
      linarith [hB i])
    refine ⟨m, M, hm, ?_⟩
    filter_upwards [h] with x hx
    have e : feynMass (fun i => -B i) x = -feynMass B x := by
      simp [feynMass, Finset.sum_neg_distrib]
    rw [e] at hx
    rwa [abs_of_neg (by linarith [hx.1])]

/-- **[P0.FP.E17c]** For `η ∈ (0, 1)` and `|Δ| ∈ [m, M]`, `‖(Δ − iη)^w‖` is bounded
uniformly. -/
theorem norm_cpow_sub_mul_I_le {Δ m M η : ℝ} (hm : 0 < m) (hΔ : |Δ| ∈ Icc m M)
    (hη : η ∈ Ioo (0 : ℝ) 1) (w : ℂ) :
    ‖((Δ : ℂ) - η * I) ^ w‖ ≤ (m ^ w.re + m ^ w.re + (M + 1) ^ w.re + (M + 1) ^ w.re) *
      Real.exp (Real.pi * |w.im|) := by
  have h := norm_cpow_neg_le ((Δ : ℂ) - η * I) (-w)
  simp only [neg_neg, neg_re, neg_im, abs_neg] at h
  refine h.trans (mul_le_mul_of_nonneg_right (rpow_le_of_mem_Icc hm ⟨?_, ?_⟩ ⟨le_rfl, le_rfl⟩)
    (Real.exp_pos _).le)
  · calc m ≤ |Δ| := hΔ.1
      _ = |((Δ : ℂ) - η * I).re| := by simp
      _ ≤ _ := abs_re_le_norm _
  · calc ‖(Δ : ℂ) - η * I‖ ≤ ‖(Δ : ℂ)‖ + ‖(η : ℂ) * I‖ := norm_sub_le _ _
      _ = |Δ| + η := by simp [abs_of_pos hη.1]
      _ ≤ M + 1 := by linarith [hΔ.2, hη.2]

/-- **[P0.FP.E18] The `i0` boundary value of E1 products** (decision E1(b)). Let `Bᵢ` be real and
all of the same sign, `Re bᵢ > 0`, and `s` with `Γ((s+a)/2) ≠ 0`, `Γ(Σb − (s+a)/2) ≠ 0`. Then at
`μᵢ = Bᵢ − iη` the regulated value has a limit as `η → 0⁺`:
`π^{s/2} Γ((s+a)/2)/Γ(s/2) · Γ(Σb − (s+a)/2)/∏Γ(bᵢ)
  · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢBᵢ − i0)^{(s+a)/2−Σb}`,
with `(Δ − i0)^w = |Δ|^w e^{−iπw}` for `Δ < 0` (the branch from below; never Mathlib's `cpow` at a
negative real, E1(c)). For mixed signs `Σ xᵢBᵢ` vanishes inside the simplex and this proof does
not apply (`NOTES/blockers.md`, B17; phase T). -/
theorem tendsto_radialDimReg_radialProductC_boundary {n : ℕ} (a : ℂ) {B : Fin (n + 1) → ℝ}
    (hB : (∀ i, 0 < B i) ∨ (∀ i, B i < 0)) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    {s : ℂ} (h1 : Gamma ((s + a) / 2) ≠ 0) (h2 : Gamma ((∑ i, b i) - (s + a) / 2) ≠ 0) :
    Tendsto (fun η : ℝ => radialDimReg.integral s 0
        (fun _ ρ => radialProductC a (fun i => (B i : ℂ) - η * I) b ρ)) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) *
          feynMassIntegralBV (s + a) B b)) := by
  set W := (s + a) / 2 - ∑ i, b i
  set K := (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
    Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i))
  obtain ⟨m, M, hm, hΔ⟩ := ae_abs_feynMass_mem_Icc hB
  set C := (m ^ W.re + m ^ W.re + (M + 1) ^ W.re + (M + 1) ^ W.re) * Real.exp (Real.pi * |W.im|)
  have hη1 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hfeyn : ∀ η : ℝ, ∀ x : Fin (n + 1) → ℝ, ∑ i, x i = 1 →
      feynMassC (fun i => (B i : ℂ) - η * I) x = (feynMass B x : ℂ) - η * I := by
    intro η x hx
    have hs : ∑ i, (x i : ℂ) = 1 := by exact_mod_cast hx
    simp only [feynMassC, feynMass, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs,
      one_mul]
    push_cast
    ring
  have hlim : Tendsto (fun η : ℝ => feynMassIntegralC (s + a) (fun i => (B i : ℂ) - η * I) b)
      (𝓝[>] 0) (𝓝 (feynMassIntegralBV (s + a) B b)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖feynWeight b x‖ * C)
      (Eventually.of_forall fun η => by
        refine Measurable.aestronglyMeasurable ?_
        unfold feynWeight feynMassC
        fun_prop) ?_ ((integrable_feynWeight hb).norm.mul_const C) ?_
    · filter_upwards [hη1] with η hη
      filter_upwards [hΔ, ae_simplexMeasure n] with x hx hsx
      rw [hfeyn η x hsx.2, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_cpow_sub_mul_I_le hm hx hη W) (norm_nonneg _)
    · filter_upwards [hΔ, ae_simplexMeasure n] with x hx hsx
      have hne : feynMass B x ≠ 0 := fun h => by
        rw [h, abs_zero] at hx; linarith [hx.1]
      refine ((tendsto_cpow_boundaryPow hne W).const_mul (feynWeight b x)).congr' ?_
      filter_upwards with η
      rw [hfeyn η x hsx.2]
  refine (hlim.const_mul K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hμ : ∀ i, (B i : ℂ) - η * I ∈ complexMassDomain ∧ (B i : ℂ) - η * I ≠ 0 := fun i => by
    have him : ((B i : ℂ) - η * I).im < 0 := by simp [hη]
    exact ⟨Or.inl him, fun h => by rw [h] at him; simp at him⟩
  rw [radialDimReg_radialProductC_apply a hμ hb h1 h2]

/-! ### Consistency with the admissible span of `radialDimReg` (P0.E1) -/

/-- **[P0.FP.E19] E1 propagator products lie in the admissible span.** For every `r` and every list
of complex-mass propagators with masses in `complexMassDomain`, `propagatorProductC r l` is in
`radialDimReg.admissible r` (the span enlarged by E1(a), [P0]). It is a generator with `c = 1` and
`p = 0`. -/
theorem propagatorProductC_mem_admissible (r : ℕ) (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) :
    propagatorProductC r l ∈ radialDimReg.admissible r := by
  refine Submodule.subset_span ⟨1, 0, one_pos, Or.inr ⟨[], Or.inr ⟨l, hl, ?_⟩⟩⟩
  funext v ρ
  simp [translate, rescale]

/-- **[P0.FP.E20] The integrands of [P0.FP.Ea] are admissible in both senses.** At `r = 0` the
E1 product `propagatorProductC 0 [(0, μᵢ, bᵢ)]` lies in the admissible span of `radialDimReg`
([P0.FP.E19]). Its radial profile on `(0, ∞)` also carries `RadialAdmissible` data, built factor by
factor with `RadialAdmissible.mul` ([P0.FP.E10]). So [P0.FP.Ea] is a statement about an integrand
of the class on which H1/P0b are posed, not about something outside it. -/
theorem propagatorProductC_zero_admissible {n : ℕ} {μ : Fin (n + 1) → ℂ} (b : Fin (n + 1) → ℂ)
    (hμ : ∀ i, μ i ∈ complexMassDomain ∧ μ i ≠ 0) :
    propagatorProductC 0 (List.ofFn fun i => (0, μ i, b i)) ∈ radialDimReg.admissible 0 ∧
      Nonempty (RadialAdmissible (propagatorProductC 0 (List.ofFn fun i => (0, μ i, b i)) 0)) := by
  refine ⟨propagatorProductC_mem_admissible 0 _ fun t ht => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (hμ i).1
  · obtain ⟨A⟩ := nonempty_radialAdmissible_radialProductC 0
      (fun i => mem_lowerSlit_of_mem_complexMassDomain (hμ i).1 (hμ i).2) b
    refine ⟨A.congr fun ρ _ => ?_⟩
    simp only [propagatorProductC, radialProductC, List.map_ofFn, List.prod_ofFn,
      Function.comp_def, cpow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [propagatorIntegrandC]

end DISFact.DR
