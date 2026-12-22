import DISFact.DimReg.SplitDR

/-!
# Chapter 2 — Dimensional regularization: radial rescaling (helpers for P0b `scaling`)

For `c > 0`, admissibility data of a radial profile `g` give data for `ρ ↦ g(cρ)` (coefficients
`a ↦ a c^α`), and the radial continuation transforms as
`radialDR (A.scale) ρ₀ s = c^{−s} radialDR A (c ρ₀) s` at every `s` ([P0b.s5]).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology Asymptotics

namespace DR

/-- **[P0b.s1]** Power-sum terms of the rescaled profile: `(a, α) ↦ (a c^α, α)`. -/
noncomputable def scaleTerms (c : ℝ) (L : List (ℂ × ℂ)) : List (ℂ × ℂ) :=
  L.map fun t => (t.1 * (c : ℂ) ^ t.2, t.2)

/-- **[P0b.s1a]** `powerSum (scaleTerms c L) r = powerSum L (c r)` for `c > 0`, `r ≥ 0`. -/
theorem powerSum_scaleTerms {c : ℝ} (hc : 0 < c) (L : List (ℂ × ℂ)) {r : ℝ} (hr : 0 ≤ r) :
    powerSum (scaleTerms c L) r = powerSum L (c * r) := by
  unfold powerSum scaleTerms
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hc.le hr, mul_assoc]

/-- **[P0b.s1b]** `powerSumIntegral (scaleTerms c L) ρ₀ s = c^{−s} powerSumIntegral L (c ρ₀) s`. -/
theorem powerSumIntegral_scaleTerms {c : ℝ} (hc : 0 < c) (L : List (ℂ × ℂ)) {ρ₀ : ℝ}
    (h₀ : 0 ≤ ρ₀) (s : ℂ) :
    powerSumIntegral (scaleTerms c L) ρ₀ s = (c : ℂ) ^ (-s) * powerSumIntegral L (c * ρ₀) s := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  unfold powerSumIntegral scaleTerms
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  have hcs : (c : ℂ) ^ s ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hc.le h₀, cpow_add _ _ hc0, cpow_neg]
  field_simp

/-- **[P0b.s2]** `r ↦ c r` maps `𝓝[>] 0` to itself for `c > 0`. -/
theorem tendsto_const_mul_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun r : ℝ => c * r) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hc hr

/-- **[P0b.s3]** IR expansion of the rescaled profile. -/
noncomputable def IRExpansion.scale {g : ℝ → ℂ} (E : IRExpansion g) {c : ℝ} (hc : 0 < c) :
    IRExpansion (fun r => g (c * r)) where
  terms := scaleTerms c E.terms
  order := E.order
  bound := by
    have h1 := E.bound.comp_tendsto (tendsto_const_mul_nhdsGT hc)
    have h2 : (fun r : ℝ => (c * r) ^ E.order) =O[𝓝[>] 0] fun r => r ^ E.order := by
      refine ((isBigO_refl (fun r : ℝ => r ^ E.order) _).const_mul_left
        (c ^ E.order)).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [Real.mul_rpow hc.le hr.le]
    refine (h1.congr' ?_ EventuallyEq.rfl).trans h2
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [Function.comp_apply]
    rw [powerSum_scaleTerms hc _ hr.le]

/-- **[P0b.s3a]** UV expansion of the rescaled profile. -/
noncomputable def UVExpansion.scale {g : ℝ → ℂ} (E : UVExpansion g) {c : ℝ} (hc : 0 < c) :
    UVExpansion (fun r => g (c * r)) where
  terms := scaleTerms c E.terms
  order := E.order
  bound := by
    have h1 := E.bound.comp_tendsto (tendsto_id.const_mul_atTop hc)
    have h2 : (fun r : ℝ => (c * r) ^ (-E.order)) =O[atTop] fun r => r ^ (-E.order) := by
      refine ((isBigO_refl (fun r : ℝ => r ^ (-E.order)) _).const_mul_left
        (c ^ (-E.order))).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop 0] with r hr
      rw [Real.mul_rpow hc.le hr.le]
    refine (h1.congr' ?_ EventuallyEq.rfl).trans h2
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [Function.comp_apply, id]
    rw [powerSum_scaleTerms hc _ hr.le]

/-- **[P0b.s4]** Admissibility data of the rescaled profile `ρ ↦ g(cρ)`. -/
noncomputable def RadialAdmissible.scale {g : ℝ → ℂ} (A : RadialAdmissible g) {c : ℝ}
    (hc : 0 < c) : RadialAdmissible (fun r => g (c * r)) where
  cont := A.cont.comp (continuousOn_const.mul continuousOn_id) fun _ hr => mul_pos hc hr
  ir N := (A.ir N).scale hc
  ir_order N := A.ir_order N
  uv N := (A.uv N).scale hc
  uv_order N := A.uv_order N

/-- **[P0b.s4a]** Pointwise form of the rescaled remainder integrand, for `r > 0`. -/
theorem scale_integrand_eq {g : ℝ → ℂ} {c : ℝ} (hc : 0 < c) (L : List (ℂ × ℂ)) (s : ℂ)
    {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ (s - 1) * (g (c * r) - powerSum (scaleTerms c L) r) =
      (c : ℂ) ^ (-(s - 1)) * (((c * r : ℝ) : ℂ) ^ (s - 1) * (g (c * r) - powerSum L (c * r))) := by
  have hc1 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hc0 : (c : ℂ) ^ (s - 1) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  rw [powerSum_scaleTerms hc _ hr.le, ofReal_mul, mul_cpow_ofReal_nonneg hc.le hr.le, cpow_neg]
  field_simp

/-- **[P0b.s4b]** `c^{−(s−1)} c⁻¹ = c^{−s}`. -/
theorem cpow_neg_sub_one_mul_inv {c : ℝ} (hc : 0 < c) (s : ℂ) :
    (c : ℂ) ^ (-(s - 1)) * ((c⁻¹ : ℝ) : ℂ) = (c : ℂ) ^ (-s) := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [ofReal_inv, ← cpow_neg_one, ← cpow_add _ _ hc0]
  ring_nf

/-- **[P0b.s5a]** The continued IR piece of the rescaled profile. -/
theorem irPart_scale {g : ℝ → ℂ} (E : IRExpansion g) {c : ℝ} (hc : 0 < c) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) (s : ℂ) :
    irPart (E.scale hc) ρ₀ s = (c : ℂ) ^ (-s) * irPart E (c * ρ₀) s := by
  simp only [irPart, IRExpansion.scale]
  rw [powerSumIntegral_scaleTerms hc _ h₀.le, mul_add]
  congr 1
  rw [intervalIntegral.integral_congr_ae (g := fun r => (c : ℂ) ^ (-(s - 1)) *
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * (g u - powerSum E.terms u)) (c * r))
    (ae_of_all _ fun r hr => by
      rw [uIoc_of_le h₀.le] at hr
      exact scale_integrand_eq hc E.terms s hr.1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * (g u - powerSum E.terms u)) hc.ne',
    mul_zero, real_smul, ← mul_assoc, cpow_neg_sub_one_mul_inv hc]

/-- **[P0b.s5b]** The continued UV piece of the rescaled profile. -/
theorem uvPart_scale {g : ℝ → ℂ} (E : UVExpansion g) {c : ℝ} (hc : 0 < c) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) (s : ℂ) :
    uvPart (E.scale hc) ρ₀ s = (c : ℂ) ^ (-s) * uvPart E (c * ρ₀) s := by
  simp only [uvPart, UVExpansion.scale]
  rw [powerSumIntegral_scaleTerms hc _ h₀.le, mul_sub]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r => (c : ℂ) ^ (-(s - 1)) *
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * (g u - powerSum E.terms u)) (c * r))
    (fun r (hr : ρ₀ < r) => scale_integrand_eq hc E.terms s (h₀.trans hr)),
    integral_const_mul, integral_comp_mul_left_Ioi
      (fun u : ℝ => (u : ℂ) ^ (s - 1) * (g u - powerSum E.terms u)) _ hc, real_smul, ← mul_assoc,
    cpow_neg_sub_one_mul_inv hc]

/-- **[P0b.s5] Radial continuation of a rescaled profile**, at every `s`. -/
theorem radialDR_scale {g : ℝ → ℂ} (A : RadialAdmissible g) {c : ℝ} (hc : 0 < c) {ρ₀ : ℝ}
    (h₀ : 0 < ρ₀) (s : ℂ) :
    radialDR (A.scale hc) ρ₀ s = (c : ℂ) ^ (-s) * radialDR A (c * ρ₀) s := by
  simp only [radialDR]
  rw [mul_add]
  exact congrArg₂ (· + ·) (irPart_scale _ hc h₀ s) (uvPart_scale _ hc h₀ s)

/-- **[P0b.s6] `radialDRAny` of a rescaled profile**, off the poles of the data. -/
theorem radialDRAny_scale {g : ℝ → ℂ} (A : RadialAdmissible g) {c : ℝ} (hc : 0 < c) {x : ℂ}
    (hx : x ∉ A.poles) :
    radialDRAny (fun r => g (c * r)) x = (c : ℂ) ^ (-x) * radialDRAny g x := by
  rw [radialDRAny_eq (A.scale hc), radialDRAny_eq A, radialDR_scale A hc one_pos, mul_one,
    radialDR_indep_split A hc one_pos hx]

/-- **[P0b.s7] Transverse continuation of a rescaled integrand**, off the poles of the data at
`c v`: `transverseDR s r (rescale f c) v = c^{−(s−r)} transverseDR s r f (c v)`. -/
theorem transverseDR_rescale {r : ℕ} (f : DRIntegrand r) {c : ℝ} (hc : 0 < c) (s : ℂ)
    (v : EuclideanSpace ℝ (Fin r)) (A : RadialAdmissible (f (c • v))) (hs : s - r ∉ A.poles) :
    transverseDR s r (rescale f c) v = (c : ℂ) ^ (-(s - r)) * transverseDR s r f (c • v) := by
  unfold transverseDR
  rw [show rescale f c v = fun ρ => f (c • v) (c * ρ) from rfl, radialDRAny_scale A hc hs]
  ring

end DR

end DISFact
