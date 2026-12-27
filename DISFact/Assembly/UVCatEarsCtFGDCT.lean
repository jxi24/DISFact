import DISFact.Assembly.UVCatEarsCtFGEta

/-!
# [R.15a.3.E.h2w19]–[R.15a.3.E.h2w22] Dominated convergence for one uncut propagator

The `ctQuark` FG skeletons (`catEarsCtQuark{Left,Left',Right,Right'}FG`) have one uncut
propagator, so their pre-integrand depends on `η` through one factor `1/(p² ± iη)` only (B67,
"E.h2 S9 (FG) + hex0"). Writing the `η`-integrand as `φ_η · G` with `G` the `η = 0` integrand and
`φ_η = p²/(p² ± iη)`, `‖φ_η‖ ≤ 1` and `φ_η → 1` off `p² = 0`, the `η → 0⁺` limit `hex0` of
[R.15a.3.E.h2w6d]–[R.15a.3.E.h2w9d] follows by dominated convergence once `G` is integrable on
`ℓ × (free minus components)`. This file proves the dominated-convergence step; the factorization
on the uncut line and the integrability of `G` from H3 are the open inputs (B67).
-/

namespace DISFact.CtGraphs

open DISFact.GE Filter Topology MeasureTheory

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w19] Dominated convergence for a bounded `η`-factor** (B67, hex0 step (3)):
if a function on a product space is `φ_η · G` off one null set (for all `η > 0`), `G` integrable,
`‖φ_η‖ ≤ 1`,
`φ_η` a.e. strongly measurable and `φ_η → 1` a.e. as `η → 0⁺`, the iterated integrals tend to the
iterated integral of `G`. -/
theorem tendsto_iterated_integral_of_bounded_factor {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (F : ℝ → α × β → ℂ) (G : α × β → ℂ) (φ : ℝ → α × β → ℂ)
    (hG : Integrable G (μ.prod ν))
    (hF' : ∀ᵐ z ∂(μ.prod ν), ∀ η, 0 < η → F η z = φ η z * G z)
    (hφm : ∀ η, 0 < η → AEStronglyMeasurable (φ η) (μ.prod ν))
    (hφb : ∀ η, 0 < η → ∀ᵐ z ∂(μ.prod ν), ‖φ η z‖ ≤ 1)
    (hφl : ∀ᵐ z ∂(μ.prod ν), Tendsto (fun η => φ η z) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun η => ∫ a, ∫ b, F η (a, b) ∂ν ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ a, ∫ b, G (a, b) ∂ν ∂μ)) := by
  have hF : ∀ η, 0 < η → ∀ᵐ z ∂(μ.prod ν), F η z = φ η z * G z := fun η hη =>
    hF'.mono fun z hz => hz η hη
  have hint : ∀ η, 0 < η → Integrable (F η) (μ.prod ν) := fun η hη =>
    hG.mono (((hφm η hη).mul hG.aestronglyMeasurable).congr
      ((hF η hη).mono fun z hz => hz.symm))
      (((hF η hη).and (hφb η hη)).mono fun z ⟨hz, hb⟩ => by
        rw [hz, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hb)
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∫ a, ∫ b, F η (a, b) ∂ν ∂μ = ∫ z, F η z ∂(μ.prod ν) :=
    eventually_nhdsWithin_of_forall fun η hη => (integral_prod _ (hint η hη)).symm
  rw [← integral_prod _ hG]
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖G z‖)
    (eventually_nhdsWithin_of_forall fun η hη => (hint η hη).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun η hη => ((hF η hη).and (hφb η hη)).mono
      fun z ⟨hz, hb⟩ => by
        rw [hz, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hb)
    hG.norm ?_
  have hev' : ∀ᵐ z ∂(μ.prod ν), ∀ᶠ η in 𝓝[>] (0 : ℝ), F η z = φ η z * G z :=
    hF'.mono fun z hz => eventually_nhdsWithin_of_forall fun η hη => hz η hη
  filter_upwards [hφl, hev'] with z hz hz'
  have := hz.mul_const (G z)
  rw [one_mul] at this
  exact this.congr' (EventuallyEq.symm hz')

/-- **[R.15a.3.E.h2w20] The propagator ratio is bounded:** `‖x/(x ± iη)‖ ≤ 1` for real `x`, `η`
(the `η`-factor `φ_η` of [R.15a.3.E.h2w19] on the one uncut line). -/
theorem norm_div_feynmanDenom_le (left : Bool) (x η : ℝ) :
    ‖(x : ℂ) / Model.SM.feynmanDenom left (x : ℂ) η‖ ≤ 1 := by
  rw [norm_div]
  rcases eq_or_ne (Model.SM.feynmanDenom left (x : ℂ) η) 0 with h | h
  · simp [h]
  · refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    have hre : (Model.SM.feynmanDenom left (x : ℂ) η).re = x := by
      simp [Model.SM.feynmanDenom]
    calc ‖(x : ℂ)‖ = |(Model.SM.feynmanDenom left (x : ℂ) η).re| := by
          rw [hre, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := Complex.abs_re_le_norm _

/-- **[R.15a.3.E.h2w21] The propagator ratio tends to `1` off `x = 0`:** `x/(x ± iη) → 1` as
`η → 0⁺` for `x ≠ 0`. -/
theorem tendsto_div_feynmanDenom (left : Bool) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun η : ℝ => (x : ℂ) / Model.SM.feynmanDenom left (x : ℂ) η) (𝓝[>] (0 : ℝ))
      (𝓝 1) := by
  have hc : Continuous fun η : ℝ => Model.SM.feynmanDenom left (x : ℂ) η := by
    unfold Model.SM.feynmanDenom; fun_prop
  have h0 : Model.SM.feynmanDenom left (x : ℂ) 0 = x := by simp [Model.SM.feynmanDenom]
  have hD := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [h0] at hD
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h := (tendsto_const_nhds (x := (x : ℂ))).div hD hx'
  rw [div_self hx'] at h
  exact h

/-- **[R.15a.3.E.h2w22] `hex0` for one uncut propagator, given integrability** (B67, hex0 step
(3)): for a term without virtual free loops, if off `s = 0` the `ε = 0` pre-integrand at `η` is
`s/(s ± iη)` times the one at `η = 0` (one uncut line of virtuality `s`), `s` measurable with
null zero set, and the `η = 0` integrand is integrable on `ℓ × (free minus components)`, then
the `η → 0⁺` limit of the `ε = 0` tree integral exists and is the `η = 0` integral. -/
theorem tendsto_integral_termEvalDAt_of_one_denom {Γ : CutGraph nf} (t : Term Γ)
    (hv : ∀ j, virtFree t j = false) (μ : Measure (LoopMomenta Γ)) [SFinite μ] (left : Bool)
    (s : LoopMomenta Γ → (FreeLoop t → ℝ) → ℝ)
    (hs : Measurable fun z : LoopMomenta Γ × (FreeLoop t → ℝ) => s z.1 z.2)
    (hnull : ∀ᵐ z ∂(μ.prod volume), s z.1 z.2 ≠ 0)
    (hscale : ∀ ℓ m η, 0 < η → s ℓ m ≠ 0 →
      preIntegrandD t ⟨0, (hardMap t 0 0 ℓ m).1, 0, true⟩ η 4 =
        (s ℓ m : ℂ) / Model.SM.feynmanDenom left (s ℓ m : ℂ) η *
          preIntegrandD t ⟨0, (hardMap t 0 0 ℓ m).1, 0, true⟩ 0 4)
    (hint : Integrable (fun z : LoopMomenta Γ × (FreeLoop t → ℝ) => (cutJac t z.1 : ℂ) *
      (((hardMap t 0 0 z.1 z.2).2 : ℂ) *
        preIntegrandD t ⟨0, (hardMap t 0 0 z.1 z.2).1, 0, true⟩ 0 4)) (μ.prod volume)) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt t false 0 0 ℓ η 0 ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ℓ, termEvalDAt t false 0 0 ℓ 0 0 ∂μ)) := by
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹
  have he : ∀ η ℓ, termEvalDAt t false 0 0 ℓ η 0 = ∫ m : FreeLoop t → ℝ,
      K * (cutJac t ℓ : ℂ) * (((hardMap t 0 0 ℓ m).2 : ℂ) *
        preIntegrandD t ⟨0, (hardMap t 0 0 ℓ m).1, 0, true⟩ η 4) := by
    intro η ℓ
    rw [termEvalDAt_of_virtFree t false 0 0 ℓ η 0 hv, integral_const_mul]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, sub_zero, K]
  simp_rw [he]
  refine tendsto_iterated_integral_of_bounded_factor
    (fun η z => K * (cutJac t z.1 : ℂ) * (((hardMap t 0 0 z.1 z.2).2 : ℂ) *
      preIntegrandD t ⟨0, (hardMap t 0 0 z.1 z.2).1, 0, true⟩ η 4))
    (fun z => K * (cutJac t z.1 : ℂ) * (((hardMap t 0 0 z.1 z.2).2 : ℂ) *
      preIntegrandD t ⟨0, (hardMap t 0 0 z.1 z.2).1, 0, true⟩ 0 4))
    (fun η z => (s z.1 z.2 : ℂ) / Model.SM.feynmanDenom left (s z.1 z.2 : ℂ) η)
    ?_ ?_ ?_ ?_ ?_
  · simpa only [mul_assoc] using hint.const_mul K
  · filter_upwards [hnull] with z hz η hη
    rw [hscale z.1 z.2 η hη hz]
    ring
  · intro η _
    have : Measurable fun z : LoopMomenta Γ × (FreeLoop t → ℝ) =>
        (s z.1 z.2 : ℂ) / Model.SM.feynmanDenom left (s z.1 z.2 : ℂ) η := by
      unfold Model.SM.feynmanDenom
      have hs' := Complex.measurable_ofReal.comp hs
      exact hs'.div (hs'.add measurable_const)
    exact this.aestronglyMeasurable
  · exact fun η _ => Eventually.of_forall fun z => norm_div_feynmanDenom_le left _ η
  · filter_upwards [hnull] with z hz
    exact tendsto_div_feynmanDenom left hz

end DISFact.CtGraphs
