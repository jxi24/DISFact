import DISFact.Assembly.UVCatEarsCtFGHintMeas

/-!
# [R.15a.3.E.h2y21] The blob at fixed `(k⁻, k_T)` is integrable in the plus components (N1c-η)

[R.15a.3.E.h2y19] and [R.15a.3.E.h2y20] need the blob `w` integrable in the plus components `(k⁺, k'⁺)` of
the target legs at almost every outer point `(k⁻, k_T, k'⁻, k'_T)`. This is Fubini applied to the joint
integrability [R.15a.3.E.h2w74].
-/

namespace DISFact.CtGraphs

open MeasureTheory

/-- **[R.15a.3.E.h2y21a]** Exchange of the middle factors of `(A × C) × (B × D)`. -/
theorem measurePreserving_prodComm4 {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    (τ : Measure D) [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun p : (A × C) × (B × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ.prod ρ).prod (ν.prod τ)) ((μ.prod ν).prod (ρ.prod τ)) := by
  have h1 := measurePreserving_prodAssoc μ ρ (ν.prod τ)
  have h2 := (measurePreserving_prodAssoc ρ ν τ).symm
  have h3 := (Measure.measurePreserving_swap (μ := ρ) (ν := ν)).prod (MeasurePreserving.id τ)
  have h4 := measurePreserving_prodAssoc ν ρ τ
  have h5 := (MeasurePreserving.id μ).prod (h4.comp (h3.comp h2))
  have h6 := (measurePreserving_prodAssoc μ ν (ρ.prod τ)).symm
  exact h6.comp (h5.comp h1)

/-- **[R.15a.3.E.h2y21a]** Fubini slice: a function integrable on `(A × B) × (C × D)` is integrable in
`(a, c)` for almost every `(b, d)`. -/
theorem ae_integrable_slice {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] {μ : Measure A} {ν : Measure B} {ρ : Measure C}
    {τ : Measure D} [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite τ] {f : (A × B) × (C × D) → ℂ}
    (hf : Integrable f ((μ.prod ν).prod (ρ.prod τ))) :
    ∀ᵐ z ∂(ν.prod τ), Integrable (fun a : A × C => f ((a.1, z.1), (a.2, z.2))) (μ.prod ρ) := by
  have h := (measurePreserving_prodComm4 μ ν ρ τ).integrable_comp_of_integrable hf
  exact h.prod_left_ae

/-- **[R.15a.3.E.h2y21] The blob is integrable in the plus components** at almost every
`(k⁻, k_T, k'⁻, k'_T)`, under the hypotheses of [R.15a.3.E.h2w74] ([H3] `decay`, `leg_support`;
`q⁺ ≠ 0`). -/
theorem ae_integrable_amp_plus {nf : ℕ} {T : TargetSubgraph nf} (hT : T.CollinearScaling)
    (legs : List (FieldKind nf × Bool))
    (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx)
    (g : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) → Fin legs.length → LC)
    (hp : ∀ j, Continuous fun z => (g z j).plus) (hm : ∀ j, Continuous fun z => (g z j).minus)
    (hv : ∀ j, Continuous fun z => (g z j).perp)
    (y y' : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) (hy : y.1 ≠ 0) (hy' : y'.1 ≠ 0) (π : Fin legs.length ≃ Fin 4)
    (hgp : ∀ z j, |(g z j).plus| = |(twoLoopLeg y y' (π j) z).1|)
    (hgw : ∀ z j, legW T.m ((g z j).plus, ((g z j).minus, (g z j).perp)) =
      legW T.m (twoLoopLeg y y' (π j) z))
    (htot : ∀ᵐ z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), ∑ j with (legs.get j).2 = true, (g z j).plus ≠ T.Pplus) :
    ∀ᵐ z : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2)),
      Integrable fun a : ℝ × ℝ => T.amp legs (g ((a.1, z.1), (a.2, z.2))) spins colors :=
  ae_integrable_slice (integrable_amp_twoLoop hT legs spins colors g hp hm hv y y' hy hy' π hgp hgw
    htot)

end DISFact.CtGraphs
