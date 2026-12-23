import DISFact.Assembly.UVCatEarsFreeLoop
import DISFact.Assembly.UVCatEarsCtFGEta
import DISFact.Assembly.DimRegTreeLimit

/-!
# [R.15a.3.E.h2x7a]–[R.15a.3.E.h2x7f] The two sets of light-front variables without cut lines (B67, B99)

A graph without cut lines [GE.E14f] and without virtual free loops (every loop runs through the target)
has only target-leg loops. The dim-reg value [GE.E29] is the integral over `ℓ⁻` at fixed `(ℓ⁺, ℓ_T)`, the
four-dimensional value [GE.E15] the one over `ℓ⁺` at fixed `(ℓ⁻, ℓ_T)`. There is no Jacobian: if the
pre-integrand is integrable over all loop components, the two integrals agree by Fubini.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.E.h2x7a]** Exchange of the light-front component of the coordinates with the free one:
`((aⱼ, vⱼ)ⱼ, (mⱼ)ⱼ) ↦ ((mⱼ, vⱼ)ⱼ, (aⱼ)ⱼ)` preserves the Lebesgue measure. -/
theorem measurePreserving_swapLoops (ι : Type*) [Fintype ι] :
    MeasurePreserving (fun z : (ι → LF.Momentum) × (ι → ℝ) =>
      ((fun j => ((z.2 j, (z.1 j).2) : LF.Momentum)), fun j => (z.1 j).1))
      (volume.prod volume) (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow LF.Momentum ℝ ι)
      volume (volume.prod volume) :=
    measurePreserving_arrowProdEquivProdArrow LF.Momentum ℝ ι (fun _ => volume) fun _ => volume
  have h2 : MeasurePreserving
      (fun p : LF.Momentum × ℝ => (((p.2, p.1.2) : LF.Momentum), p.1.1)) volume volume := by
    have a1 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ ≃ᵐ _)
        volume volume := volume_preserving_prodAssoc
    have a2 : MeasurePreserving
        (Prod.swap : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) → (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ)
        volume volume := Measure.measurePreserving_swap
    have a3 : MeasurePreserving (Prod.map (Prod.swap : EuclideanSpace ℝ (Fin 2) × ℝ → _)
        (id : ℝ → ℝ)) volume volume :=
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod (MeasurePreserving.id volume)
    exact a3.comp (a2.comp a1)
  exact (h1.comp (volume_preserving_pi fun _ : ι => h2)).comp h1.symm

/-- **[R.15a.3.E.h2x7b]** Fubini in the two sets of variables ([R.15a.3.E.h2x7a]): for a function `F`
integrable over all loop components, the integrals over `m` at fixed coordinates, with `m` as the minus
or as the plus components, are both integrable and have the same integral. -/
theorem integral_swapLoops {ι : Type*} [Fintype ι] {F : (ι → LC) → ℂ}
    (hF : Integrable (fun z : (ι → LF.Momentum) × (ι → ℝ) =>
      F fun j => ⟨(z.1 j).1, z.2 j, (z.1 j).2⟩) (volume.prod volume)) :
    Integrable (fun ℓ : ι → LF.Momentum => ∫ m : ι → ℝ, F fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩) ∧
      ∫ ℓ : ι → LF.Momentum, ∫ m : ι → ℝ, F (fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩) =
        ∫ ℓ : ι → LF.Momentum, ∫ m : ι → ℝ, F fun j => ⟨(ℓ j).1, m j, (ℓ j).2⟩ := by
  have hs := measurePreserving_swapLoops ι
  have hF' : Integrable (fun z : (ι → LF.Momentum) × (ι → ℝ) =>
      F fun j => ⟨z.2 j, (z.1 j).1, (z.1 j).2⟩) (volume.prod volume) :=
    hs.integrable_comp_of_integrable hF
  refine ⟨hF'.integral_prod_left, ?_⟩
  refine (integral_prod _ hF').symm.trans (Eq.trans ?_ (integral_prod _ hF))
  have hm := hF.aestronglyMeasurable
  rw [← hs.map_eq] at hm
  have h := integral_map hs.measurable.aemeasurable hm
  rw [hs.map_eq] at h
  exact h.symm

variable {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2x7c]** Full loop momenta from the coordinates `(ℓ⁻, ℓ_T)` and all plus components
(the counterpart of [R.15a.3.E.h2o15] `freeAll` for [GE.E15]). -/
def freeAllMinus (ℓ : LoopMomenta Γ) (m : Fin Γ.g.loops → ℝ) : FullLoop Γ :=
  fun j => ⟨m j, (ℓ j).1, (ℓ j).2⟩

/-- **[R.15a.3.E.h2x7d] The value [GE.E15] of a base term without cut lines** and without virtual free
loops: the integral of the pre-integrand over the plus components (cf. [R.15a.3.E.h2o15]). -/
theorem termEvalAt_base_of_noCut (k : Kin nf) (R : MomentumRouting Γ)
    (hc : cutReps (Γ := Γ) = []) (hv : ∀ j, virtFree (Term.base k R) j = false)
    (ℓ : LoopMomenta Γ) (η : ℝ) :
    termEvalAt (Term.base k R) ℓ η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      ∫ m : Fin Γ.g.loops → ℝ, preIntegrand (Term.base k R) (freeAllMinus ℓ m) η := by
  haveI : IsEmpty (Fin (cutReps (Γ := Γ)).length) := by rw [hc, List.length_nil]; infer_instance
  have hs : solveLoops (Term.base k R) = [] := by simp [solveLoops_of_noCut _ hc]
  have hcl : ∀ j, cutLoop (Term.base k R) j = false := fun j => by simp [cutLoop, hs]
  have hJ : cutJacMinus (Term.base k R) ℓ = 1 := by
    simp [cutJacMinus, Matrix.det_isEmpty]
  rw [termEvalAt, LF.minusValue_of_forall_false _ hv, hJ]
  simp only [hardMapMinus_of_none (Term.base k R) rfl, mul_one, Complex.ofReal_one, one_mul]
  congr 1
  let e : FreeLoop (Term.base k R) ≃ Fin Γ.g.loops := Equiv.subtypeUnivEquiv hcl
  have hmp := volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  refine (integral_congr_ae (ae_of_all _ fun m => ?_)).trans
    (hmp.integral_comp' (fun m : Fin Γ.g.loops → ℝ =>
      preIntegrand (Term.base k R) (freeAllMinus ℓ m) η))
  refine congrArg (fun L => preIntegrand (Term.base k R) L η) (funext fun j => ?_)
  simp only [assembleMinusD, freeAllMinus, hcl j, Bool.false_eq_true, dite_false]
  rfl

/-- **[R.15a.3.E.h2x7e] Change of variables without cut lines** (B99 (A), 4-d side; every line on the
target, so no `η`): if the `d = 4` pre-integrand is integrable over all loop components, the value
[GE.E15] in `(ℓ⁻, ℓ_T)` is integrable and has the same integral as [GE.E29] at `ε = 0`, which is the
value [GE.E15p] in `(ℓ⁺, ℓ_T)` ([R.15c.1.h85]). -/
theorem integral_limUnder_termEvalAt_of_noCut (k : Kin nf) (R : MomentumRouting Γ)
    (hpdf : k.pdf = none)
    (htgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target)
    (hggg : ∀ v, Γ.g.kind v ≠ .ggg) (hc : cutReps (Γ := Γ) = [])
    (hv : ∀ j, virtFree (Term.base k R) j = false)
    (hb : ∀ (L : FullLoop Γ) (η : ℝ),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η 4 = preIntegrand (Term.base k R) L η)
    (hI : Integrable (fun z : LoopMomenta Γ × (Fin Γ.g.loops → ℝ) =>
      preIntegrandD (Term.base k R) ⟨0, freeAll z.1 z.2, 0, true⟩ 0 4) (volume.prod volume)) :
    Integrable (fun ℓ : LoopMomenta Γ =>
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => termEvalAt (Term.base k R) ℓ η) ∧
      ∫ ℓ : LoopMomenta Γ,
          limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt (Term.base k R) ℓ η) =
        ∫ ℓ : LoopMomenta Γ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 := by
  have h1 : ∀ ℓ : LoopMomenta Γ,
      limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt (Term.base k R) ℓ η) =
        ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ∫ m : Fin Γ.g.loops → ℝ,
          preIntegrandD (Term.base k R) ⟨0, freeAllMinus ℓ m, 0, true⟩ 0 4 := fun ℓ => by
    have he : (fun η : ℝ => termEvalAt (Term.base k R) ℓ η) = fun _ =>
        ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ∫ m : Fin Γ.g.loops → ℝ,
          preIntegrandD (Term.base k R) ⟨0, freeAllMinus ℓ m, 0, true⟩ 0 4 := by
      funext η
      rw [termEvalAt_base_of_noCut k R hc hv ℓ η]
      refine congrArg _ (integral_congr_ae (Eventually.of_forall fun m => ?_))
      exact (hb _ η).symm.trans
        (preIntegrandD_eta_indep_of_tgtAdj (Term.base k R) hpdf htgt hggg _ η 0 4)
    rw [he]
    exact tendsto_const_nhds.limUnder_eq
  have h2 : ∀ ℓ : LoopMomenta Γ, termEvalDAt (Term.base k R) false 0 0 ℓ 0 0 =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * ∫ m : Fin Γ.g.loops → ℝ,
        preIntegrandD (Term.base k R) ⟨0, freeAll ℓ m, 0, true⟩ 0 4 := fun ℓ => by
    have h := termEvalDAt_base_of_noCut k R hc hv ℓ 0 0
    rwa [mul_zero, sub_zero] at h
  obtain ⟨hi, he⟩ := integral_swapLoops
    (F := fun L : FullLoop Γ => preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ 0 4) hI
  simp_rw [h1, h2]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul]
  exact congrArg _ he

end DISFact.CtGraphs
