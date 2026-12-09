import DISFact.Graphs.PartonicEval

/-! # Closed fermion chains with gluon target legs

B56 and B57 use the physical block of the external gluon density to compare the
hadronic and partonic fusion pre-integrands at four dimensions.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.cl1]** The hadronic and partonic evaluators traverse the fusion fermion
cycle in the same order. -/
theorem closedDISCycle_eq_fusionCycle (Γ : CutGraph nf) :
    closedDISCycle Γ = PartonicEval.fusionCycle Γ := rfl

/-- **[GE.15.cl2]** With the physical gluon density inserted into the target
amplitude and matched light-front momenta, the closed DIS fallback gives [G.37.E20] at
`d = 4`. The partonic radius is placed along the first physical transverse axis. At
four dimensions the density has weight `1/16` for each diagonal transverse and colour slot.
TODO (B62): prove the physical-basis contraction. -/
theorem preIntegrandD_fusion_four (t : Term Γ) (H K : HardSplit Γ) (vT : Fin Γ.g.nV)
    (l r : Fin Γ.g.nH) (η : ℝ)
    (hpdf : t.kin.pdf = none) (hopen : openChain t = none)
    (hmulti : openChains t = none) (hpair : t.pairProj = [])
    (hlegs : closedTargetLegs t = some (vT, l, r)) (hphysical : H.lsq = 0)
    (hkin : H.loops = fun j =>
      ⟨(K.loops j).plus, (K.loops j).minus,
        (K.dir j : ℝ) • EuclideanSpace.single 0 (Real.sqrt (-K.lsq))⟩)
    (hdensity : ∀ (σ : Assign Γ) (μ ν : Fin 4),
      targetFactor t (closedTargetSpins σ l r μ ν) H.loops vT =
        if adjOf (Γ.g.field l) (σ l).2 = adjOf (Γ.g.field r) (σ r).2 ∧
            μ = ν ∧ (μ = 1 ∨ μ = 2) then (1 / 16 : ℂ) else 0) :
    preIntegrandD t H η 4 = PartonicEval.fusionPreIntegrand t K t.kin.T.P t.kin.q l r η 4 := by
  calc
    _ = closedPreIntegrandD t H η 4 := by
      simp [preIntegrandD, hpdf, hopen, preIntegrandMCD, hmulti, hpair]
    _ = _ := by
      unfold closedPreIntegrandD PartonicEval.fusionPreIntegrand
      simp only [hlegs, hpdf, closedDISCycle_eq_fusionCycle]
      cases hcycle : PartonicEval.fusionCycle Γ with
      | none => simp [hcycle]
      | some _ => sorry

end DISFact.GE
