import DISFact.Graphs.PairFlow

/-!
# [GE.15.pf8] Antiquark targets: the target-line pre-integrand along the quark flow (B62, route (Q))

Antiquark analogue of [GE.15.pf6] (`preIntegrandPPT_of_not_antiquark`): for a single projection
`.quark hL hR` with `hL` an antiquark half-edge, [GE.E26d] contracts the hard matrix with the
fermion-flow orientation `.quark hR hL` of the projection ([GE.15.pf4a], Q-B61-antiq (a)).
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.pf8] Antiquark targets: [GE.E26d] along the quark flow** (antiquark analogue of
[GE.15.pf6]): for a single projection `.quark hL hR` with `hL` an antiquark half-edge, the
target-line pre-integrand is the body of [GE.E26d] with the projection read in fermion-flow
orientation `.quark hR hL`. -/
theorem preIntegrandPPT_of_antiquark (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) (hL hR : Fin Γ.g.nH) (f : Fin nf)
    (hp : t.pairProj = [.quark hL hR]) (h : Γ.g.field hL = .antiquark f) :
    preIntegrandPPT t H η d hs vT =
      match hs.head?, hs.getLast? with
      | some h0, some hk =>
        let tE := t
        let t := t.factorTerm
        let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
        let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
        label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
            let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
            let M : Matrix (Fin 4) (Fin 4) ℂ :=
              (-ab.1) • pairHardMatD t H η d .metric hs μT +
                ab.2 • pairHardMatD t H η d .momenta hs μT
            colorFactorD t σ * targetFactor tE σ H.loops vT *
              ∑ u : Fin 4, ∑ v : Fin 4, M u v *
                pairSpinFactor tE H.loops η
                  (Function.update (Function.update μT hk u) (Γ.g.pair h0) v) (.quark hR hL)
      | _, _ => 0 := by
  unfold preIntegrandPPT
  rw [hp]
  cases hs.head? <;> cases hs.getLast? <;>
    simp only [pairFlow_quark_of_antiquark hL hR f h]

end GE

end DISFact
