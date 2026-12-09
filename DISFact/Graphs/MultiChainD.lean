import DISFact.Graphs.PairChainD

/-!
# Several open quark chains in the `d`-dimensional evaluator (B60 option (a), Q-B60-4q (b))

The project lead decided on 2026-12-08 (B60 option (a)) to extend [GE.15] so that the
`d`-dimensional value covers the same graphs as the four-dimensional [GE.14], and on 2026-12-09
(Q-B60-4q (b)) to sum the photon index that joins two different open chains over four dimensions.
The definitions [GE.E24n]–[GE.E24t], [GE.E26b] live in `GraphExpr.lean` (they precede [GE.E26]).
This file has their lemmas:
* [GE.15.mc1]: where [GE.E24] has a chain, [GE.E26] is unchanged; elsewhere it is [GE.E26b];
* [GE.15.mc2]–[GE.15.mc4]: ghost vertices and pair projections are outside the scope of [GE.E24n]
  (so the proved zero lemma [GE.CZ4] keeps its statement). Since B61 (a) (project lead,
  2026-12-09) the fallback of [GE.E26b] is the pair-projected pre-integrand [GE.E26c]
  (`PairChainD.lean`); the former [GE.15.mc5] (value `0` on pair-projected terms) no longer holds
  and was removed;
* [GE.15.mc6]: with one chain carrying both photon vertices and all inner gluon lines, the
  several-chain amplitude [GE.E24t] is the single-chain entry of [GE.E26].
The checks on cat's ears and a `k = 1` two-chain graph are in `MultiChainDExamples.lean`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.mc1]** On a DIS term outside the single-chain scope [GE.E24], the pre-integrand
[GE.E26] is the several-chain pre-integrand [GE.E26b]. -/
theorem preIntegrandD_eq_preIntegrandMCD (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hc : openChain t = none) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandMCD t H η d := by
  simp [preIntegrandD, hpdf, hc]

/-- **[GE.15.mc2]** A term whose graph has a ghost vertex is outside the scope of [GE.E24n]. -/
theorem openChains_eq_none_of_ghost (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost) : openChains t = none := by
  unfold openChains
  split
  · rfl
  · rw [ite_eq_right_iff]
    intro h
    exfalso
    have hall := (Bool.and_eq_true _ _ ▸ h).2
    rw [List.all_eq_true] at hall
    have := hall v (List.mem_finRange v)
    simp [hv] at this

/-- **[GE.15.mc3]** A term with a pair projection is outside the scope of [GE.E24n]. -/
theorem openChains_of_pairProj_ne_nil (t : Term Γ) (h : t.pairProj ≠ []) :
    openChains t = none := by
  have he : t.pairProj.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
  unfold openChains
  split
  · rfl
  · simp [he]

/-- **[GE.15.mc4]** The several-chain pre-integrand [GE.E26b] vanishes for a ghost vertex. -/
theorem preIntegrandMCD_eq_zero_of_ghost (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    preIntegrandMCD t H η d = 0 := by
  have hg : (List.finRange Γ.g.nV).any (fun w => Γ.g.kind w == .ghost) = true :=
    List.any_eq_true.mpr ⟨v, List.mem_finRange _, by simp [hv]⟩
  simp [preIntegrandMCD, openChains_eq_none_of_ghost t v hv, closedPreIntegrandD,
    closedTargetLegs, hg,
    preIntegrandPPD_of_pairChain_none t (pairChain_eq_none_of_ghost t v hv)]

/-- **[GE.15.mc6]** Reduction to one chain: for a single chain `hs` that carries both photon
vertices and all inner gluon lines, the several-chain amplitude [GE.E24t] is the entry of
[GE.E26]'s single-chain matrix `−a M^{g} + b M^{PP}` ([GE.E24l]) at the target's Dirac indices. -/
theorem multiChainAmpD_single (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (σ : Assign Γ)
    (hg : chainGluonReps (Γ := Γ) hs = innerGluonReps (Γ := Γ))
    (hp : 2 ≤ photonCount (Γ := Γ) hs) {h0 hk : Fin Γ.g.nH}
    (h0e : hs.head? = some h0) (hke : hs.getLast? = some hk) :
    multiChainAmpD t H η d [hs] σ =
      ((-(photonSplit d t.kin.T.P t.kin.q t.kin.Q t.kin.i).1) •
          chainMatTD t H η d .metric hs (fun h => spin4 (Γ.g.field h) (σ h).1) +
        (photonSplit d t.kin.T.P t.kin.q t.kin.Q t.kin.i).2 •
          chainMatTD t H η d .momenta hs (fun h => spin4 (Γ.g.field h) (σ h).1))
        (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1) (spin4 (Γ.g.field h0) (σ h0).1) := by
  simp [multiChainAmpD, chainEntryD, chainMatMD, chainMatTD, hg, hp, h0e, hke]

end GE

end DISFact
