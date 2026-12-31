import DISFact.Assembly.UVCatEarsRelabelPre
import DISFact.Graphs.FermionOrder

/-!
# The target factor does not depend on the labelling (Q-IDFERM (a))

[GE.E11u]: at every arity, without the hypothesis that the legs have distinct keys
(`targetFactor_unrelabel_of_keys` [R.15a.3.E.h2p12]).
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E11u]** With B184 sorting every target list, completeness
of the open quark chains suffices at any arity. -/
theorem targetFactor_unrelabel_of_complete_all (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (vT : Fin Γ.g.nV)
    (hc : LegChainsComplete vT) :
    targetFactor (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (σV vT) = targetFactor (Term.base k R.unrelabel) σ L vT := by
  have sorted {G : CutGraph nf} (t : Term G) (v : Fin G.g.nV) :
      (targetFactorEdges t v).Perm (hList G v) ∧ (targetFactorEdges t v).Pairwise
        fun a b => targetLegOrderKey (Γ := G) a ≤ targetLegOrderKey b := by
    rw [targetFactorEdges_sort]
    refine ⟨List.mergeSort_perm _ _, ?_⟩
    refine (List.pairwise_mergeSort ?_ ?_ _).imp fun h => of_decide_eq_true h
    · intro a b c
      simp only [decide_eq_true_eq]
      exact le_trans
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  have hp := hList_relabel_perm Γ σV σH vT
  obtain ⟨p1, s1⟩ := sorted (Term.base k R.unrelabel) vT
  obtain ⟨p2, s2⟩ := sorted (Term.base k R) (σV vT)
  obtain ⟨l, hl⟩ : ∃ l : List (Fin Γ.g.nH), targetFactorEdges (Term.base k R) (σV vT) = l.map σH :=
    ⟨(targetFactorEdges (Term.base k R) (σV vT)).map σH.symm, by
      refine (List.map_id _).symm.trans ((List.map_congr_left fun x _ => ?_).trans List.map_map.symm)
      exact (σH.apply_symm_apply x).symm⟩
  have p3 : l.Perm (hList Γ vT) :=
    (List.map_perm_map_iff σH.injective).mp ((List.Perm.of_eq hl.symm).trans (p2.trans hp))
  have s3 : l.Pairwise fun a b => targetLegOrderKey (Γ := Γ) a ≤ targetLegOrderKey b := by
    rw [hl] at s2
    refine (List.pairwise_map.mp s2).imp fun {a b} h => ?_
    rwa [targetLegOrderKey_relabel, targetLegOrderKey_relabel] at h
  have key := eq_of_sorted_perm (targetLegOrderKey (Γ := Γ))
    (fun hs => (-1 : ℂ) ^ chainCrossings hs (legChains vT) *
      targetFactorOn (Term.base k R.unrelabel) σ L hs) (hList Γ vT)
    (fun l₁ l₂ a b h he => signedTargetFactorOn_swap _ σ L hc l₁ l₂ a b h he)
    l _ [] (p3.trans p1.symm) s3 s1 p3
  unfold targetFactor fermionOrderSign
  rw [hl]
  erw [targetFactorOn_base_unrelabel_map k R σ L l,
    chainCrossings_perm _ (legChains_relabel_perm σV σH vT)]
  refine Eq.trans ?_ key
  exact congrArg (fun n => (-1 : ℂ) ^ n * _) (chainCrossings_map σH σH.injective l (legChains vT))

/-- **[GE.E11u] The target factor of a base term does not depend on the labelling** (Q-IDFERM (a)):
for a target with
three or more legs whose quark legs are covered by the open chains [GE.E11s], at the transported
assignment. Two legs may have
the same key [GE.E11] (compare `targetFactor_unrelabel_of_keys` [R.15a.3.E.h2p12]). -/
theorem targetFactor_unrelabel_of_complete (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (vT : Fin Γ.g.nV)
    (hlen : 3 ≤ (hList Γ vT).length) (hc : LegChainsComplete vT) :
    targetFactor (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (σV vT) = targetFactor (Term.base k R.unrelabel) σ L vT :=
  targetFactor_unrelabel_of_complete_all σV σH k R σ L vT hc

end DISFact.GE
