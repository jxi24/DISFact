import DISFact.Assembly.HardKernelAntiRoute

/-!
# The branch of the one-loop value on the reversed graph (P4.h13.e)

The cut lines, the insertions on external and on cut lines, and the hard direction are the same for `Γ` and `Γ.rev` with the
same routing. So [G.37.E33] takes the same branch on both graphs.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.e1]** Equality of species is kept by the dual. -/
theorem beq_dual (a b : FieldKind nf) : (a.dual == b.dual) = (a == b) := by
  have hdd : ∀ k : FieldKind nf, k.dual.dual = k := fun k => by cases k <;> rfl
  refine Bool.eq_iff_iff.2 ?_
  simp only [beq_iff_eq]
  exact ⟨fun h => by rw [← hdd a, h, hdd], congrArg _⟩

/-- **[P4.h13.e1]** The Wilson line is its own dual. -/
theorem beq_dual_eikonal (a : FieldKind nf) : (a.dual == .eikonal) = (a == .eikonal) := beq_dual a .eikonal

/-- **[P4.h13.e1]** The Wilson line is its own dual. -/
theorem bne_dual_eikonal (a : FieldKind nf) : (a.dual != .eikonal) = (a != .eikonal) :=
  congrArg (!·) (beq_dual_eikonal a)

/-- **[P4.h13.e2]** The cut lines [GE.E14g] agree. -/
theorem cutReps_rev : cutReps (Γ := Γ.rev) = cutReps (Γ := Γ) := by
  refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).filter F) (funext fun h => ?_)
  exact congrArg (fun b => Canon.isCut Γ h && Γ.side (Γ.g.vtx h) && b) (bne_dual_eikonal (Γ.g.field h))

/-- **[P4.h13.e3]** Insertions on an external leg [G.37.E21] agree. -/
theorem externalInsertion_rev (R : MomentumRouting Γ) :
    PartonicEval.externalInsertion (revRouting R) = PartonicEval.externalInsertion R := by
  refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).any F) (funext fun h => ?_)
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl (bne_dual_eikonal (Γ.g.field h))) ?_
  refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).any F) (funext fun k => ?_)
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) rfl
  exact congrArg₂ (· || ·) (beq_dual (Γ.g.field h) (Γ.g.field k)) (beq_dual (Γ.g.field h) (Γ.g.field k).dual)

/-- **[P4.h13.e4]** Insertions on a cut line [GE.E27b] agree. -/
theorem onShellInsertion_rev {t : Term Γ} {t' : Term Γ.rev} (h : t'.route = revRouting t.route) :
    onShellInsertion t' = onShellInsertion t := by
  unfold onShellInsertion
  rw [h]
  refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).any F) (funext fun e => ?_)
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl (bne_dual_eikonal (Γ.g.field e))) ?_
  refine congrArg (fun F : Fin Γ.g.nH → Bool => (List.finRange Γ.g.nH).any F) (funext fun k => ?_)
  exact congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl (bne_dual_eikonal (Γ.g.field k))) rfl

/-- **[P4.h13.e5]** The eikonal-cut coordinates [GE.E8c] agree. -/
theorem eikCoord_rev (R : MomentumRouting Γ) (j : Fin Γ.g.loops) : eikCoord (revRouting R) j = eikCoord R j := by
  exact congrArg (fun b => Canon.isCut Γ (R.coord j) && b) (beq_dual_eikonal (Γ.g.field (R.coord j)))

/-- **[P4.h13.e6]** The hard direction [GE.E27g] is the same. -/
theorem hardShape_rev (R : MomentumRouting Γ) : hardShape (revRouting R) = hardShape R := by
  have hd : hardDirs (revRouting R) = hardDirs R := rfl
  have he : eikCoord (revRouting R) = eikCoord R := funext (eikCoord_rev R)
  have hc : tgtCarriesLoop (revRouting R) = tgtCarriesLoop R := rfl
  have hr : targetRows (revRouting R) = targetRows R := rfl
  unfold hardShape
  rw [hd, he, hc, hr]
  rcases hardDirs R with _ | ⟨c, _ | ⟨c', L⟩⟩
  · rfl
  · dsimp only
    cases hX : ((List.finRange Γ.g.loops).find? fun k => c k != 0 && eikCoord R k && tgtCarriesLoop R).or
        ((List.finRange Γ.g.loops).find? fun k => c k != 0 && !eikCoord R k) with
    | none =>
      have hX' : ((List.finRange Γ.rev.g.loops).find? fun k => c k != 0 && eikCoord R k && tgtCarriesLoop R).or
          ((List.finRange Γ.rev.g.loops).find? fun k => c k != 0 && !eikCoord R k) = none := hX
      erw [hX']
      rfl
    | some j =>
      have hX' : ((List.finRange Γ.rev.g.loops).find? fun k => c k != 0 && eikCoord R k && tgtCarriesLoop R).or
          ((List.finRange Γ.rev.g.loops).find? fun k => c k != 0 && !eikCoord R k) = some j := hX
      erw [hX']
      rfl
  · rfl

end DISFact.GE
