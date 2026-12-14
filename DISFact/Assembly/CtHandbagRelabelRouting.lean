import DISFact.Assembly.CtHandbagRelabel

/-!
# Routing data under relabelling ([R.15a.3.p2i])

The routing tests, bare coupling factor and plus pinning used by the dimensionally
regularized evaluator are invariant under relabelling.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2i.h3]** The on-shell insertion test is invariant under pullback of the routing. -/
theorem onShellInsertion_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) :
    onShellInsertion (Term.base k R) = onShellInsertion (Term.base k R.unrelabel) := by
  apply Bool.eq_iff_iff.mpr
  simp only [onShellInsertion, Term.base, Bool.and_eq_true, List.any_eq_true,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨h, ha, h', hb, hs⟩
    obtain ⟨a, rfl⟩ := σH.surjective h
    obtain ⟨b, rfl⟩ := σH.surjective h'
    refine ⟨a, ?_, b, ?_, ?_⟩
    · simpa only [isCut_relabel, relabel_pair, relabel_vtx, relabel_kind, relabel_field] using ha
    · simpa only [isCut_relabel, relabel_field] using hb
    · simpa only [relabel_pair, MomentumRouting.unrelabel] using! hs
  · rintro ⟨a, ha, b, hb, hs⟩
    refine ⟨σH a, ?_, σH b, ?_, ?_⟩
    · simpa only [isCut_relabel, relabel_pair, relabel_vtx, relabel_kind, relabel_field] using ha
    · simpa only [isCut_relabel, relabel_field] using hb
    · simpa only [relabel_pair, MomentumRouting.unrelabel] using! hs

/-- **[R.15a.3.p2i.h4]** The hard shape, including its distinguished coordinate in the one-hard-loop
case, is invariant under pullback of the routing. -/
theorem hardShape_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) :
    hardShape R = hardShape R.unrelabel := by
  have hr : (targetRows R).rank = (targetRows R.unrelabel).rank := by
    rw [targetRows_unrelabel]
    exact Matrix.rank_submatrix _ _ _
  have hf (c : Fin Γ.g.loops → ℤ) :
      ((List.finRange Γ.g.loops).find? fun j => c j != 0 && !eikCoord R j) =
        ((List.finRange Γ.g.loops).find? fun j => c j != 0 && !eikCoord R.unrelabel j) := by
    apply List.find?_congr
    intro j _
    rw [eikCoord_unrelabel]
  unfold hardShape
  rw [hardDirs_unrelabel, hr]
  rcases hardDirs R.unrelabel with _ | ⟨c, _ | _⟩
  · rfl
  · dsimp only
    erw [hf c]
    cases (List.finRange Γ.g.loops).find? (fun j => c j != 0 && !eikCoord R.unrelabel j) <;> rfl
  · rfl

/-- **[R.15a.3.p2i.h5]** Relabelling preserves the coupling factor of the bare dim-reg value. -/
theorem couplingFactor_relabel (μ : ℝ) (ε : ℂ) :
    FR.couplingFactor μ ε ((Γ.relabel σV σH).g.gPower -
      2 * ctOrderSum (Γ := Γ.relabel σV σH)) =
    FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) := by
  rw [CutGraph.gPower_relabel, ctOrderSum_relabel]

/-- **[R.15a.3.p2i.h6]** The pinned plus component agrees with that of the pulled-back routing. -/
theorem pinPlus_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) :
    pinPlus (Term.base k R) = pinPlus (Term.base k R.unrelabel) := by
  funext j
  have he := eikCoord_unrelabel R j
  obtain ⟨h, hh⟩ := σH.surjective (R.coord j)
  have hc : R.unrelabel.coord j = h := by
    change σH.symm (R.coord j) = h
    rw [← hh, Equiv.symm_apply_apply]
  have hq : R.unrelabel.qCoeff h = R.qCoeff (σH h) := rfl
  simp only [pinPlus, Term.base]
  cases k.pdf with
  | none => rfl
  | some p =>
    simp only [he, hc, ← hh, side_vtx_relabel, hq]


end DISFact.GE
