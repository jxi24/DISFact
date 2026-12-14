import DISFact.Assembly.CtHandbagRelabel
import DISFact.Graphs.TreePdfCollins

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


/-- **[R.15a.3.p2i.h7]** For a target with two legs, one attached on each side of the cut, the
target legs [GE.E11] read left before right (B66 (A)), and those of a labelling are the images of
the original ones. -/
theorem targetFactorEdges_relabel_two (t : Term Γ) (t' : Term (Γ.relabel σV σH))
    (vT : Fin Γ.g.nV) {a c : Fin Γ.g.nH} (hp : (hList Γ vT).Perm [a, c])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hc : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    targetFactorEdges t vT = [a, c] ∧ targetFactorEdges t' (σV vT) = [σH a, σH c] := by
  have hl : (hList Γ vT).length = 2 := by simpa using hp.length_eq
  have hp' : (hList (Γ.relabel σV σH) (σV vT)).Perm [σH a, σH c] :=
    (hList_relabel_perm Γ σV σH vT).trans (hp.map σH)
  have hl' : (hList (Γ.relabel σV σH) (σV vT)).length = 2 := by rw [hp'.length_eq]; rfl
  constructor
  · simp only [targetFactorEdges, hl, beq_self_eq_true, Bool.or_true, if_true]
    exact filter_append_of_perm_pair hp _ ha hc
  · simp only [targetFactorEdges, hl', beq_self_eq_true, Bool.or_true, if_true]
    refine filter_append_of_perm_pair hp' _ ?_ ?_
    · erw [relabel_pair, relabel_vtx, relabel_side]; exact ha
    · erw [relabel_pair, relabel_vtx, relabel_side]; exact hc

/-- **[R.15a.3.p2i.h8]** The target factor [GE.E11] of a relabelled base term at the transported
assignment equals that of the pulled-back routing, for a target with one leg on each side of the
cut (B66 (A)). -/
theorem targetFactor_unrelabel_two (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (vT : Fin Γ.g.nV) {a c : Fin Γ.g.nH}
    (hp : (hList Γ vT).Perm [a, c])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hc : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    targetFactor (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (σV vT) = targetFactor (Term.base k R.unrelabel) σ L vT := by
  obtain ⟨h1, h2⟩ :=
    targetFactorEdges_relabel_two (Term.base k R.unrelabel) (Term.base k R) vT hp ha hc
  have key : ∀ (x0 x1 : Fin Γ.g.nH) (s0 s1 : Bool) (m : Fin 2 → LC), x0 = a → x1 = c →
      s0 = Γ.side (Γ.g.vtx (Γ.g.pair a)) → s1 = Γ.side (Γ.g.vtx (Γ.g.pair c)) →
      m = ![if Γ.side (Γ.g.vtx (Γ.g.pair a)) then (Term.base k R.unrelabel).vertexMom a L
            else lcNeg ((Term.base k R.unrelabel).vertexMom a L),
          if Γ.side (Γ.g.vtx (Γ.g.pair c)) then (Term.base k R.unrelabel).vertexMom c L
            else lcNeg ((Term.base k R.unrelabel).vertexMom c L)] →
      k.T.amp [(Γ.g.field x0, s0), (Γ.g.field x1, s1)] m
        (Fin.cons (σ x0).1 (Fin.cons (σ x1).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ x0).2) (Fin.cons (toColorIdx _ (σ x1).2) finZeroElim)) =
      targetFactorOn (Term.base k R.unrelabel) σ L [a, c] := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl
    exact (targetFactorOn_pair k R.unrelabel σ _ _ _).symm
  have hm : ∀ h, (Term.base k R).vertexMom (σH h) L =
      (Term.base k R.unrelabel).vertexMom h L := fun h => by
    simp only [Term.vertexMom, Term.base, MomSub.id_apply]
    exact (congrArg (lineMomentum R.unrelabel k.q h) (MomSub.id_apply (Γ := Γ) L)).symm
  have hs : ∀ h, (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx
      ((Γ.relabel σV σH).g.pair (σH h))) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := fun h => by
    erw [relabel_pair, relabel_vtx, relabel_side]
  unfold targetFactor
  rw [h1, h2]
  refine (targetFactorOn_pair k R _ L _ _).trans ?_
  refine key _ _ _ _ _ (σH.symm_apply_apply a) (σH.symm_apply_apply c) (hs a) (hs c) ?_
  funext j
  fin_cases j
  · show (if _ then _ else _) = (if _ then _ else _)
    erw [hs a, hm a]
  · show (if _ then _ else _) = (if _ then _ else _)
    erw [hs c, hm c]

end DISFact.GE
