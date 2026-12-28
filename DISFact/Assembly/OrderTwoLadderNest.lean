import DISFact.Assembly.OrderTwoLadderDisPoint

/-!
# [B137.chk] The nested ladder term is in the scope of the `d`-dimensional evaluator

The term of `T_{T} T_{T,x,y}` on the quark ladder carries two pair projections since B137 (A) ([RG.11.d7]). The
`d`-dimensional pre-integrand evaluates it with the two-cut branch [GE.E26e], and the closed-label test [GE.E24z3] of this
branch holds. So the value is not `0` for lack of support.
-/

namespace DISFact

namespace OrderTwo

open CutGraph DISFact.GE CtGraphs Chain

variable {nf : ℕ} {f : Fin nf} {anti : Bool}

/-- **[B137.chk.d1]** The term of `T_{T} T_{T,x,y}` on the representative of the ladder. -/
noncomputable def nestTerm (K : Kin nf) (R : MomentumRouting (ladderRep f anti)) : Term (ladderRep f anti) :=
  quarkRegionTerm (Γ := ladderRep f anti) ({0} : Finset (Fin 5)) (0 : Fin 12) (1 : Fin 12) (topTerm K R)

/-- **[B137.chk.h1]** The nested term carries the pair of `{T}` and the pair of `{T, x, y}`. -/
theorem nestTerm_pairProj (K : Kin nf) (R : MomentumRouting (ladderRep f anti)) :
    (nestTerm K R).pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] := by
  have h : (topTerm K R).pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] := rfl
  exact (addPair_of_disjoint _ ((overlapsPair_of_single _ h).trans (by cases anti <;> rfl))).trans
    (congrArg (List.cons _) h)

/-- **[B137.chk.h2]** The two pairs cut the chain at the nested positions `(0, 4)` and `(1, 3)`. -/
theorem ladder_pairCuts_two (f : Fin nf) (anti : Bool) :
    pairOnTargets (Γ := ladderRep f anti) (ladderChain anti)
        [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] = false ∧
      pairCuts (Γ := ladderRep f anti) (ladderChain anti)
        [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] = some [(0, 4), (1, 3)] := by
  refine ⟨rfl, ?_⟩
  change pairCuts (Γ := ladderLit f anti) (ladderChain anti) [.quark 0 1, .quark 6 10] = _
  cases anti <;> simp (config := {decide := true}) [ladderChain, pairCuts, pairPos, pairFlow,
    pairPosAt, pairNested, repField, FieldKind.dual, List.mapM_cons]

/-- **[B137.chk.h3]** A quark line without insertion and residue rule is `1` or a slashed momentum. -/
theorem quarkLineD_shape {Γ : CutGraph nf} (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH) :
    (∃ a, quarkLineD t H η ho = [(a, [])]) ∨ ∃ a b v, quarkLineD t H η ho = [(a, [.vec v]), (b, [.lT])] := by
  unfold quarkLineD
  dsimp only
  rw [hins, hins, hres, show matLine 1 = fone from ite_eq_left rfl, (fone_fmul_fmul_fone _).1, (fone_fmul_fmul_fone _).2]
  split_ifs
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩

/-- **[B137.chk.h3a]** The pieces [GE.E24z2] of a chain of five lines cut at the positions `(0, 4)` and `(1, 3)`. -/
theorem pairPieceLines_five_two {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (h0 h1 h2 h3 h4 : Fin Γ.g.nH) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    let V := fun ho => vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho
    let L := quarkLineD t H η
    pairPieceLines t H η pm [h0, h1, h2, h3, h4] [(0, 4), (1, 3)] ch =
      [fmul (V h3) (fmul (L h2) (V h2)), fmul (fmul (V h4) (L h3)) (fmul gPlusLine (fmul (fmul (L h1) (V h1)) gMinusLine)),
        fmul (L h4) (fmul gPlusLine (L h0))] := by
  intro V L
  simp [pairPieceLines, chainElemsD, elemSlice, (fone_fmul_fmul_fone _).2, V, L]

/-- **[B137.chk.h4]** The closed-label test of the three pieces of the ladder chain cut at `(0, 4)`, `(1, 3)`. -/
theorem nest_labels (t : Term (ladderRep f anti)) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (H : HardSplit (ladderRep f anti)) (η : ℝ) (pm : PhotonMode) :
    (pairPieceLines t H η pm (ladderChain anti) [(0, 4), (1, 3)] [((8 : Fin 12), (-1, .label, .label))]).all
      labelsPaired = true := by
  have L := quarkLineD_shape t hins hres H η
  have hv1 := vertexLineD_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := ladderCut anti) (f := f)
    (by cases anti <;> rfl)
  have hv2 := vertexLineD_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (pdfEnds anti).2.1)
    (f := f) (by cases anti <;> rfl)
  have hw1 := vertexLineD_qqg t H pm (ho := (pdfEnds anti).1.2) (hg := (cond anti 11 8 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-1) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> intro h <;> cases h)
  have hw2 := vertexLineD_qqg t H pm (ho := (pdfEnds anti).2.2) (hg := (cond anti 8 11 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-1) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> rfl) (by cases anti <;> intro h <;> cases h)
  have hch : ladderChain anti = [(pdfEnds anti).1.1, (pdfEnds anti).1.2, ladderCut anti, (pdfEnds anti).2.1,
      (pdfEnds anti).2.2] := by cases anti <;> rfl
  rw [hch]
  refine (congrArg (fun x => List.all x labelsPaired) (pairPieceLines_five_two t H η pm (pdfEnds anti).1.1
    (pdfEnds anti).1.2 (ladderCut anti) (pdfEnds anti).2.1 (pdfEnds anti).2.2 [((8 : Fin 12), (-1, .label, .label))])).trans ?_
  dsimp only
  rw [hv1, hv2, hw1, hw2]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · rcases L (ladderCut anti) with ⟨a, h⟩ | ⟨a, b, v, h⟩ <;> rw [h] <;> cases pm <;> simp [labelsPaired, fmul]
  · rcases L (pdfEnds anti).1.2 with ⟨a, h⟩ | ⟨a, b, v, h⟩ <;>
      rcases L (pdfEnds anti).2.1 with ⟨a', h'⟩ | ⟨a', b', v', h'⟩ <;> rw [h, h'] <;>
      simp [labelsPaired, fmul, fsmul, gPlusLine, gMinusLine]
  · rcases L (pdfEnds anti).1.1 with ⟨a, h⟩ | ⟨a, b, v, h⟩ <;>
      rcases L (pdfEnds anti).2.2 with ⟨a', h'⟩ | ⟨a', b', v', h'⟩ <;> rw [h, h'] <;>
      simp [labelsPaired, fmul, gPlusLine]

/-- **[B137.chk]** The `d`-dimensional pre-integrand of the nested ladder term `T_{T} T_{T,x,y}` takes the two-cut branch
[GE.E26e], with the cut positions `(0, 4)` and `(1, 3)`, and the closed-label test of this branch holds for every choice
of the gluon terms and both photon modes. -/
theorem nestTerm_twoPair (K : Kin nf) (hK : K.pdf = none) (R : MomentumRouting (ladderRep f anti))
    (H : HardSplit (ladderRep f anti)) (η : ℝ) (d : ℂ) :
    preIntegrandD (nestTerm K R) H η d =
        preIntegrandPPN (nestTerm K R) H η d (ladderChain anti) (0 : Fin 5) ∧
      pairCuts (Γ := ladderRep f anti) (ladderChain anti) (nestTerm K R).pairProj = some [(0, 4), (1, 3)] ∧
      ∀ (pm : PhotonMode) (μT : Fin (ladderRep f anti).g.nH → Fin 4),
        ((((innerGluonReps (Γ := ladderRep f anti)).map fun h =>
            (gluonTermsD (nestTerm K R).factorTerm H η h).map fun x => (h, x)).sections).map fun ch =>
              ch ++ (tgtGluonReps (Γ := ladderRep f anti)).map (tgtGluonEntry μT)).all (fun ch =>
          (pairPieceLines (nestTerm K R).factorTerm H η pm (ladderChain anti) [(0, 4), (1, 3)] ch).all labelsPaired) =
            true := by
  have hpp := nestTerm_pairProj K R
  obtain ⟨h1, h2⟩ := ladder_pairCuts_two f anti
  have hne : (nestTerm K R).pairProj ≠ [] := by rw [hpp]; exact List.cons_ne_nil _ _
  have ho : openChain { nestTerm K R with pairProj := [] } = some (ladderChain anti) :=
    ladder_openChain f anti _ rfl hK
  have hc : pairChain (nestTerm K R) = some (ladderChain anti) := by
    unfold pairChain
    rw [ho, hpp]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [h1, h2]
    rfl
  have hv : (List.finRange (ladderRep f anti).g.nV).find? (fun v => (ladderRep f anti).g.kind v == .target) =
      some (0 : Fin 5) := rfl
  refine ⟨?_, by rw [hpp]; exact h2, fun pm μT => ?_⟩
  · rw [preIntegrandD_of_pairProj _ hK hne]
    unfold preIntegrandPPD
    rw [hc, hv]
    dsimp only
    rw [hpp]
    exact ite_eq_right (by rw [h1]; exact Bool.false_ne_true)
  · have hnk : ∀ e : Fin 12, e = 8 ∨ e = 11 → (nestTerm K R).factorTerm.gnum e = (Term.base K R).gnum e := by
      intro e he
      refine (quarkRegionTerm_gnum_of_not (Γ := ladderRep f anti) (A := ({0} : Finset (Fin 5))) (0 : Fin 12)
        (1 : Fin 12) (topTerm K R) (e := e) fun hh => ?_).trans
        (quarkRegionTerm_gnum_of_not (Γ := ladderRep f anti) (A := ladderTop) (6 : Fin 12)
          (10 : Fin 12) (Term.base K R) (e := e) fun hh => ?_)
      · have h3 := ((mem_hardAttach_iff (Γ := ladderRep f anti) ({0} : Finset (Fin 5)) e).1 hh).2
        rcases he with rfl | rfl
        · exact absurd h3 (by decide : (4 : Fin 5) ∉ ({0} : Finset (Fin 5)))
        · exact absurd h3 (by decide : (3 : Fin 5) ∉ ({0} : Finset (Fin 5)))
      · have h3 := ((ladder_mem_hardAttach f anti e).1 hh).1
        rcases he with rfl | rfl
        · exact h3 (by decide : (3 : Fin 5) ∈ ladderTop)
        · exact h3 (by decide : (4 : Fin 5) ∈ ladderTop)
    have hg : gluonTermsD (nestTerm K R).factorTerm H η (8 : Fin 12) = [(-1, .label, .label)] :=
      GE.gluonTermsD_cut_base (nestTerm K R).factorTerm H η (k := K) (R := R)
        (rfl : Canon.isCut (ladderRep f anti) (8 : Fin 12) = true) (hnk 8 (.inl rfl)) (hnk 11 (.inr rfl))
    have hG := ladder_oneGluonLine f anti
    rw [hG.inner, hG.tgt, gluon_choice hg]
    simp only [List.map_cons, List.map_nil, List.append_nil, List.all_cons, List.all_nil, Bool.and_true]
    exact nest_labels _ (fun _ => rfl) (fun _ => rfl) H η pm

end OrderTwo

end DISFact
