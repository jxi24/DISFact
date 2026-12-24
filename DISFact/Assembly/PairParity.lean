import DISFact.Assembly.FlatParity

/-!
# [P4.h11.c1.p] The nested pre-integrand is even in the regulated direction

For a term whose gluon lines enter the chain through Lorentz labels only (`−g^{μν}`, no K-gluon), the
nested pre-integrand [GE.E26e] is the same at the directions `c` and `−c`.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h11.c1.p13]** The split [GE.E21] with the reversed direction. -/
def HardSplit.negDir (H : HardSplit Γ) : HardSplit Γ := ⟨-H.dir, H.loops, H.lsq, H.extra⟩

/-- **[P4.h11.c1.p14]** A single atom other than `l̸_T`. -/
theorem flipLT_single {a : Chain.Atom (Fin 4 → ℂ)} (h : a.isLT = false) (c : ℂ) :
    flipLT [(c, [a])] = [(c, [a])] := by
  simp [flipLT, ltFlip, Chain.ltCount, h]

/-- **[P4.h11.c1.p15]** Counterterm vertices at the reversed direction. -/
theorem ctVertexLineD_neg_dir (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) (ho : Fin Γ.g.nH) :
    ctVertexLineD t H.negDir pm ho = flipLT (ctVertexLineD t H pm ho) := by
  unfold ctVertexLineD
  dsimp only
  generalize Γ.g.kind (Γ.g.vtx ho) = κ
  cases κ
  case ctQuark =>
    dsimp only
    rw [flipLT_fsmul]
    exact congrArg _ (momLine_neg_dir t H ho _)
  case ctCurrent =>
    dsimp only
    rw [flipLT_fsmul]
    cases pm
    · exact congrArg _ (flipLT_single rfl 1).symm
    · exact congrArg _ (flipLT_single rfl 1).symm
  all_goals rfl

/-- **[P4.h11.c1.p16]** Vertices [GE.E24c] with labelled gluon slots carry no `l̸_T`. -/
theorem flipLT_vertexLineD (t : Term Γ) (pm : PhotonMode)
    {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))}
    (hch : ∀ e ∈ ch, e.2.2.1 = .label ∧ e.2.2.2 = .label) (v : Fin Γ.g.nV) :
    flipLT (vertexLineD t pm ch v) = vertexLineD t pm ch v := by
  unfold vertexLineD
  dsimp only
  rw [flipLT_fsmul]
  refine congrArg _ ?_
  split
  · cases pm
    · exact flipLT_single rfl 1
    · exact flipLT_single rfl 1
  · split
    · rfl
    · split
      · rfl
      · rename_i hx
        obtain ⟨h1, h2⟩ := hch _ (List.mem_of_find?_eq_some hx)
        dsimp only at h1 h2
        rw [h1, h2, ite_self]
        dsimp only
        split_ifs
        · exact flipLT_single rfl 1
        · exact flipLT_single rfl 1

/-- **[P4.h11.c1.p17]** Chain factors [GE.E24f] at the reversed direction. -/
theorem chainElemsD_neg_dir (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))}
    (hch : ∀ e ∈ ch, e.2.2.1 = .label ∧ e.2.2.2 = .label) :
    chainElemsD t H.negDir η pm hs ch = (chainElemsD t H η pm hs ch).map flipLT := by
  have hq : ∀ ho, quarkLineD t H.negDir η ho = flipLT (quarkLineD t H η ho) :=
    quarkLineD_neg_dir t H η
  unfold chainElemsD
  cases hs with
  | nil => rfl
  | cons h0 rest =>
    dsimp only
    rw [List.map_append, List.map_flatMap]
    simp only [hq, ctVertexLineD_neg_dir, List.map_cons, List.map_nil, flipLT_append,
      flipLT_vertexLineD t pm hch]

/-- **[P4.h11.c1.p18]** The pieces [GE.E24z2] at the reversed direction. -/
theorem pairPieceLines_neg_dir (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (cs : List (ℕ × ℕ)) {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))}
    (hch : ∀ e ∈ ch, e.2.2.1 = .label ∧ e.2.2.2 = .label) :
    pairPieceLines t H.negDir η pm hs cs ch = (pairPieceLines t H η pm hs cs ch).map flipLT := by
  have hl : ∀ s e, (elemSlice (chainElemsD t H.negDir η pm hs ch) s e).foldr fmul fone =
      flipLT ((elemSlice (chainElemsD t H η pm hs ch) s e).foldr fmul fone) := fun s e => by
    rw [chainElemsD_neg_dir t H η pm hs hch, flipLT_foldr]
    simp only [elemSlice, List.map_take, List.map_drop]
  have hP : flipLT gPlusLine = gPlusLine := by
    simp [gPlusLine, flipLT, ltFlip, Chain.ltCount, Chain.Atom.isLT]
  have hM : flipLT gMinusLine = gMinusLine := by
    simp [gMinusLine, flipLT, ltFlip, Chain.ltCount, Chain.Atom.isLT]
  unfold pairPieceLines
  dsimp only
  simp only [hl]
  split
  · simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      flipLT_fmul, hP, hM]
  · rfl

/-- **[P4.h11.c1.p19]** The amplitude of the pieces [GE.E24z4] does not see the sign of `l̸_T`. -/
theorem pairNestAmpD_flipLT (H : HardSplit Γ) (hx : H.extra = true) (d : ℂ)
    (ls : List (List (Chain.FTerm (Fin 4 → ℂ)))) (a₀ b₀ : Fin 4) :
    pairNestAmpD H.negDir d (ls.map flipLT) a₀ b₀ = pairNestAmpD H d ls a₀ b₀ := by
  have hf : ∀ ts, flatMatD H.negDir d (flipLT ts) = flatMatD H d ts :=
    flatMatD_flipLT H H.negDir hx hx rfl d
  cases ls with
  | nil => rfl
  | cons hard rest =>
    unfold pairNestAmpD
    rw [List.map_cons]
    dsimp only
    rw [← List.map_reverse]
    cases rest.reverse with
    | nil => rfl
    | cons outer mids =>
      rw [List.map_cons]
      dsimp only
      simp only [hf, List.map_map, Function.comp_def]

/-- **[P4.h11.c1.p19a]** `List.all` of tests that agree on the list. -/
theorem all_congr_mem {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **[P4.h11.c1.p20] The nested pre-integrand [GE.E26e] is even in the regulated direction**, if the
gluon lines enter through labels only and do not see the direction. -/
theorem preIntegrandPPN_neg_dir (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) (htg : tgtGluonReps (Γ := Γ) = [])
    (hg : ∀ h ∈ innerGluonReps (Γ := Γ), ∀ H' : HardSplit Γ,
      gluonTermsD t.factorTerm H' η h = [(-1, .label, .label)]) :
    preIntegrandPPN t H.negDir η d hs vT = preIntegrandPPN t H η d hs vT := by
  have hsec : ∀ H' : HardSplit Γ, ((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t.factorTerm H' η h).map fun x => (h, x)) =
        (innerGluonReps (Γ := Γ)).map fun h => [(h, ((-1 : ℂ), GEnd.label, GEnd.label))] :=
    fun H' => List.map_congr_left fun h hh => by rw [hg h hh H']; rfl
  have hlab : ∀ l : List (Fin Γ.g.nH),
      ∀ ch ∈ (l.map fun h => [(h, ((-1 : ℂ), GEnd.label, GEnd.label))]).sections,
        ∀ e ∈ ch, e.2.2.1 = .label ∧ e.2.2.2 = .label := by
    intro l
    induction l with
    | nil =>
      intro ch hch e he
      simp only [List.map_nil, List.sections, List.mem_singleton] at hch
      rw [hch] at he
      simp at he
    | cons a l ih =>
      intro ch hch e he
      rw [List.map_cons, List.mem_sections] at hch
      cases hch with
      | cons h1 h2 =>
        rcases List.mem_cons.1 he with rfl | he
        · rw [List.mem_singleton.1 h1]; exact ⟨rfl, rfl⟩
        · exact ih _ (List.mem_sections.2 h2) e he
  have hamp : ∀ (pm : PhotonMode) (cs : List (ℕ × ℕ)) (a₀ b₀ : Fin 4),
      ∀ ch ∈ ((innerGluonReps (Γ := Γ)).map fun h =>
        [(h, ((-1 : ℂ), GEnd.label, GEnd.label))]).sections,
      (pairPieceLines t.factorTerm H.negDir η pm hs cs ch).all labelsPaired =
          (pairPieceLines t.factorTerm H η pm hs cs ch).all labelsPaired ∧
        pairNestAmpD H.negDir d (pairPieceLines t.factorTerm H.negDir η pm hs cs ch) a₀ b₀ =
          pairNestAmpD H d (pairPieceLines t.factorTerm H η pm hs cs ch) a₀ b₀ := by
    intro pm cs a₀ b₀ ch hch
    rw [pairPieceLines_neg_dir t.factorTerm H η pm hs cs (hlab _ ch hch)]
    refine ⟨?_, pairNestAmpD_flipLT H hx d _ a₀ b₀⟩
    rw [List.all_map]
    exact congrArg (fun p => List.all _ p) (funext labelsPaired_flipLT)
  unfold preIntegrandPPN
  split
  · rename_i cs h0 hk _ _ _
    dsimp only
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
    refine congrArg _ ?_
    rw [hsec, hsec, htg]
    simp only [List.map_nil, List.append_nil, List.map_id']
    have key : ∀ pm : PhotonMode, ∀ a₀ b₀ : Fin 4,
        (if (((innerGluonReps (Γ := Γ)).map fun h =>
            [(h, ((-1 : ℂ), GEnd.label, GEnd.label))]).sections.all fun ch =>
              (pairPieceLines t.factorTerm H.negDir η pm hs cs ch).all labelsPaired) = true then
          ((((innerGluonReps (Γ := Γ)).map fun h =>
            [(h, ((-1 : ℂ), GEnd.label, GEnd.label))]).sections.map fun ch =>
              (ch.map fun e => e.2.1).prod *
                pairNestAmpD H.negDir d (pairPieceLines t.factorTerm H.negDir η pm hs cs ch) a₀ b₀).sum)
          else 0) =
        (if (((innerGluonReps (Γ := Γ)).map fun h =>
            [(h, ((-1 : ℂ), GEnd.label, GEnd.label))]).sections.all fun ch =>
              (pairPieceLines t.factorTerm H η pm hs cs ch).all labelsPaired) = true then
          ((((innerGluonReps (Γ := Γ)).map fun h =>
            [(h, ((-1 : ℂ), GEnd.label, GEnd.label))]).sections.map fun ch =>
              (ch.map fun e => e.2.1).prod *
                pairNestAmpD H d (pairPieceLines t.factorTerm H η pm hs cs ch) a₀ b₀).sum)
          else 0) := by
      intro pm a₀ b₀
      refine if_congr (iff_of_eq (congrArg (· = true)
        (all_congr_mem fun ch hch => (hamp pm cs a₀ b₀ ch hch).1))) ?_ rfl
      exact congrArg List.sum (List.map_congr_left fun ch hch =>
        congrArg _ (hamp pm cs a₀ b₀ ch hch).2)
    exact congrArg₂ (· + ·) (congrArg _ (key .metric _ _)) (congrArg _ (key .momenta _ _))
  · rfl

end DISFact.GE
