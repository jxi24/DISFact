import DISFact.Graphs.FermionOrder

/-!
# Returns of quark lines across the cut (Q-CUTSIGN (a))

The returns [GE.E12b2], [GE.E12b3] do not depend on the labels, on any graph; the exponent
[GE.E12b] does not if no vertex has two outgoing quark half-edges of a flavour. On the graph of
Q-CUTSIGN the exponent is `1`.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

section Relabel

variable (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))

/-- **[GE.E12b17]** The walks [GE.E12b4] transport along a relabelling. -/
theorem signWalk_relabel (n : ℕ) (h : Fin Γ.g.nH) :
    signWalk (Γ := Γ.relabel σV σH) n (σH h) = (signWalk n h).map σH := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have e := signNext_relabel σV σH h
    cases hn : signNext h with
    | none =>
      rw [hn] at e
      simp only [signWalk, hn]
      erw [e]
      rfl
    | some h' =>
      rw [hn] at e
      simp only [signWalk, hn]
      erw [e]
      exact congrArg (σH h :: ·) (ih h')

/-- **[GE.E12b18]** The side changes [GE.E12b5] transport along a relabelling. -/
theorem sideSteps_relabel (a : Bool) (h : Fin Γ.g.nH) :
    sideSteps (Γ := Γ.relabel σV σH) a (σH h) = sideSteps a h := by
  have e := signNext_relabel σV σH h
  unfold sideSteps
  simp only [relabel_pair, relabel_vtx, relabel_kind, relabel_side]
  congr 1
  cases hn : signNext h with
  | none => rw [hn] at e; erw [e]; rfl
  | some h' =>
    rw [hn] at e
    erw [e]
    simp only [Option.map_some, relabel_vtx, relabel_side]

/-- **[GE.E12b19]** The returns of the open chains do not depend on the labels. -/
theorem openReturns_relabel :
    openReturns (Γ := Γ.relabel σV σH) = openReturns (Γ := Γ) := by
  have hw : ∀ a (h : Fin Γ.g.nH),
      ((signWalk (Γ := Γ.relabel σV σH) Γ.g.nH (σH h)).map (sideSteps (Γ := Γ.relabel σV σH) a)).sum =
        ((signWalk Γ.g.nH h).map (sideSteps a)).sum := fun a h => by
    rw [signWalk_relabel]
    refine (congrArg List.sum List.map_map).trans ?_
    exact congrArg List.sum (List.map_congr_left fun k _ => sideSteps_relabel σV σH a k)
  unfold openReturns
  have hp : ((List.finRange (Γ.relabel σV σH).g.nH).filter fun h =>
      (match (Γ.relabel σV σH).g.field h with | .quark _ => true | _ => false) &&
      (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx h) == .target).Perm
      (((List.finRange Γ.g.nH).filter fun h =>
        (match Γ.g.field h with | .quark _ => true | _ => false) &&
        Γ.g.kind (Γ.g.vtx h) == .target).map σH) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (((List.nodup_finRange _).filter _).map σH.injective)).mpr fun y => ?_
    obtain ⟨z, rfl⟩ := σH.surjective y
    rw [List.mem_map_of_injective σH.injective]
    refine List.mem_filter.trans ((and_congr
      (iff_of_true (List.mem_finRange _) (List.mem_finRange _)) ?_).trans List.mem_filter.symm)
    simp only [relabel_vtx, relabel_field, relabel_kind]
  refine (hp.map _).sum_eq.trans ?_
  refine (congrArg List.sum List.map_map).trans ?_
  exact congrArg List.sum (List.map_congr_left fun k _ =>
    congrArg₂ min (hw true k) (hw false k))

/-- **[GE.E12b20]** Lying on a closed line transports along a relabelling. -/
theorem onClosedLine_relabel (h : Fin Γ.g.nH) :
    onClosedLine (Γ := Γ.relabel σV σH) (σH h) = onClosedLine h := by
  have e := signNext_relabel σV σH h
  unfold onClosedLine
  cases hn : signNext h with
  | none => rw [hn] at e; erw [e]; rfl
  | some h' =>
    rw [hn] at e
    erw [e]
    refine Bool.eq_iff_iff.mpr (Iff.trans ?_ (List.contains_iff_mem (a := h)).symm)
    refine (List.contains_iff_mem (a := σH h)).trans ?_
    exact (iff_of_eq (congrArg (σH h ∈ ·) (signWalk_relabel σV σH Γ.g.nH h'))).trans
      (List.mem_map_of_injective σH.injective)

/-- **[GE.E12b20a]** The closed quark lines transport along a relabelling. -/
theorem closedLines_relabel :
    closedLines (Γ := Γ.relabel σV σH) =
      (closedLines (Γ := Γ)).image (Finset.map σH.toEmbedding) := by
  have hl : ∀ l : List (Fin Γ.g.nH), (l.map σH).toFinset = l.toFinset.map σH.toEmbedding :=
    fun l => by
      ext x
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
  have hset : ∀ h : Fin Γ.g.nH, (signWalk (Γ := Γ.relabel σV σH) Γ.g.nH (σH h)).toFinset =
      Finset.map σH.toEmbedding (signWalk Γ.g.nH h).toFinset := fun h =>
    (congrArg List.toFinset (signWalk_relabel σV σH _ h)).trans (hl _)
  refine Finset.ext fun s => mem_closedLines.trans (Iff.trans ?_ Finset.mem_image.symm)
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, rfl⟩ := σH.surjective y
    exact ⟨_, mem_closedLines.mpr ⟨h, (onClosedLine_relabel σV σH h).symm.trans hy, rfl⟩,
      (hset h).symm⟩
  · rintro ⟨_, ht, rfl⟩
    obtain ⟨h, hh, rfl⟩ := mem_closedLines.mp ht
    exact ⟨σH h, (onClosedLine_relabel σV σH h).trans hh, hset h⟩

/-- **[GE.E12b21]** The returns of the closed lines do not depend on the labels. -/
theorem loopReturns_relabel :
    loopReturns (Γ := Γ.relabel σV σH) = loopReturns (Γ := Γ) := by
  unfold loopReturns
  rw [closedLines_relabel]
  erw [Finset.sum_image fun _ _ _ _ e => Finset.map_injective _ e]
  refine Finset.sum_congr rfl fun s _ => ?_
  erw [Finset.sum_map]
  exact congrArg (· - 1) (Finset.sum_congr rfl fun k _ => sideSteps_relabel σV σH false k)

/-- **[GE.E12b22]** The exponent does not depend on the labels if the number of uncut loops does
not. -/
theorem closedFermionLoops_relabel_of_uncut
    (h : uncutFermionLoops (Γ := Γ.relabel σV σH) = uncutFermionLoops (Γ := Γ)) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ) := by
  rw [closedFermionLoops, closedFermionLoops, h, openReturns_relabel, loopReturns_relabel]

/-- **[GE.E12b23]** Without closed quark walks in either labelling, the exponent does not depend on
the labels. -/
theorem closedFermionLoops_relabel_of_acyclic
    (ha' : ∀ h : Fin (Γ.relabel σV σH).g.nH, h ∉ walkQuark (Γ.relabel σV σH).g.nH h)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) :
    closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ) :=
  closedFermionLoops_relabel_of_uncut σV σH
    ((uncutFermionLoops_eq_zero ha').trans (uncutFermionLoops_eq_zero ha).symm)

end Relabel

/-- **[GE.E12b24] The graph of Q-CUTSIGN:** target legs `q q̄ | q q̄`; the first chain runs target,
`v` (vertex 1, left photon), `w` (2, right photon), `y` (3, left), target; the second one target,
`z` (4, right), target; the gluon `y`–`z` is cut. -/
def returnGraph : CutGraph 1 where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current 0, .current 0, .qqg 0, .qqg 0]
      pair := ![4, 9, 11, 12, 0, 6, 5, 8, 7, 1, 13, 2, 3, 10]
      pair_invol := by decide
      field := ![.quark 0, .antiquark 0, .quark 0, .antiquark 0, .antiquark 0, .quark 0,
        .antiquark 0, .quark 0, .antiquark 0, .quark 0, .gluon, .antiquark 0, .quark 0, .gluon] }
  side := ![true, true, false, true, false]

/-- **[GE.E12b25] The sign of Q-CUTSIGN acts:** on [GE.E12b24] the first chain crosses the cut from
left to right and returns, so the exponent is `1`; the old count [GE.E12b1] was `0`. -/
theorem closedFermionLoops_returnGraph :
    uncutFermionLoops (Γ := returnGraph) = 0 ∧ openReturns (Γ := returnGraph) = 1 ∧
      loopReturns (Γ := returnGraph) = 0 ∧ closedFermionLoops (Γ := returnGraph) = 1 := by
  decide

end DISFact.GE
