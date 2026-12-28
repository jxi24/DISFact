import DISFact.Assembly.HardKernelAntiRev

/-!
# Routing of the reversed graph (P4.h13.b)

The canonical routing [GE.7] reads the vertices, the pairing, the sides, and of the fields only whether a line is a quark line or a
Wilson line. All of this is the same for `Γ` and `Γ.rev`, and so are the regions. Hence a DIS graph of order at most two and its
reversed graph have the same routing.
-/

namespace DISFact

variable {nf : ℕ}

namespace CutGraph

/-- **[P4.h13.b1]** The reversed graph has the same regions [RG.5]. -/
theorem IsRegion.rev {Γ : CutGraph nf} {A : Finset (Fin Γ.g.nV)} (H : Γ.IsRegion A) : Γ.rev.IsRegion A := by
  have p : ∀ k : FieldKind nf, isParton k → isParton k.dual := fun k => by cases k <;> exact id
  have q : ∀ k : FieldKind nf, isQuarkLike k.dual → isQuarkLike k := fun k => by cases k <;> exact id
  have g : ∀ k : FieldKind nf, isGhostLike k.dual → isGhostLike k := fun k => by cases k <;> exact id
  exact
    { target_mem := H.target_mem
      current_not_mem := H.current_not_mem
      A_connected := H.A_connected
      H_connected := H.H_connected
      attach_nonempty := H.attach_nonempty
      attach_parton := fun s h hh => p _ (H.attach_parton s h hh)
      attach_one_quark := fun s h hh h' hh' a b => H.attach_one_quark s h hh h' hh' (q _ a) (q _ b)
      attach_not_cut := fun s h hh a => H.attach_not_cut s h hh (q _ a)
      target_one_quark := fun s h hh h' hh' a b => H.target_one_quark s h hh h' hh' (q _ a) (q _ b)
      target_no_ghost := fun s h hh a => H.target_no_ghost s h hh (g _ a)
      no_target_selfEnergy := H.no_target_selfEnergy
      H_photon := H.H_photon }

/-- **[P4.h13.b1]** Regions of the two graphs. -/
theorem isRegion_rev_iff {Γ : CutGraph nf} {A : Finset (Fin Γ.g.nV)} : Γ.rev.IsRegion A ↔ Γ.IsRegion A := by
  refine ⟨fun H => ?_, IsRegion.rev⟩
  have p : ∀ k : FieldKind nf, isParton k.dual → isParton k := fun k => by cases k <;> exact id
  have q : ∀ k : FieldKind nf, isQuarkLike k → isQuarkLike k.dual := fun k => by cases k <;> exact id
  have g : ∀ k : FieldKind nf, isGhostLike k → isGhostLike k.dual := fun k => by cases k <;> exact id
  exact
    { target_mem := H.target_mem
      current_not_mem := H.current_not_mem
      A_connected := H.A_connected
      H_connected := H.H_connected
      attach_nonempty := H.attach_nonempty
      attach_parton := fun s h hh => p _ (H.attach_parton s h hh)
      attach_one_quark := fun s h hh h' hh' a b => H.attach_one_quark s h hh h' hh' (q _ a) (q _ b)
      attach_not_cut := fun s h hh a => H.attach_not_cut s h hh (q _ a)
      target_one_quark := fun s h hh h' hh' a b => H.target_one_quark s h hh h' hh' (q _ a) (q _ b)
      target_no_ghost := fun s h hh a => H.target_no_ghost s h hh (g _ a)
      no_target_selfEnergy := H.no_target_selfEnergy
      H_photon := H.H_photon }

/-- **[P4.h13.b1]** The unions of the collinear subgraphs [RG.D8] agree. -/
theorem regionUnion_rev (Γ : CutGraph nf) : Γ.rev.regionUnion = Γ.regionUnion := by
  ext v
  simp only [regionUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun A => and_congr isRegion_rev_iff Iff.rfl

end CutGraph

namespace GE

/-- **[P4.h13.b2]** A routing of `Γ`, read on the reversed graph. -/
def revRouting {Γ : CutGraph nf} (R : MomentumRouting Γ) : MomentumRouting Γ.rev where
  loopCoeff := R.loopCoeff
  qCoeff := R.qCoeff
  pair_loop := R.pair_loop
  pair_q := R.pair_q
  cons_loop := R.cons_loop
  cons_q := R.cons_q
  coord := R.coord
  coord_loop := R.coord_loop

/-- **[P4.h13.b2]** Two routings with the same coefficients and coordinates are equal. -/
theorem MomentumRouting.ext_data {Γ : CutGraph nf} {R R' : MomentumRouting Γ} (h1 : R.loopCoeff = R'.loopCoeff)
    (h2 : R.qCoeff = R'.qCoeff) (h3 : R.coord = R'.coord) : R = R' := by
  cases R; cases R'; cases h1; cases h2; cases h3; rfl

namespace Canon

variable (Γ : CutGraph nf)

/-- **[P4.h13.b3]** Quark lines of the reversed graph. -/
theorem isQuarkLine_rev : isQuarkLine Γ.rev = isQuarkLine Γ := by
  funext h
  change (match (Γ.g.field h).dual with | .quark _ | .antiquark _ => true | _ => false) =
    (match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false)
  cases Γ.g.field h <;> rfl

/-- **[P4.h13.b3]** Cut Wilson lines of the reversed graph. -/
theorem cutWilson_rev : cutWilson Γ.rev = cutWilson Γ := by
  funext h
  change (isCut Γ h && (Γ.g.field h).dual == .eikonal) = (isCut Γ h && Γ.g.field h == .eikonal)
  have e : ∀ k : FieldKind nf, (k.dual == .eikonal) = (k == .eikonal) := fun k => by
    refine Bool.eq_iff_iff.2 ?_
    simp only [beq_iff_eq]
    cases k <;> simp [FieldKind.dual]
  rw [e]

/-- **[P4.h13.b3]** One sweep of the search [GE.7a] does not read the fields. -/
theorem bfsStep_rev (a : Fin Γ.g.nH → Bool) (i : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) :
    bfsStep Γ.rev a i = bfsStep Γ a i := by
  unfold bfsStep
  refine congrArg (fun F : (Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) → Fin Γ.g.nH →
    (Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) => (List.finRange Γ.g.nH).foldl F i) (funext fun w => funext fun h => ?_)
  cases a h
  · rfl
  · cases h1 : w (Γ.g.vtx h) <;> cases h2 : w (Γ.g.vtx (Γ.g.pair h)) <;> simp [h1, h2]

/-- **[P4.h13.b3]** The root [GE.7a'] does not depend on the fields. -/
theorem rootInit_rev : rootInit Γ.rev = rootInit Γ := by
  have hr : ∀ v, isRoot Γ.rev v = isRoot Γ v := by
    intro v
    unfold isRoot
    cases hX : (((List.finRange Γ.g.nV).find? fun u => (Γ.g.kind u).photonFlavor.isSome && hasOffTargetLine Γ u).or
        ((List.finRange Γ.g.nV).find? fun u => (Γ.g.kind u).photonFlavor.isSome)) with
    | none =>
      have hX' : (((List.finRange Γ.rev.g.nV).find? fun u => (Γ.rev.g.kind u).photonFlavor.isSome &&
          hasOffTargetLine Γ.rev u).or
          ((List.finRange Γ.rev.g.nV).find? fun u => (Γ.rev.g.kind u).photonFlavor.isSome)) = none := hX
      rw [hX']
    | some r =>
      have hX' : (((List.finRange Γ.rev.g.nV).find? fun u => (Γ.rev.g.kind u).photonFlavor.isSome &&
          hasOffTargetLine Γ.rev u).or
          ((List.finRange Γ.rev.g.nV).find? fun u => (Γ.rev.g.kind u).photonFlavor.isSome)) = some r := hX
      rw [hX']
  funext v
  unfold rootInit
  rw [hr]

/-- **[P4.h13.b3]** The search [GE.7a] does not read the fields. -/
theorem bfsFrom_rev (a : Fin Γ.g.nH → Bool) (i : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) :
    ∀ n : ℕ, bfsFrom Γ.rev a i n = bfsFrom Γ a i n
  | 0 => rfl
  | n + 1 => (bfsStep_rev Γ a _).trans (congrArg (bfsStep Γ a) (bfsFrom_rev a i n))

/-- **[P4.h13.b3]** The search tree [GE.7b] of the reversed graph. -/
theorem bfs_rev : bfs Γ.rev = bfs Γ := by
  unfold bfs bfsSeed quarkSeed hasCutWilson
  rw [isQuarkLine_rev, cutWilson_rev]
  simp only [bfsFrom_rev, rootInit_rev] <;> rfl

/-- **[P4.h13.b3]** The up half-edges agree. -/
theorem up_rev : up Γ.rev = up Γ := by
  unfold up
  rw [bfs_rev]

/-- **[P4.h13.b3]** The chords agree. -/
theorem chords_rev : chords Γ.rev = chords Γ := by
  unfold chords isTree
  rw [up_rev]

/-- **[P4.h13.b3]** The tree paths agree. -/
theorem path_rev : ∀ (n : ℕ) (u : Fin Γ.g.nV), path Γ.rev n u = path Γ n u
  | 0, _ => rfl
  | n + 1, u => by
    have hp : parent Γ.rev u = parent Γ u := by
      unfold parent
      rw [up_rev]
    unfold path
    rw [hp]
    cases parent Γ u with
    | none => rfl
    | some p => exact congrArg (u :: ·) (path_rev n p)

/-- **[P4.h13.b3]** The search tree of `q` [GE.7c'] agrees. -/
theorem qUp_rev (S : Finset (Fin Γ.g.nV)) : qUp Γ.rev S = qUp Γ S := by
  funext v
  unfold qUp
  rw [bfsFrom_rev, rootInit_rev]

/-- **[P4.h13.b3]** The paths of `q` agree. -/
theorem qTreePath_rev (S : Finset (Fin Γ.g.nV)) : ∀ (n : ℕ) (u : Fin Γ.g.nV), qTreePath Γ.rev S n u = qTreePath Γ S n u
  | 0, _ => rfl
  | n + 1, u => by
    have hp : qParent Γ.rev S u = qParent Γ S u := by
      unfold qParent
      rw [qUp_rev]
    unfold qTreePath
    rw [hp]
    cases qParent Γ S u with
    | none => rfl
    | some p => exact congrArg (u :: ·) (qTreePath_rev S n p)

/-- **[P4.h13.b3]** The coefficients of `q` agree. -/
theorem qCoeff_rev (S : Finset (Fin Γ.g.nV)) : qCoeff (Γ := Γ.rev) S = qCoeff (Γ := Γ) S := by
  have hs : subQ Γ.rev S = subQ Γ S := by
    funext v
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : inQSubtree Γ.rev S v u = inQSubtree Γ S v u :=
      congrArg (fun l : List (Fin Γ.g.nV) => l.contains v) (qTreePath_rev Γ S _ u)
    rw [e]
    rfl
  funext h
  unfold qCoeff
  rw [qUp_rev, hs]

variable {Γ}

/-- **[P4.h13.b3]** The coordinates agree. -/
theorem coord_rev (h' : (chords Γ.rev).length = Γ.rev.g.loops) (h : (chords Γ).length = Γ.g.loops) :
    coord h' = coord h := by
  funext j
  exact List.get_of_eq (chords_rev Γ) _

/-- **[P4.h13.b3]** The chord coefficients agree. -/
theorem chordCoeff_rev (h' : (chords Γ.rev).length = Γ.rev.g.loops) (h : (chords Γ).length = Γ.g.loops) :
    chordCoeff h' = chordCoeff h := by
  funext e j
  have hj := congrFun (coord_rev h' h) j
  change (if coord h' j = e then (1 : ℤ) else if coord h' j = Γ.g.pair e then -1 else 0) =
    if coord h j = e then 1 else if coord h j = Γ.g.pair e then -1 else 0
  rw [hj]

/-- **[P4.h13.b3]** The subtree sums agree. -/
theorem subLoop_rev (h' : (chords Γ.rev).length = Γ.rev.g.loops) (h : (chords Γ).length = Γ.g.loops) :
    subLoop h' = subLoop h := by
  funext v j
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : inSubtree Γ.rev v u = inSubtree Γ v u := by
    unfold inSubtree
    exact congrArg (fun l : List (Fin Γ.g.nV) => l.contains v) (path_rev Γ _ u)
  rw [e, chordCoeff_rev h' h]
  rfl

/-- **[P4.h13.b3]** The loop coefficients agree. -/
theorem loopCoeff_rev (h' : (chords Γ.rev).length = Γ.rev.g.loops) (h : (chords Γ).length = Γ.g.loops) :
    loopCoeff h' = loopCoeff h := by
  funext e
  unfold loopCoeff
  rw [up_rev, subLoop_rev h' h, chordCoeff_rev h' h]
  rfl

end Canon

/-- **[P4.h13.b4]** The canonical routing [GE.7p'] of the reversed graph. -/
theorem canonicalRoutingAvoiding_rev (Γ : CutGraph nf) (S : Finset (Fin Γ.g.nV)) :
    canonicalRoutingAvoiding Γ.rev S = (canonicalRoutingAvoiding Γ S).map revRouting := by
  have hl : (Canon.chords Γ.rev).length = (Canon.chords Γ).length := congrArg List.length (Canon.chords_rev Γ)
  unfold canonicalRoutingAvoiding
  by_cases h : (Canon.chords Γ).length = Γ.g.loops
  · have h' : (Canon.chords Γ.rev).length = Γ.rev.g.loops := hl.trans h
    have hc : Canon.Checks (Γ := Γ.rev) S h' ↔ Canon.Checks (Γ := Γ) S h := by
      unfold Canon.Checks
      rw [Canon.loopCoeff_rev h' h, Canon.coord_rev h' h, Canon.qCoeff_rev Γ S]
      rfl
    rw [dite_eq_left h, dite_eq_left h']
    by_cases c : Canon.Checks (Γ := Γ) S h
    · rw [dite_eq_left c, dite_eq_left (hc.2 c)]
      exact congrArg some (MomentumRouting.ext_data (Canon.loopCoeff_rev h' h) (Canon.qCoeff_rev Γ S)
        (Canon.coord_rev h' h))
    · rw [dite_eq_right c, dite_eq_right fun x => c (hc.1 x)]
      rfl
  · have h' : ¬ (Canon.chords Γ.rev).length = Γ.rev.g.loops := fun x => h (hl.symm.trans x)
    rw [dite_eq_right h, dite_eq_right h']
    rfl

/-- **[P4.h13.b5] The routing [GE.7] of the reversed graph,** if the canonical routing off the regions exists. -/
theorem routing_rev_of_canonical {Γ : CutGraph nf} (hD : Γ.IsDIS) {R : MomentumRouting Γ}
    (hR : canonicalRoutingAvoiding Γ Γ.regionUnion = some R) :
    routing Γ = some R ∧ routing Γ.rev = some (revRouting R) := by
  have hR' : canonicalRoutingAvoiding Γ.rev Γ.rev.regionUnion = some (revRouting R) := by
    rw [CutGraph.regionUnion_rev]
    exact (canonicalRoutingAvoiding_rev Γ _).trans (by rw [hR]; rfl)
  constructor
  · unfold routing
    rw [ite_eq_right (by simp [Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase]), hR]
  · unfold routing
    rw [ite_eq_right (by simp [Canon.hasCutWilson_eq_false_of_isDIS hD.rev.toIsDISBase]), hR']

end GE

end DISFact
