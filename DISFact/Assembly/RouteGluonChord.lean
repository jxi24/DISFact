import DISFact.Assembly.RouteTree

/-!
# [R.15a.3.p2.v90] The gluon is the chord of the UV loop on the vertex skeletons

The spanning-tree search [GE.7b6] visits the quark lines off the target first [GE.7b7]. On both
vertex skeletons this pass already reaches every vertex except the target, so no gluon end records
the gluon: the gluon is a chord in every labelling, and only one shell centre of [R.15a.3.p2.v82]
occurs.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v90a]** The up half-edge of a vertex reached by the quark-line pass [GE.7b7] is a
quark line. -/
theorem Canon.up_isQuarkLine (hW : Canon.hasCutWilson Γ = false) {v : Fin Γ.g.nV}
    (hv : Canon.quarkSeed Γ v ≠ none) {h : Fin Γ.g.nH} (hu : Canon.up Γ v = some h) :
    Canon.isQuarkLine Γ h = true := by
  have h0 : Canon.bfsSeed Γ v = Canon.quarkSeed Γ v := by
    unfold Canon.bfsSeed
    rw [hW]
    exact Canon.bfsFrom_mono _ _ _ v hv
  have h1 : Canon.bfs Γ v = Canon.quarkSeed Γ v :=
    (Canon.bfsFrom_mono _ _ _ v (by rw [h0]; exact hv)).trans h0
  have h2 : Canon.quarkSeed Γ v = some (some h) := by
    rw [← h1]
    unfold Canon.up at hu
    cases hb : Canon.bfs Γ v with
    | none => simp [hb] at hu
    | some z => simpa [hb] using hu
  have h3 := Canon.bfsFrom_allowed _ _ v h h2
  simp only [Bool.and_eq_true] at h3
  exact h3.1

/-- **[R.15a.3.p2.v90b]** A line that is not a quark line is off the spanning tree, if the quark-line
pass reaches both its ends. -/
theorem Canon.isTree_eq_false_of_quarkSeed (hW : Canon.hasCutWilson Γ = false) {h : Fin Γ.g.nH}
    (h1 : Canon.isQuarkLine Γ h = false) (h2 : Canon.isQuarkLine Γ (Γ.g.pair h) = false)
    (s1 : Canon.quarkSeed Γ (Γ.g.vtx h) ≠ none)
    (s2 : Canon.quarkSeed Γ (Γ.g.vtx (Γ.g.pair h)) ≠ none) : Canon.isTree Γ h = false := by
  rw [Bool.eq_false_iff]
  intro ht
  simp only [Canon.isTree, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with ht | ht
  · have := Canon.up_isQuarkLine hW s1 ht
    rw [h1] at this
    exact Bool.false_ne_true this
  · have := Canon.up_isQuarkLine hW s2 ht
    rw [h2] at this
    exact Bool.false_ne_true this

/-- **[R.15a.3.p2.v90c]** [R.15a.3.p2.v69g] with two loops: the coordinates on a line with `β = 0`
and on a line with `β = ±1` are different and exhaust the loops. -/
theorem centre_of_two_coords (F : TwoLoopFrame Γ) (R : MomentumRouting Γ) (κ : ℤ)
    (hn : Γ.g.loops = 2) {o u : Fin Γ.g.loops}
    (hao : F.α (R.coord o) = 1 ∨ F.α (R.coord o) = -1) (hbo : F.β (R.coord o) = 0)
    (hbu : F.β (R.coord u) = 1 ∨ F.β (R.coord u) = -1)
    (hau : F.α (R.coord u) = -κ * F.β (R.coord u)) : Centre F R κ o u := by
  have hne : o ≠ u := by
    rintro rfl
    rw [hbo] at hbu
    omega
  refine centre_of_coord F R κ hne ?_ hao hbo hbu hau
  have : ∀ n : ℕ, n = 2 → ∀ o u : Fin n, o ≠ u → ∀ j, j = o ∨ j = u := by
    rintro n rfl; decide
  exact this _ hn o u hne

section Relabel

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v90d]** The quark-line pass [GE.7b7] on a relabelled graph, at an old vertex. -/
def SeenK (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (n : ℕ)
    (w : Fin Γ.g.nV) : Prop :=
  Canon.bfsFrom (Γ.relabel σV σH) (fun h => Canon.isQuarkLine (Γ.relabel σV σH) h &&
    !Canon.atTarget (Γ.relabel σV σH) h) (Canon.rootInit (Γ.relabel σV σH)) n (σV w) ≠ none

/-- **[R.15a.3.p2.v90d]** The quark-line test [GE.7a8] transports. -/
theorem Canon.isQuarkLine_relabel (h : Fin Γ.g.nH) :
    Canon.isQuarkLine (Γ.relabel σV σH) (σH h) = Canon.isQuarkLine Γ h := by
  have : (Γ.relabel σV σH).g.field (σH h) = Γ.g.field h :=
    congrArg Γ.g.field (σH.symm_apply_apply h)
  unfold Canon.isQuarkLine
  rw [this]

/-- **[R.15a.3.p2.v90d]** One more sweep sees a neighbour along a quark line off the target. -/
theorem SeenK.step {n : ℕ} (h : Fin Γ.g.nH) (hk : Canon.isQuarkLine Γ h = true)
    (ha : Canon.atTarget Γ h = false) (hp : SeenK Γ σV σH n (Γ.g.vtx (Γ.g.pair h))) :
    SeenK Γ σV σH (n + 1) (Γ.g.vtx h) := by
  have e1 : (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) := relabel_vtx Γ σV σH h
  have e2 : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) =
      σV (Γ.g.vtx (Γ.g.pair h)) := by rw [relabel_pair, relabel_vtx]
  have ha' : Canon.atTarget (Γ.relabel σV σH) (σH h) = false := by
    rw [← ha]
    simp only [Canon.atTarget, relabel_pair, relabel_vtx, relabel_kind]
  have h1 := Canon.bfsFrom_step (Γ := Γ.relabel σV σH)
    (allowed := fun h => Canon.isQuarkLine (Γ.relabel σV σH) h &&
      !Canon.atTarget (Γ.relabel σV σH) h)
    (init := Canon.rootInit (Γ.relabel σV σH)) (n := n) (σH h)
    ((Bool.and_eq_true _ _).mpr ⟨(Canon.isQuarkLine_relabel h).trans hk, by simp [ha']⟩)
    (by rw [e2]; exact hp)
  rw [e1] at h1
  exact h1

/-- **[R.15a.3.p2.v90d]** A seen vertex stays seen. -/
theorem SeenK.succ {n : ℕ} {w : Fin Γ.g.nV} (h : SeenK Γ σV σH n w) : SeenK Γ σV σH (n + 1) w :=
  Canon.bfsFrom_succ h

/-- **[R.15a.3.p2.v90e]** A line that is not a quark line carries a loop coordinate of the canonical
routing of every labelling, in the old labels, if the quark-line pass reaches both its ends. -/
theorem exists_coord_unrelabel_of_seenK (hwf : Γ.g.WellFormed)
    (hW : Canon.hasCutWilson Γ = false) {S : Finset (Fin (Γ.relabel σV σH).g.nV)}
    {R' : MomentumRouting (Γ.relabel σV σH)}
    (hR : canonicalRoutingAvoiding (Γ.relabel σV σH) S = some R') {h : Fin Γ.g.nH}
    (h1 : Canon.isQuarkLine Γ h = false) (h2 : Canon.isQuarkLine Γ (Γ.g.pair h) = false)
    (s1 : SeenK Γ σV σH Γ.g.nV (Γ.g.vtx h))
    (s2 : SeenK Γ σV σH Γ.g.nV (Γ.g.vtx (Γ.g.pair h))) :
    ∃ j, R'.unrelabel.coord j = h ∨ R'.unrelabel.coord j = Γ.g.pair h := by
  have hW' : Canon.hasCutWilson (Γ.relabel σV σH) = false := by
    unfold Canon.hasCutWilson at hW ⊢
    rw [List.any_eq_false] at hW ⊢
    intro x _
    obtain ⟨h, rfl⟩ := σH.surjective x
    rw [Canon.cutWilson_relabel]
    exact hW h (List.mem_finRange h)
  have ht : Canon.isTree (Γ.relabel σV σH) (σH h) = false := by
    refine Canon.isTree_eq_false_of_quarkSeed hW' ((Canon.isQuarkLine_relabel h).trans h1) ?_ ?_ ?_
    · rw [relabel_pair]; exact (Canon.isQuarkLine_relabel _).trans h2
    · rw [relabel_vtx]; exact s1
    · rw [relabel_pair, relabel_vtx]; exact s2
  obtain ⟨j, hj⟩ := exists_coord_of_not_isTree hR (h := σH h) (fun e => by
    rw [relabel_pair] at e
    exact hwf.no_external h (σH.injective e)) ht
  rw [relabel_pair] at hj
  exact ⟨j, hj.imp (σH.symm_apply_eq.mpr ·) (σH.symm_apply_eq.mpr ·)⟩

end Relabel

end GE

open CtGraphs DISFact.GE

/-- **[R.15a.3.p2.v90f]** The quark-line pass sees both ends of the gluon on `vertexLeftQ a f`. -/
theorem vertexLeftQ_seenK {nf : ℕ} (a : Bool) (f : Fin nf)
    (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) :
    SeenK (vertexLeftQ a f) σV σH 5 (3 : Fin 5) ∧ SeenK (vertexLeftQ a f) σV σH 5 (4 : Fin 5) := by
  obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := vertexLeftQ a f) (σV := σV) (σH := σH)
    (u := (1 : Fin 5)) rfl
  have h0 : SeenK (vertexLeftQ a f) σV σH 0 w := h0
  have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
    fin_cases w <;> first
      | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
  rcases hw' with rfl | rfl
  · have h4 : SeenK (vertexLeftQ a f) σV σH 1 (4 : Fin 5) :=
      SeenK.step (Γ := vertexLeftQ a f) (n := 0) (8 : Fin 12) (by cases a <;> rfl) rfl h0
    have h3 : SeenK (vertexLeftQ a f) σV σH 1 (3 : Fin 5) :=
      SeenK.step (Γ := vertexLeftQ a f) (n := 0) (2 : Fin 12) (by cases a <;> rfl) rfl h0
    exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ.succ⟩
  · have h4 : SeenK (vertexLeftQ a f) σV σH 1 (4 : Fin 5) :=
      SeenK.step (Γ := vertexLeftQ a f) (n := 0) (7 : Fin 12) (by cases a <;> rfl) rfl h0
    have h1 : SeenK (vertexLeftQ a f) σV σH 2 (1 : Fin 5) :=
      SeenK.step (Γ := vertexLeftQ a f) (n := 1) (5 : Fin 12) (by cases a <;> rfl) rfl h4
    have h3 : SeenK (vertexLeftQ a f) σV σH 3 (3 : Fin 5) :=
      SeenK.step (Γ := vertexLeftQ a f) (n := 2) (2 : Fin 12) (by cases a <;> rfl) rfl h1
    exact ⟨h3.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.p2.v90f]** The quark-line pass sees both ends of the gluon on `vertexRightQ a f`. -/
theorem vertexRightQ_seenK {nf : ℕ} (a : Bool) (f : Fin nf)
    (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) :
    SeenK (vertexRightQ a f) σV σH 5 (3 : Fin 5) ∧ SeenK (vertexRightQ a f) σV σH 5 (4 : Fin 5) := by
  obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (Γ := vertexRightQ a f) (σV := σV) (σH := σH)
    (u := (1 : Fin 5)) rfl
  have h0 : SeenK (vertexRightQ a f) σV σH 0 w := h0
  have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
    fin_cases w <;> first
      | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
  rcases hw' with rfl | rfl
  · have h4 : SeenK (vertexRightQ a f) σV σH 1 (4 : Fin 5) :=
      SeenK.step (Γ := vertexRightQ a f) (n := 0) (8 : Fin 12) (by cases a <;> rfl) rfl h0
    have h2 : SeenK (vertexRightQ a f) σV σH 2 (2 : Fin 5) :=
      SeenK.step (Γ := vertexRightQ a f) (n := 1) (11 : Fin 12) (by cases a <;> rfl) rfl h4
    have h3 : SeenK (vertexRightQ a f) σV σH 3 (3 : Fin 5) :=
      SeenK.step (Γ := vertexRightQ a f) (n := 2) (3 : Fin 12) (by cases a <;> rfl) rfl h2
    exact ⟨h3.succ.succ, h4.succ.succ.succ.succ⟩
  · have h4 : SeenK (vertexRightQ a f) σV σH 1 (4 : Fin 5) :=
      SeenK.step (Γ := vertexRightQ a f) (n := 0) (7 : Fin 12) (by cases a <;> rfl) rfl h0
    have h3 : SeenK (vertexRightQ a f) σV σH 1 (3 : Fin 5) :=
      SeenK.step (Γ := vertexRightQ a f) (n := 0) (3 : Fin 12) (by cases a <;> rfl) rfl h0
    exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.p2.v90] The gluon is the chord of the UV loop** in every labelling of
`vertexLeftQ a f`: the canonical routing has the shell centre `κ = 1`. -/
theorem vertexLeftQ_centre_one {nf : ℕ} (a : Bool) (f : Fin nf)
    {σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)} {σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)}
    {S : Finset (Fin ((vertexLeftQ a f).relabel σV σH).g.nV)}
    {R' : MomentumRouting ((vertexLeftQ a f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexLeftQ a f).relabel σV σH) S = some R') :
    ∃ o u, Centre (vertexLeftQFrame a f) R'.unrelabel 1 o u := by
  have hI := vertexLeftQ_isDIS a f
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase
  obtain ⟨h3, h2⟩ := vertexLeftQ_seen a f σV σH
  obtain ⟨k3, k4⟩ := vertexLeftQ_seenK a f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hI.1.wf hW hR
    (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl h3 h2
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hI.1.wf hW hR (h := (4 : Fin 12))
    (by cases a <;> rfl) (by cases a <;> rfl) k3 k4
  refine ⟨o, u, centre_of_two_coords (vertexLeftQFrame a f) R'.unrelabel 1
    (by simp [FGraph.loops]) ?_ ?_ ?_ ?_⟩
  · rcases ho with h | h | h | h <;> rw [h] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rcases ho with h | h | h | h <;> rw [h] <;> rfl
  · rcases hu with h | h <;> rw [h] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h <;> rw [h] <;> rfl

/-- **[R.15a.3.p2.v90] The gluon is the chord of the UV loop** in every labelling of
`vertexRightQ a f`: the canonical routing has the shell centre `κ = −1`. -/
theorem vertexRightQ_centre_neg_one {nf : ℕ} (a : Bool) (f : Fin nf)
    {σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)} {σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)}
    {S : Finset (Fin ((vertexRightQ a f).relabel σV σH).g.nV)}
    {R' : MomentumRouting ((vertexRightQ a f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexRightQ a f).relabel σV σH) S = some R') :
    ∃ o u, Centre (vertexRightQFrame a f) R'.unrelabel (-1) o u := by
  have hI := vertexRightQ_isDIS a f
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase
  obtain ⟨h1, h3⟩ := vertexRightQ_seen a f σV σH
  obtain ⟨k3, k4⟩ := vertexRightQ_seenK a f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hI.1.wf hW hR
    (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl h1 h3
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hI.1.wf hW hR (h := (4 : Fin 12))
    (by cases a <;> rfl) (by cases a <;> rfl) k3 k4
  refine ⟨o, u, centre_of_two_coords (vertexRightQFrame a f) R'.unrelabel (-1)
    (by simp [FGraph.loops]) ?_ ?_ ?_ ?_⟩
  · rcases ho with h | h | h | h <;> rw [h] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rcases ho with h | h | h | h <;> rw [h] <;> rfl
  · rcases hu with h | h <;> rw [h] <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h <;> rw [h] <;> rfl

end DISFact
