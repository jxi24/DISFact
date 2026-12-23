import DISFact.Assembly.RouteVertex

/-!
# [R.15a.3.p2.v81] The canonical routing puts one loop on a target line

The spanning tree [GE.7b''] reaches every vertex off the target through lines off the target first. So
on a graph with two target legs exactly one target line is on the tree and the other carries a loop
coordinate. On the vertex skeletons the second loop then lies on the triangle, and every canonical
routing has one of the two shell centres of [R.15a.3.p2.v69h].
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v81a0]** The search records only allowed half-edges if its start does. -/
theorem Canon.bfsFrom_allowed_of_init (allowed : Fin Γ.g.nH → Bool) (init : Canon.VisMap Γ)
    (hi : ∀ v h, init v = some (some h) → allowed h = true) (n : ℕ) :
    ∀ v h, Canon.bfsFrom Γ allowed init n v = some (some h) → allowed h = true := by
  have hstep : ∀ (l : List (Fin Γ.g.nH)) (vis : Canon.VisMap Γ),
      (∀ v h, vis v = some (some h) → allowed h = true) →
      ∀ v h, l.foldl (Canon.stepFn Γ allowed) vis v = some (some h) → allowed h = true := by
    intro l
    induction l with
    | nil => intro vis hv; exact hv
    | cons e l ih =>
      intro vis hv
      refine ih _ fun v h hh => ?_
      rcases Canon.stepFn_cases allowed vis e with h1 | ⟨h1, -, -, h2⟩
      · rw [h1] at hh; exact hv v h hh
      · rw [h2] at hh
        by_cases hve : v = Γ.g.vtx e
        · subst hve
          rw [Function.update_self] at hh
          cases hh
          exact h1
        · rw [Function.update_of_ne hve] at hh
          exact hv v h hh
  induction n with
  | zero => exact hi
  | succ n ih => exact hstep _ _ ih

/-- **[R.15a.3.p2.v81a]** The search from the root records only allowed half-edges. -/
theorem Canon.bfsFrom_allowed (allowed : Fin Γ.g.nH → Bool) (n : ℕ) :
    ∀ v h, Canon.bfsFrom Γ allowed (Canon.rootInit Γ) n v = some (some h) → allowed h = true :=
  Canon.bfsFrom_allowed_of_init allowed _ (fun v h hh => by
    simp only [Canon.rootInit] at hh
    split_ifs at hh
    cases hh) n

/-- **[R.15a.3.p2.v81b]** One more sweep visits a neighbour along an allowed line. -/
theorem Canon.bfsFrom_step {allowed : Fin Γ.g.nH → Bool} {init : Canon.VisMap Γ} {n : ℕ}
    (h : Fin Γ.g.nH) (ha : allowed h = true)
    (hp : Canon.bfsFrom Γ allowed init n (Γ.g.vtx (Γ.g.pair h)) ≠ none) :
    Canon.bfsFrom Γ allowed init (n + 1) (Γ.g.vtx h) ≠ none :=
  Canon.bfsStep_grow allowed _ h ha hp

/-- **[R.15a.3.p2.v81c]** A visited vertex stays visited. -/
theorem Canon.bfsFrom_succ {allowed : Fin Γ.g.nH → Bool} {init : Canon.VisMap Γ} {n : ℕ}
    {v : Fin Γ.g.nV} (hv : Canon.bfsFrom Γ allowed init n v ≠ none) :
    Canon.bfsFrom Γ allowed init (n + 1) v ≠ none := by
  change Canon.bfsStep Γ allowed _ v ≠ none
  rwa [Canon.bfsStep_mono allowed _ v hv]

/-- **[R.15a.3.p2.v81d]** The up half-edge of a vertex reached by the first pass is off the target. -/
theorem Canon.up_not_atTarget (hW : Canon.hasCutWilson Γ = false) {v : Fin Γ.g.nV}
    (hv : Canon.bfsSeed Γ v ≠ none) {h : Fin Γ.g.nH} (hu : Canon.up Γ v = some h) :
    Canon.atTarget Γ h = false := by
  have h1 : Canon.bfs Γ v = Canon.bfsSeed Γ v := Canon.bfsFrom_mono _ _ _ v hv
  have h2 : Canon.bfsSeed Γ v = some (some h) := by
    rw [← h1]
    unfold Canon.up at hu
    cases hb : Canon.bfs Γ v with
    | none => simp [hb] at hu
    | some z => simpa [hb] using hu
  unfold Canon.bfsSeed at h2
  rw [hW] at h2
  have h3 := Canon.bfsFrom_allowed_of_init (fun h => !Canon.atTarget Γ h) (Canon.quarkSeed Γ)
    (fun w x hx => by
      have := Canon.bfsFrom_allowed _ _ w x hx
      simp only [Bool.and_eq_true] at this
      exact this.2) _ v h h2
  simpa using h3

/-- **[R.15a.3.p2.v81e]** A line off the spanning tree carries a loop coordinate of the canonical
routing [GE.7p']. -/
theorem exists_coord_of_not_isTree {S : Finset (Fin Γ.g.nV)} {R : MomentumRouting Γ}
    (hR : canonicalRoutingAvoiding Γ S = some R) {h : Fin Γ.g.nH} (hne : Γ.g.pair h ≠ h)
    (ht : Canon.isTree Γ h = false) : ∃ j, R.coord j = h ∨ R.coord j = Γ.g.pair h := by
  unfold canonicalRoutingAvoiding at hR
  split_ifs at hR with hlen hc
  obtain rfl := Option.some.inj hR
  have key : ∀ x ∈ Canon.chords Γ, ∃ j, Canon.coord hlen j = x := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨n, hlen ▸ hn⟩, rfl⟩
  have ht' : Canon.isTree Γ (Γ.g.pair h) = false := (Canon.isTree_pair h).trans ht
  rcases lt_or_gt_of_ne hne with hl | hl
  · obtain ⟨j, hj⟩ := key (Γ.g.pair h) (List.mem_filter.mpr ⟨List.mem_finRange _, by
      simp [Γ.g.pair_invol, ht', Fin.lt_def.mp hl]⟩)
    exact ⟨j, Or.inr hj⟩
  · obtain ⟨j, hj⟩ := key h (List.mem_filter.mpr ⟨List.mem_finRange _, by
      simp [ht, Fin.lt_def.mp hl]⟩)
    exact ⟨j, Or.inl hj⟩

/-- **[R.15a.3.p2.v81] One of two target lines carries a loop coordinate** of the canonical routing,
if the other ends of both are reached by the first pass. -/
theorem exists_coord_at_target (hW : Canon.hasCutWilson Γ = false) {S : Finset (Fin Γ.g.nV)}
    {R : MomentumRouting Γ} (hR : canonicalRoutingAvoiding Γ S = some R) {a b : Fin Γ.g.nH}
    (hab : a ≠ b) (hv : Γ.g.vtx a = Γ.g.vtx b) (hT : Γ.g.kind (Γ.g.vtx a) = .target)
    (ha : Canon.bfsSeed Γ (Γ.g.vtx (Γ.g.pair a)) ≠ none)
    (hb : Canon.bfsSeed Γ (Γ.g.vtx (Γ.g.pair b)) ≠ none)
    (hna : Γ.g.pair a ≠ a) (hnb : Γ.g.pair b ≠ b) :
    ∃ j, R.coord j = a ∨ R.coord j = Γ.g.pair a ∨ R.coord j = b ∨ R.coord j = Γ.g.pair b := by
  have hup : ∀ x, Γ.g.kind (Γ.g.vtx x) = .target →
      Canon.bfsSeed Γ (Γ.g.vtx (Γ.g.pair x)) ≠ none → Canon.isTree Γ x = true →
      Canon.up Γ (Γ.g.vtx x) = some x := by
    intro x hx hs ht
    simp only [Canon.isTree, Bool.or_eq_true, beq_iff_eq] at ht
    refine ht.resolve_right fun h => ?_
    have := Canon.up_not_atTarget hW hs h
    simp [Canon.atTarget, Γ.g.pair_invol, hx] at this
  by_cases h1 : Canon.isTree Γ a = true
  · by_cases h2 : Canon.isTree Γ b = true
    · have e1 := hup a hT ha h1
      have e2 := hup b (hv ▸ hT) hb h2
      rw [hv, e2] at e1
      exact absurd (Option.some.inj e1).symm hab
    · obtain ⟨j, hj⟩ := exists_coord_of_not_isTree hR hnb (by simpa using h2)
      exact ⟨j, by tauto⟩
  · obtain ⟨j, hj⟩ := exists_coord_of_not_isTree hR hna (by simpa using h1)
    exact ⟨j, by tauto⟩

/-- **[R.15a.3.p2.v81f]** With a photon vertex, the root [GE.7a'] is one. -/
theorem Canon.isRoot_photon {u v : Fin Γ.g.nV} (hu : (Γ.g.kind u).photonFlavor.isSome = true)
    (hv : Canon.isRoot Γ v = true) : (Γ.g.kind v).photonFlavor.isSome = true := by
  unfold Canon.isRoot at hv
  cases hf : (List.finRange Γ.g.nV).find? (fun u => (Γ.g.kind u).photonFlavor.isSome) with
  | none => exact absurd hu (by simpa using List.find?_eq_none.mp hf u (List.mem_finRange u))
  | some r =>
    rw [hf] at hv
    have hr := List.find?_some hf
    simp only [beq_iff_eq] at hv
    rw [hv]; exact hr

/-- **[R.15a.3.p2.v81g] The centre from one coordinate on a line with `β = 0`:** in a frame whose
half-edges have `β = 0`, `α = ±1` or `β = ±1`, `α = −κ β`, with two loops. -/
theorem centre_of_outer (F : TwoLoopFrame Γ) (R : MomentumRouting Γ) (K : ℤ → Prop)
    (hn : Γ.g.loops = 2)
    (hF : ∀ x, (F.β x = 0 ∧ (F.α x = 1 ∨ F.α x = -1)) ∨
      ((F.β x = 1 ∨ F.β x = -1) ∧ ∃ κ, K κ ∧ F.α x = -κ * F.β x))
    {o : Fin Γ.g.loops} (ho : F.β (R.coord o) = 0) :
    ∃ κ u, K κ ∧ Centre F R κ o u := by
  obtain ⟨u, hne, hall⟩ : ∃ u, o ≠ u ∧ ∀ j, j = o ∨ j = u := by
    have : ∀ (n : ℕ), n = 2 → ∀ o : Fin n, ∃ u, o ≠ u ∧ ∀ j, j = o ∨ j = u := by
      rintro n rfl; decide
    exact this _ hn o
  have hao : F.α (R.coord o) = 1 ∨ F.α (R.coord o) = -1 := by
    rcases hF (R.coord o) with h | ⟨h, -⟩
    · exact h.2
    · rw [ho] at h; omega
  rcases hF (R.coord u) with ⟨hb, -⟩ | ⟨hb, κ, hK, ha⟩
  · exfalso
    have ou := F.eq _ (R.conserved u) (R.coord o)
    have uu := F.eq _ (R.conserved u) (R.coord u)
    simp only [R.coord_loop, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, ho, hb,
      zero_mul, add_zero] at ou uu
    have hcu : R.loopCoeff F.c u = 0 := by
      rcases hao with h | h <;> rw [h] at ou <;> omega
    rw [hcu] at uu
    omega
  · exact ⟨κ, u, hK, centre_of_coord F R κ hne hall hao ho hb ha⟩

section Relabel

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v81h]** The pass off the target of [GE.7b6] on a relabelled graph, at an old vertex
(old → new, B94 item 4: started from the root → from the quark-line pass [GE.7b7]). -/
def Seen (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (n : ℕ)
    (w : Fin Γ.g.nV) : Prop :=
  Canon.bfsFrom (Γ.relabel σV σH) (fun h => !Canon.atTarget (Γ.relabel σV σH) h)
    (Canon.quarkSeed (Γ.relabel σV σH)) n (σV w) ≠ none

/-- **[R.15a.3.p2.v81h]** One more sweep sees a neighbour along a line off the target. -/
theorem Seen.step {n : ℕ} (h : Fin Γ.g.nH) (ha : Canon.atTarget Γ h = false)
    (hp : Seen Γ σV σH n (Γ.g.vtx (Γ.g.pair h))) : Seen Γ σV σH (n + 1) (Γ.g.vtx h) := by
  have e1 : (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) := relabel_vtx Γ σV σH h
  have e2 : (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) =
      σV (Γ.g.vtx (Γ.g.pair h)) := by rw [relabel_pair, relabel_vtx]
  have ha' : Canon.atTarget (Γ.relabel σV σH) (σH h) = false := by
    rw [← ha]
    simp only [Canon.atTarget, relabel_pair, relabel_vtx, relabel_kind]
  have h1 := Canon.bfsFrom_step (Γ := Γ.relabel σV σH)
    (allowed := fun h => !Canon.atTarget (Γ.relabel σV σH) h)
    (init := Canon.quarkSeed (Γ.relabel σV σH)) (n := n) (σH h) (by simp [ha'])
    (by rw [e2]; exact hp)
  rw [e1] at h1
  exact h1

/-- **[R.15a.3.p2.v81h]** A seen vertex stays seen. -/
theorem Seen.succ {n : ℕ} {w : Fin Γ.g.nV} (h : Seen Γ σV σH n w) : Seen Γ σV σH (n + 1) w :=
  Canon.bfsFrom_succ h

/-- **[R.15a.3.p2.v81i0]** The root of a relabelled graph with a photon vertex is an old photon
vertex. -/
theorem exists_rootInit_photon {u : Fin Γ.g.nV} (hu : (Γ.g.kind u).photonFlavor.isSome = true) :
    ∃ w, (Γ.g.kind w).photonFlavor.isSome = true ∧
      Canon.rootInit (Γ.relabel σV σH) (σV w) ≠ none := by
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ.relabel σV σH) (Fin.pos u)
  obtain ⟨w, rfl⟩ := σV.surjective r
  have h1 : Canon.isRoot (Γ.relabel σV σH) (σV w) = true := (hr _).mpr rfl
  refine ⟨w, ?_, by simp [Canon.rootInit, h1]⟩
  have h2 := Canon.isRoot_photon (Γ := Γ.relabel σV σH) (u := σV u)
    (by rw [relabel_kind]; exact hu) h1
  rwa [relabel_kind] at h2

/-- **[R.15a.3.p2.v81i]** The search on a relabelled graph with a photon vertex starts at an old
photon vertex. -/
theorem exists_seen_photon {u : Fin Γ.g.nV} (hu : (Γ.g.kind u).photonFlavor.isSome = true) :
    ∃ w, (Γ.g.kind w).photonFlavor.isSome = true ∧ Seen Γ σV σH 0 w := by
  obtain ⟨w, hw, h0⟩ := exists_rootInit_photon (σV := σV) (σH := σH) hu
  refine ⟨w, hw, ?_⟩
  change Canon.quarkSeed (Γ.relabel σV σH) (σV w) ≠ none
  unfold Canon.quarkSeed
  rwa [Canon.bfsFrom_mono (Γ := Γ.relabel σV σH) _ _ _ (σV w) h0]

/-- **[R.15a.3.p2.v81j] [R.15a.3.p2.v81] on a relabelled graph**, in the old labels. -/
theorem exists_coord_at_target_unrelabel (hwf : Γ.g.WellFormed)
    (hW : Canon.hasCutWilson Γ = false) {S : Finset (Fin (Γ.relabel σV σH).g.nV)}
    {R' : MomentumRouting (Γ.relabel σV σH)}
    (hR : canonicalRoutingAvoiding (Γ.relabel σV σH) S = some R') {a b : Fin Γ.g.nH}
    (hab : a ≠ b) (hv : Γ.g.vtx a = Γ.g.vtx b) (hT : Γ.g.kind (Γ.g.vtx a) = .target)
    (ha : Seen Γ σV σH Γ.g.nV (Γ.g.vtx (Γ.g.pair a)))
    (hb : Seen Γ σV σH Γ.g.nV (Γ.g.vtx (Γ.g.pair b))) :
    ∃ j, R'.unrelabel.coord j = a ∨ R'.unrelabel.coord j = Γ.g.pair a ∨
      R'.unrelabel.coord j = b ∨ R'.unrelabel.coord j = Γ.g.pair b := by
  have hW' : Canon.hasCutWilson (Γ.relabel σV σH) = false := by
    unfold Canon.hasCutWilson at hW ⊢
    rw [List.any_eq_false] at hW ⊢
    intro x _
    obtain ⟨h, rfl⟩ := σH.surjective x
    rw [Canon.cutWilson_relabel]
    exact hW h (List.mem_finRange h)
  have hs : ∀ w, Seen Γ σV σH Γ.g.nV w → Canon.bfsSeed (Γ.relabel σV σH) (σV w) ≠ none := by
    intro w hw
    unfold Canon.bfsSeed
    rw [hW']
    exact hw
  have hne : ∀ x, (Γ.relabel σV σH).g.pair (σH x) ≠ σH x := fun x h => by
    rw [relabel_pair] at h
    exact hwf.no_external x (σH.injective h)
  obtain ⟨j, hj⟩ := exists_coord_at_target hW' hR (a := σH a) (b := σH b)
    (fun h => hab (σH.injective h)) (by rw [relabel_vtx, relabel_vtx, hv])
    (by rw [relabel_vtx, relabel_kind]; exact hT)
    (by rw [relabel_pair, relabel_vtx]; exact hs _ ha)
    (by rw [relabel_pair, relabel_vtx]; exact hs _ hb) (hne a) (hne b)
  rw [relabel_pair, relabel_pair] at hj
  refine ⟨j, ?_⟩
  change σH.symm (R'.coord j) = _ ∨ σH.symm (R'.coord j) = _ ∨ σH.symm (R'.coord j) = _ ∨
    σH.symm (R'.coord j) = _
  exact hj.imp (σH.symm_apply_eq.mpr ·) (Or.imp (σH.symm_apply_eq.mpr ·)
    (Or.imp (σH.symm_apply_eq.mpr ·) (σH.symm_apply_eq.mpr ·)))

end Relabel

end GE

open CtGraphs DISFact.GE

/-- **[R.15a.3.p2.v81k]** The first pass sees the neighbours of the target on `vertexLeftQ a f`. -/
theorem vertexLeftQ_seen {nf : ℕ} (a : Bool) (f : Fin nf)
    (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) :
    Seen (vertexLeftQ a f) σV σH 5 (3 : Fin 5) ∧ Seen (vertexLeftQ a f) σV σH 5 (2 : Fin 5) := by
  obtain ⟨w, hw, h0⟩ := exists_seen_photon (Γ := vertexLeftQ a f) (σV := σV) (σH := σH)
    (u := (1 : Fin 5)) rfl
  have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
    fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
  rcases hw' with rfl | rfl
  · have h4 : Seen (vertexLeftQ a f) σV σH 1 (4 : Fin 5) :=
      Seen.step (Γ := vertexLeftQ a f) (n := 0) (8 : Fin 12) rfl h0
    have h3 : Seen (vertexLeftQ a f) σV σH 1 (3 : Fin 5) :=
      Seen.step (Γ := vertexLeftQ a f) (n := 0) (2 : Fin 12) rfl h0
    have h2 : Seen (vertexLeftQ a f) σV σH 2 (2 : Fin 5) :=
      Seen.step (Γ := vertexLeftQ a f) (n := 1) (11 : Fin 12) rfl h4
    exact ⟨h3.succ.succ.succ.succ, h2.succ.succ.succ⟩
  · have h4 : Seen (vertexLeftQ a f) σV σH 1 (4 : Fin 5) :=
      Seen.step (Γ := vertexLeftQ a f) (n := 0) (7 : Fin 12) rfl h0
    have h3 : Seen (vertexLeftQ a f) σV σH 2 (3 : Fin 5) :=
      Seen.step (Γ := vertexLeftQ a f) (n := 1) (4 : Fin 12) rfl h4
    exact ⟨h3.succ.succ.succ, h0.succ.succ.succ.succ.succ⟩

/-- **[R.15a.3.p2.v81k]** The first pass sees the neighbours of the target on `vertexRightQ a f`. -/
theorem vertexRightQ_seen {nf : ℕ} (a : Bool) (f : Fin nf)
    (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)) (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) :
    Seen (vertexRightQ a f) σV σH 5 (1 : Fin 5) ∧ Seen (vertexRightQ a f) σV σH 5 (3 : Fin 5) := by
  obtain ⟨w, hw, h0⟩ := exists_seen_photon (Γ := vertexRightQ a f) (σV := σV) (σH := σH)
    (u := (1 : Fin 5)) rfl
  have hw' : w = (1 : Fin 5) ∨ w = (2 : Fin 5) := by
    fin_cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hw (by simp [VertexKind.photonFlavor])
  rcases hw' with rfl | rfl
  · have h4 : Seen (vertexRightQ a f) σV σH 1 (4 : Fin 5) :=
      Seen.step (Γ := vertexRightQ a f) (n := 0) (8 : Fin 12) rfl h0
    have h3 : Seen (vertexRightQ a f) σV σH 2 (3 : Fin 5) :=
      Seen.step (Γ := vertexRightQ a f) (n := 1) (4 : Fin 12) rfl h4
    exact ⟨h0.succ.succ.succ.succ.succ, h3.succ.succ.succ⟩
  · have h4 : Seen (vertexRightQ a f) σV σH 1 (4 : Fin 5) :=
      Seen.step (Γ := vertexRightQ a f) (n := 0) (7 : Fin 12) rfl h0
    have h3 : Seen (vertexRightQ a f) σV σH 1 (3 : Fin 5) :=
      Seen.step (Γ := vertexRightQ a f) (n := 0) (3 : Fin 12) rfl h0
    have h1 : Seen (vertexRightQ a f) σV σH 2 (1 : Fin 5) :=
      Seen.step (Γ := vertexRightQ a f) (n := 1) (5 : Fin 12) rfl h4
    exact ⟨h1.succ.succ.succ, h3.succ.succ.succ.succ⟩

/-- **[R.15a.3.p2.v82] Every canonical routing of a relabelled `vertexLeftQ a f` has one of the two
shell centres** `κ = 0` (quark chord) or `κ = 1` (gluon chord). -/
theorem vertexLeftQ_exists_centre {nf : ℕ} (a : Bool) (f : Fin nf)
    {σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV)} {σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)}
    {S : Finset (Fin ((vertexLeftQ a f).relabel σV σH).g.nV)}
    {R' : MomentumRouting ((vertexLeftQ a f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexLeftQ a f).relabel σV σH) S = some R') :
    ∃ κ o u, (κ = 0 ∨ κ = 1) ∧ Centre (vertexLeftQFrame a f) R'.unrelabel κ o u := by
  have hI := vertexLeftQ_isDIS a f
  obtain ⟨h3, h2⟩ := vertexLeftQ_seen a f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hI.1.wf
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) hR
    (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl h3 h2
  obtain ⟨κ, u, hκ, hC⟩ := centre_of_outer (vertexLeftQFrame a f) R'.unrelabel
    (fun κ => κ = 0 ∨ κ = 1) (by simp [FGraph.loops]) (fun x => by
      fin_cases x <;> first
        | exact Or.inl ⟨rfl, Or.inl rfl⟩ | exact Or.inl ⟨rfl, Or.inr rfl⟩
        | exact Or.inr ⟨Or.inl rfl, 0, Or.inl rfl, rfl⟩ | exact Or.inr ⟨Or.inr rfl, 0, Or.inl rfl, rfl⟩
        | exact Or.inr ⟨Or.inl rfl, 1, Or.inr rfl, rfl⟩ | exact Or.inr ⟨Or.inr rfl, 1, Or.inr rfl, rfl⟩)
    (o := o) (by rcases ho with h | h | h | h <;> rw [h] <;> rfl)
  exact ⟨κ, o, u, hκ, hC⟩

/-- **[R.15a.3.p2.v82] Every canonical routing of a relabelled `vertexRightQ a f` has one of the two
shell centres** `κ = 0` (quark chord) or `κ = −1` (gluon chord). -/
theorem vertexRightQ_exists_centre {nf : ℕ} (a : Bool) (f : Fin nf)
    {σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)} {σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)}
    {S : Finset (Fin ((vertexRightQ a f).relabel σV σH).g.nV)}
    {R' : MomentumRouting ((vertexRightQ a f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexRightQ a f).relabel σV σH) S = some R') :
    ∃ κ o u, (κ = 0 ∨ κ = -1) ∧ Centre (vertexRightQFrame a f) R'.unrelabel κ o u := by
  have hI := vertexRightQ_isDIS a f
  obtain ⟨h1, h3⟩ := vertexRightQ_seen a f σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hI.1.wf
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) hR
    (a := (0 : Fin 12)) (b := (1 : Fin 12)) (by simp) rfl rfl h1 h3
  obtain ⟨κ, u, hκ, hC⟩ := centre_of_outer (vertexRightQFrame a f) R'.unrelabel
    (fun κ => κ = 0 ∨ κ = -1) (by simp [FGraph.loops]) (fun x => by
      fin_cases x <;> first
        | exact Or.inl ⟨rfl, Or.inl rfl⟩ | exact Or.inl ⟨rfl, Or.inr rfl⟩
        | exact Or.inr ⟨Or.inl rfl, 0, Or.inl rfl, rfl⟩ | exact Or.inr ⟨Or.inr rfl, 0, Or.inl rfl, rfl⟩
        | exact Or.inr ⟨Or.inl rfl, -1, Or.inr rfl, rfl⟩
        | exact Or.inr ⟨Or.inr rfl, -1, Or.inr rfl, rfl⟩)
    (o := o) (by rcases ho with h | h | h | h <;> rw [h] <;> rfl)
  exact ⟨κ, o, u, hκ, hC⟩

end DISFact
