import DISFact.Assembly.RouteGluonChord
import DISFact.Assembly.UVCatEarsN1Regroup

/-!
# [R.15a.3.E.h2n17] The [GE.19a] entry on every labelling of the N1 skeletons

The root [GE.7a'] is the corrected photon vertex: the other one has both lines at the target ([GE.7a11]). The
quark-line pass [GE.7b7] reaches both neighbours `3`, `4` of the triangle in one sweep, for every order of vertices
and half-edges. So the gluon is a chord, one of the target legs of `3`, `4` is a chord, and conservation puts the
third chord on the other chain. The gluon's fundamental cycle is then the triangle, and the other two loops pass
the target. With [R.15a.3.E.h2n16] this gives [R.15a.3.E.h2n].
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2n17a]** A `filterMap` over `Fin n` that keeps one element. -/
theorem filterMap_eq_singleton {n : ℕ} {β : Type*} {u : Fin n} (F : Fin n → Option β) {y : β} (hu : F u = some y)
    (ho : ∀ j, j ≠ u → F j = none) : (List.finRange n).filterMap F = [y] := by
  have h : ∀ l : List (Fin n), l.Nodup → u ∈ l → l.filterMap F = [y] := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a l ih =>
      intro hn hm
      rw [List.nodup_cons] at hn
      by_cases ha : a = u
      · subst ha
        rw [List.filterMap_cons_some hu]
        exact congrArg _ (List.filterMap_eq_nil_iff.mpr fun b hb => ho b fun e => hn.1 (e ▸ hb))
      · rw [List.filterMap_cons_none (ho a ha)]
        exact ih hn.2 ((List.mem_cons.mp hm).resolve_left (Ne.symm ha))
  exact h _ (List.nodup_finRange n) (List.mem_finRange u)

/-- **[R.15a.3.E.h2n17b]** The number of lines of a loop is half its number of half-edges. -/
theorem two_mul_length_lines (hfix : ∀ h, Γ.g.pair h ≠ h) (R : MomentumRouting Γ) (u : Fin Γ.g.loops) :
    2 * ((List.finRange Γ.g.nH).filter fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0).length =
      (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0).card := by
  classical
  have hpc : ∀ h, R.loopCoeff (Γ.g.pair h) u ≠ 0 ↔ R.loopCoeff h u ≠ 0 := fun h => by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]
  let A := Finset.univ.filter fun h => h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0
  let B := Finset.univ.filter fun h => Γ.g.pair h < h ∧ R.loopCoeff h u ≠ 0
  have hA : ((List.finRange Γ.g.nH).filter fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0).length =
      A.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext h
    simp [A]
  have hAB : A.card = B.card := Finset.card_bij' (fun h _ => Γ.g.pair h) (fun h _ => Γ.g.pair h)
    (fun h hh => by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨by rw [Γ.g.pair_invol]; exact hh.1, (hpc h).2 hh.2⟩)
    (fun h hh => by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact ⟨by rw [Γ.g.pair_invol]; exact hh.1, (hpc h).2 hh.2⟩)
    (fun h _ => Γ.g.pair_invol h) (fun h _ => Γ.g.pair_invol h)
  have hU : (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0) = A ∪ B := by
    ext h
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := lt_or_gt_of_ne (hfix h)
    tauto
  have hd : Disjoint A B := Finset.disjoint_left.2 fun h h1 h2 => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact absurd h1.1 (not_lt.2 h2.1.le)
  rw [hA, hU, Finset.card_union_of_disjoint hd, ← hAB, two_mul]

/-- **[R.15a.3.E.h2n17c] One vertex entry:** if every loop but `u` passes a target half-edge, and `u` runs through
three uncut lines off the target, one of them at a photon vertex, then [GE.19a] has exactly the vertex entry `u`. -/
theorem uvSubsOf_eq_vertex (hfix : ∀ h, Γ.g.pair h ≠ h) (R : MomentumRouting Γ) (u : Fin Γ.g.loops)
    (hcut : ∀ h, Canon.isCut Γ h = false)
    (ho : ∀ j, j ≠ u → ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧ R.loopCoeff h j ≠ 0)
    (hu : ∀ h, R.loopCoeff h u ≠ 0 → Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (hc : (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0).card = 6)
    (hp : ∃ h, R.loopCoeff h u ≠ 0 ∧ (Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome = true) :
    uvSubsOf R = [⟨u, .vertex⟩] := by
  have hpc : ∀ h j, R.loopCoeff h j ≠ 0 → R.loopCoeff (Γ.g.pair h) j ≠ 0 := fun h j hh => by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have hlen := two_mul_length_lines hfix R u
  rw [hc] at hlen
  refine filterMap_eq_singleton (u := u) _ ?_ fun j hj => ?_
  · dsimp only
    rw [ite_eq_right, ite_eq_right, ite_eq_left]
    · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.or_eq_true]
      refine ⟨by omega, ?_⟩
      obtain ⟨h, h1, h2⟩ := hp
      rcases lt_or_gt_of_ne (hfix h) with hl | hl
      · exact ⟨Γ.g.pair h, by simp [Γ.g.pair_invol, hl, hpc h u h1], .inr (by rw [Γ.g.pair_invol]; exact h2)⟩
      · exact ⟨h, by simp [hl, h1], .inl h2⟩
    · simp only [Bool.and_eq_true, beq_iff_eq]
      intro h
      omega
    · simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and]
      refine ⟨fun h hh => ?_, fun h _ => by simp [hcut h]⟩
      have h1 : R.loopCoeff h u ≠ 0 := by simpa using (List.mem_filter.1 hh).2 |> fun z => (Bool.and_eq_true_iff.1 z).2
      simp [hu h h1, hu _ (hpc h u h1)]
  · dsimp only
    rw [ite_eq_left]
    obtain ⟨h, h1, h2⟩ := ho j hj
    simp only [Bool.or_eq_true, List.any_eq_true]
    left
    rcases lt_or_gt_of_ne (hfix h) with hl | hl
    · exact ⟨Γ.g.pair h, by simp [Γ.g.pair_invol, hl, hpc h j h2], .inr (by simp [Γ.g.pair_invol, h1])⟩
    · exact ⟨h, by simp [hl, h2], .inl (by simp [h1])⟩

/-- **[R.15a.3.E.h2n17d]** Conserved flows on the N1 skeletons, in the half-edge labels of vertex `L`. -/
structure N1Flow (y : Fin 14 → ℤ) : Prop where
  /-- antisymmetry on the lines -/
  pair : y 9 = -y 0 ∧ y 11 = -y 1 ∧ y 7 = -y 2 ∧ y 6 = -y 3 ∧ y 12 = -y 4 ∧ y 8 = -y 5 ∧ y 13 = -y 10
  /-- conservation at the vertices -/
  cons : y 0 + y 1 + y 2 + y 3 = 0 ∧ y 4 + y 5 = 0 ∧ y 6 + y 7 = 0 ∧ y 8 + y 9 + y 10 = 0 ∧ y 11 + y 12 + y 13 = 0

/-- **[R.15a.3.E.h2n17d]** A flow without gluon component that vanishes on the target half-edges vanishes. -/
theorem N1Flow.eq_zero {y : Fin 14 → ℤ} (h : N1Flow y) (hg : y 10 = 0) (h0 : y 0 = 0) (h1 : y 1 = 0) (h2 : y 2 = 0)
    (h3 : y 3 = 0) (x : Fin 14) : y x = 0 := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5⟩ := h
  fin_cases x <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- **[R.15a.3.E.h2n17d]** A flow without gluon component and without the target leg `0` lives on the other chain. -/
theorem N1Flow.chain {y : Fin 14 → ℤ} (h : N1Flow y) (hg : y 10 = 0) (h0 : y 0 = 0) (x : Fin 14) (hx : y x ≠ 0) :
    x = 2 ∨ x = 3 ∨ x = 6 ∨ x = 7 := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5⟩ := h
  fin_cases x <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hx ⊢ <;>
    first | (exfalso; omega) | decide

/-- **[R.15a.3.E.h2n17d]** A flow with gluon component `±1` that vanishes on the target half-edges is the triangle. -/
theorem N1Flow.triangle {y : Fin 14 → ℤ} (h : N1Flow y) (hg : y 10 ≠ 0) (h0 : y 0 = 0) (h1 : y 1 = 0) (h2 : y 2 = 0)
    (h3 : y 3 = 0) (x : Fin 14) : y x ≠ 0 ↔ x ∈ ({4, 5, 8, 10, 12, 13} : Finset (Fin 14)) := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5⟩ := h
  fin_cases x <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    first | exact iff_of_true (by omega) (by decide) | exact iff_of_false (by omega) (by decide)

/-- **[R.15a.3.E.h2n17e] The loops of N1:** three flows with coordinates `C j`; if one coordinate is the gluon and
another a target leg of the triangle, the third is on the other chain and the gluon's loop avoids the target. -/
theorem n1_loops {n : ℕ} (hn : n = 3) (y : Fin 14 → Fin n → ℤ) (hy : ∀ j, N1Flow fun h => y h j) (C : Fin n → Fin 14)
    (hC : ∀ j k, y (C j) k = if k = j then 1 else 0) {o u : Fin n} (hu : C u = 10 ∨ C u = 13)
    (ho : C o = 0 ∨ C o = 9 ∨ C o = 1 ∨ C o = 11) :
    y 10 u ≠ 0 ∧ (∀ j, j ≠ u → y 10 j = 0) ∧ y 0 u = 0 ∧ y 1 u = 0 ∧ y 2 u = 0 ∧ y 3 u = 0 := by
  have hou : o ≠ u := by rintro rfl; rcases hu with h | h <;> rw [h] at ho <;> revert ho <;> decide
  obtain ⟨p, hpu, hpo⟩ : ∃ p, p ≠ u ∧ p ≠ o := by
    subst hn; revert o u; intro o u _ _ _; clear * -; revert o u; decide
  have g : ∀ j, y 10 j = 0 ↔ y (C u) j = 0 := fun j => by
    have := (hy j).pair.2.2.2.2.2.2
    rcases hu with h | h <;> rw [h] <;> omega
  have t : ∀ j, y 10 j = 0 ∨ y 0 j + y 1 j = 0 := fun j => by
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5⟩ := hy j
    right; omega
  have t' : ∀ j, y 0 j + y 1 j = 0 := fun j => by
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5⟩ := hy j
    omega
  have l : ∀ j, j ≠ o → y 0 j = 0 := fun j hj => by
    have e := hC o j
    rw [if_neg hj] at e
    have a1 := (hy j).pair.1
    have a2 := (hy j).pair.2.1
    have := t' j
    rcases ho with h | h | h | h <;> rw [h] at e <;> omega
  have gz : ∀ j, j ≠ u → y 10 j = 0 := fun j hj => (g j).2 (by rw [hC, if_neg hj])
  have hp := (hy p).chain (gz p hpu) (l p hpo) (C p) (by change y (C p) p ≠ 0; rw [hC, if_pos rfl]; decide)
  have e := hC p u
  rw [if_neg hpu.symm] at e
  have h0 := l u hou.symm
  have := t' u
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, b1, b2, b3, b4, b5⟩ := hy u
  refine ⟨fun h => ?_, gz, h0, by omega, ?_, ?_⟩
  · have := (g u).1 h
    rw [hC, if_pos rfl] at this
    exact absurd this one_ne_zero
  all_goals rcases hp with h | h | h | h <;> rw [h] at e <;> omega

/-- **[R.15a.3.E.h2n17f] The entry from the coordinates**, for a graph whose half-edges are named by `E` as those of
the N1 skeleton, vertex `L`. -/
theorem uvSubsOf_of_n1Names (E : Fin 14 ≃ Fin Γ.g.nH) (hfix : ∀ h, Γ.g.pair h ≠ h) (hloops : Γ.g.loops = 3)
    (hcut : ∀ h, Canon.isCut Γ h = false) (R : MomentumRouting Γ)
    (hy : ∀ j, N1Flow fun h => R.loopCoeff (E h) j)
    (hT : ∀ h ∈ ({0, 1, 2, 3} : Finset (Fin 14)), Γ.g.kind (Γ.g.vtx (E h)) = .target)
    (hN : ∀ h ∈ ({4, 5, 8, 10, 12, 13} : Finset (Fin 14)), Γ.g.kind (Γ.g.vtx (E h)) ≠ .target)
    (hph : (Γ.g.kind (Γ.g.vtx (E 4))).photonFlavor.isSome = true) {o u : Fin Γ.g.loops}
    (hu : R.coord u = E 10 ∨ R.coord u = E 13)
    (ho : R.coord o = E 0 ∨ R.coord o = E 9 ∨ R.coord o = E 1 ∨ R.coord o = E 11) :
    uvSubsOf R = [⟨u, .vertex⟩] := by
  obtain ⟨hg, hz, h0, h1, h2, h3⟩ := n1_loops hloops (fun h j => R.loopCoeff (E h) j) hy (fun j => E.symm (R.coord j))
    (fun j k => by
      simp only [Equiv.apply_symm_apply, R.coord_loop, Pi.single_apply])
    (hu.imp E.symm_apply_eq.mpr E.symm_apply_eq.mpr)
    (ho.imp E.symm_apply_eq.mpr (Or.imp E.symm_apply_eq.mpr (Or.imp E.symm_apply_eq.mpr E.symm_apply_eq.mpr)))
  have ht := (hy u).triangle hg h0 h1 h2 h3
  refine uvSubsOf_eq_vertex hfix R u hcut (fun j hj => ?_) (fun h hh => ?_) ?_ ⟨E 4, (ht 4).2 (by decide), hph⟩
  · by_contra hc
    push Not at hc
    have h := (hy j).eq_zero (hz j hj) (hc _ (hT 0 (by decide))) (hc _ (hT 1 (by decide)))
      (hc _ (hT 2 (by decide))) (hc _ (hT 3 (by decide))) (E.symm (R.coord j))
    simp only [Equiv.apply_symm_apply, R.coord_loop, Pi.single_eq_same] at h
    exact absurd h one_ne_zero
  · obtain ⟨x, rfl⟩ := E.surjective h
    exact hN x ((ht x).1 hh)
  · have e : (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0) =
        ({4, 5, 8, 10, 12, 13} : Finset (Fin 14)).map E.toEmbedding := by
      ext h
      obtain ⟨x, rfl⟩ := E.surjective h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ht x).trans (Finset.mem_map' E.toEmbedding).symm
    rw [e, Finset.card_map]
    rfl

section Relabel

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.E.h2n17g]** The root of a relabelled graph is an old photon vertex with a line off the target, if
there is one ([GE.7a11]). -/
theorem exists_rootInit_offTarget {a : Fin Γ.g.nH} (hu : (Γ.g.kind (Γ.g.vtx a)).photonFlavor.isSome = true)
    (ha : Canon.atTarget Γ a = false) :
    ∃ b, (Γ.g.kind (Γ.g.vtx b)).photonFlavor.isSome = true ∧ Canon.atTarget Γ b = false ∧
      Canon.rootInit (Γ.relabel σV σH) (σV (Γ.g.vtx b)) ≠ none := by
  have hat : ∀ h, Canon.atTarget (Γ.relabel σV σH) (σH h) = Canon.atTarget Γ h := fun h => by
    simp only [Canon.atTarget, relabel_pair, relabel_vtx, relabel_kind]
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ.relabel σV σH) (Fin.pos (Γ.g.vtx a))
  have h1 : Canon.isRoot (Γ.relabel σV σH) r = true := (hr _).mpr rfl
  obtain ⟨h2, h3⟩ := Canon.isRoot_hasOffTargetLine (Γ := Γ.relabel σV σH) (u := σV (Γ.g.vtx a))
    (by rw [relabel_kind]; exact hu)
    ((Canon.hasOffTargetLine_iff _).2 ⟨σH a, relabel_vtx Γ σV σH a, (hat a).trans ha⟩) h1
  obtain ⟨b', hb, hb'⟩ := (Canon.hasOffTargetLine_iff _).1 h3
  obtain ⟨b, rfl⟩ := σH.surjective b'
  rw [relabel_vtx] at hb
  subst hb
  rw [relabel_kind] at h2
  exact ⟨b, h2, (hat b).symm.trans hb', by simp [Canon.rootInit, h1]⟩

/-- **[R.15a.3.E.h2n17g]** What the quark-line pass sees, the pass off the target sees. -/
theorem SeenK.seen {w : Fin Γ.g.nV} (h : SeenK Γ σV σH Γ.g.nV w) : Seen Γ σV σH Γ.g.nV w := by
  have h' : Canon.quarkSeed (Γ.relabel σV σH) (σV w) ≠ none := Canon.quarkSeed_of_reached h
  unfold Seen
  rwa [Canon.bfsFrom_mono (Γ := Γ.relabel σV σH) _ _ _ (σV w) h']

end Relabel

/-- **[R.15a.3.E.h2n17h]** A graph failing [R.15a.3.keep] with a canonical routing and no cut Wilson line has the
canonical routing [GE.7p] as its routing [GE.7]: it has no region. -/
theorem routing_eq_canonicalRouting_of_not_keep (hk : ¬ Keep Γ) (hW : Canon.hasCutWilson Γ = false)
    {R : MomentumRouting Γ} (hR : canonicalRouting Γ = some R) : routing Γ = some R := by
  have he : Γ.regionUnion = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨S, -⟩ := (CutGraph.mem_regionUnion v).1 hv
    exact hk (keep_of_region S)
  have hR' : canonicalRoutingAvoiding Γ Γ.regionUnion = some R := by rw [he]; exact hR
  unfold routing
  rw [hW]
  simp only [Bool.false_eq_true, ite_false]
  rw [hR']

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2n17i]** The quark-line pass sees the vertices `3`, `4` on every labelling of N1, vertex `L`. -/
theorem n1L_seenK (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) :
    SeenK (catEarsVertexLeftFG f g) σV σH 5 (3 : Fin 5) ∧ SeenK (catEarsVertexLeftFG f g) σV σH 5 (4 : Fin 5) := by
  obtain ⟨b, hb, hb', h0⟩ := exists_rootInit_offTarget (Γ := catEarsVertexLeftFG f g) (σV := σV) (σH := σH)
    (a := (4 : Fin 14)) rfl rfl
  have hw : (catEarsVertexLeftFG f g).g.vtx b = (1 : Fin 5) := by
    revert hb hb'; clear h0; revert b
    intro (b : Fin 14)
    fin_cases b <;> simp [VertexKind.photonFlavor, Canon.atTarget]
  rw [hw] at h0
  have h0 : SeenK (catEarsVertexLeftFG f g) σV σH 0 (1 : Fin 5) := h0
  have h3 : SeenK (catEarsVertexLeftFG f g) σV σH 1 (3 : Fin 5) :=
    SeenK.step (Γ := catEarsVertexLeftFG f g) (n := 0) (8 : Fin 14) rfl rfl h0
  have h4 : SeenK (catEarsVertexLeftFG f g) σV σH 1 (4 : Fin 5) :=
    SeenK.step (Γ := catEarsVertexLeftFG f g) (n := 0) (12 : Fin 14) rfl rfl h0
  exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.E.h2n17i]** The quark-line pass sees the vertices `3`, `4` on every labelling of N1, vertex `R`. -/
theorem n1R_seenK (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) :
    SeenK (catEarsVertexRightFG f g) σV σH 5 (3 : Fin 5) ∧ SeenK (catEarsVertexRightFG f g) σV σH 5 (4 : Fin 5) := by
  obtain ⟨b, hb, hb', h0⟩ := exists_rootInit_offTarget (Γ := catEarsVertexRightFG f g) (σV := σV) (σH := σH)
    (a := (6 : Fin 14)) rfl rfl
  have hw : (catEarsVertexRightFG f g).g.vtx b = (2 : Fin 5) := by
    revert hb hb'; clear h0; revert b
    intro (b : Fin 14)
    fin_cases b <;> simp [VertexKind.photonFlavor, Canon.atTarget]
  rw [hw] at h0
  have h0 : SeenK (catEarsVertexRightFG f g) σV σH 0 (2 : Fin 5) := h0
  have h3 : SeenK (catEarsVertexRightFG f g) σV σH 1 (3 : Fin 5) :=
    SeenK.step (Γ := catEarsVertexRightFG f g) (n := 0) (8 : Fin 14) rfl rfl h0
  have h4 : SeenK (catEarsVertexRightFG f g) σV σH 1 (4 : Fin 5) :=
    SeenK.step (Γ := catEarsVertexRightFG f g) (n := 0) (12 : Fin 14) rfl rfl h0
  exact ⟨h3.succ.succ.succ.succ, h4.succ.succ.succ.succ⟩

/-- **[R.15a.3.E.h2n17j]** The flows of N1, vertex `L`. -/
theorem n1L_flow (f g : Fin nf) (R : MomentumRouting (catEarsVertexLeftFG f g))
    (j : Fin (catEarsVertexLeftFG f g).g.loops) : N1Flow fun h : Fin 14 => R.loopCoeff h j := by
  have P : ∀ h, R.loopCoeff ((catEarsVertexLeftFG f g).g.pair h) j = -R.loopCoeff h j :=
    fun h => by rw [R.pair_loop h]; rfl
  have C : ∀ v, ∑ h ∈ (catEarsVertexLeftFG f g).g.halfEdgesAt v, R.loopCoeff h j = 0 :=
    fun v => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have c0 := C 0; have c1 := C 1; have c2 := C 2; have c3 := C 3; have c4 := C 4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at c0 c1 c2 c3 c4
  refine ⟨⟨P 0, P 1, P 2, P 3, P 4, P 5, P 10⟩, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [c0]
  · linarith [c1]
  · linarith [c2]
  · linarith [c3]
  · linarith [c4]

/-- **[R.15a.3.E.h2n17j]** The half-edges of N1, vertex `R`, in the order of those of vertex `L`. -/
def n1RNames : Equiv.Perm (Fin 14) where
  toFun := ![2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13]
  invFun := ![2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10, 11, 12, 13]
  left_inv := by decide
  right_inv := by decide

/-- **[R.15a.3.E.h2n17j]** The flows of N1, vertex `R`. -/
theorem n1R_flow (f g : Fin nf) (R : MomentumRouting (catEarsVertexRightFG f g))
    (j : Fin (catEarsVertexRightFG f g).g.loops) : N1Flow fun h : Fin 14 => R.loopCoeff (n1RNames h) j := by
  have P : ∀ h, R.loopCoeff ((catEarsVertexRightFG f g).g.pair h) j = -R.loopCoeff h j :=
    fun h => by rw [R.pair_loop h]; rfl
  have C : ∀ v, ∑ h ∈ (catEarsVertexRightFG f g).g.halfEdgesAt v, R.loopCoeff h j = 0 :=
    fun v => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have c0 := C 0; have c1 := C 1; have c2 := C 2; have c3 := C 3; have c4 := C 4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at c0 c1 c2 c3 c4
  refine ⟨⟨P 2, P 3, P 0, P 1, P 6, P 7, P 10⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change R.loopCoeff 2 j + R.loopCoeff 3 j + R.loopCoeff 0 j + R.loopCoeff 1 j = 0
    linarith [c0]
  · change R.loopCoeff 6 j + R.loopCoeff 7 j = 0
    linarith [c2]
  · change R.loopCoeff 4 j + R.loopCoeff 5 j = 0
    linarith [c1]
  · change R.loopCoeff 8 j + R.loopCoeff 9 j + R.loopCoeff 10 j = 0
    linarith [c3]
  · change R.loopCoeff 11 j + R.loopCoeff 12 j + R.loopCoeff 13 j = 0
    linarith [c4]

/-- **[R.15a.3.E.h2n17k]** The canonical routing exists on every labelling of a DIS graph, and is the routing [GE.7]
if the graph fails [R.15a.3.keep]. -/
theorem exists_canonicalRouting_relabel {Γ : CutGraph nf} (hD : Γ.IsDIS) (hV : 0 < Γ.g.nV)
    (hq : ∑ v, qSource Γ v = 0) (hk : ¬ Keep Γ)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    ∃ R, canonicalRouting (Γ.relabel σV σH) = some R ∧ GE.routing (Γ.relabel σV σH) = some R := by
  have hD' := hD.relabel σV σH
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (canonicalRouting_isSome (Γ.relabel σV σH) hD'.1.wf hV
    ((Fintype.sum_equiv σV.symm _ _ fun v => rfl).trans hq))
  exact ⟨R, hR, routing_eq_canonicalRouting_of_not_keep (by rwa [keep_relabel])
    (Canon.hasCutWilson_eq_false_of_isDIS hD'.1) hR⟩

/-- **[R.15a.3.E.h2n17l]** The entry on every labelling of N1, vertex `L`. -/
theorem n1L_entry (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) :
    ∃ (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
      (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops),
      GE.routing ((catEarsVertexLeftFG f g).relabel σV σH) = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩] := by
  obtain ⟨hD, hk⟩ := catEarsVertexLeftFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hwf := hD.1.1.wf
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.1.1
  obtain ⟨R, hR, hr⟩ := exists_canonicalRouting_relabel hD.1 (Nat.succ_pos 4)
    (by simp [qSource, Fin.sum_univ_succ, VertexKind.photonFlavor]) hk σV σH
  obtain ⟨k3, k4⟩ := n1L_seenK f g σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hwf hW hR (a := (0 : Fin 14)) (b := (1 : Fin 14)) (by simp)
    rfl rfl (SeenK.seen k3) (SeenK.seen k4)
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hwf hW hR (h := (10 : Fin 14)) rfl rfl k3 k4
  refine ⟨R, u, hr, uvSubsOf_of_n1Names (Γ := (catEarsVertexLeftFG f g).relabel σV σH) σH
    (CutGraph.wellFormed_relabel hwf σV σH).no_external
    (by simp [FGraph.loops, CutGraph.relabel])
    (n1L_isCut f g σV σH) R (n1L_flow f g R.unrelabel) ?_ ?_ ?_ (o := o)
    (hu.imp σH.symm_apply_eq.mp σH.symm_apply_eq.mp)
    (ho.imp σH.symm_apply_eq.mp (Or.imp σH.symm_apply_eq.mp (Or.imp σH.symm_apply_eq.mp σH.symm_apply_eq.mp)))⟩
  · intro h hh
    refine ((congrArg _ (relabel_vtx _ σV σH h)).trans (relabel_kind _ σV σH _)).trans ?_
    fin_cases h <;> first | exact absurd hh (by decide) | rfl
  · intro h hh
    refine fun e => ?_
    have e' := ((congrArg _ (relabel_vtx _ σV σH h)).trans (relabel_kind _ σV σH _)).symm.trans e
    fin_cases h <;> first | exact absurd hh (by decide) | cases e'
  · refine (congrArg (fun k => k.photonFlavor.isSome)
      ((congrArg _ (relabel_vtx _ σV σH (4 : Fin 14))).trans (relabel_kind _ σV σH _))).trans rfl

/-- **[R.15a.3.E.h2n17l]** The entry on every labelling of N1, vertex `R`. -/
theorem n1R_entry (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) :
    ∃ (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
      (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops),
      GE.routing ((catEarsVertexRightFG f g).relabel σV σH) = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩] := by
  obtain ⟨hD, hk⟩ := catEarsVertexRightFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hwf := hD.1.1.wf
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.1.1
  obtain ⟨R, hR, hr⟩ := exists_canonicalRouting_relabel hD.1 (Nat.succ_pos 4)
    (by simp [qSource, Fin.sum_univ_succ, VertexKind.photonFlavor]) hk σV σH
  obtain ⟨k3, k4⟩ := n1R_seenK f g σV σH
  obtain ⟨o, ho⟩ := exists_coord_at_target_unrelabel hwf hW hR (a := (2 : Fin 14)) (b := (3 : Fin 14)) (by simp)
    rfl rfl (SeenK.seen k3) (SeenK.seen k4)
  obtain ⟨u, hu⟩ := exists_coord_unrelabel_of_seenK hwf hW hR (h := (10 : Fin 14)) rfl rfl k3 k4
  refine ⟨R, u, hr, uvSubsOf_of_n1Names (Γ := (catEarsVertexRightFG f g).relabel σV σH)
    (n1RNames.trans σH) (CutGraph.wellFormed_relabel hwf σV σH).no_external
    (by simp [FGraph.loops, CutGraph.relabel])
    (n1R_isCut f g σV σH) R (n1R_flow f g R.unrelabel) ?_ ?_ ?_ (o := o)
    (hu.imp σH.symm_apply_eq.mp σH.symm_apply_eq.mp)
    (ho.imp σH.symm_apply_eq.mp (Or.imp σH.symm_apply_eq.mp (Or.imp σH.symm_apply_eq.mp σH.symm_apply_eq.mp)))⟩
  · intro h hh
    refine ((congrArg _ (relabel_vtx _ σV σH (n1RNames h))).trans (relabel_kind _ σV σH _)).trans ?_
    fin_cases h <;> first | exact absurd hh (by decide) | rfl
  · intro h hh
    refine fun e => ?_
    have e' := ((congrArg _ (relabel_vtx _ σV σH (n1RNames h))).trans (relabel_kind _ σV σH _)).symm.trans e
    fin_cases h <;> first | exact absurd hh (by decide) | cases e'
  · refine (congrArg (fun k => k.photonFlavor.isSome)
      ((congrArg _ (relabel_vtx _ σV σH (n1RNames 4))).trans (relabel_kind _ σV σH _))).trans rfl

/-- **[R.15a.3.E.h2n17m]** A property of every relabelling holds on the labelling class. -/
theorem forall_labellings_of_relabel {Γ₀ : CutGraph nf} (P : CutGraph nf → Prop)
    (h : ∀ σV σH, P (Γ₀.relabel σV σH)) : ∀ Γ ∈ labellings Γ₀, P Γ := by
  classical
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hΓ
  exact h σ.1 σ.2

/-- **[R.15a.3.E.h2n17] The entry hypothesis [R.15a.3.E.h2n16b] holds** with the root rule [GE.7a'] of B127 (A): on
every labelling of both N1 skeletons (`f = g` included) the routing [GE.7] has exactly one [GE.19a] entry, the
vertex correction. -/
theorem n1Entry (nf : ℕ) : N1Entry nf := fun f g b =>
  match b with
  | false => forall_labellings_of_relabel (Γ₀ := catEarsVertexLeftFG f g)
      (fun Γ => ∃ (R : MomentumRouting Γ) (u : Fin Γ.g.loops),
        GE.routing Γ = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩]) (n1L_entry f g)
  | true => forall_labellings_of_relabel (Γ₀ := catEarsVertexRightFG f g)
      (fun Γ => ∃ (R : MomentumRouting Γ) (u : Fin Γ.g.loops),
        GE.routing Γ = some R ∧ GE.uvSubsOf R = [⟨u, .vertex⟩]) (n1R_entry f g)

/-! ### The coefficient of the limit -/

/-- **[R.15a.3.E.h2n18a]** `P·q = Q²/(2x)` for the photon momentum [GE.3a]. -/
theorem dot_P_photonMom (T : TargetSubgraph nf) {x Q : ℝ} (hx : 0 < x) (hQ : Q ≠ 0) :
    LC.dot T.P (photonMom T.Pplus T.m x Q) = Q ^ 2 / (2 * x) := by
  have hP := T.Pplus_pos.ne'
  have hs0 := Real.sqrt_nonneg (1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2)
  have hs : Real.sqrt (1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2) ^ 2 = 1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp only [LC.dot, TargetSubgraph.P, photonMom, xNachtmann, inner_zero_left, sub_zero]
  generalize Real.sqrt (1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2) = s at hs hs0
  have h1 : (1 + s) ≠ 0 := by positivity
  have h2 : Q ^ 2 * (s ^ 2 - 1) = 4 * x ^ 2 * T.m ^ 2 := by rw [hs]; field_simp; ring
  field_simp
  linear_combination h2

/-- **[R.15a.3.E.h2n18b]** The ratio [R.15a.3.E.h2w82] is bounded: `‖r‖ ≤ 2x` for `Q ≠ 0`. -/
theorem norm_f2Ratio_le {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    {x Q : ℝ} (hx : 0 < x) (hQ : Q ≠ 0) (μ : ℝ) : ‖f2Ratio (disKin th ct T i x Q μ)‖ ≤ 2 * x := by
  have hP := T.Pplus_pos.ne'
  have h1 : LC.dot (disKin th ct T i x Q μ).projectorP (disKin th ct T i x Q μ).q = Q ^ 2 / (2 * x) :=
    dot_P_photonMom T hx hQ
  have h2 : LC.dot (disKin th ct T i x Q μ).projectorP (disKin th ct T i x Q μ).projectorP = T.m ^ 2 := by
    change LC.dot T.P T.P = _
    simp only [LC.dot, TargetSubgraph.P, inner_zero_left, sub_zero]
    field_simp
    ring
  have hQ2 : 0 < Q ^ 2 := by positivity
  rw [f2Ratio, h1, h2]
  change ‖((Q ^ 2 / (2 * x) : ℝ) : ℂ) / (((T.m ^ 2 : ℝ) : ℂ) + ((Q ^ 2 / (2 * x) : ℝ) : ℂ) ^ 2 / (Q : ℂ) ^ 2)‖ ≤ _
  rw [show ((Q ^ 2 / (2 * x) : ℝ) : ℂ) / (((T.m ^ 2 : ℝ) : ℂ) + ((Q ^ 2 / (2 * x) : ℝ) : ℂ) ^ 2 / (Q : ℂ) ^ 2) =
    ((Q ^ 2 / (2 * x) / (T.m ^ 2 + (Q ^ 2 / (2 * x)) ^ 2 / Q ^ 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h3 : 2 * x * ((Q ^ 2 / (2 * x)) ^ 2 / Q ^ 2) = Q ^ 2 / (2 * x) := by field_simp
  nlinarith [mul_nonneg hx.le (sq_nonneg T.m)]

open Filter Topology in
/-- **[R.15a.3.E.h2n18] The limit of the h2n sum with bounded coefficients:** [R.15a.3.E.h2n16] with
[R.15a.3.E.h2n17], `c = −C_F · 3!8!` for `F1` and `−C_F · 3!8! · r(Q)` for `F2`, `r = O(1)`. -/
theorem exists_coeff_tendsto_sum_notKeep {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {μr : ℝ} (hμ : 0 < μr) :
    ∃ c : Fin th.nf → Fin th.nf → ℝ → ℂ, (∀ f g, c f g =O[atTop] (fun _ => (1 : ℝ))) ∧
      ∀ᶠ Q in atTop,
        Tendsto (fun ε => ∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ),
            remainderUVValueD radialDimReg th ren.ct T Γ i x Q μr ε) (𝓝[≠] 0)
          (𝓝 (∑ f, ∑ g, c f g Q * catEarsTreeValueFG th ren.ct T f g .F1 x Q μr)) := by
  refine ⟨fun _ _ Q => -FR.CF * ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ) *
    (match i with | .F1 => 1 | .F2 => f2Ratio (disKin th ren.ct T .F1 x Q μr)), fun f g => ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (‖-FR.CF * ((Nat.factorial 3 * Nat.factorial 8 : ℕ) : ℂ)‖ * (1 + 2 * x)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
    rw [norm_mul, norm_one, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    match i with
    | .F1 => simp only [norm_one]; linarith
    | .F2 => exact (norm_f2Ratio_le ren.ct T .F1 hx0 hQ.ne' μr).trans (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Q hQ
    have h := tendsto_sum_notKeep_of_n1Entry (n1Entry th.nf) hξ ren hren T hT hfin i hx0 hx1 hQ.ne' hμ
    convert h using 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    clear h
    cases i <;> ring

end DISFact.CtGraphs
