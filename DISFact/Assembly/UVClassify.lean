import DISFact.Assembly.UVCancelTwo
import DISFact.Assembly.UVSkeleton
import DISFact.Assembly.CtClassify
import DISFact.Assembly.CtHandbagRelabelRouting

/-!
# Toward the `k = 2` UV classification ([R.15a.3.p3] h4 (ii), B62 (b))

Inputs for the classification "a `Keep` graph of `disGraphs nf 2` without counterterm vertex and
with a [GE.19a] entry is a labelling of a `V`/`S` skeleton": the no-counterterm analogue of
[R.15a.3.p2h.h16] `ctSetup` ([R.15a.3.p3.h6d]), the two loop legs at each `g_s` vertex
([R.15a.3.p3.h6e]) and the uncut entry lines ([R.15a.3.p3.h6f]).

The self-energy on the cut photon-to-photon line ([R.15a.3.p3.h6a], [R.15a.3.p3.h6b]) is a `Keep`
graph of `disGraphs nf 2` with a self-energy entry that is none of the eight skeletons of
`UVSkeleton.lean` (B85): its value is `0` by the LSZ amputation [GE.E27b], but it is in the set.
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

/-- **[R.15a.3.p3.h6a] Self-energy on the cut line, left of the cut** (B85) for flavor `f`: the quark
line runs target → `1` (left current) → `3` → `4` → `2` (right current, across the cut `4`–`2`) →
target, with the gluon `3`–`4`. Vertices and half-edge order as in [R.15a.3.p3.h4s]. -/
abbrev selfEnergyCutLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 3, 3, 3, 4, 4, 4, 2, 2]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f, .gluon,
        .quark f, .antiquark f, .gluon, .quark f, .antiquark f] }
  side := ![true, true, false, true, true]

/-- **[R.15a.3.p3.h6b] Self-energy on the cut line, right of the cut** (B85): [R.15a.3.p3.h6a] with
the self-energy vertices `3`, `4` on the right (the cut is `1`–`3`). -/
abbrev selfEnergyCutRight (f : Fin nf) : CutGraph nf :=
  { selfEnergyCutLeft f with side := ![true, true, false, false, false] }

/-- **[R.15a.3.p3.h6a1]** The left cut-line self-energy graph is a DIS cut graph with
`gPower = 2`. -/
theorem selfEnergyCutLeft_mem_disGraphs (f : Fin nf) :
    selfEnergyCutLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩
          · exact .tail (.tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩) ⟨4, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 5, rfl, rfl⟩⟩
      · exact ⟨1, f, rfl, .tail (.single ⟨by simp, by simp, 8, rfl, rfl⟩)
        ⟨by simp, by simp, 5, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h6b1]** The right cut-line self-energy graph is a DIS cut graph with
`gPower = 2`. -/
theorem selfEnergyCutRight_mem_disGraphs (f : Fin nf) :
    selfEnergyCutRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩
          · exact .tail (.tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩) ⟨4, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 5, rfl, rfl⟩⟩
      · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 7, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h6c]** Without counterterm vertices, a DIS vertex carrying no power of `g_s` is
the target or a current (the no-counterterm analogue of [R.15a.3.p2h.h10]). -/
theorem kind_of_gPower_zero_noCt {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (w : Fin Γ.g.nV)
    (h0 : (Γ.g.kind w).gPower = 0) :
    Γ.g.kind w = .target ∨ ∃ g, Γ.g.kind w = .current g := by
  have h1 := hct w
  have h2 := hD.no_eikonal w
  have h3 := hD.no_pdfOp w
  cases hk : Γ.g.kind w <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]

/-- **[R.15a.3.p3.h6d] Setup of the no-counterterm classification** (the analogue of
[R.15a.3.p2h.h16] `ctSetup`): the unique target `u` (left), the left current `p`, the right
current `q`, the photon vertices are exactly `p`, `q`, and every other vertex carries `g_s`. -/
theorem noCtSetup {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) :
    ∃ u p q, (∀ w, Γ.g.kind w = .target ↔ w = u) ∧ Γ.side u = true ∧
      Γ.side p = true ∧ Γ.side q = false ∧ (∃ g, Γ.g.kind p = .current g) ∧
      (∃ g, Γ.g.kind q = .current g) ∧
      (∀ w g, (Γ.g.kind w).photonFlavor = some g → w = p ∨ w = q) ∧
      (∀ w, w = u ∨ w = p ∨ w = q ∨ 0 < (Γ.g.kind w).gPower) := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have htgt : ∀ w, Γ.g.kind w = .target ↔ w = u := fun w => by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  obtain ⟨g1, g2, p, q, -, hp, hq, hps, hqs, huniq⟩ := hD.currents
  have hcur : ∀ w g, (Γ.g.kind w).photonFlavor = some g → Γ.g.kind w = .current g := by
    intro w g hw
    have h1 := hct w
    cases hk : Γ.g.kind w <;> simp_all [VertexKind.photonFlavor, VertexKind.ctOrder]
  refine ⟨u, p, q, htgt, hD.target_side u ((htgt u).2 rfl), hps, hqs, ⟨g1, hcur p g1 hp⟩,
    ⟨g2, hcur q g2 hq⟩, huniq, fun w => ?_⟩
  rcases Nat.eq_zero_or_pos (Γ.g.kind w).gPower with h0 | h0
  · rcases kind_of_gPower_zero_noCt hD hct w h0 with hk | ⟨g, hk⟩
    · exact .inl ((htgt w).1 hk)
    · rcases huniq w g (by simp [hk, VertexKind.photonFlavor]) with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h0))

end CtGraphs

/-- **[R.15a.3.p3.h6e] The entry loop meets each `g_s` vertex on exactly two legs** (B62 (b),
step 2): at `k = 2`, for an entry `e` of [GE.19a] `uvSubsOf R`, every vertex carrying `g_s` has
exactly two half-edges carrying `e.loop` ([R.15a.3.p3.h4d], [R.15a.3.p3.h4q] with `e' = e`;
[R.15a.3.p3.h4j] at valence two). -/
theorem GE.card_loopLegs_gVertex_two {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) (v : Fin Γ.g.nV)
    (hv : 0 < (Γ.g.kind v).gPower) :
    ((Γ.g.halfEdgesAt v).filter fun x => R.loopCoeff x e.loop ≠ 0).card = 2 := by
  classical
  obtain ⟨h, hh, hvh⟩ := gVertex_on_loop_two hΓ R he v hv
  by_cases h2 : (Γ.g.halfEdgesAt v).card = 2
  · have hall : (Γ.g.halfEdgesAt v).filter (fun x => R.loopCoeff x e.loop ≠ 0) =
        Γ.g.halfEdgesAt v := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      have hx' : Γ.g.vtx x = v := by simpa [FGraph.halfEdgesAt] using hx
      subst hvh
      exact R.loopCoeff_ne_zero_of_card_two e.loop hh h2 hx'
    rw [hall, h2]
  · have := GE.card_loopLegs_eq_two hΓ R he he v ⟨h, hvh, .inl hh⟩ h2
    simpa only [or_self] using this

/-- **[R.15a.3.p3.h6f] Entry lines are uncut:** every half-edge carrying the loop of an entry of
[GE.19a] `uvSubsOf R` has both ends on the same side of the cut (the `isCut` filter, with
[R.15a.3.p3.h4i] for the target clause of `isCut`). -/
theorem GE.uvSubsOf_loop_side_eq {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) {h : Fin Γ.g.nH}
    (hh : R.loopCoeff h e.loop ≠ 0) :
    Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := by
  classical
  obtain ⟨hn1, hn2⟩ := GE.uvSubsOf_loop_ne_target hwf R he hh
  have hcut : ∀ x, GE.Canon.isCut Γ x = false → Γ.g.kind (Γ.g.vtx x) ≠ .target →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair x)) ≠ .target →
      Γ.side (Γ.g.vtx x) = Γ.side (Γ.g.vtx (Γ.g.pair x)) := by
    intro x hx h1 h2
    simpa [GE.Canon.isCut, h1, h2] using hx
  unfold GE.uvSubsOf at he
  obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
  dsimp only at hu
  set L := (List.finRange Γ.g.nH).filter
    (fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0) with hL
  have hmem : ∀ h, h ∈ L ↔ h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 := by
    intro h
    simp [hL]
  split_ifs at hu with h1 h2 h3 <;> first | (simp at hu; done) | cases Option.some.inj hu
  all_goals
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and, beq_iff_eq]
      at h1
    have hpc : ∀ h, R.loopCoeff h u ≠ 0 → R.loopCoeff (Γ.g.pair h) u ≠ 0 := fun h hh => by
      rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
    rcases lt_trichotomy h (Γ.g.pair h) with hlt | heq | hgt
    · exact hcut h (by simpa using h1.2 h ((hmem h).mpr ⟨hlt, hh⟩)) hn1 hn2
    · exact absurd heq.symm (hwf.no_external h)
    · have := hcut _ (by simpa using h1.2 _ ((hmem _).mpr ⟨by rwa [Γ.g.pair_invol], hpc h hh⟩))
        hn2 (by rw [Γ.g.pair_invol]; exact hn1)
      rw [Γ.g.pair_invol] at this
      exact this.symm

/-- **[R.15a.3.p3.h6g] Half-edge count of an entry loop:** for an entry `e` of [GE.19a]
`uvSubsOf R`, a self-energy entry's loop is carried by exactly `4` half-edges (two lines), one of
them a quark or antiquark and one a gluon; a vertex entry's loop by exactly `6` (three lines), one
of them at a photon vertex. -/
theorem GE.uvSubsOf_card_loopLegs {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ} (he : e ∈ GE.uvSubsOf R) :
    (e.kind = .selfEnergy ∧
        (Finset.univ.filter fun h => R.loopCoeff h e.loop ≠ 0).card = 4 ∧
        (∃ h, R.loopCoeff h e.loop ≠ 0 ∧
          ∃ g, Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g) ∧
        ∃ h, R.loopCoeff h e.loop ≠ 0 ∧ Γ.g.field h = .gluon) ∨
      (e.kind = .vertex ∧
        (Finset.univ.filter fun h => R.loopCoeff h e.loop ≠ 0).card = 6 ∧
        ∃ h, R.loopCoeff h e.loop ≠ 0 ∧ ∃ g, (Γ.g.kind (Γ.g.vtx h)).photonFlavor = some g) := by
  classical
  unfold GE.uvSubsOf at he
  obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
  dsimp only at hu
  set L := (List.finRange Γ.g.nH).filter
    (fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0) with hL
  have hmem : ∀ h, h ∈ L ↔ h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 := by
    intro h
    simp [hL]
  have hpc : ∀ h, R.loopCoeff h u ≠ 0 → R.loopCoeff (Γ.g.pair h) u ≠ 0 := fun h hh => by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have pinv := Γ.g.pair_invol
  set A := Finset.univ.filter fun h => h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 with hA
  have hLA : L.length = A.card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1
    ext x
    simp [hA]
  let pe : Fin Γ.g.nH ↪ Fin Γ.g.nH := ⟨Γ.g.pair, Function.Involutive.injective pinv⟩
  have hS : (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0) = A ∪ A.map pe := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      hA, pe, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      rcases lt_trichotomy x (Γ.g.pair x) with hlt | heq | hgt
      · exact .inl ⟨hlt, hx⟩
      · exact absurd heq.symm (hwf.no_external x)
      · exact .inr ⟨Γ.g.pair x, ⟨by rwa [pinv], hpc x hx⟩, pinv x⟩
    · rintro (⟨-, hx⟩ | ⟨y, ⟨-, hy⟩, rfl⟩)
      · exact hx
      · exact hpc y hy
  have hdisj : Disjoint A (A.map pe) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map, hA, Finset.mem_filter, Finset.mem_univ, true_and, pe,
      Function.Embedding.coeFn_mk] at hx hx'
    obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx'
    rw [pinv] at hx
    exact absurd (hx.1.trans hy) (lt_irrefl _)
  have hcard : (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0).card = 2 * L.length := by
    rw [hS, Finset.card_union_of_disjoint hdisj, Finset.card_map, hLA]; ring
  split_ifs at hu with h1 h2 h3 <;> first | (simp at hu; done) | cases Option.some.inj hu
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h2
    obtain ⟨⟨hlen, x, hxL, hx⟩, y, hyL, hy⟩ := h2
    refine .inl ⟨rfl, by rw [hcard, hlen], ⟨x, ((hmem x).1 hxL).2, ?_⟩,
      y, ((hmem y).1 hyL).2, hy⟩
    clear hcard hS hdisj hLA
    cases hf : Γ.g.field x
    all_goals first
      | exact ⟨_, .inl rfl⟩
      | exact ⟨_, .inr rfl⟩
      | (simp only [hf] at hx; simp at hx)
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h3
    obtain ⟨hlen, x, hxL, hx⟩ := h3
    refine .inr ⟨rfl, by rw [hcard, hlen], ?_⟩
    have hx0 := ((hmem x).1 hxL).2
    simp only [Bool.or_eq_true, Option.isSome_iff_exists] at hx
    rcases hx with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact ⟨x, hx0, g, hg⟩
    · exact ⟨Γ.g.pair x, hpc x hx0, g, hg⟩

/-- **[R.15a.3.p3.h6h] A quark leg at a non-target, non-current vertex is at a `qqg` vertex**
(no counterterm vertex): the other kinds with a signature have no quark or antiquark slot. -/
theorem CtGraphs.kind_qqg_of_quarkLeg {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) {x : Fin Γ.g.nH}
    (hx : ∃ g, Γ.g.field x = .quark g ∨ Γ.g.field x = .antiquark g)
    (ht : Γ.g.kind (Γ.g.vtx x) ≠ .target) (hcur : ∀ g, Γ.g.kind (Γ.g.vtx x) ≠ .current g) :
    ∃ g, Γ.g.kind (Γ.g.vtx x) = .qqg g := by
  classical
  obtain ⟨g, hg⟩ := hx
  have hmem : Γ.g.field x ∈ (Γ.g.halfEdgesAt (Γ.g.vtx x)).val.map Γ.g.field :=
    Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt])
  have h1 := hct (Γ.g.vtx x)
  have h2 := hD.no_eikonal (Γ.g.vtx x)
  have h3 := hD.no_pdfOp (Γ.g.vtx x)
  have hsig := hD.wf.signature (Γ.g.vtx x)
  cases hk : Γ.g.kind (Γ.g.vtx x)
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso
       rw [hk] at hsig
       rcases hsig _ rfl with hm | ⟨a, ha, -⟩
       · rw [hm] at hmem; rcases hg with hg | hg <;> simp [hg] at hmem
       · cases ha)
    | simp_all [VertexKind.ctOrder]

/-- **[R.15a.3.p3.h6i] A loop leg at a current leaves it for a `qqg` vertex** (B62 (b), step 2):
at `k = 2` without counterterm vertices, a half-edge `h` at a current carrying the loop of an
entry ends at a different vertex, which is a `qqg` vertex (a current self-line would be a closed
cover, [R.15a.3.p3.h4l]; the other current is across the cut, [R.15a.3.p3.h6f]; the target is
excluded by [R.15a.3.p3.h4i]). -/
theorem GE.loopLeg_current_far_qqg {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) {g : Fin nf} {h : Fin Γ.g.nH}
    (hc : Γ.g.kind (Γ.g.vtx h) = .current g) (hh : R.loopCoeff h e.loop ≠ 0) :
    Γ.g.vtx (Γ.g.pair h) ≠ Γ.g.vtx h ∧ ∃ g', Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .qqg g' := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hmap : (Γ.g.halfEdgesAt (Γ.g.vtx h)).val.map Γ.g.field = {.quark g, .antiquark g} := by
    have hsig := hD.wf.signature (Γ.g.vtx h)
    rw [hc] at hsig
    rcases hsig _ rfl with hm | ⟨a, ha, -⟩
    · exact hm
    · cases ha
  have hcard : (Γ.g.halfEdgesAt (Γ.g.vtx h)).card = 2 := by
    have := congrArg Multiset.card hmap
    simpa using this
  have hfh : Γ.g.field h = .quark g ∨ Γ.g.field h = .antiquark g := by
    have : Γ.g.field h ∈ (Γ.g.halfEdgesAt (Γ.g.vtx h)).val.map Γ.g.field :=
      Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt])
    rw [hmap] at this; simpa using this
  have hne : Γ.g.vtx (Γ.g.pair h) ≠ Γ.g.vtx h := by
    intro hpc
    have hsub : ({h, Γ.g.pair h} : Finset _) ⊆ Γ.g.halfEdgesAt (Γ.g.vtx h) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [FGraph.halfEdgesAt, hpc]
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard, Finset.card_pair (Ne.symm (hD.wf.no_external h))])
    have hat : ∀ x, Γ.g.vtx x = Γ.g.vtx h → x = h ∨ x = Γ.g.pair h := fun x hx => by
      have : x ∈ Γ.g.halfEdgesAt (Γ.g.vtx h) := by simp [FGraph.halfEdgesAt, hx]
      rw [← heq] at this; simpa using this
    refine GE.false_of_closed_cover hD (fun x => Γ.g.vtx x = Γ.g.vtx h) (fun x hx => ?_)
      (fun x hx => by rw [hx, hc]; simp) ⟨h, rfl⟩ (fun x k hx hk => hk.trans hx)
    rcases hat x hx with rfl | rfl
    · exact hpc
    · rw [Γ.g.pair_invol]
  refine ⟨hne, CtGraphs.kind_qqg_of_quarkLeg hD hct ⟨g, ?_⟩
    (GE.uvSubsOf_loop_ne_target hD.wf R he hh).2 ?_⟩
  · rw [hD.wf.dual h]; rcases hfh with hf | hf <;> rw [hf] <;> simp [FieldKind.dual]
  · intro g' hg'
    obtain ⟨f1, f2, P, Q, -, -, -, hPs, hQs, huniq⟩ := hD.currents
    have hside := GE.uvSubsOf_loop_side_eq hD.wf R he hh
    rcases huniq (Γ.g.vtx h) g (by simp [hc, VertexKind.photonFlavor]) with h1 | h1 <;>
      rcases huniq (Γ.g.vtx (Γ.g.pair h)) g' (by simp [hg', VertexKind.photonFlavor]) with h2 | h2
    · exact hne (h2.trans h1.symm)
    · rw [h1, h2, hPs, hQs] at hside; exact absurd hside (by decide)
    · rw [h1, h2, hPs, hQs] at hside; exact absurd hside (by decide)
    · exact hne (h2.trans h1.symm)

/-- **[R.15a.3.p3.h6j] An entry forces a `qqg` vertex** (B62 (b), step 1): at `k = 2` without
counterterm vertices, a graph with an entry of [GE.19a] `uvSubsOf R` has a `qqg` vertex (the quark
line of a self-energy entry, or the line at the current of a vertex entry, ends at one:
[R.15a.3.p3.h6g], [R.15a.3.p3.h6h], [R.15a.3.p3.h6i]). -/
theorem GE.exists_qqg_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) : ∃ v g, Γ.g.kind v = .qqg g := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have key : ∀ x, R.loopCoeff x e.loop ≠ 0 →
      (∃ g, Γ.g.field x = .quark g ∨ Γ.g.field x = .antiquark g) ∨
        (∃ g, (Γ.g.kind (Γ.g.vtx x)).photonFlavor = some g) → ∃ v g, Γ.g.kind v = .qqg g := by
    intro x hx hq
    by_cases hcur : ∃ g, Γ.g.kind (Γ.g.vtx x) = .current g
    · obtain ⟨g, hg⟩ := hcur
      exact ⟨_, (GE.loopLeg_current_far_qqg hΓ hct R he hg hx).2⟩
    · simp only [not_exists] at hcur
      rcases hq with hq | ⟨g, hg⟩
      · exact ⟨_, CtGraphs.kind_qqg_of_quarkLeg hD hct hq
          (GE.uvSubsOf_loop_ne_target hD.wf R he hx).1 hcur⟩
      · exfalso
        have h1 := hct (Γ.g.vtx x)
        have h2 := hcur g
        cases hk : Γ.g.kind (Γ.g.vtx x) <;>
          simp_all [VertexKind.photonFlavor, VertexKind.ctOrder]
  rcases GE.uvSubsOf_card_loopLegs hD.wf R he with ⟨-, -, ⟨x, hx, hq⟩, -⟩ | ⟨-, -, x, hx, hg⟩
  · exact key x hx (.inl hq)
  · exact key x hx (.inr hg)

/-- **[R.15a.3.p3.h6k] No vertex carries `g_s²`** (B62 (b), step 1): at `k = 2` without counterterm
vertices, with an entry every vertex has `gPower ≤ 1` (the `qqg` vertex of [R.15a.3.p3.h6j] already
carries one power; a `gggg` would carry the other two). -/
theorem GE.gPower_le_one_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) (w : Fin Γ.g.nV) : (Γ.g.kind w).gPower ≤ 1 := by
  classical
  obtain ⟨v, g, hv⟩ := GE.exists_qqg_of_entry hΓ hct R he
  have hΓ' := hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ'
  obtain ⟨-, hg2⟩ := hΓ'
  by_contra hlt
  rw [not_le] at hlt
  by_cases hvw : v = w
  · subst hvw; rw [hv] at hlt; simp [VertexKind.gPower] at hlt
  · have hsum : ∑ x ∈ ({v, w} : Finset _), (Γ.g.kind x).gPower ≤ 2 := by
      calc ∑ x ∈ ({v, w} : Finset _), (Γ.g.kind x).gPower ≤ ∑ x, (Γ.g.kind x).gPower :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Nat.zero_le _
        _ = 2 := hg2
    rw [Finset.sum_pair hvw, hv] at hsum
    have h1 : (VertexKind.qqg g : VertexKind nf).gPower = 1 := rfl
    omega

/-- **[R.15a.3.p3.h6l] Exactly two `g_s` vertices** (B62 (b), step 1): at `k = 2` without counterterm
vertices, with an entry there are two distinct vertices of `gPower = 1` and no other vertex carries
`g_s` ([R.15a.3.p3.h6k] and `gPower = 2`). -/
theorem GE.exists_two_gVertices_of_entry {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) :
    ∃ w₁ w₂, w₁ ≠ w₂ ∧ (Γ.g.kind w₁).gPower = 1 ∧ (Γ.g.kind w₂).gPower = 1 ∧
      ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂ := by
  classical
  have hle := GE.gPower_le_one_of_entry hΓ hct R he
  have hΓ' := hΓ
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ'
  obtain ⟨-, hg2⟩ := hΓ'
  set P := Finset.univ.filter fun w => (Γ.g.kind w).gPower ≠ 0 with hP
  have hcard : P.card = 2 := by
    have h1 : ∑ w ∈ P, (Γ.g.kind w).gPower = 2 := by
      rw [hP, Finset.sum_filter_ne_zero]; exact hg2
    have h2 : ∑ w ∈ P, (Γ.g.kind w).gPower = ∑ w ∈ P, 1 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have := (Finset.mem_filter.mp hw).2
      have := hle w
      omega
    rw [h2, Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact h1
  obtain ⟨w₁, w₂, h12, hPeq⟩ := Finset.card_eq_two.mp hcard
  have hmemP : ∀ w, w ∈ P ↔ (Γ.g.kind w).gPower ≠ 0 := fun w => by simp [hP]
  have hw1 : (Γ.g.kind w₁).gPower ≠ 0 := (hmemP w₁).1 (by rw [hPeq]; simp)
  have hw2 : (Γ.g.kind w₂).gPower ≠ 0 := (hmemP w₂).1 (by rw [hPeq]; simp)
  refine ⟨w₁, w₂, h12, by have := hle w₁; omega, by have := hle w₂; omega, fun w hw => ?_⟩
  have := (hmemP w).2 hw
  rw [hPeq] at this
  simpa using this

/-- **[R.15a.3.p3.h6q] Where the entry loop runs** (B62 (b), step 2): at `k = 2` without
counterterm vertices, with `g_s` vertices `w₁ ≠ w₂` and no other ([R.15a.3.p3.h6l]), a
self-energy entry's loop is carried only by half-edges at `w₁`, `w₂` (two each, [R.15a.3.p3.h6e];
four in all, [R.15a.3.p3.h6g]); a vertex entry's loop only by half-edges at `w₁`, `w₂` and one
current `c` (the remaining two half-edges are off the target [R.15a.3.p3.h4i], hence at a current
[R.15a.3.p3.h6c], whose two legs both carry the loop [R.15a.3.p3.h4j]). -/
theorem GE.entry_loopLegs_at {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂) :
    (e.kind = .selfEnergy →
        ∀ h, R.loopCoeff h e.loop ≠ 0 → Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = w₂) ∧
      (e.kind = .vertex → ∃ c g, Γ.g.kind c = .current g ∧
        ∀ h, R.loopCoeff h e.loop ≠ 0 → Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = w₂ ∨ Γ.g.vtx h = c) := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  set S := Finset.univ.filter fun h => R.loopCoeff h e.loop ≠ 0 with hS
  set A := (Γ.g.halfEdgesAt w₁).filter fun x => R.loopCoeff x e.loop ≠ 0 with hAdef
  set B := (Γ.g.halfEdgesAt w₂).filter fun x => R.loopCoeff x e.loop ≠ 0 with hBdef
  have hA : A.card = 2 := GE.card_loopLegs_gVertex_two hΓ R he w₁ hw₁
  have hB : B.card = 2 := GE.card_loopLegs_gVertex_two hΓ R he w₂ hw₂
  have hmemAB : ∀ x, x ∈ A ∪ B ↔
      R.loopCoeff x e.loop ≠ 0 ∧ (Γ.g.vtx x = w₁ ∨ Γ.g.vtx x = w₂) := by
    intro x
    simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_filter, FGraph.halfEdgesAt,
      Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [hAdef, hBdef, Finset.mem_filter, FGraph.halfEdgesAt, Finset.mem_univ, true_and]
      at hxA hxB
    exact h12 (hxA.1.symm.trans hxB.1)
  have hAB : A ∪ B ⊆ S := fun x hx => by
    simpa [hS] using ((hmemAB x).1 hx).1
  have hcardAB : (A ∪ B).card = 4 := by rw [Finset.card_union_of_disjoint hdisj, hA, hB]
  have hmemS : ∀ x, x ∈ S ↔ R.loopCoeff x e.loop ≠ 0 := fun x => by simp [hS]
  rcases GE.uvSubsOf_card_loopLegs hD.wf R he with ⟨hk, h4, -⟩ | ⟨hk, h6, -⟩
  · refine ⟨fun _ h hh => ?_, fun hv => absurd (hk.symm.trans hv) (by decide)⟩
    have hEq : A ∪ B = S := Finset.eq_of_subset_of_card_le hAB (by rw [h4, hcardAB])
    exact ((hmemAB h).1 (hEq ▸ (hmemS h).2 hh)).2
  · refine ⟨fun hs => absurd (hk.symm.trans hs) (by decide), fun _ => ?_⟩
    have hsd := Finset.card_sdiff_add_card_eq_card hAB
    rw [h6, hcardAB] at hsd
    obtain ⟨x, hx⟩ : (S \ (A ∪ B)).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff, hmemS, hmemAB] at hx
    obtain ⟨hxS, hxn⟩ := hx
    have hxw : Γ.g.vtx x ≠ w₁ ∧ Γ.g.vtx x ≠ w₂ := by
      constructor <;> intro h <;> exact hxn ⟨hxS, by tauto⟩
    have h0 : (Γ.g.kind (Γ.g.vtx x)).gPower = 0 := by
      by_contra hne
      rcases hall _ hne with h | h
      · exact hxw.1 h
      · exact hxw.2 h
    have hnt := (GE.uvSubsOf_loop_ne_target hD.wf R he hxS).1
    obtain ⟨g, hc⟩ : ∃ g, Γ.g.kind (Γ.g.vtx x) = .current g := by
      rcases CtGraphs.kind_of_gPower_zero_noCt hD hct _ h0 with h | h
      · exact absurd h hnt
      · exact h
    have hmap : (Γ.g.halfEdgesAt (Γ.g.vtx x)).val.map Γ.g.field = {.quark g, .antiquark g} := by
      have hsig := hD.wf.signature (Γ.g.vtx x)
      rw [hc] at hsig
      rcases hsig _ rfl with hm | ⟨a, ha, -⟩
      · exact hm
      · cases ha
    have hcard : (Γ.g.halfEdgesAt (Γ.g.vtx x)).card = 2 := by
      have := congrArg Multiset.card hmap
      simpa using this
    have hsub : Γ.g.halfEdgesAt (Γ.g.vtx x) ⊆ S \ (A ∪ B) := by
      intro y hy
      have hy' : Γ.g.vtx y = Γ.g.vtx x := by simpa [FGraph.halfEdgesAt] using hy
      have hyS : R.loopCoeff y e.loop ≠ 0 := R.loopCoeff_ne_zero_of_card_two _ hxS hcard hy'
      rw [Finset.mem_sdiff, hmemS, hmemAB, hy']
      exact ⟨hyS, fun ⟨_, h⟩ => by rcases h with h | h; exacts [hxw.1 h, hxw.2 h]⟩
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨Γ.g.vtx x, g, hc, fun h hh => ?_⟩
    by_cases hw : Γ.g.vtx h = w₁ ∨ Γ.g.vtx h = w₂
    · rcases hw with hw | hw
      · exact .inl hw
      · exact .inr (.inl hw)
    · have : h ∈ S \ (A ∪ B) := by
        rw [Finset.mem_sdiff, hmemS, hmemAB]
        exact ⟨hh, fun ⟨_, h'⟩ => hw h'⟩
      rw [← hEq] at this
      exact .inr (.inr (by simpa [FGraph.halfEdgesAt] using this))

/-- **[R.15a.3.p3.h6r] Two-tadpole reduction** (B62 (b), step 1): in the setting of
[R.15a.3.p3.h6q], if a self-energy entry exists and `w₁` is not a `qqg` vertex, then the entry's
quark line is a self-line at `w₂` and every entry half-edge at `w₁` has its pair at `w₁` (a gluon
self-line). The `qqg`-ness of `w₁` then needs the coordinate argument (B62). -/
theorem GE.selfEnergy_tadpoles_of_not_qqg {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 2)
    (hct : ∀ v, (Γ.g.kind v).ctOrder = none) (R : GE.MomentumRouting Γ) {e : GE.UVSub Γ}
    (he : e ∈ GE.uvSubsOf R) (hk : e.kind = .selfEnergy) {w₁ w₂ : Fin Γ.g.nV} (h12 : w₁ ≠ w₂)
    (hw₁ : 0 < (Γ.g.kind w₁).gPower) (hw₂ : 0 < (Γ.g.kind w₂).gPower)
    (hall : ∀ w, (Γ.g.kind w).gPower ≠ 0 → w = w₁ ∨ w = w₂)
    (hq₁ : ∀ g, Γ.g.kind w₁ ≠ .qqg g) :
    (∃ x, R.loopCoeff x e.loop ≠ 0 ∧ Γ.g.vtx x = w₂ ∧ Γ.g.vtx (Γ.g.pair x) = w₂ ∧
        ∃ g, Γ.g.field x = .quark g ∨ Γ.g.field x = .antiquark g) ∧
      ∀ y, R.loopCoeff y e.loop ≠ 0 → Γ.g.vtx y = w₁ → Γ.g.vtx (Γ.g.pair y) = w₁ := by
  classical
  have hD : Γ.IsDIS := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ; exact hΓ.1
  have hat := (GE.entry_loopLegs_at hΓ hct R he h12 hw₁ hw₂ hall).1 hk
  have hpc : ∀ h, R.loopCoeff h e.loop ≠ 0 → R.loopCoeff (Γ.g.pair h) e.loop ≠ 0 := fun h hh => by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
  have hcur0 : ∀ w g, Γ.g.kind w = .current g → (Γ.g.kind w).gPower = 0 := fun w g h => by
    rw [h]; rfl
  -- a quark-like entry half-edge sits at `w₂`
  have hq : ∀ x, R.loopCoeff x e.loop ≠ 0 →
      (∃ g, Γ.g.field x = .quark g ∨ Γ.g.field x = .antiquark g) → Γ.g.vtx x = w₂ := by
    intro x hx hfx
    have hnt := (GE.uvSubsOf_loop_ne_target hD.wf R he hx).1
    rcases hat x hx with h1 | h2
    · exfalso
      have hnc : ∀ g, Γ.g.kind (Γ.g.vtx x) ≠ .current g := fun g hg => by
        have := hcur0 _ g hg; rw [h1] at this; omega
      obtain ⟨g, hg⟩ := CtGraphs.kind_qqg_of_quarkLeg hD hct hfx hnt hnc
      rw [h1] at hg; exact hq₁ g hg
    · exact h2
  obtain ⟨-, -, ⟨x, hx, g, hfx⟩, -⟩ := (GE.uvSubsOf_card_loopLegs hD.wf R he).resolve_right
    (fun ⟨hv, _⟩ => absurd (hk.symm.trans hv) (by decide))
  have hxw := hq x hx ⟨g, hfx⟩
  have hpxw := hq _ (hpc x hx) ⟨g, by rw [hD.wf.dual]; rcases hfx with h | h <;> simp [h, FieldKind.dual]⟩
  refine ⟨⟨x, hx, hxw, hpxw, g, hfx⟩, fun y hy hyw => ?_⟩
  rcases hat _ (hpc y hy) with h | h
  · exact h
  · exfalso
    have hB := GE.card_loopLegs_gVertex_two hΓ R he w₂ hw₂
    have hsub : ({x, Γ.g.pair x, Γ.g.pair y} : Finset _) ⊆
        (Γ.g.halfEdgesAt w₂).filter fun z => R.loopCoeff z e.loop ≠ 0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simp [FGraph.halfEdgesAt, hxw, hx]
      · simp [FGraph.halfEdgesAt, hpxw, hpc _ hx]
      · simp [FGraph.halfEdgesAt, h, hpc _ hy]
    have h3 : ({x, Γ.g.pair x, Γ.g.pair y} : Finset _).card = 3 := by
      have hne1 : x ≠ Γ.g.pair x := fun h' => hD.wf.no_external x h'.symm
      have hne2 : x ≠ Γ.g.pair y := fun h' => by
        have : Γ.g.vtx y = w₂ := by rw [← Γ.g.pair_invol y, ← h', hpxw]
        exact h12 (hyw.symm.trans this)
      have hne3 : Γ.g.pair x ≠ Γ.g.pair y := fun h' => by
        have : x = y := by rw [← Γ.g.pair_invol x, h', Γ.g.pair_invol]
        exact h12 (hyw.symm.trans (this ▸ hxw))
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_pair hne3]
    have := Finset.card_le_card hsub
    omega

namespace CtGraphs

/-- **[R.15a.3.p3.h6m] Antiquark-flow cut-line self-energy, left** (B85 option (a)) for flavor `f`:
[R.15a.3.p3.h6a] with every field replaced by its `dual` (same vertices, pairing and sides), as
[R.15a.3.p3.h4z1]. -/
abbrev antiSelfEnergyCutLeft (f : Fin nf) : CutGraph nf :=
  ⟨{ (selfEnergyCutLeft f).g with field := fun h => ((selfEnergyCutLeft f).g.field h).dual },
    (selfEnergyCutLeft f).side⟩

/-- **[R.15a.3.p3.h6n] Antiquark-flow cut-line self-energy, right** (B85 option (a)) for flavor
`f`: [R.15a.3.p3.h6b] with every field replaced by its `dual` (same vertices, pairing and sides). -/
abbrev antiSelfEnergyCutRight (f : Fin nf) : CutGraph nf :=
  ⟨{ (selfEnergyCutRight f).g with field := fun h => ((selfEnergyCutRight f).g.field h).dual },
    (selfEnergyCutRight f).side⟩

/-- **[R.15a.3.p3.h6m1]** The antiquark-flow graph [R.15a.3.p3.h6m] is a DIS cut graph with
`gPower = 2`. -/
theorem antiSelfEnergyCutLeft_mem_disGraphs (f : Fin nf) :
    antiSelfEnergyCutLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    selfEnergyCutLeft_mem_disGraphs f : (selfEnergyCutLeft f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.p3.h6n1]** The antiquark-flow graph [R.15a.3.p3.h6n] is a DIS cut graph with
`gPower = 2`. -/
theorem antiSelfEnergyCutRight_mem_disGraphs (f : Fin nf) :
    antiSelfEnergyCutRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    selfEnergyCutRight_mem_disGraphs f : (selfEnergyCutRight f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

open DISFact.GE

/-- **[R.15a.3.p3.h6o1]** Every term of [R.15a.3.p3.h6a] is an on-shell insertion [GE.E27b]: the
uncut line `1`–`3` (half-edge `5`) carries the momentum of the cut line `4`–`2` (half-edge `11`), by
conservation at the self-energy vertices `3`, `4`. -/
theorem onShellInsertion_selfEnergyCutLeft (f : Fin nf) (t : Term (selfEnergyCutLeft f)) :
    onShellInsertion t = true := by
  refine onShellInsertion_of_matching_quark_lines t 5 11 rfl
    rfl (by simp) (by simp) (by simp)
    (by simp) (fun j => ?_) ?_
  · have e3 := congrFun (t.route.cons_loop 3) j
    have e4 := congrFun (t.route.cons_loop 4) j
    have p4 := congrFun (t.route.pair_loop 4) j
    have p6 := congrFun (t.route.pair_loop 6) j
    have p7 := congrFun (t.route.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 e4 p4 p6 p7
    omega
  · have e3 := t.route.cons_q 3
    have e4 := t.route.cons_q 4
    have p4 := t.route.pair_q 4
    have p6 := t.route.pair_q 6
    have p7 := t.route.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
      VertexKind.photonFlavor] at e3 e4 p4 p6 p7
    omega

/-- **[R.15a.3.p3.h6o2]** Every term of [R.15a.3.p3.h6b] is an on-shell insertion [GE.E27b]: the
uncut line `4`–`2` (half-edge `7`) carries the momentum of the cut line `1`–`3` (half-edge `2`), by
conservation at the self-energy vertices `3`, `4`. -/
theorem onShellInsertion_selfEnergyCutRight (f : Fin nf) (t : Term (selfEnergyCutRight f)) :
    onShellInsertion t = true := by
  refine onShellInsertion_of_matching_quark_lines t 7 2 rfl
    rfl (by simp) (by simp) (by simp)
    (by simp) (fun j => ?_) ?_
  · have e3 := congrFun (t.route.cons_loop 3) j
    have e4 := congrFun (t.route.cons_loop 4) j
    have p4 := congrFun (t.route.pair_loop 4) j
    have p6 := congrFun (t.route.pair_loop 6) j
    have p7 := congrFun (t.route.pair_loop 2) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 e4 p4 p6 p7
    omega
  · have e3 := t.route.cons_q 3
    have e4 := t.route.cons_q 4
    have p4 := t.route.pair_q 4
    have p6 := t.route.pair_q 6
    have p7 := t.route.pair_q 2
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
      VertexKind.photonFlavor] at e3 e4 p4 p6 p7
    omega

/-- **[R.15a.3.p3.h6o3]** Every term of [R.15a.3.p3.h6m] is an on-shell insertion [GE.E27b], as
[R.15a.3.p3.h6o1]. -/
theorem onShellInsertion_antiSelfEnergyCutLeft (f : Fin nf) (t : Term (antiSelfEnergyCutLeft f)) :
    onShellInsertion t = true := by
  refine onShellInsertion_of_matching_quark_lines t 5 11 rfl
    rfl (by simp) (by simp) (by simp [FieldKind.dual])
    (by simp [FieldKind.dual]) (fun j => ?_) ?_
  · have e3 := congrFun (t.route.cons_loop 3) j
    have e4 := congrFun (t.route.cons_loop 4) j
    have p4 := congrFun (t.route.pair_loop 4) j
    have p6 := congrFun (t.route.pair_loop 6) j
    have p7 := congrFun (t.route.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 e4 p4 p6 p7
    omega
  · have e3 := t.route.cons_q 3
    have e4 := t.route.cons_q 4
    have p4 := t.route.pair_q 4
    have p6 := t.route.pair_q 6
    have p7 := t.route.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
      VertexKind.photonFlavor] at e3 e4 p4 p6 p7
    omega

/-- **[R.15a.3.p3.h6o4]** Every term of [R.15a.3.p3.h6n] is an on-shell insertion [GE.E27b], as
[R.15a.3.p3.h6o2]. -/
theorem onShellInsertion_antiSelfEnergyCutRight (f : Fin nf) (t : Term (antiSelfEnergyCutRight f)) :
    onShellInsertion t = true := by
  refine onShellInsertion_of_matching_quark_lines t 7 2 rfl
    rfl (by simp) (by simp) (by simp [FieldKind.dual])
    (by simp [FieldKind.dual]) (fun j => ?_) ?_
  · have e3 := congrFun (t.route.cons_loop 3) j
    have e4 := congrFun (t.route.cons_loop 4) j
    have p4 := congrFun (t.route.pair_loop 4) j
    have p6 := congrFun (t.route.pair_loop 6) j
    have p7 := congrFun (t.route.pair_loop 2) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 e4 p4 p6 p7
    omega
  · have e3 := t.route.cons_q 3
    have e4 := t.route.cons_q 4
    have p4 := t.route.pair_q 4
    have p6 := t.route.pair_q 6
    have p7 := t.route.pair_q 2
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource,
      VertexKind.photonFlavor] at e3 e4 p4 p6 p7
    omega

/-- **[R.15a.3.p3.h6p] The cut-line self-energy graphs contribute `0`** (B85 option (a), as
[R.15a.3.p2h.h2]): for any labelling `G.relabel σV σH` of one of the four cut-line self-energy
skeletons [R.15a.3.p3.h6a], [R.15a.3.p3.h6b], [R.15a.3.p3.h6m], [R.15a.3.p3.h6n], every term is an
on-shell insertion [GE.E27b] ([R.15a.3.p3.h6o1]–[R.15a.3.p3.h6o4], [R.15a.3.p2i.h3]), so the graph
and its region terms evaluate to `0`. -/
theorem evalD_disExpr_and_regions_cutSelfEnergy {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {f : Fin th.nf} {G : CutGraph th.nf}
    (hG : G = selfEnergyCutLeft f ∨ G = selfEnergyCutRight f ∨ G = antiSelfEnergyCutLeft f ∨
      G = antiSelfEnergyCutRight f)
    (σV : Equiv.Perm (Fin G.g.nV)) (σH : Equiv.Perm (Fin G.g.nH))
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T (G.relabel σV σH) i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T (G.relabel σV σH) i x Q μr A) ε) = 0 := by
  refine evalD_disExpr_and_regions_of_onShellInsertion ct T i x Q μr ε fun R _ => ?_
  rw [onShellInsertion_unrelabel]
  rcases hG with rfl | rfl | rfl | rfl
  · exact onShellInsertion_selfEnergyCutLeft f _
  · exact onShellInsertion_selfEnergyCutRight f _
  · exact onShellInsertion_antiSelfEnergyCutLeft f _
  · exact onShellInsertion_antiSelfEnergyCutRight f _

end CtGraphs

end DISFact
