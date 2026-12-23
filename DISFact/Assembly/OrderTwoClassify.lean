import DISFact.Assembly.OrderTwoSkeleton
import DISFact.Assembly.OrderOneTargetOnly

/-!
# [P4.h10.a] Classification of the order-two DIS graphs with a region

A DIS graph with `gPower = 2` and a region is a relabelling of one of the representatives of
`OrderTwoSkeleton.lean`, of a current-counterterm triangle, or of the struck line with a `ctQuark`
insertion. Route: the vertices are the target, two currents and two `qqg` vertices, or one
counterterm ([P4.h10.a.c5]); the graph has a skeleton ([P4.h10.a.c6]); `IsDIS` and the region
restrict the skeleton ([P4.h10.a.c9]); the finite check [P4.h10.a.m18] leaves the shapes.
-/

namespace DISFact

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

variable {Γ : CutGraph nf}

/-! ### Corrections on a target leg and tadpoles -/

/-- **[P4.h10.a.c0]** An inner vertex of a DIS graph may belong to a target-leg correction. -/
theorem legVertexOK_of_inner (hD : Γ.IsDIS) {x : Fin Γ.g.nV} (hx : Γ.Inner x) : Γ.LegVertexOK x :=
  ⟨hx.1, hx.2, hD.no_pdfOp x, hD.no_eikonal x⟩

/-- **[P4.h10.a.c1]** One vertex with a line to the target, self-loops, and at most one other line
is a correction on a target leg ([G.20c6] with self-loops). -/
theorem isTargetLegCorrection_one {x : Fin Γ.g.nV} (hx : Γ.LegVertexOK x) (t l : Fin Γ.g.nH)
    (ht : Γ.g.vtx t = x) (ht' : Γ.g.kind (Γ.g.vtx (Γ.g.pair t)) = .target)
    (hl : ∀ h, Γ.g.vtx h = x → Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
      Γ.g.vtx (Γ.g.pair h) = x ∨ h = l) : Γ.IsTargetLegCorrection {x} where
  vertex_ok v hv := by rw [Finset.mem_singleton.1 hv]; exact hx
  connected := ⟨x, Finset.mem_singleton_self x, fun v hv => by
    rw [Finset.mem_singleton.1 hv]⟩
  target_line := ⟨t, Finset.mem_singleton.2 ht, ht'⟩
  one_line := by
    have key : ∀ h, (Γ.g.vtx h ∈ ({x} : Finset _) ∧ Γ.g.vtx (Γ.g.pair h) ∉ ({x} : Finset _) ∧
        Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) → h = l := by
      rintro h ⟨h1, h2, h3⟩
      rcases hl h (Finset.mem_singleton.1 h1) with h' | h' | h'
      · exact absurd h' h3
      · exact absurd (Finset.mem_singleton.2 h') h2
      · exact h'
    exact fun h h' hh hh' => (key h hh).trans (key h' hh').symm

/-- **[P4.h10.a.c2]** Two joined vertices with a line to the target and at most one line to other
vertices are a correction on a target leg. -/
theorem isTargetLegCorrection_pair {x y : Fin Γ.g.nV} (hx : Γ.LegVertexOK x)
    (hy : Γ.LegVertexOK y) (m t l : Fin Γ.g.nH) (hm : Γ.g.vtx m = x)
    (hm' : Γ.g.vtx (Γ.g.pair m) = y) (ht : Γ.g.vtx t = x ∨ Γ.g.vtx t = y)
    (ht' : Γ.g.kind (Γ.g.vtx (Γ.g.pair t)) = .target)
    (hl : ∀ h, Γ.g.vtx h = x ∨ Γ.g.vtx h = y → Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
      (Γ.g.vtx (Γ.g.pair h) = x ∨ Γ.g.vtx (Γ.g.pair h) = y) ∨ h = l) :
    Γ.IsTargetLegCorrection {x, y} where
  vertex_ok v hv := by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hx
    · rw [Finset.mem_singleton.1 hv]; exact hy
  connected := ⟨y, by simp, fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact .single ⟨by simp, by simp, m, hm, hm'⟩
    · rw [Finset.mem_singleton.1 hv]⟩
  target_line := ⟨t, by simpa using ht, ht'⟩
  one_line := by
    have key : ∀ h, (Γ.g.vtx h ∈ ({x, y} : Finset _) ∧ Γ.g.vtx (Γ.g.pair h) ∉ ({x, y} : Finset _) ∧
        Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) → h = l := by
      rintro h ⟨h1, h2, h3⟩
      rcases hl h (by simpa using h1) with h' | h' | h'
      · exact absurd h' h3
      · exact absurd (by simpa using h') h2
      · exact h'
    exact fun h h' hh hh' => (key h hh).trans (key h' hh').symm

/-- **[P4.h10.a.c3] No tadpoles in a region graph:** in a DIS graph with a region, an inner vertex
`y` cannot have all its lines but one gluon line `l` return to it, if that line ends at a `qqg`
vertex `x` and there is no other inner vertex. For `y` in the hard part the line `l` is uncut by
[RG.5b] and separates off `y`, against [RG.5a]; for `y ∈ A` the vertex `x` is in `A` and has a
target leg, so `{x, y}` is a correction on a target leg [G.20c]. -/
theorem false_of_tadpole (hD : Γ.IsDIS) (R : Region Γ) {x y : Fin Γ.g.nV} {f : Fin nf}
    (hxy : x ≠ y) (hx : Γ.g.kind x = .qqg f) (hy : Γ.Inner y)
    (cover : ∀ w, Γ.g.kind w = .target ∨ (∃ f, (Γ.g.kind w).photonFlavor = some f) ∨ w = x ∨ w = y)
    (l : Fin Γ.g.nH) (hl : Γ.g.vtx l = y) (hlx : Γ.g.vtx (Γ.g.pair l) = x)
    (hlf : Γ.g.field (Γ.g.pair l) = .gluon)
    (hy' : ∀ h, Γ.g.vtx h = y → Γ.g.vtx (Γ.g.pair h) = y ∨ h = l) : False := by
  have pinv := Γ.g.pair_invol
  obtain ⟨u, hu⟩ := hD.exists_target
  have hut := (hu u).2 rfl
  have hxi : Γ.Inner x := ⟨by rw [hx]; simp, by rw [hx]; rfl⟩
  have huA : u ∈ R.A := R.2.target_mem u hut
  have huy : u ≠ y := by rintro rfl; exact hy.1 hut
  have hux : u ≠ x := by rintro rfl; exact hxi.1 hut
  by_cases hyA : y ∈ R.A
  · obtain ⟨a, b, ⟨haA, -, e, he, he'⟩, ha, hb⟩ :=
      exists_boundary_step (R.2.A_connected u huA y hyA) (· ≠ y) huy (by simp)
    have hb' : b = y := not_not.1 hb
    have hel : Γ.g.pair e = l := by
      rcases hy' (Γ.g.pair e) (he'.trans hb') with h | h
      · rw [pinv, he] at h; exact absurd h ha
      · exact h
    have hax : a = x := by rw [← he, ← pinv e, hel, hlx]
    rw [hax] at haA
    obtain ⟨a', b', ⟨-, hbA, e', h1, h2⟩, ha', hb''⟩ :=
      exists_boundary_step (R.2.A_connected u huA x haA) (· = u) rfl hux.symm
    have hb'x : b' = x := by
      rcases cover b' with h | ⟨f', h⟩ | h | h
      · exact absurd ((hu b').1 h) hb''
      · exact absurd hbA (R.2.current_not_mem b' f' h)
      · exact h
      · exfalso
        rcases hy' (Γ.g.pair e') (h2.trans h) with h' | h'
        · rw [pinv, h1, ha'] at h'; exact huy h'
        · have : Γ.g.vtx (Γ.g.pair (Γ.g.pair e')) = x := by rw [h', hlx]
          rw [pinv, h1, ha'] at this; exact hux this
    have hte : Γ.g.vtx (Γ.g.pair e') = x := h2.trans hb'x
    have htt : Γ.g.vtx (Γ.g.pair (Γ.g.pair e')) = u := by rw [pinv, h1, ha']
    have hne : Γ.g.pair e' ≠ Γ.g.pair l := fun h => by
      rw [h, pinv, hl] at htt; exact huy htt.symm
    obtain ⟨a1, b1, c1, -, -, -, hfa, hfb, hfc, hat⟩ := orderOne_qqg_legs hD.wf hx
    have hlc : Γ.g.pair l = c1 := by
      rcases hat _ hlx with h | h | h
      · rw [h, hfa] at hlf; cases hlf
      · rw [h, hfb] at hlf; cases hlf
      · exact h
    obtain ⟨l', hl'⟩ : ∃ l', ∀ h, Γ.g.vtx h = x → h = Γ.g.pair l ∨ h = Γ.g.pair e' ∨ h = l' := by
      rcases hat _ hte with h | h | h
      · refine ⟨b1, fun z hz => ?_⟩
        rcases hat z hz with h' | h' | h'
        exacts [.inr (.inl (h'.trans h.symm)), .inr (.inr h'), .inl (h'.trans hlc.symm)]
      · refine ⟨a1, fun z hz => ?_⟩
        rcases hat z hz with h' | h' | h'
        exacts [.inr (.inr h'), .inr (.inl (h'.trans h.symm)), .inl (h'.trans hlc.symm)]
      · exact absurd (h.trans hlc.symm) hne
    refine hD.no_target_leg _ (isTargetLegCorrection_pair (legVertexOK_of_inner hD hxi)
      (legVertexOK_of_inner hD hy) (Γ.g.pair l) (Γ.g.pair e') l' hlx (by rw [pinv, hl])
      (.inl hte) (by rw [htt]; exact hut) ?_)
    rintro h (hh | hh)
    · rcases hl' h hh with h' | h' | h'
      · exact .inr (.inl (.inr (by rw [h', pinv, hl])))
      · exact .inl (by rw [h', htt]; exact hut)
      · exact .inr (.inr h')
    · rcases hy' h hh with h' | h'
      · exact .inr (.inl (.inr h'))
      · exact .inr (.inl (.inl (by rw [h', hlx])))
  · obtain ⟨w, hw, hp⟩ := R.2.H_photon y hyA
    have hwy : w ≠ y := by rintro rfl; rw [hy.2] at hw; simp at hw
    obtain ⟨a, b, ⟨-, ⟨hbA, hbs⟩, e, he, he'⟩, ha, hb⟩ :=
      exists_boundary_step hp (· = y) rfl hwy
    have hel : e = l := by
      rcases hy' e (he.trans ha) with h | h
      · exact absurd (he'.symm.trans h) hb
      · exact h
    have hbx : b = x := by rw [← he', hel, hlx]
    rw [hbx] at hbA hbs
    have hsub : ({y} : Finset (Fin Γ.g.nV)) ⊆ R.Aᶜ := by
      intro v hv; rw [Finset.mem_singleton.1 hv]; exact Finset.mem_compl.2 hyA
    rcases R.2.no_target_selfEnergy l (by rw [hl]; exact hyA) (by rw [hlx]; exact hbA)
      (fun hc => hc.2.2 (by rw [hl, hlx, hbs])) {y} hsub (by rw [hl]; simp)
      (by rw [hlx]; simpa using hxy)
      (fun e' h1 _ h3 _ => by
        rcases hy' e' (Finset.mem_singleton.1 h3) with h | h
        · exact Finset.mem_singleton.2 h
        · exact absurd h h1) with ⟨v, hv, hv'⟩ | ⟨e', h1, h2, -⟩
    · rw [Finset.mem_singleton.1 hv, hy.2] at hv'; simp at hv'
    · rcases hy' e' (Finset.mem_singleton.1 h1) with h | h
      · rw [h] at h2; exact hyA h2
      · rw [h, hlx] at h2; exact hbA h2

/-- **[P4.h10.a.c4] No three-gluon or ghost vertex:** in a DIS graph with a region whose inner
vertices are a `qqg` vertex `x` and a vertex `y`, the vertex `y` is not `ggg` or `ghost`: `y` has at
most one line to `x` and none to a photon vertex; with a target leg it is a correction on that leg,
otherwise a tadpole [P4.h10.a.c3]. -/
theorem not_gluonic_of_region (hD : Γ.IsDIS) (R : Region Γ) {x y : Fin Γ.g.nV} {f : Fin nf}
    (hxy : x ≠ y) (hx : Γ.g.kind x = .qqg f)
    (hyk : Γ.g.kind y = .ggg ∨ Γ.g.kind y = .ghost)
    (cover : ∀ w, Γ.g.kind w = .target ∨ (∃ f, (Γ.g.kind w).photonFlavor = some f) ∨ w = x ∨
      w = y) : False := by
  have pinv := Γ.g.pair_invol
  have hy : Γ.Inner y := by
    rcases hyk with h | h <;> exact ⟨by rw [h]; simp, by rw [h]; rfl⟩
  have hfy : ∀ h, Γ.g.vtx h = y →
      Γ.g.field h = .gluon ∨ Γ.g.field h = .ghost ∨ Γ.g.field h = .antighost := by
    intro h hh
    rcases hyk with hk | hk
    · have := hD.field_mem_sig hh (sig := {.gluon, .gluon, .gluon}) (by rw [hk]; rfl)
      simp at this; exact .inl this
    · have := hD.field_mem_sig hh (sig := {.ghost, .antighost, .gluon}) (by rw [hk]; rfl)
      simp at this; tauto
  obtain ⟨a1, b1, c1, -, -, -, hfa, hfb, hfc, hat⟩ := orderOne_qqg_legs hD.wf hx
  have hlines : ∀ h, Γ.g.vtx h = y → Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
      Γ.g.vtx (Γ.g.pair h) = y ∨ h = Γ.g.pair c1 := by
    intro h hh
    have hf := hfy h hh
    rcases cover (Γ.g.vtx (Γ.g.pair h)) with h' | ⟨f', h'⟩ | h' | h'
    · exact .inl h'
    · have hq := isQuarkLike_of_photon hD.wf h' rfl
      rcases hf with e | e | e <;> rw [e] at hq <;> simp [isQuarkLike] at hq
    · have hd := hD.wf.dual h
      refine .inr (.inr ?_)
      rcases hat _ h' with e | e | e
      · rw [e, hfa] at hd; rcases hf with e' | e' | e' <;> rw [e'] at hd <;> cases hd
      · rw [e, hfb] at hd; rcases hf with e' | e' | e' <;> rw [e'] at hd <;> cases hd
      · rw [← e, pinv]
    · exact .inr (.inl h')
  by_cases hT : ∃ t, Γ.g.vtx t = y ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair t)) = .target
  · obtain ⟨t, ht, ht'⟩ := hT
    exact hD.no_target_leg _ (isTargetLegCorrection_one (legVertexOK_of_inner hD hy) t _ ht ht'
      hlines)
  · push Not at hT
    obtain ⟨w, f', hw, hp⟩ := hD.photon_reach y hy.1
    have hwy : w ≠ y := by rintro rfl; rw [hy.2] at hw; simp at hw
    obtain ⟨a, b, ⟨-, hbt, e, he, he'⟩, ha, hb⟩ := exists_boundary_step hp (· = y) rfl hwy
    have hey : Γ.g.vtx e = y := he.trans ha
    have hec : e = Γ.g.pair c1 := by
      rcases hlines e hey with h | h | h
      · exact absurd h (hT e hey)
      · exact absurd (he'.symm.trans h) hb
      · exact h
    have hc1 : Γ.g.pair e = c1 := by rw [hec, pinv]
    have hcx : Γ.g.vtx (Γ.g.pair e) = x := by
      rcases cover (Γ.g.vtx (Γ.g.pair e)) with h | ⟨g, h⟩ | h | h
      · exact absurd h (hT e hey)
      · have hq := isQuarkLike_of_photon hD.wf h rfl
        rcases hfy e hey with e' | e' | e' <;> rw [e'] at hq <;> simp [isQuarkLike] at hq
      · exact h
      · exact absurd (he'.symm.trans h) hb
    refine false_of_tadpole hD R hxy hx hy cover e hey hcx (by rw [hc1, hfc]) fun h hh => ?_
    rcases hlines h hh with h' | h' | h'
    · exact absurd h' (hT h hh)
    · exact .inl h'
    · exact .inr (h'.trans hec.symm)

/-- **[P4.h10.a.c5] Vertices of the order-two DIS graphs with a region:** the target, two currents
and two `qqg` vertices, or one `ctCurrent` or `ctQuark` vertex of order one and vertices without
powers of `g_s`. -/
theorem orderTwo_vertices (hΓ : Γ ∈ disGraphs nf 2) (R : Region Γ) :
    (∃ x y fx fy, x ≠ y ∧ Γ.g.kind x = .qqg fx ∧ Γ.g.kind y = .qqg fy ∧
      ∀ w, Γ.g.kind w = .target ∨ (∃ f, Γ.g.kind w = .current f) ∨ w = x ∨ w = y) ∨
    ∃ v f, (Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1) ∧
      ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0 := by
  classical
  obtain ⟨hD, h2⟩ : Γ.IsDIS ∧ Γ.g.gPower = 2 := (Set.Finite.mem_toFinset _).mp hΓ
  by_cases hct : GE.hasCt (Γ := Γ) = true
  · right
    obtain ⟨v, hv, hpow⟩ := CtGraphs.ctVertex_of_mem_disGraphs_two hΓ hct
    rcases hv with ⟨f, hv⟩ | hv
    · exact ⟨v, f, hv, hpow⟩
    · exfalso
      have hvi : Γ.Inner v := by
        rcases hv with h | h <;> exact ⟨by rw [h]; simp, by rw [h]; rfl⟩
      obtain ⟨y, e, hy, hey, hq⟩ := hD.exists_inner_quark hvi
      have hyv : y = v := by
        by_contra hne
        rcases CtGraphs.kind_of_ne_ctVertex hD v hpow y hne with h | ⟨g, h⟩
        · exact hy.1 h
        · have := hy.2; rw [h] at this; simp at this
      rw [hyv] at hey
      rcases hv with h | h
      · have := hD.field_mem_sig hey (sig := {.gluon, .gluon}) (by rw [h]; rfl)
        simp at this; rw [this] at hq; exact hq
      · have := hD.field_mem_sig hey (sig := {.ghost, .antighost}) (by rw [h]; rfl)
        simp at this
        rcases this with h' | h' <;> rw [h'] at hq <;> exact hq
  · left
    have hct0 : ∀ v, (Γ.g.kind v).ctOrder = none := by
      intro v
      by_contra hv
      exact hct (List.any_eq_true.mpr ⟨v, List.mem_finRange v, Option.isSome_iff_ne_none.2 hv⟩)
    have hkinds : ∀ v, Γ.g.kind v = .target ∨ (∃ f, Γ.g.kind v = .current f) ∨
        (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .ggg ∨ Γ.g.kind v = .ghost ∨
        Γ.g.kind v = .gggg := by
      intro v
      have h1 := hct0 v
      have h3 := hD.no_eikonal v
      have h4 := hD.no_pdfOp v
      cases hk : Γ.g.kind v <;> simp_all [VertexKind.ctOrder]
    have hzero : ∀ v, (Γ.g.kind v).gPower = 0 → Γ.g.kind v = .target ∨
        ∃ f, Γ.g.kind v = .current f := by
      intro v hv
      rcases hkinds v with h | h | ⟨f, h⟩ | h | h | h
      · exact .inl h
      · exact .inr h
      all_goals rw [h] at hv; simp [VertexKind.gPower] at hv
    have hinner : ∀ v, 1 ≤ (Γ.g.kind v).gPower → Γ.Inner v := by
      intro v hv
      rcases hkinds v with h | ⟨f, h⟩ | ⟨f, h⟩ | h | h | h
      · rw [h] at hv; simp [VertexKind.gPower] at hv
      · rw [h] at hv; simp [VertexKind.gPower] at hv
      all_goals exact ⟨by rw [h]; simp, by rw [h]; rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, 1 ≤ (Γ.g.kind v).gPower := by
      by_contra hno
      push Not at hno
      have h0 : Γ.g.gPower = 0 := Finset.sum_eq_zero fun v _ => by have := hno v; omega
      omega
    obtain ⟨x, e, hxi, hex, hq⟩ := hD.exists_inner_quark (hinner v hv)
    obtain ⟨fx, hx⟩ : ∃ f, Γ.g.kind x = .qqg f := by
      rcases hkinds x with h | ⟨f, h⟩ | h | h | h | h
      · exact absurd h hxi.1
      · have := hxi.2; rw [h] at this; simp at this
      · exact h
      · have := hD.field_mem_sig hex (sig := {.gluon, .gluon, .gluon}) (by rw [h]; rfl)
        simp at this; rw [this] at hq; exact hq.elim
      · have := hD.field_mem_sig hex (sig := {.ghost, .antighost, .gluon}) (by rw [h]; rfl)
        simp at this
        rcases this with h' | h' | h' <;> rw [h'] at hq <;> exact hq.elim
      · have := hD.field_mem_sig hex (sig := {.gluon, .gluon, .gluon, .gluon}) (by rw [h]; rfl)
        simp at this; rw [this] at hq; exact hq.elim
    have hx1 : (Γ.g.kind x).gPower = 1 := by rw [hx]; rfl
    obtain ⟨y, hyx, hy1⟩ : ∃ y, y ≠ x ∧ 1 ≤ (Γ.g.kind y).gPower := by
      by_contra hno
      push Not at hno
      have : Γ.g.gPower = (Γ.g.kind x).gPower :=
        Finset.sum_eq_single x (fun w _ hw => by have := hno w hw; omega) (by simp)
      omega
    have hy1' : (Γ.g.kind y).gPower = 1 := by
      have := gPower_add_le (Γ := Γ) hyx; omega
    have hcov : ∀ w, Γ.g.kind w = .target ∨ (∃ f, Γ.g.kind w = .current f) ∨ w = x ∨ w = y := by
      intro w
      by_cases hwx : w = x
      · exact .inr (.inr (.inl hwx))
      by_cases hwy : w = y
      · exact .inr (.inr (.inr hwy))
      have hsum : ∑ v ∈ ({w, x, y} : Finset (Fin Γ.g.nV)), (Γ.g.kind v).gPower ≤ Γ.g.gPower :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
      rw [Finset.sum_insert (by simp [hwx, hwy]), Finset.sum_pair hyx.symm] at hsum
      rcases hzero w (by omega) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    have hcov' : ∀ w, Γ.g.kind w = .target ∨ (∃ f, (Γ.g.kind w).photonFlavor = some f) ∨ w = x ∨
        w = y := by
      intro w
      rcases hcov w with h | ⟨f, h⟩ | h
      · exact .inl h
      · exact .inr (.inl ⟨f, by rw [h]; rfl⟩)
      · exact .inr (.inr h)
    rcases hkinds y with h | ⟨f, h⟩ | ⟨fy, h⟩ | h | h | h
    · rw [h] at hy1; simp [VertexKind.gPower] at hy1
    · rw [h] at hy1; simp [VertexKind.gPower] at hy1
    · exact ⟨x, y, fx, fy, hyx.symm, hx, h, hcov⟩
    · exact (not_gluonic_of_region hD R hyx.symm hx (.inl h) hcov').elim
    · exact (not_gluonic_of_region hD R hyx.symm hx (.inr h) hcov').elim
    · rw [h] at hy1'; simp [VertexKind.gPower] at hy1'

/-! ### The skeleton of a graph -/

/-- **[P4.h10.a.c6a]** `skelPrev` inverts the quark flow. -/
theorem skelPrev_eq {n : Fin 4 → Fin 5} (hn : ∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j)
    {i j : Fin 4} (h : n j = i.succ) : skelPrev n i = j.succ := by
  have hne : ∀ k, k ≠ j → n k ≠ i.succ := fun k hk hk' =>
    hk (hn k j (hk'.trans h.symm) (by rw [hk']; exact Fin.succ_ne_zero i))
  unfold skelPrev
  fin_cases j
  · exact if_pos h
  · rw [if_neg (hne 0 (by decide))]; exact if_pos h
  · rw [if_neg (hne 0 (by decide)), if_neg (hne 1 (by decide))]; exact if_pos h
  · rw [if_neg (hne 0 (by decide)), if_neg (hne 1 (by decide)), if_neg (hne 2 (by decide))]
    exact if_pos h

/-- **[P4.h10.a.c6b]** A vertex that no quark line enters comes after the target. -/
theorem skelPrev_eq_zero {n : Fin 4 → Fin 5} {i : Fin 4} (h : ∀ j, n j ≠ i.succ) :
    skelPrev n i = 0 := by
  unfold skelPrev
  rw [if_neg (h 0), if_neg (h 1), if_neg (h 2), if_neg (h 3)]

/-- **[P4.h10.a.c6] Skeleton of a graph** whose vertices `V` have the kinds [P4.h10.a.d1]: the quark
flow is injective away from the target and conserves the flavour. -/
theorem exists_hasSkel (hwf : Γ.g.WellFormed) (V : Fin 5 → Fin Γ.g.nV) (F : Fin 4 → Fin nf)
    (s : Fin 5 → Bool) (hV : Function.Bijective V) (hkind : ∀ i, Γ.g.kind (V i) = skelKind F i)
    (hside : ∀ i, Γ.side (V i) = s i) :
    ∃ n J, HasSkel Γ V F n J s ∧ (∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j) ∧
      ∀ i k : Fin 4, n i = k.succ → F i = F k := by
  have pinv := Γ.g.pair_invol
  have hVi := hV.injective
  let E := Equiv.ofBijective V hV
  have hE : ∀ w, V (E.symm w) = w := E.apply_symm_apply
  choose sig hsig hnd hpd hqm ham hgm hall using skel_sig F
  have ksig : ∀ i, (Γ.g.kind (V (Fin.succ i))).signature = some (sig i) := fun i => by
    rw [hkind]; exact hsig i
  have kpd : ∀ i a, Γ.g.kind (V (Fin.succ i)) ≠ .pdfOp a := fun i a => by
    rw [hkind]; exact hpd i a
  have uniq : ∀ i h h', Γ.g.vtx h = V (Fin.succ i) → Γ.g.vtx h' = V (Fin.succ i) →
      Γ.g.field h = Γ.g.field h' → h = h' := fun i h h' h1 h2 h3 =>
    halfEdge_unique hwf (ksig i) (kpd i) (hnd i) h1 h2 h3
  have fmem : ∀ i h, Γ.g.vtx h = V (Fin.succ i) → Γ.g.field h ∈ sig i := fun i h h1 =>
    field_mem hwf (ksig i) (kpd i) h1
  choose Q hQv hQf using fun i => exists_halfEdge hwf (ksig i) (kpd i) (hqm i)
  choose A hAv hAf using fun i => exists_halfEdge hwf (ksig i) (kpd i) (ham i)
  obtain ⟨gx, hgxv, hgxf⟩ := exists_halfEdge hwf (ksig 2) (kpd 2) (hgm 2 (.inl rfl))
  obtain ⟨gy, hgyv, hgyf⟩ := exists_halfEdge hwf (ksig 3) (kpd 3) (hgm 3 (.inr rfl))
  let n : Fin 4 → Fin 5 := fun i => E.symm (Γ.g.vtx (Γ.g.pair (Q i)))
  have hn : ∀ i, V (n i) = Γ.g.vtx (Γ.g.pair (Q i)) := fun i => hE _
  -- a quark line ends at the antiquark half-edge of the next vertex
  have hQA : ∀ i k, n i = Fin.succ k → Γ.g.pair (Q i) = A k ∧ F i = F k := by
    intro i k hik
    have hv : Γ.g.vtx (Γ.g.pair (Q i)) = V (Fin.succ k) := by rw [← hn, hik]
    have hf : Γ.g.field (Γ.g.pair (Q i)) = .antiquark (F i) := by rw [hwf.dual, hQf]; rfl
    have hF : F i = F k := by
      rcases hall k _ (fmem k _ hv) with h | h | ⟨h, -⟩ <;> rw [hf] at h
      · cases h
      · exact FieldKind.antiquark.inj h
      · cases h
    exact ⟨uniq k _ _ hv (hAv k) (by rw [hf, hAf, hF]), hF⟩
  have hinj : ∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j := by
    intro i j hij h0
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h0
    have h1 := (hQA i k hk.symm).1
    have h2 := (hQA j k (hij ▸ hk.symm)).1
    have h3 : Q i = Q j := by rw [← pinv (Q i), h1, ← h2, pinv]
    have h4 : V (Fin.succ i) = V (Fin.succ j) := by rw [← hQv, ← hQv, h3]
    exact Fin.succ_injective _ (hVi h4)
  have hAn : ∀ i, Γ.g.vtx (Γ.g.pair (A i)) = V (skelPrev n i) := by
    intro i
    obtain ⟨w, hw⟩ := hV.surjective (Γ.g.vtx (Γ.g.pair (A i)))
    cases w using Fin.cases with
    | zero =>
      rw [skelPrev_eq_zero, hw]
      intro j hj
      have h1 := (hQA j i hj).1
      rw [← h1, pinv, hQv] at hw
      exact Fin.succ_ne_zero j (hVi hw).symm
    | succ k =>
      have hf : Γ.g.field (Γ.g.pair (A i)) = .quark (F i) := by rw [hwf.dual, hAf]; rfl
      have hF : F i = F k := by
        rcases hall k _ (fmem k _ hw.symm) with h | h | ⟨h, -⟩ <;> rw [hf] at h
        · exact FieldKind.quark.inj h
        · cases h
        · cases h
      have hQk : Γ.g.pair (A i) = Q k := uniq k _ _ hw.symm (hQv k) (by rw [hf, hQf, hF])
      have hnk : n k = Fin.succ i := hVi (by rw [hn, ← hQk, pinv, hAv])
      rw [skelPrev_eq hinj hnk, hw]
  have hglu : ∀ g, Γ.g.field g = .gluon → Γ.g.vtx (Γ.g.pair g) = V 0 ∨
      Γ.g.pair g = gx ∨ Γ.g.pair g = gy := by
    intro g hg
    have hf : Γ.g.field (Γ.g.pair g) = .gluon := by rw [hwf.dual, hg]; rfl
    obtain ⟨w, hw⟩ := hV.surjective (Γ.g.vtx (Γ.g.pair g))
    cases w using Fin.cases with
    | zero => exact .inl hw.symm
    | succ k =>
      rcases hall k _ (fmem k _ hw.symm) with h | h | ⟨-, rfl | rfl⟩
      · rw [hf] at h; cases h
      · rw [hf] at h; cases h
      · exact .inr (.inl (uniq 2 _ _ hw.symm hgxv (by rw [hf, hgxf])))
      · exact .inr (.inr (uniq 3 _ _ hw.symm hgyv (by rw [hf, hgyf])))
  have h34 : V 3 ≠ V 4 := fun h => absurd (hVi h) (by decide)
  refine ⟨n, decide (Γ.g.pair gx = gy), ⟨hV, hkind, hside, fun i h hv hf => ?_, fun i h hv hf => ?_,
    fun h hv hf => ?_, fun h hv hf => ?_⟩, hinj, fun i k h => (hQA i k h).2⟩
  · rw [uniq i h (Q i) hv (hQv i) (by rw [hf, hQf]), hn]
  · rw [uniq i h (A i) hv (hAv i) (by rw [hf, hAf]), hAn]
  · rw [uniq 2 h gx hv hgxv (by rw [hf, hgxf])]
    by_cases hJ : Γ.g.pair gx = gy
    · simp only [hJ, decide_true, if_true]; exact hgyv
    · simp only [hJ, decide_false]
      rcases hglu gx hgxf with h' | h' | h'
      · exact h'
      · exact absurd h' (hwf.no_external gx)
      · exact absurd h' hJ
  · rw [uniq 3 h gy hv hgyv (by rw [hf, hgyf])]
    by_cases hJ : Γ.g.pair gx = gy
    · simp only [hJ, decide_true, if_true]; rw [← hJ, pinv]; exact hgxv
    · simp only [hJ, decide_false]
      rcases hglu gy hgyf with h' | h' | h'
      · exact h'
      · exact absurd (by rw [← h', pinv]) hJ
      · exact absurd h' (hwf.no_external gy)

/-! ### Restrictions on the skeleton -/

variable {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5} {J sx sy : Bool}

/-- **[P4.h10.a.c7]** Every half-edge gives a line of the skeleton. -/
theorem HasSkel.line (hwf : Γ.g.WellFormed) {s : Fin 5 → Bool} (H : HasSkel Γ V F n J s) {i : Fin 4}
    {w : Fin 5} {h : Fin Γ.g.nH} (hv : Γ.g.vtx h = V i.succ) (hw : Γ.g.vtx (Γ.g.pair h) = V w) :
    SkelLine n J i w := by
  obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
  have hm := field_mem hwf (v := V i.succ) (by rw [H.kind]; exact hs)
    (fun a => by rw [H.kind]; exact hp a) hv
  have hVi := H.bij.injective
  rcases hall _ hm with h' | h' | ⟨h', rfl | rfl⟩
  · exact .inl (hVi (by rw [← H.quark i h hv h', hw]))
  · exact .inr (.inl (hVi (by rw [← H.anti i h hv h', hw])))
  · exact .inr (.inr (.inl ⟨rfl, hVi (by rw [← H.gluX h hv h', hw])⟩))
  · exact .inr (.inr (.inr ⟨rfl, hVi (by rw [← H.gluY h hv h', hw])⟩))

/-- **[P4.h10.a.c8]** Restrictions at the first `qqg` vertex `x`: no quark self-loop, and no
correction on a target leg made of `x`, or of `x` followed by `y` and their gluon. -/
theorem skel_local (hD : Γ.IsDIS) (R : Region Γ) {s : Fin 5 → Bool} (H : HasSkel Γ V F n J s)
    (hn : ∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j) :
    n 2 ≠ 3 ∧ ¬ (n 2 = 0 ∧ skelPrev n 2 = 0) ∧ (J = false → n 2 ≠ 0 ∧ skelPrev n 2 ≠ 0) ∧
      (J = true → n 2 = 4 → skelPrev n 2 ≠ 0 ∧ n 3 ≠ 0) := by
  have pinv := Γ.g.pair_invol
  have hT : Γ.g.kind (V 0) = .target := H.kind 0
  have hx : Γ.g.kind (V 3) = .qqg (F 2) := H.kind 3
  have hy : Γ.g.kind (V 4) = .qqg (F 3) := H.kind 4
  have hxi : Γ.Inner (V 3) := ⟨by rw [hx]; simp, by rw [hx]; rfl⟩
  have hyi : Γ.Inner (V 4) := ⟨by rw [hy]; simp, by rw [hy]; rfl⟩
  have hxo := legVertexOK_of_inner hD hxi
  have hyo := legVertexOK_of_inner hD hyi
  obtain ⟨a, b, c, hav, hbv, hcv, haf, hbf, hcf, hat⟩ := orderOne_qqg_legs hD.wf hx
  obtain ⟨a', b', c', hav', hbv', hcv', haf', hbf', hcf', hat'⟩ := orderOne_qqg_legs hD.wf hy
  have ea : Γ.g.vtx (Γ.g.pair a) = V (n 2) := H.quark 2 a hav haf
  have eb : Γ.g.vtx (Γ.g.pair b) = V (skelPrev n 2) := H.anti 2 b hbv hbf
  have ec := H.gluX c hcv hcf
  have ea' : Γ.g.vtx (Γ.g.pair a') = V (n 3) := H.quark 3 a' hav' haf'
  have eb' : Γ.g.vtx (Γ.g.pair b') = V (skelPrev n 3) := H.anti 3 b' hbv' hbf'
  have ec' := H.gluY c' hcv' hcf'
  have hxy : V 4 ≠ V 3 := fun h => absurd (H.bij.injective h) (by decide)
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_, fun hJ => ⟨fun h => ?_, fun h => ?_⟩, fun hJ h4 =>
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- quark self-loop
    have hp : skelPrev n 2 = 3 := skelPrev_eq hn (i := 2) (j := 2) h
    rw [h] at ea; rw [hp] at eb
    cases J
    · refine hD.no_target_leg _ (isTargetLegCorrection_one hxo c c hcv (by rw [ec]; exact hT)
        fun z hz => ?_)
      rcases hat z hz with e | e | e
      exacts [.inr (.inl (by rw [e, ea])), .inr (.inl (by rw [e, eb])), .inr (.inr e)]
    · refine false_of_tadpole hD R hxy hy hxi (fun w => ?_) c hcv ec
        (by rw [hD.wf.dual, hcf]; rfl) fun z hz => ?_
      · obtain ⟨i, rfl⟩ := H.bij.surjective w
        have hk := H.kind i
        fin_cases i
        · exact .inl hk
        · exact .inr (.inl ⟨F 0, by rw [hk]; rfl⟩)
        · exact .inr (.inl ⟨F 1, by rw [hk]; rfl⟩)
        · exact .inr (.inr (.inr rfl))
        · exact .inr (.inr (.inl rfl))
      · rcases hat z hz with e | e | e
        exacts [.inl (by rw [e, ea]), .inl (by rw [e, eb]), .inr e]
  · rw [h1] at ea; rw [h2] at eb
    refine hD.no_target_leg _ (isTargetLegCorrection_one hxo a c hav (by rw [ea]; exact hT)
      fun z hz => ?_)
    rcases hat z hz with e | e | e
    exacts [.inl (by rw [e, ea]; exact hT), .inl (by rw [e, eb]; exact hT), .inr (.inr e)]
  · subst hJ; rw [h] at ea
    refine hD.no_target_leg _ (isTargetLegCorrection_one hxo a b hav (by rw [ea]; exact hT)
      fun z hz => ?_)
    rcases hat z hz with e | e | e
    exacts [.inl (by rw [e, ea]; exact hT), .inr (.inr e), .inl (by rw [e, ec]; exact hT)]
  · subst hJ; rw [h] at eb
    refine hD.no_target_leg _ (isTargetLegCorrection_one hxo b a hbv (by rw [eb]; exact hT)
      fun z hz => ?_)
    rcases hat z hz with e | e | e
    exacts [.inr (.inr e), .inl (by rw [e, eb]; exact hT), .inl (by rw [e, ec]; exact hT)]
  all_goals
    subst hJ
    have hp : skelPrev n 3 = 3 := skelPrev_eq hn (i := 3) (j := 2) h4
    rw [h4] at ea; rw [hp] at eb'
  · rw [h] at eb
    refine hD.no_target_leg _ (isTargetLegCorrection_pair hxo hyo a b a' hav ea (.inl hbv)
      (by rw [eb]; exact hT) ?_)
    rintro z (hz | hz)
    · rcases hat z hz with e | e | e
      exacts [.inr (.inl (.inr (by rw [e, ea]))), .inl (by rw [e, eb]; exact hT),
        .inr (.inl (.inr (by rw [e, ec]; rfl)))]
    · rcases hat' z hz with e | e | e
      exacts [.inr (.inr e), .inr (.inl (.inl (by rw [e, eb']))),
        .inr (.inl (.inl (by rw [e, ec']; rfl)))]
  · rw [h] at ea'
    refine hD.no_target_leg _ (isTargetLegCorrection_pair hxo hyo a a' b hav ea (.inr hav')
      (by rw [ea']; exact hT) ?_)
    rintro z (hz | hz)
    · rcases hat z hz with e | e | e
      exacts [.inr (.inl (.inr (by rw [e, ea]))), .inr (.inr e),
        .inr (.inl (.inr (by rw [e, ec]; rfl)))]
    · rcases hat' z hz with e | e | e
      exacts [.inl (by rw [e, ea']; exact hT), .inr (.inl (.inl (by rw [e, eb']))),
        .inr (.inl (.inl (by rw [e, ec']; rfl)))]

/-- **[P4.h10.a.c9] The skeleton of a DIS graph with a region** has the properties
[P4.h10.a.d9]. -/
theorem skelOK_of_region (hD : Γ.IsDIS) (R : Region Γ)
    (H : HasSkel Γ V F n J ![true, true, false, sx, sy])
    (hn : ∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j) : SkelOK n J sx sy := by
  have pinv := Γ.g.pair_invol
  have hVi := H.bij.injective
  have hT : Γ.g.kind (V 0) = .target := H.kind 0
  have hA0 : V 0 ∈ R.A := R.2.target_mem _ hT
  have hA1 : V 1 ∉ R.A := R.2.current_not_mem _ (F 0) (by rw [H.kind]; rfl)
  have hA2 : V 2 ∉ R.A := R.2.current_not_mem _ (F 1) (by rw [H.kind]; rfl)
  have hkS : ∀ i : Fin 4, Γ.g.kind (V i.succ) ≠ .target := fun i => by
    rw [H.kind]; exact skelKind_succ_ne F i
  have hphoton : ∀ w f, (Γ.g.kind w).photonFlavor = some f → w = V 1 ∨ w = V 2 := by
    intro w f hw
    obtain ⟨i, rfl⟩ := H.bij.surjective w
    rw [H.kind] at hw
    fin_cases i
    · cases hw
    · exact .inl rfl
    · exact .inr rfl
    · cases hw
    · cases hw
  have hq : ∀ i, ∃ h, Γ.g.vtx h = V (Fin.succ i) ∧ Γ.g.field h = .quark (F i) ∧
      Γ.g.vtx (Γ.g.pair h) = V (n i) := fun i => by
    obtain ⟨sig, hs, -, hp, h1, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hD.wf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) h1
    exact ⟨h, hv, hf, H.quark i h hv hf⟩
  have ha : ∀ i, ∃ h, Γ.g.vtx h = V (Fin.succ i) ∧ Γ.g.field h = .antiquark (F i) ∧
      Γ.g.vtx (Γ.g.pair h) = V (skelPrev n i) := fun i => by
    obtain ⟨sig, hs, -, hp, -, h1, -⟩ := skel_sig F i
    obtain ⟨h, hv, hf⟩ := exists_halfEdge hD.wf (v := V i.succ) (by rw [H.kind]; exact hs)
      (fun a => by rw [H.kind]; exact hp a) h1
    exact ⟨h, hv, hf, H.anti i h hv hf⟩
  -- two quark legs of the target on the same side coincide
  have hone : ∀ i j h h', Γ.g.vtx h = V (Fin.succ i) → Γ.g.vtx h' = V (Fin.succ j) →
      isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → Γ.g.vtx (Γ.g.pair h) = V 0 →
      Γ.g.vtx (Γ.g.pair h') = V 0 →
      (![true, true, false, sx, sy] : Fin 5 → Bool) i.succ =
        (![true, true, false, sx, sy] : Fin 5 → Bool) j.succ → h = h' := by
    intro i j h h' hv hv' hf hf' ht ht' hs
    have hdq : ∀ e, isQuarkLike (Γ.g.field e) → isQuarkLike (Γ.g.field (Γ.g.pair e)) := by
      intro e he
      rw [hD.wf.dual]
      cases hk : Γ.g.field e <;> rw [hk] at he <;> first | exact trivial | exact he.elim
    have hmem : ∀ k e, Γ.g.vtx e = V (Fin.succ k) → Γ.g.vtx (Γ.g.pair e) = V 0 →
        Γ.g.pair e ∈ Γ.targetLegs ((![true, true, false, sx, sy] : Fin 5 → Bool) k.succ) := by
      intro k e he he'
      simp only [targetLegs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [he']; exact hT, by rw [pinv, he, H.side]⟩
    have := R.2.target_one_quark _ _ (hmem i h hv ht) _ (hs ▸ hmem j h' hv' ht') (hdq h hf)
      (hdq h' hf')
    rw [← pinv h, this, pinv]
  obtain ⟨x1, x2, x3, x4⟩ := skel_local hD R H hn
  -- the same at `y`, by exchanging the two vertices
  have H' := H.swap hn
  have hn' : ∀ i j : Fin 4, swapNext n i = swapNext n j → swapNext n i ≠ 0 → i = j := by
    intro i j hij h0
    have h1 : n (Equiv.swap 2 3 i) = n (Equiv.swap 2 3 j) :=
      (Equiv.swap (3 : Fin 5) 4).injective hij
    refine (Equiv.swap (2 : Fin 4) 3).injective (hn _ _ h1 fun h => h0 ?_)
    rw [swapNext, h]; decide
  have hpv : skelPrev (swapNext n) 2 = Equiv.swap 3 4 (skelPrev n 3) := by
    have hnv : n = ![n 0, n 1, n 2, n 3] := by funext i; fin_cases i <;> rfl
    have h := hn
    rw [hnv] at h ⊢
    exact skelPrev_swapNext _ _ _ _ h 2
  have h2v : swapNext n 2 = Equiv.swap 3 4 (n 3) := rfl
  have h3v : swapNext n 3 = Equiv.swap 3 4 (n 2) := rfl
  obtain ⟨y1, y2, y3, y4⟩ := skel_local hD R H' hn'
  rw [hpv] at y2 y3 y4
  rw [h2v] at y1 y2 y3 y4
  rw [h3v] at y4
  have z0 : Equiv.swap (3 : Fin 5) 4 0 = 0 := by decide
  have z3 : Equiv.swap (3 : Fin 5) 4 3 = 4 := by decide
  have z4 : Equiv.swap (3 : Fin 5) 4 4 = 3 := by decide
  refine ⟨⟨x1, fun h => y1 (by rw [h, z4])⟩, ⟨x2, fun ⟨h, h'⟩ => y2 (by rw [h, h', z0]; simp)⟩,
    fun hJ => ⟨(x3 hJ).1, (x3 hJ).2, fun h => (y3 hJ).1 (by rw [h, z0]),
      fun h => (y3 hJ).2 (by rw [h, z0])⟩,
    fun hJ => ⟨x4 hJ, fun h => ⟨fun h' => (y4 hJ (by rw [h, z3])).1 (by rw [h', z0]),
      fun h' => (y4 hJ (by rw [h, z3])).2 (by rw [h', z0])⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj hs
    obtain ⟨h, h1, h2, h3⟩ := hq i
    obtain ⟨h', h1', h2', h3'⟩ := ha j
    rw [hi] at h3; rw [hj] at h3'
    have := hone i j h h' h1 h1' (by rw [h2]; trivial) (by rw [h2']; trivial) h3 h3' hs
    rw [this, h2'] at h2; cases h2
  · intro i j hij hi hj hs
    obtain ⟨h, h1, h2, h3⟩ := hq i
    obtain ⟨h', h1', h2', h3'⟩ := hq j
    rw [hi] at h3; rw [hj] at h3'
    have := hone i j h h' h1 h1' (by rw [h2]; trivial) (by rw [h2']; trivial) h3 h3' hs
    rw [this, h1'] at h1
    exact hij (Fin.succ_injective _ (hVi h1)).symm
  · intro i j hij hi hj hs
    obtain ⟨h, h1, h2, h3⟩ := ha i
    obtain ⟨h', h1', h2', h3'⟩ := ha j
    rw [hi] at h3; rw [hj] at h3'
    have := hone i j h h' h1 h1' (by rw [h2]; trivial) (by rw [h2']; trivial) h3 h3' hs
    rw [this, h1'] at h1
    exact hij (Fin.succ_injective _ (hVi h1)).symm
  · -- `target_cut`
    intro t
    obtain ⟨h, h1, h2⟩ := hD.target_cut (V 0) hT t
    obtain ⟨w, hw⟩ := H.bij.surjective (Γ.g.vtx (Γ.g.pair h))
    cases w using Fin.cases with
    | zero =>
      exact absurd (by rw [← hw]; exact hT) (hD.wf.no_target_selfloop h (by rw [h1]; exact hT))
    | succ i =>
      refine ⟨i, H.line hD.wf (h := Γ.g.pair h) hw.symm (by rw [pinv, h1]), ?_⟩
      rw [← H.side, hw, h2]
  · -- `photon_reach`
    obtain ⟨w, f, hw, hp⟩ := hD.photon_reach (V 3) (hkS 2)
    have hw' := hphoton w f hw
    obtain ⟨a, b, ⟨-, hbt, e, he, he'⟩, hab, hb⟩ :=
      exists_boundary_step hp (fun v => v = V 3 ∨ v = V 4) (.inl rfl) (by
        rintro (h | h) <;> rcases hw' with h' | h' <;> rw [h'] at h <;>
          exact absurd (hVi h) (by decide))
    obtain ⟨j, rfl⟩ := H.bij.surjective b
    have hj : j = 1 ∨ j = 2 := by
      fin_cases j
      · exact absurd hT hbt
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd (.inl rfl) hb
      · exact absurd (.inr rfl) hb
    rcases hab with rfl | rfl
    · refine ⟨2, .inl rfl, ?_⟩
      rcases hj with rfl | rfl
      exacts [.inl (H.line hD.wf (i := 2) he he'), .inr (H.line hD.wf (i := 2) he he')]
    · refine ⟨3, .inr rfl, ?_⟩
      rcases hj with rfl | rfl
      exacts [.inl (H.line hD.wf (i := 3) he he'), .inr (H.line hD.wf (i := 3) he he')]
  · -- `H_connected`
    intro c d
    obtain ⟨a, b, ⟨-, hbA, e, he, he'⟩, hab, hb⟩ :=
      exists_boundary_step (R.2.H_connected (V 1) (Finset.mem_compl.2 hA1) (V 2)
        (Finset.mem_compl.2 hA2))
        (fun v => v = V 1 ∨ (c = true ∧ v = V 3) ∨ (d = true ∧ v = V 4)) (.inl rfl) (by
        rintro (h | ⟨-, h⟩ | ⟨-, h⟩) <;> exact absurd (hVi h) (by decide))
    obtain ⟨j, rfl⟩ := H.bij.surjective b
    push Not at hb
    have hj : j ≠ 0 ∧ j ≠ 1 ∧ (c = true → j ≠ 3) ∧ (d = true → j ≠ 4) := by
      refine ⟨?_, ?_, fun hc => ?_, fun hd => ?_⟩ <;> rintro rfl
      exacts [Finset.mem_compl.1 hbA hA0, hb.1 rfl, hb.2.1 hc rfl, hb.2.2 hd rfl]
    rcases hab with rfl | ⟨hc, rfl⟩ | ⟨hd, rfl⟩
    · exact ⟨0, j, .inl rfl, H.line hD.wf (i := 0) he he', hj⟩
    · exact ⟨2, j, .inr (.inl ⟨rfl, hc⟩), H.line hD.wf (i := 2) he he', hj⟩
    · exact ⟨3, j, .inr (.inr ⟨rfl, hd⟩), H.line hD.wf (i := 3) he he', hj⟩
  · -- [RG.5b] and `attach_not_cut`
    rintro i hi ⟨hcut, hcur⟩
    have hii : (Γ.g.kind (V i.succ)).photonFlavor = none := by
      rw [H.kind]; rcases hi with rfl | rfl <;> rfl
    by_cases hA : V i.succ ∈ R.A
    · -- the quark line to a current is a cut attachment
      have key : ∀ h w, Γ.g.vtx h = V i.succ → isQuarkLike (Γ.g.field h) →
          Γ.g.vtx (Γ.g.pair h) = V w → (w = 1 ∨ w = 2) → False := by
        intro h w h1 h2 h3 hw
        have hwA : V w ∉ R.A := by rcases hw with rfl | rfl; exacts [hA1, hA2]
        have hwT : Γ.g.kind (V w) ≠ .target := by
          rcases hw with rfl | rfl; exacts [hkS 0, hkS 1]
        have hs := (hcut w (H.line hD.wf h1 h3)).resolve_left (by
          rcases hw with rfl | rfl <;> decide)
        refine R.2.attach_not_cut (Γ.side (V w)) h ?_ h2 ⟨by rw [h1]; exact hkS i,
          by rw [h3]; exact hwT, by rw [h1, h3, H.side, H.side]; exact hs.symm⟩
        simp only [attachments, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [h1]; exact hA, by rw [h3]; exact hwA, by rw [h3]⟩
      obtain ⟨h, h1, h2, h3⟩ := hq i
      obtain ⟨h', h1', h2', h3'⟩ := ha i
      rcases hcur with e | e | e | e
      · exact key h _ h1 (by rw [h2]; trivial) h3 (.inl e)
      · exact key h _ h1 (by rw [h2]; trivial) h3 (.inr e)
      · exact key h' _ h1' (by rw [h2']; trivial) h3' (.inl e)
      · exact key h' _ h1' (by rw [h2']; trivial) h3' (.inr e)
    · -- no uncut line leaves the vertex inside the hard part
      obtain ⟨w, hw, hp⟩ := R.2.H_photon _ hA
      have hwy : w ≠ V i.succ := by rintro rfl; rw [hii] at hw; simp at hw
      obtain ⟨a, b, ⟨-, ⟨hbA, hbs⟩, e, he, he'⟩, hab, hb⟩ :=
        exists_boundary_step hp (· = V i.succ) rfl hwy
      obtain ⟨j, rfl⟩ := H.bij.surjective b
      rcases hcut j (H.line hD.wf (he.trans hab) he') with rfl | hs
      · exact hbA hA0
      · rw [H.side, H.side] at hbs; exact hs hbs

/-- **[P4.h10.a.c10]** A function on four values is fixed by its values. -/
theorem fin4_ext {α : Type*} {G K : Fin 4 → α} (h0 : G 0 = K 0) (h1 : G 1 = K 1) (h2 : G 2 = K 2)
    (h3 : G 3 = K 3) : G = K := by
  funext i; fin_cases i <;> assumption

/-- **[P4.h10.a.c11]** Flavour conservation along the quark flow of a shape leaves the flavours of
the representative. -/
theorem flav_eq {F : Fin 4 → Fin nf} (S : OrderTwoShape) (anti : Bool)
    (hF : ∀ i k : Fin 4, S.next anti i = k.succ → F i = F k) : S.flav (F 2) (F 3) = F := by
  rcases S with _ | ⟨_ | _, s⟩ | c | c | ⟨_ | _⟩ | _ | _ <;> cases anti
  all_goals
    try have k01 : F 0 = F 1 := hF 0 1 rfl
    try have k02 : F 0 = F 2 := hF 0 2 rfl
    try have k03 : F 0 = F 3 := hF 0 3 rfl
    try have k10 : F 1 = F 0 := hF 1 0 rfl
    try have k12 : F 1 = F 2 := hF 1 2 rfl
    try have k13 : F 1 = F 3 := hF 1 3 rfl
    try have k20 : F 2 = F 0 := hF 2 0 rfl
    try have k21 : F 2 = F 1 := hF 2 1 rfl
    try have k23 : F 2 = F 3 := hF 2 3 rfl
    try have k30 : F 3 = F 0 := hF 3 0 rfl
    try have k31 : F 3 = F 1 := hF 3 1 rfl
    try have k32 : F 3 = F 2 := hF 3 2 rfl
    clear hF
    refine fin4_ext ?_ ?_ ?_ ?_
  all_goals
    first
    | rfl
    | exact (show F 2 = F 0 by simp only [*])
    | exact (show F 3 = F 0 by simp only [*])
    | exact (show F 2 = F 1 by simp only [*])
    | exact (show F 3 = F 1 by simp only [*])
    | exact (show F 2 = F 3 by simp only [*])
    | exact (show F 2 = F 0 by grind)
    | exact (show F 3 = F 0 by grind)
    | exact (show F 2 = F 1 by grind)
    | exact (show F 3 = F 1 by grind)
    | exact (show F 2 = F 3 by grind)

/-- **[P4.h10.a.1] Classification without counterterms:** a DIS graph with a region whose vertices
are the target, two currents and two `qqg` vertices is a relabelling of a representative
[P4.h10.a.d6], and `V` numbers its vertices as in the skeleton of the representative. -/
theorem mem_labellings_of_region_qqg (hD : Γ.IsDIS) (R : Region Γ) {x y : Fin Γ.g.nV}
    {fx fy : Fin nf} (hxy : x ≠ y) (hx : Γ.g.kind x = .qqg fx) (hy : Γ.g.kind y = .qqg fy)
    (cover : ∀ w, Γ.g.kind w = .target ∨ (∃ f, Γ.g.kind w = .current f) ∨ w = x ∨ w = y) :
    ∃ (S : OrderTwoShape) (f f' : Fin nf) (anti : Bool),
      Γ ∈ CtGraphs.labellings (S.graph f f' anti) ∧ ∃ V, HasSkel Γ V (S.flav f f') (S.next anti)
        S.joined ![true, true, false, S.sides.1, S.sides.2] := by
  obtain ⟨u, hu⟩ := hD.exists_target
  have hut := (hu u).2 rfl
  obtain ⟨fp, fq, p, q, hpq, hp, hq, sp, sq, hcurr⟩ := hD.currents
  have hcurrent : ∀ {v f}, (Γ.g.kind v).photonFlavor = some f → Γ.g.kind v = .current f := by
    intro v f hv
    rcases cover v with h | ⟨g, h⟩ | h | h
    · rw [h] at hv; cases hv
    · rw [h] at hv ⊢; cases hv; rfl
    · rw [h, hx] at hv; cases hv
    · rw [h, hy] at hv; cases hv
  have kp := hcurrent hp
  have kq := hcurrent hq
  have hup : u ≠ p := by rintro rfl; rw [hut] at kp; cases kp
  have huq : u ≠ q := by rintro rfl; rw [hut] at kq; cases kq
  have hux : u ≠ x := by rintro rfl; rw [hut] at hx; cases hx
  have huy : u ≠ y := by rintro rfl; rw [hut] at hy; cases hy
  have hpx : p ≠ x := by rintro rfl; rw [kp] at hx; cases hx
  have hpy : p ≠ y := by rintro rfl; rw [kp] at hy; cases hy
  have hqx : q ≠ x := by rintro rfl; rw [kq] at hx; cases hx
  have hqy : q ≠ y := by rintro rfl; rw [kq] at hy; cases hy
  let V : Fin 5 → Fin Γ.g.nV := ![u, p, q, x, y]
  let F : Fin 4 → Fin nf := ![fp, fq, fx, fy]
  have hV : Function.Bijective V := by
    refine ⟨fun i j h => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd h hup | exact absurd h huq | exact absurd h hux | exact absurd h huy
        | exact absurd h hpq | exact absurd h hpx | exact absurd h hpy | exact absurd h hqx
        | exact absurd h hqy | exact absurd h hxy
        | exact absurd h.symm hup | exact absurd h.symm huq | exact absurd h.symm hux
        | exact absurd h.symm huy | exact absurd h.symm hpq | exact absurd h.symm hpx
        | exact absurd h.symm hpy | exact absurd h.symm hqx | exact absurd h.symm hqy
        | exact absurd h.symm hxy
    · rcases cover w with h | ⟨f, h⟩ | h | h
      · exact ⟨0, ((hu w).1 h).symm⟩
      · rcases hcurr w f (by rw [h]; rfl) with h' | h'
        exacts [⟨1, h'.symm⟩, ⟨2, h'.symm⟩]
      · exact ⟨3, h.symm⟩
      · exact ⟨4, h.symm⟩
  obtain ⟨n, J, H, hn, hF⟩ := exists_hasSkel hD.wf V F
    ![true, true, false, Γ.side x, Γ.side y] hV
    (by intro i; fin_cases i; exacts [hut, kp, kq, hx, hy])
    (by intro i; fin_cases i; exacts [hD.target_side u hut, sp, sq, rfl, rfl])
  have hOK := skelOK_of_region hD R H hn
  have hnv : n = ![n 0, n 1, n 2, n 3] := by funext i; fin_cases i <;> rfl
  have hfin : IsShape n J (Γ.side x) (Γ.side y) ∨
      IsShape (swapNext n) J (Γ.side y) (Γ.side x) := by
    have h := hn
    rw [hnv] at h hOK ⊢
    exact isShape_of_skelOK _ _ _ _ h _ _ _ hOK
  have finish : ∀ {V' : Fin 5 → Fin Γ.g.nV} {F' : Fin 4 → Fin nf} {n' : Fin 4 → Fin 5}
      {a b : Bool}, HasSkel Γ V' F' n' J ![true, true, false, a, b] →
      (∀ i k : Fin 4, n' i = k.succ → F' i = F' k) → IsShape n' J a b →
      ∃ (S : OrderTwoShape) (f f' : Fin nf) (anti : Bool),
        Γ ∈ CtGraphs.labellings (S.graph f f' anti) ∧ ∃ V, HasSkel Γ V (S.flav f f')
          (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2] := by
    rintro V' F' n' a b H' hF' ⟨S, -, anti, rfl, hJ, hs⟩
    obtain ⟨hwf, V₀, H₀⟩ := S.graph_spec (F' 2) (F' 3) anti
    have H'' : HasSkel Γ V' (S.flav (F' 2) (F' 3)) (S.next anti) S.joined
        ![true, true, false, S.sides.1, S.sides.2] := by
      rw [flav_eq S anti hF', hJ, hs]; exact H'
    exact ⟨S, F' 2, F' 3, anti, mem_labellings_of_hasSkel hwf hD.wf H₀ H'', V', H''⟩
  rcases hfin with h | h
  · exact finish H hF h
  · refine finish (H.swap hn) (fun i k hik => ?_) h
    refine hF _ _ ?_
    have hs : ∀ k : Fin 4, Equiv.swap (3 : Fin 5) 4 k.succ = (Equiv.swap (2 : Fin 4) 3 k).succ := by
      decide
    have hss : ∀ w : Fin 5, Equiv.swap (3 : Fin 5) 4 (Equiv.swap (3 : Fin 5) 4 w) = w := by decide
    rw [← hs, ← hik, swapNext, hss]

end OrderTwo

end DISFact
