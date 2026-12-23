import DISFact.Assembly.CtClassifyLegs
import DISFact.Regions.Examples

/-!
# [P4.h10.a] Order-two DIS graphs with two `qqg` vertices: skeletons and representatives

A graph with the target, two currents and two `qqg` vertices is fixed up to relabelling by its
*skeleton*: the vertex reached from each vertex along the quark flow, whether the two gluon
half-edges are joined, and the sides of the two `qqg` vertices ([P4.h10.a.m2], [P4.h10.a.m4]). The
representatives of the region classes at `gPower = 2` are the shapes [P4.h10.a.d5]
(`NOTES/design-p4-k2-class.md`).
-/

namespace DISFact

variable {nf : ℕ}

namespace OrderTwo

open CutGraph

/-! ### Matching graphs vertex by vertex -/

/-- **[P4.h10.a.m0]** The species at a vertex that is no PDF operator are its signature. -/
theorem map_field_eq {G : FGraph nf} (hwf : G.WellFormed) {v : Fin G.nV}
    {sig : Multiset (FieldKind nf)} (hs : (G.kind v).signature = some sig)
    (hp : ∀ a, G.kind v ≠ .pdfOp a) : (G.halfEdgesAt v).val.map G.field = sig :=
  (hwf.signature v sig hs).resolve_right fun ⟨a, ha, _⟩ => hp a ha

/-- **[P4.h10.a.m0a]** Every species of the signature has a half-edge. -/
theorem exists_halfEdge {G : FGraph nf} (hwf : G.WellFormed) {v : Fin G.nV}
    {sig : Multiset (FieldKind nf)} (hs : (G.kind v).signature = some sig)
    (hp : ∀ a, G.kind v ≠ .pdfOp a) {φ : FieldKind nf} (hφ : φ ∈ sig) :
    ∃ h, G.vtx h = v ∧ G.field h = φ := by
  rw [← map_field_eq hwf hs hp] at hφ
  obtain ⟨h, hh, he⟩ := Multiset.mem_map.1 hφ
  exact ⟨h, by simpa [FGraph.halfEdgesAt] using hh, he⟩

/-- **[P4.h10.a.m0b]** The species of a half-edge lies in the signature of its vertex. -/
theorem field_mem {G : FGraph nf} (hwf : G.WellFormed) {v : Fin G.nV}
    {sig : Multiset (FieldKind nf)} (hs : (G.kind v).signature = some sig)
    (hp : ∀ a, G.kind v ≠ .pdfOp a) {h : Fin G.nH} (hh : G.vtx h = v) : G.field h ∈ sig := by
  rw [← map_field_eq hwf hs hp]
  exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt, hh])

/-- **[P4.h10.a.m0c]** If the signature has no repeated species, a half-edge is fixed by its vertex
and its species. -/
theorem halfEdge_unique {G : FGraph nf} (hwf : G.WellFormed) {v : Fin G.nV}
    {sig : Multiset (FieldKind nf)} (hs : (G.kind v).signature = some sig)
    (hp : ∀ a, G.kind v ≠ .pdfOp a) (hn : sig.Nodup) {h h' : Fin G.nH} (hh : G.vtx h = v)
    (hh' : G.vtx h' = v) (he : G.field h = G.field h') : h = h' := by
  rw [← map_field_eq hwf hs hp] at hn
  exact Multiset.inj_on_of_nodup_map hn h (by simp [FGraph.halfEdgesAt, hh]) h'
    (by simp [FGraph.halfEdgesAt, hh']) he

/-- **[P4.h10.a.m1]** Two well-formed graphs whose vertices correspond (kinds, sides), whose
non-target vertices have no repeated species, and whose half-edges with the same vertex and species
lead to corresponding vertices, are relabellings of each other. The legs of the target need no
data: each is the partner of a half-edge at another vertex. -/
theorem mem_labellings_of_match {Γ₀ Γ : CutGraph nf} (h0 : Γ₀.g.WellFormed) (h1 : Γ.g.WellFormed)
    (V : Fin Γ₀.g.nV → Fin Γ.g.nV) (hV : Function.Bijective V)
    (hkind : ∀ v, Γ.g.kind (V v) = Γ₀.g.kind v) (hside : ∀ v, Γ.side (V v) = Γ₀.side v)
    (hsig : ∀ v, Γ₀.g.kind v ≠ .target → ∃ sig, (Γ₀.g.kind v).signature = some sig ∧ sig.Nodup ∧
      ∀ a, Γ₀.g.kind v ≠ .pdfOp a)
    (hpart : ∀ h₀ h, Γ₀.g.kind (Γ₀.g.vtx h₀) ≠ .target → Γ.g.vtx h = V (Γ₀.g.vtx h₀) →
      Γ.g.field h = Γ₀.g.field h₀ → Γ.g.vtx (Γ.g.pair h) = V (Γ₀.g.vtx (Γ₀.g.pair h₀))) :
    Γ ∈ CtGraphs.labellings Γ₀ := by
  classical
  have pinv := Γ.g.pair_invol
  have pinv0 := Γ₀.g.pair_invol
  have hex : ∀ h₀, Γ₀.g.kind (Γ₀.g.vtx h₀) ≠ .target →
      ∃ h, Γ.g.vtx h = V (Γ₀.g.vtx h₀) ∧ Γ.g.field h = Γ₀.g.field h₀ := by
    intro h₀ ht
    obtain ⟨sig, hs, -, hp⟩ := hsig _ ht
    exact exists_halfEdge h1 (v := V (Γ₀.g.vtx h₀)) (sig := sig) (by rw [hkind, hs])
      (fun a => by rw [hkind]; exact hp a) (field_mem h0 hs hp rfl)
  have uniq : ∀ h h', Γ.g.kind (Γ.g.vtx h) ≠ .target → Γ.g.vtx h' = Γ.g.vtx h →
      Γ.g.field h = Γ.g.field h' → h = h' := by
    intro h h' ht hv hf
    obtain ⟨v, hv0⟩ := hV.surjective (Γ.g.vtx h)
    rw [← hv0, hkind] at ht
    obtain ⟨sig, hs, hn, hp⟩ := hsig _ ht
    exact halfEdge_unique h1 (v := V v) (by rw [hkind, hs]) (fun a => by rw [hkind]; exact hp a)
      hn hv0.symm (hv.trans hv0.symm) hf
  have uniq0 : ∀ h h', Γ₀.g.kind (Γ₀.g.vtx h) ≠ .target → Γ₀.g.vtx h' = Γ₀.g.vtx h →
      Γ₀.g.field h = Γ₀.g.field h' → h = h' := by
    intro h h' ht hv hf
    obtain ⟨sig, hs, hn, hp⟩ := hsig _ ht
    exact halfEdge_unique h0 hs hp hn rfl hv hf
  let H : Fin Γ₀.g.nH → Fin Γ.g.nH := fun h₀ =>
    if ht : Γ₀.g.kind (Γ₀.g.vtx h₀) = .target then
      Γ.g.pair (hex (Γ₀.g.pair h₀) (h0.no_target_selfloop h₀ ht)).choose
    else (hex h₀ ht).choose
  have HN : ∀ h₀, Γ₀.g.kind (Γ₀.g.vtx h₀) ≠ .target →
      Γ.g.vtx (H h₀) = V (Γ₀.g.vtx h₀) ∧ Γ.g.field (H h₀) = Γ₀.g.field h₀ := by
    intro h₀ ht
    simp only [H, dif_neg ht]
    exact (hex h₀ ht).choose_spec
  have HT : ∀ h₀, Γ₀.g.kind (Γ₀.g.vtx h₀) = .target → H h₀ = Γ.g.pair (H (Γ₀.g.pair h₀)) := by
    intro h₀ ht
    simp only [H, dif_pos ht, dif_neg (h0.no_target_selfloop h₀ ht)]
  have hpairN : ∀ h₀, Γ₀.g.kind (Γ₀.g.vtx h₀) ≠ .target →
      Γ.g.pair (H h₀) = H (Γ₀.g.pair h₀) := by
    intro h₀ ht
    by_cases ht' : Γ₀.g.kind (Γ₀.g.vtx (Γ₀.g.pair h₀)) = .target
    · rw [HT _ ht', pinv0]
    · have hv := hpart h₀ (H h₀) ht (HN h₀ ht).1 (HN h₀ ht).2
      refine uniq _ _ (by rw [hv, hkind]; exact ht') ((HN _ ht').1.trans hv.symm) ?_
      rw [h1.dual, (HN h₀ ht).2, (HN _ ht').2, h0.dual]
  have hpair : ∀ h₀, Γ.g.pair (H h₀) = H (Γ₀.g.pair h₀) := by
    intro h₀
    by_cases ht : Γ₀.g.kind (Γ₀.g.vtx h₀) = .target
    · rw [HT _ ht, pinv]
    · exact hpairN h₀ ht
  have hvtx : ∀ h₀, Γ.g.vtx (H h₀) = V (Γ₀.g.vtx h₀) := by
    intro h₀
    by_cases ht : Γ₀.g.kind (Γ₀.g.vtx h₀) = .target
    · have hn := h0.no_target_selfloop h₀ ht
      rw [HT _ ht, hpart _ _ hn (HN _ hn).1 (HN _ hn).2, pinv0]
    · exact (HN h₀ ht).1
  have hfield : ∀ h₀, Γ.g.field (H h₀) = Γ₀.g.field h₀ := by
    intro h₀
    by_cases ht : Γ₀.g.kind (Γ₀.g.vtx h₀) = .target
    · have hn := h0.no_target_selfloop h₀ ht
      rw [HT _ ht, h1.dual, (HN _ hn).2, ← h0.dual, pinv0]
    · exact (HN h₀ ht).2
  have injN : ∀ a b, Γ₀.g.kind (Γ₀.g.vtx a) ≠ .target → H a = H b → a = b := by
    intro a b ha hab
    have hv : V (Γ₀.g.vtx b) = V (Γ₀.g.vtx a) := by rw [← hvtx, ← hvtx, hab]
    exact uniq0 a b ha (hV.injective hv) (by rw [← hfield, ← hfield, hab])
  refine CtGraphs.mem_labellings_of_bijective V H hV ⟨fun a b hab => ?_, fun h => ?_⟩ hvtx hkind
    hpair hfield hside
  · by_cases ha : Γ₀.g.kind (Γ₀.g.vtx a) = .target
    · have h2 := injN (Γ₀.g.pair a) (Γ₀.g.pair b) (h0.no_target_selfloop a ha)
        (by rw [← hpair, ← hpair, hab])
      rw [← pinv0 a, h2, pinv0]
    · exact injN a b ha hab
  · have surjN : ∀ h, Γ.g.kind (Γ.g.vtx h) ≠ .target → ∃ a, H a = h := by
      intro h ht
      obtain ⟨v, hv⟩ := hV.surjective (Γ.g.vtx h)
      have ht0 : Γ₀.g.kind v ≠ .target := by rw [← hkind, hv]; exact ht
      obtain ⟨sig, hs, hn, hp⟩ := hsig v ht0
      have hm : Γ.g.field h ∈ sig := field_mem h1 (v := V v) (by rw [hkind, hs])
        (fun a => by rw [hkind]; exact hp a) hv.symm
      obtain ⟨a, hav, haf⟩ := exists_halfEdge h0 hs hp hm
      exact ⟨a, (uniq h (H a) ht (by rw [hvtx, hav, hv]) (by rw [hfield, haf])).symm⟩
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · obtain ⟨a, ha⟩ := surjN (Γ.g.pair h) (h1.no_target_selfloop h ht)
      exact ⟨Γ₀.g.pair a, by rw [← hpair, ha, pinv]⟩
    · exact surjN h ht

/-! ### Skeletons -/

/-- **[P4.h10.a.d1]** Vertex kinds of the graphs with two `qqg` vertices: target, left and right
current, two `qqg` vertices; `F` are the flavours. -/
def skelKind (F : Fin 4 → Fin nf) : Fin 5 → VertexKind nf :=
  ![.target, .current (F 0), .current (F 1), .qqg (F 2), .qqg (F 3)]

/-- **[P4.h10.a.d2]** The vertex before `i + 1` along the quark flow `n` (`0` = target). -/
def skelPrev (n : Fin 4 → Fin 5) (i : Fin 4) : Fin 5 :=
  if n 0 = i.succ then 1 else if n 1 = i.succ then 2 else if n 2 = i.succ then 3 else
    if n 3 = i.succ then 4 else 0

/-- **[P4.h10.a.d3] Skeleton of a graph** with vertices `V`: `n i` is the vertex reached from the
quark half-edge of vertex `i + 1`, `J` says that the two gluon half-edges are joined (otherwise both
end at the target), `s` are the sides of the cut. -/
structure HasSkel (Γ : CutGraph nf) (V : Fin 5 → Fin Γ.g.nV) (F : Fin 4 → Fin nf)
    (n : Fin 4 → Fin 5) (J : Bool) (s : Fin 5 → Bool) : Prop where
  bij : Function.Bijective V
  kind : ∀ i, Γ.g.kind (V i) = skelKind F i
  side : ∀ i, Γ.side (V i) = s i
  quark : ∀ i h, Γ.g.vtx h = V (Fin.succ i) → Γ.g.field h = .quark (F i) →
    Γ.g.vtx (Γ.g.pair h) = V (n i)
  anti : ∀ i h, Γ.g.vtx h = V (Fin.succ i) → Γ.g.field h = .antiquark (F i) →
    Γ.g.vtx (Γ.g.pair h) = V (skelPrev n i)
  gluX : ∀ h, Γ.g.vtx h = V 3 → Γ.g.field h = .gluon →
    Γ.g.vtx (Γ.g.pair h) = V (if J then 4 else 0)
  gluY : ∀ h, Γ.g.vtx h = V 4 → Γ.g.field h = .gluon →
    Γ.g.vtx (Γ.g.pair h) = V (if J then 3 else 0)

/-- **[P4.h10.a.m2]** The signature of a non-target vertex of a skeleton. -/
theorem skel_sig (F : Fin 4 → Fin nf) (i : Fin 4) :
    ∃ sig, (skelKind F i.succ).signature = some sig ∧ sig.Nodup ∧
      (∀ a, skelKind F i.succ ≠ .pdfOp a) ∧ FieldKind.quark (F i) ∈ sig ∧
      FieldKind.antiquark (F i) ∈ sig ∧ ((i = 2 ∨ i = 3) → FieldKind.gluon ∈ sig) ∧
      ∀ φ ∈ sig, φ = .quark (F i) ∨ φ = .antiquark (F i) ∨ (φ = .gluon ∧ (i = 2 ∨ i = 3)) := by
  fin_cases i <;> exact ⟨_, rfl, by simp, by simp [skelKind], by simp, by simp, by simp, by simp⟩

/-- **[P4.h10.a.m3]** Only the vertex `0` of a skeleton is the target. -/
theorem skelKind_succ_ne (F : Fin 4 → Fin nf) (i : Fin 4) : skelKind F i.succ ≠ .target := by
  fin_cases i <;> simp [skelKind]

/-- **[P4.h10.a.m4]** Well-formed graphs with the same skeleton are relabellings of each other. -/
theorem mem_labellings_of_hasSkel {Γ₀ Γ : CutGraph nf} (h0 : Γ₀.g.WellFormed)
    (h1 : Γ.g.WellFormed) {V₀ : Fin 5 → Fin Γ₀.g.nV} {V : Fin 5 → Fin Γ.g.nV}
    {F : Fin 4 → Fin nf} {n : Fin 4 → Fin 5} {J : Bool} {s : Fin 5 → Bool}
    (H₀ : HasSkel Γ₀ V₀ F n J s) (H : HasSkel Γ V F n J s) : Γ ∈ CtGraphs.labellings Γ₀ := by
  let e := Equiv.ofBijective V₀ H₀.bij
  have he : ∀ i, e.symm (V₀ i) = i := e.symm_apply_apply
  have hsurj := H₀.bij.surjective
  refine mem_labellings_of_match h0 h1 (V ∘ e.symm) (H.bij.comp e.symm.bijective) ?_ ?_ ?_ ?_
  · intro v; obtain ⟨i, rfl⟩ := hsurj v
    rw [Function.comp_apply, he, H.kind, H₀.kind]
  · intro v; obtain ⟨i, rfl⟩ := hsurj v
    rw [Function.comp_apply, he, H.side, H₀.side]
  · intro v hv; obtain ⟨i, rfl⟩ := hsurj v
    rw [H₀.kind] at hv ⊢
    cases i using Fin.cases with
    | zero => exact absurd rfl hv
    | succ i =>
      obtain ⟨sig, hs, hn, hp, -⟩ := skel_sig F i
      exact ⟨sig, hs, hn, hp⟩
  · intro h₀ h ht hv hf
    obtain ⟨i, hi⟩ := hsurj (Γ₀.g.vtx h₀)
    rw [← hi, Function.comp_apply, he] at hv
    rw [← hi, H₀.kind] at ht
    cases i using Fin.cases with
    | zero => exact absurd rfl ht
    | succ i =>
      obtain ⟨sig, hs, -, hp, -, -, -, hall⟩ := skel_sig F i
      have hm := field_mem h0 (v := V₀ i.succ) (by rw [H₀.kind]; exact hs)
        (fun a => by rw [H₀.kind]; exact hp a) hi.symm
      rcases hall _ hm with h' | h' | ⟨h', rfl | rfl⟩
      · rw [H₀.quark i h₀ hi.symm h', H.quark i h hv (hf.trans h'), Function.comp_apply, he]
      · rw [H₀.anti i h₀ hi.symm h', H.anti i h hv (hf.trans h'), Function.comp_apply, he]
      · rw [H₀.gluX h₀ hi.symm h', H.gluX h hv (hf.trans h'), Function.comp_apply, he]
      · rw [H₀.gluY h₀ hi.symm h', H.gluY h hv (hf.trans h'), Function.comp_apply, he]

/-- **[P4.h10.a.m5]** Exchanging the two `qqg` vertices of a skeleton. -/
def swapNext (n : Fin 4 → Fin 5) : Fin 4 → Fin 5 :=
  fun i => Equiv.swap 3 4 (n (Equiv.swap 2 3 i))

/-- **[P4.h10.a.m6]** `skelPrev` after exchanging the two `qqg` vertices. -/
theorem skelPrev_swapNext : ∀ a b c d : Fin 5,
    (∀ i j : Fin 4, ![a, b, c, d] i = ![a, b, c, d] j → ![a, b, c, d] i ≠ 0 → i = j) →
    ∀ i, skelPrev (swapNext ![a, b, c, d]) i =
      Equiv.swap 3 4 (skelPrev ![a, b, c, d] (Equiv.swap 2 3 i)) := by
  decide +kernel

/-- **[P4.h10.a.m7]** The skeleton with the two `qqg` vertices exchanged. -/
theorem HasSkel.swap {Γ : CutGraph nf} {V : Fin 5 → Fin Γ.g.nV} {F : Fin 4 → Fin nf}
    {n : Fin 4 → Fin 5} {J sx sy : Bool} (H : HasSkel Γ V F n J ![true, true, false, sx, sy])
    (hn : ∀ i j : Fin 4, n i = n j → n i ≠ 0 → i = j) :
    HasSkel Γ (V ∘ Equiv.swap 3 4) (F ∘ Equiv.swap 2 3) (swapNext n) J
      ![true, true, false, sy, sx] := by
  have hs : ∀ i : Fin 4, Equiv.swap (3 : Fin 5) 4 i.succ = (Equiv.swap (2 : Fin 4) 3 i).succ := by
    decide
  have hss : ∀ i : Fin 5, Equiv.swap (3 : Fin 5) 4 (Equiv.swap (3 : Fin 5) 4 i) = i := by decide
  have hnv : n = ![n 0, n 1, n 2, n 3] := by funext i; fin_cases i <;> rfl
  have hprev : ∀ i, skelPrev (swapNext n) i =
      Equiv.swap 3 4 (skelPrev n (Equiv.swap 2 3 i)) := by
    rw [hnv] at hn ⊢
    exact skelPrev_swapNext _ _ _ _ hn
  exact
    { bij := H.bij.comp (Equiv.swap (3 : Fin 5) 4).bijective
      kind := fun i => by
        rw [Function.comp_apply, H.kind]; fin_cases i <;> rfl
      side := fun i => by
        rw [Function.comp_apply, H.side]; fin_cases i <;> rfl
      quark := fun i h hv hf => by
        rw [Function.comp_apply, hs] at hv
        rw [H.quark _ h hv hf, Function.comp_apply, swapNext, hss]
      anti := fun i h hv hf => by
        rw [Function.comp_apply, hs] at hv
        rw [H.anti _ h hv hf, Function.comp_apply, hprev, hss]
      gluX := fun h hv hf => by
        rw [H.gluY h hv hf]; cases J <;> rfl
      gluY := fun h hv hf => by
        rw [H.gluX h hv hf]; cases J <;> rfl }

/-! ### The representatives -/

/-- **[P4.h10.a.d4a]** Vertices of the half-edges: two legs of the target, then quark and antiquark
of the currents, then quark, antiquark and gluon of the `qqg` vertices. -/
def repVtx : Fin 12 → Fin 5 := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]

/-- **[P4.h10.a.d4b]** The species of the half-edges [P4.h10.a.d4a], with the quark flow reversed
for `anti`; `T` are the species of the two target legs. -/
def repField (T : Fin 2 → FieldKind nf) (F : Fin 4 → Fin nf) (anti : Bool) (h : Fin 12) :
    FieldKind nf :=
  let x : FieldKind nf := (![T 0, T 1, .quark (F 0), .antiquark (F 0), .quark (F 1),
    .antiquark (F 1), .quark (F 2), .antiquark (F 2), .gluon, .quark (F 3), .antiquark (F 3),
    .gluon] : Fin 12 → FieldKind nf) h
  if anti then x.dual else x

/-- **[P4.h10.a.d4]** The graph with two `qqg` vertices, two target legs and pairing `p`. -/
def repGraph (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (T : Fin 2 → FieldKind nf)
    (F : Fin 4 → Fin nf) (anti sx sy : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := repVtx
      kind := skelKind F
      pair := p
      pair_invol := hp
      field := repField T F anti }
  side := ![true, true, false, sx, sy]

/-- **[P4.h10.a.d4c]** Vertices of the half-edges of the graphs with two gluon legs on the target:
as [P4.h10.a.d4a], then the two gluon legs. -/
def repVtxW : Fin 14 → Fin 5 := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 0, 0]

/-- **[P4.h10.a.d4d]** The species of the half-edges [P4.h10.a.d4c]. -/
def repFieldW (f : Fin nf) (anti : Bool) (h : Fin 14) : FieldKind nf :=
  let x : FieldKind nf := (![.quark f, .antiquark f, .quark f, .antiquark f, .quark f,
    .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon, .gluon,
    .gluon] : Fin 14 → FieldKind nf) h
  if anti then x.dual else x

/-- **[P4.h10.a.d4e]** The quark line `T – cur – x – y – cur – T` with the gluons of `x` and `y`
ending at the target (two K gluons). -/
def repGraphW (f : Fin nf) (anti sx sy : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := repVtxW
      kind := skelKind fun _ => f
      pair := ![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11]
      pair_invol := by decide
      field := repFieldW f anti }
  side := ![true, true, false, sx, sy]

/-- **[P4.h10.a.d5] Shapes of the order-two DIS graphs with two `qqg` vertices and a region**
(`c` = left current, `c'` = right current; `x`, `y` the `qqg` vertices; quark line written as a
word):
* `ladder`: `T x c c' y T`, cut gluon `x y`;
* `outer m s`: gluon `x y`, `x` between the target and the current on side `m`, `y` between the
  currents on side `s` (`m = s`: vertex correction, otherwise real interference);
* `struck c`: `T c x y c' T` with the gluon `x y` (self-energy of the struck line), `x`, `y` on
  side `b` for `c = some b`, on the two sides (real emission) for `c = none`;
* `wilson c`: the same line, the gluons of `x` and `y` end at the target;
* `tadpole m`: the current on side `m` in a closed quark loop with `y`, joined by a gluon to `x` on
  the quark line of the other current;
* `gluonLadder`: gluon target legs, quark loop `x c c' y`;
* `gluonBox`: gluon target legs, quark loop `x c y c'`. -/
inductive OrderTwoShape where
  | ladder
  | outer (m s : Bool)
  | struck (c : Option Bool)
  | wilson (c : Option Bool)
  | tadpole (m : Bool)
  | gluonLadder
  | gluonBox
  deriving DecidableEq

namespace OrderTwoShape

/-- **[P4.h10.a.d5a]** All shapes. -/
def all : List OrderTwoShape :=
  [ladder, outer true true, outer true false, outer false true, outer false false,
    struck none, struck (some true), struck (some false), wilson none, wilson (some true),
    wilson (some false), tadpole true, tadpole false, gluonLadder, gluonBox]

/-- **[P4.h10.a.d6]** The representative graph of a shape. `f` is the flavour of the quark line
(the quark loop for gluon legs), `f'` that of the loop of `tadpole` (unused otherwise). -/
def graph (f f' : Fin nf) (anti : Bool) : OrderTwoShape → CutGraph nf
  | ladder => repGraph ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] (by decide)
      ![.quark f, .antiquark f] (fun _ => f) anti true false
  | outer true s => repGraph ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] (by decide)
      ![.quark f, .antiquark f] (fun _ => f) anti true s
  | outer false s => repGraph ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] (by decide)
      ![.quark f, .antiquark f] (fun _ => f) anti false s
  | struck c => repGraph ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8] (by decide)
      ![.quark f, .antiquark f] (fun _ => f) anti (c.getD true) (c.getD false)
  | wilson c => repGraphW f anti (c.getD true) (c.getD false)
  | tadpole true => repGraph ![7, 4, 10, 9, 1, 6, 5, 0, 11, 3, 2, 8] (by decide)
      ![.quark f, .antiquark f] ![f', f, f, f'] anti true true
  | tadpole false => repGraph ![7, 2, 1, 6, 10, 9, 3, 0, 11, 5, 4, 8] (by decide)
      ![.quark f, .antiquark f] ![f, f', f, f'] anti false false
  | gluonLadder => repGraph ![8, 11, 5, 6, 10, 2, 3, 9, 0, 7, 4, 1] (by decide)
      ![.gluon, .gluon] (fun _ => f) anti true false
  | gluonBox => repGraph ![8, 11, 10, 6, 7, 9, 3, 4, 0, 5, 2, 1] (by decide)
      ![.gluon, .gluon] (fun _ => f) anti true false

/-- **[P4.h10.a.d6a]** The flavours of the representative [P4.h10.a.d6]. -/
def flav (f f' : Fin nf) : OrderTwoShape → Fin 4 → Fin nf
  | tadpole true => ![f', f, f, f']
  | tadpole false => ![f, f', f, f']
  | _ => fun _ => f

/-- **[P4.h10.a.d7]** The quark flow of the representative [P4.h10.a.d6]. -/
def next (anti : Bool) : OrderTwoShape → Fin 4 → Fin 5
  | ladder => bif anti then ![3, 1, 0, 2] else ![2, 4, 1, 0]
  | outer true _ => bif anti then ![3, 4, 0, 1] else ![4, 0, 1, 2]
  | outer false _ => bif anti then ![0, 4, 2, 1] else ![4, 3, 0, 2]
  | struck _ | wilson _ => bif anti then ![0, 4, 1, 3] else ![3, 0, 4, 2]
  | tadpole true => bif anti then ![4, 3, 0, 1] else ![4, 0, 2, 1]
  | tadpole false => bif anti then ![3, 4, 0, 2] else ![0, 4, 1, 2]
  | gluonLadder => bif anti then ![3, 1, 4, 2] else ![2, 4, 1, 3]
  | gluonBox => bif anti then ![3, 4, 2, 1] else ![4, 3, 1, 2]

/-- **[P4.h10.a.d7a]** Whether the two gluon half-edges of the shape are joined. -/
def joined : OrderTwoShape → Bool
  | wilson _ | gluonLadder | gluonBox => false
  | _ => true

/-- **[P4.h10.a.d7b]** The sides of the two `qqg` vertices of the shape. -/
def sides : OrderTwoShape → Bool × Bool
  | ladder | gluonLadder | gluonBox => (true, false)
  | outer m s => (m, s)
  | struck c | wilson c => (c.getD true, c.getD false)
  | tadpole m => (m, m)

end OrderTwoShape

/-- **[P4.h10.a.m8]** A graph is connected if every vertex other than the root has a line to a
vertex of smaller rank. -/
theorem connected_of_rank {G : FGraph nf} (r : Fin G.nV → ℕ) (o : Fin G.nV)
    (h : ∀ v, v ≠ o → ∃ e, G.vtx (G.pair e) = v ∧ r (G.vtx e) < r v) : G.Connected := by
  refine FGraph.connected_of_root G o fun v => ?_
  induction hk : r v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hv : v = o
    · rw [hv]
    · obtain ⟨e, he, hr⟩ := h v hv
      exact (ih _ (hk ▸ hr) _ rfl).tail ⟨e, rfl, he⟩

/-- **[P4.h10.a.m9]** [P4.h10.a.d4] is well-formed if the pairing joins dual species, has no fixed
point, no target self-loop, and connects the graph. -/
theorem repGraph_wf (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (T : Fin 2 → FieldKind nf)
    (F : Fin 4 → Fin nf) (anti sx sy : Bool) (hne : ∀ h, p h ≠ h)
    (hT : ∀ h, repVtx h = 0 → repVtx (p h) ≠ 0)
    (hd : ∀ h, repField T F anti (p h) = (repField T F anti h).dual) (r : Fin 5 → ℕ)
    (hr : ∀ v, v ≠ 0 → ∃ e, repVtx (p e) = v ∧ r (repVtx e) < r v) :
    (repGraph p hp T F anti sx sy).g.WellFormed where
  no_external := hne
  dual := hd
  no_target_selfloop := by
    have h0 : ∀ v : Fin 5, skelKind F v = .target ↔ v = 0 := fun v => by
      cases v using Fin.cases with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ i => exact ⟨fun h => absurd h (skelKind_succ_ne F i), fun h => absurd h (Fin.succ_ne_zero i)⟩
    intro h hh h'
    exact hT h ((h0 _).1 hh) ((h0 _).1 h')
  signature := by
    intro v sig hsig
    left
    have sw2 : ∀ g : Fin nf, ({.antiquark g, .quark g} : Multiset (FieldKind nf)) =
        {.quark g, .antiquark g} := fun g => Multiset.cons_swap _ _ _
    have sw3 : ∀ g : Fin nf, ({.antiquark g, .quark g, .gluon} : Multiset (FieldKind nf)) =
        {.quark g, .antiquark g, .gluon} := fun g => Multiset.cons_swap _ _ _
    cases anti <;> fin_cases v <;> cases hsig
    all_goals first
      | rfl
      | exact sw2 (F 0)
      | exact sw2 (F 1)
      | exact sw3 (F 2)
      | exact sw3 (F 3)
  ct_pos := by
    intro v j hv
    fin_cases v <;> simp [repGraph, skelKind, VertexKind.ctOrder] at hv
  connected := connected_of_rank (G := (repGraph p hp T F anti sx sy).g) r (0 : Fin 5) hr

/-- **[P4.h10.a.m10]** The quark half-edge of vertex `i + 1` in [P4.h10.a.d4]. -/
def repQ (anti : Bool) : Fin 4 → Fin 12 := bif anti then ![3, 5, 7, 10] else ![2, 4, 6, 9]

/-- **[P4.h10.a.m11]** The half-edge [P4.h10.a.m10] is the only quark half-edge at its vertex. -/
theorem eq_repQ (T : Fin 2 → FieldKind nf) (F : Fin 4 → Fin nf) (anti : Bool) (i : Fin 4)
    (h : Fin 12) (hv : repVtx h = i.succ) (hf : repField T F anti h = .quark (F i)) :
    h = repQ anti i := by
  cases anti <;> fin_cases i <;> fin_cases h <;>
    first
    | rfl
    | exact absurd hv (by decide)
    | exact absurd hf (by simp [repField, FieldKind.dual])

/-- **[P4.h10.a.m12]** The antiquark half-edge at a vertex of [P4.h10.a.d4]. -/
theorem eq_repQ_not (T : Fin 2 → FieldKind nf) (F : Fin 4 → Fin nf) (anti : Bool) (i : Fin 4)
    (h : Fin 12) (hv : repVtx h = i.succ) (hf : repField T F anti h = .antiquark (F i)) :
    h = repQ (!anti) i := by
  cases anti <;> fin_cases i <;> fin_cases h <;>
    first
    | rfl
    | exact absurd hv (by decide)
    | exact absurd hf (by simp [repField, FieldKind.dual])

/-- **[P4.h10.a.m13]** The gluon half-edges of [P4.h10.a.d4] at the `qqg` vertices. -/
theorem eq_repG (T : Fin 2 → FieldKind nf) (F : Fin 4 → Fin nf) (anti : Bool) (h : Fin 12)
    (hf : repField T F anti h = .gluon) :
    (repVtx h = 3 → h = 8) ∧ (repVtx h = 4 → h = 11) := by
  cases anti <;> fin_cases h <;>
    first
    | exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    | exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | exact absurd hf (by simp [repField, FieldKind.dual])

/-- **[P4.h10.a.m14]** The skeleton of [P4.h10.a.d4], read off its pairing. -/
theorem repGraph_hasSkel (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (T : Fin 2 → FieldKind nf)
    (F : Fin 4 → Fin nf) (anti sx sy : Bool) (n : Fin 4 → Fin 5) (J : Bool)
    (hq : ∀ i, repVtx (p (repQ anti i)) = n i)
    (ha : ∀ i, repVtx (p (repQ (!anti) i)) = skelPrev n i)
    (h8 : repVtx (p 8) = if J then 4 else 0) (h11 : repVtx (p 11) = if J then 3 else 0) :
    HasSkel (repGraph p hp T F anti sx sy) id F n J ![true, true, false, sx, sy] where
  bij := Function.bijective_id
  kind _ := rfl
  side _ := rfl
  quark i h hv hf := by
    change repVtx (p h) = n i
    rw [eq_repQ T F anti i h hv hf, hq]
  anti i h hv hf := by
    change repVtx (p h) = skelPrev n i
    rw [eq_repQ_not T F anti i h hv hf, ha]
  gluX h hv hf := by
    change repVtx (p h) = if J then 4 else 0
    rw [(eq_repG T F anti h hf).1 hv, h8]
  gluY h hv hf := by
    change repVtx (p h) = if J then 3 else 0
    rw [(eq_repG T F anti h hf).2 hv, h11]

/-- **[P4.h10.a.m15]** [P4.h10.a.d4e] is well-formed. -/
theorem repGraphW_wf (f : Fin nf) (anti sx sy : Bool) : (repGraphW f anti sx sy).g.WellFormed where
  no_external := (by decide : ∀ h : Fin 14,
    (![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11] : Fin 14 → Fin 14) h ≠ h)
  dual := by intro h; cases anti <;> fin_cases h <;> rfl
  no_target_selfloop := by
    intro h
    fin_cases h <;> simp [repGraphW, repVtxW, skelKind]
  signature := by
    intro v sig hsig
    left
    have sw2 : ∀ g : Fin nf, ({.antiquark g, .quark g} : Multiset (FieldKind nf)) =
        {.quark g, .antiquark g} := fun g => Multiset.cons_swap _ _ _
    have sw3 : ∀ g : Fin nf, ({.antiquark g, .quark g, .gluon} : Multiset (FieldKind nf)) =
        {.quark g, .antiquark g, .gluon} := fun g => Multiset.cons_swap _ _ _
    cases anti <;> fin_cases v <;> cases hsig
    all_goals first
      | rfl
      | exact sw2 f
      | exact sw3 f
  ct_pos := by
    intro v j hv
    fin_cases v <;> simp [repGraphW, skelKind, VertexKind.ctOrder] at hv
  connected := connected_of_rank (G := (repGraphW f anti sx sy).g) (![0, 1, 1, 1, 1] : Fin 5 → ℕ)
    (0 : Fin 5)
    (by
      change ∀ v : Fin 5, v ≠ 0 → ∃ e : Fin 14,
        repVtxW ((![3, 4, 7, 0, 1, 9, 10, 2, 12, 5, 6, 13, 8, 11] : Fin 14 → Fin 14) e) = v ∧
          (![0, 1, 1, 1, 1] : Fin 5 → ℕ) (repVtxW e) < (![0, 1, 1, 1, 1] : Fin 5 → ℕ) v
      decide)

/-- **[P4.h10.a.m16a]** The quark half-edge of vertex `i + 1` in [P4.h10.a.d4e]. -/
def repQW (anti : Bool) : Fin 4 → Fin 14 := bif anti then ![3, 5, 7, 10] else ![2, 4, 6, 9]

/-- **[P4.h10.a.m16b]** The quark and antiquark half-edges of [P4.h10.a.d4e]. -/
theorem eq_repQW (f : Fin nf) (anti : Bool) (i : Fin 4) (h : Fin 14) (hv : repVtxW h = i.succ) :
    (repFieldW f anti h = .quark f → h = repQW anti i) ∧
      (repFieldW f anti h = .antiquark f → h = repQW (!anti) i) := by
  cases anti <;> fin_cases i <;> fin_cases h <;>
    first
    | exact absurd hv (by decide)
    | exact ⟨fun _ => rfl, fun hf => absurd hf (by simp [repFieldW, FieldKind.dual])⟩
    | exact ⟨fun hf => absurd hf (by simp [repFieldW, FieldKind.dual]), fun _ => rfl⟩
    | exact ⟨fun hf => absurd hf (by simp [repFieldW, FieldKind.dual]),
        fun hf => absurd hf (by simp [repFieldW, FieldKind.dual])⟩

/-- **[P4.h10.a.m16c]** The gluon half-edges of [P4.h10.a.d4e] at the `qqg` vertices. -/
theorem eq_repGW (f : Fin nf) (anti : Bool) (h : Fin 14) (hf : repFieldW f anti h = .gluon) :
    (repVtxW h = 3 → h = 8) ∧ (repVtxW h = 4 → h = 11) := by
  cases anti <;> fin_cases h <;>
    first
    | exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
    | exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | exact absurd hf (by simp [repFieldW, FieldKind.dual])

/-- **[P4.h10.a.m16]** The skeleton of [P4.h10.a.d4e]. -/
theorem repGraphW_hasSkel (f : Fin nf) (anti sx sy : Bool) :
    HasSkel (repGraphW f anti sx sy) id (fun _ => f)
      (bif anti then ![0, 4, 1, 3] else ![3, 0, 4, 2]) false ![true, true, false, sx, sy] where
  bij := Function.bijective_id
  kind _ := rfl
  side _ := rfl
  quark i h hv hf := by
    have := (eq_repQW f anti i h hv).1 hf
    subst this; cases anti <;> fin_cases i <;> rfl
  anti i h hv hf := by
    have := (eq_repQW f anti i h hv).2 hf
    subst this; cases anti <;> fin_cases i <;> rfl
  gluX h hv hf := by
    have := (eq_repGW f anti h hf).1 hv
    subst this; rfl
  gluY h hv hf := by
    have := (eq_repGW f anti h hf).2 hv
    subst this; rfl

/-- **[P4.h10.a.m17]** Every representative is well-formed and has the skeleton of its shape. -/
theorem OrderTwoShape.graph_spec (f f' : Fin nf) (anti : Bool) (S : OrderTwoShape) :
    (S.graph f f' anti).g.WellFormed ∧ ∃ V, HasSkel (S.graph f f' anti) V (S.flav f f')
      (S.next anti) S.joined ![true, true, false, S.sides.1, S.sides.2] := by
  rcases S with _ | ⟨_ | _, s⟩ | c | c | ⟨_ | _⟩ | _ | _
  case wilson => exact ⟨repGraphW_wf f anti _ _, id, repGraphW_hasSkel f anti _ _⟩
  all_goals
    refine ⟨repGraph_wf _ _ _ _ _ _ _ (by decide) (by decide)
      (by intro h; cases anti <;> fin_cases h <;> rfl) ?_ ?_, id,
      repGraph_hasSkel _ _ _ _ _ _ _ _ _ (by intro i; cases anti <;> fin_cases i <;> rfl)
        (by intro i; cases anti <;> fin_cases i <;> rfl) rfl rfl⟩
  -- ranks: distance from the target
  case ladder.refine_1 => exact ![0, 2, 2, 1, 1]
  case ladder.refine_2 => decide
  case outer.false.refine_1 => exact ![0, 1, 2, 1, 2]
  case outer.false.refine_2 => decide
  case outer.true.refine_1 => exact ![0, 2, 1, 1, 2]
  case outer.true.refine_2 => decide
  case struck.refine_1 => exact ![0, 1, 1, 2, 2]
  case struck.refine_2 => decide
  case tadpole.false.refine_1 => exact ![0, 1, 3, 1, 2]
  case tadpole.false.refine_2 => decide
  case tadpole.true.refine_1 => exact ![0, 3, 1, 1, 2]
  case tadpole.true.refine_2 => decide
  case gluonLadder.refine_1 => exact ![0, 2, 2, 1, 1]
  case gluonLadder.refine_2 => decide
  case gluonBox.refine_1 => exact ![0, 2, 2, 1, 1]
  case gluonBox.refine_2 => decide

/-! ### The skeletons allowed by a region -/

/-- **[P4.h10.a.d8]** Vertex `i + 1` has a line to `w` in the skeleton `(n, J)`. -/
abbrev SkelLine (n : Fin 4 → Fin 5) (J : Bool) (i : Fin 4) (w : Fin 5) : Prop :=
  n i = w ∨ skelPrev n i = w ∨ (i = 2 ∧ w = if J then 4 else 0) ∨
    (i = 3 ∧ w = if J then 3 else 0)

/-- **[P4.h10.a.d8a]** The sides of the vertices of a skeleton. -/
abbrev skelSide (sx sy : Bool) : Fin 5 → Bool := ![true, true, false, sx, sy]

/-- **[P4.h10.a.d9] Consequences of `IsDIS` and of a region for a skeleton:** no quark self-loop at a
`qqg` vertex ([RG.5a], `photon_reach`); no correction on a target leg [G.20c] at one or at both `qqg`
vertices; at most one quark leg of the target per side (`target_one_quark`); a target leg on each
side (`target_cut`); some `qqg` vertex joined to a current (`photon_reach`); the currents connected
without the target (`H_connected`); and no `qqg` vertex with a quark line to a current all of whose
lines to non-target vertices are cut ([RG.5b], `attach_not_cut`). -/
abbrev SkelOK (n : Fin 4 → Fin 5) (J sx sy : Bool) : Prop :=
  (n 2 ≠ 3 ∧ n 3 ≠ 4) ∧
  (¬ (n 2 = 0 ∧ skelPrev n 2 = 0) ∧ ¬ (n 3 = 0 ∧ skelPrev n 3 = 0)) ∧
  (J = false → n 2 ≠ 0 ∧ skelPrev n 2 ≠ 0 ∧ n 3 ≠ 0 ∧ skelPrev n 3 ≠ 0) ∧
  (J = true → (n 2 = 4 → skelPrev n 2 ≠ 0 ∧ n 3 ≠ 0) ∧ (n 3 = 3 → skelPrev n 3 ≠ 0 ∧ n 2 ≠ 0)) ∧
  (∀ i j, n i = 0 → skelPrev n j = 0 → skelSide sx sy i.succ ≠ skelSide sx sy j.succ) ∧
  (∀ i j, i ≠ j → n i = 0 → n j = 0 → skelSide sx sy i.succ ≠ skelSide sx sy j.succ) ∧
  (∀ i j, i ≠ j → skelPrev n i = 0 → skelPrev n j = 0 → skelSide sx sy i.succ ≠ skelSide sx sy j.succ) ∧
  (∀ t : Bool, ∃ i, SkelLine n J i 0 ∧ skelSide sx sy i.succ = t) ∧
  (∃ i, (i = 2 ∨ i = 3) ∧ (SkelLine n J i 1 ∨ SkelLine n J i 2)) ∧
  (∀ c d : Bool, ∃ i w, (i = 0 ∨ (i = 2 ∧ c = true) ∨ (i = 3 ∧ d = true)) ∧ SkelLine n J i w ∧
    w ≠ 0 ∧ w ≠ 1 ∧ (c = true → w ≠ 3) ∧ (d = true → w ≠ 4)) ∧
  (∀ i, (i = 2 ∨ i = 3) → ¬ ((∀ w, SkelLine n J i w → w = 0 ∨ skelSide sx sy w ≠ skelSide sx sy i.succ) ∧
    (n i = 1 ∨ n i = 2 ∨ skelPrev n i = 1 ∨ skelPrev n i = 2)))

/-- **[P4.h10.a.d10]** `(n, J, sx, sy)` is the skeleton of a shape. -/
abbrev IsShape (n : Fin 4 → Fin 5) (J sx sy : Bool) : Prop :=
  ∃ S ∈ OrderTwoShape.all, ∃ anti : Bool, S.next anti = n ∧ S.joined = J ∧ S.sides = (sx, sy)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **[P4.h10.a.d9a]** [P4.h10.a.d9] is decidable. -/
instance decSkelOK (n : Fin 4 → Fin 5) (J sx sy : Bool) : Decidable (SkelOK n J sx sy) := by
  unfold SkelOK
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals
    first
    | infer_instance
    | (refine @Fintype.decidableForallFintype _ _ (fun c =>
          @Fintype.decidableForallFintype _ _ (fun d =>
            @Fintype.decidableExistsFintype _ _ (fun i =>
              @Fintype.decidableExistsFintype _ _ (fun w => ?_) _) _) _) _
       repeat' refine @instDecidableAnd _ _ ?_ ?_
       all_goals infer_instance)

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **[P4.h10.a.d10a]** [P4.h10.a.d10] is decidable. -/
instance decIsShape (n : Fin 4 → Fin 5) (J sx sy : Bool) : Decidable (IsShape n J sx sy) := by
  unfold IsShape
  infer_instance

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **[P4.h10.a.m18]** A skeleton with the properties [P4.h10.a.d9] is the skeleton of a shape, up to
the exchange of the two `qqg` vertices. (Finite check over the quark flows, not over graphs.) -/
theorem isShape_of_skelOK : ∀ a b c d : Fin 5,
    (∀ i j : Fin 4, ![a, b, c, d] i = ![a, b, c, d] j → ![a, b, c, d] i ≠ 0 → i = j) →
    ∀ J sx sy : Bool, SkelOK ![a, b, c, d] J sx sy →
      IsShape ![a, b, c, d] J sx sy ∨ IsShape (swapNext ![a, b, c, d]) J sy sx := by
  decide +kernel

end OrderTwo

end DISFact
