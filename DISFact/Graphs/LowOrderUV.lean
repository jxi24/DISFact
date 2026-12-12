import DISFact.Graphs.GraphExpr

/-!
# [R.15c.1] graph facts: no quark self-energy at `gPower ≤ 1`

Helpers for [R.15c.1] `dimRegContinuity_lowOrder` (B61, "Progress (agent-r15c1-terms)"). A
`.selfEnergy` entry of [GE.19a] `uvSubsOf` needs two vertices carrying a power of `g_s`: the
gluon line of the loop ends on two such vertices, or it is a tadpole and the quark line ends on a
second one. The argument uses only loop-momentum conservation `cons_loop` and the vertex field
signatures [G.7], so it holds for every routing, not only the canonical one.
-/

namespace DISFact

open Finset

variable {nf : ℕ}

/-- **[R.15c.1.h28] Quark-like species:** a quark or an antiquark (the test `isQuark` of
[GE.19a]). -/
def FieldKind.quarkLike : FieldKind nf → Bool
  | .quark _ | .antiquark _ => true
  | _ => false

/-- **[R.15c.1.h29] Signature counts, case by case** [G.7], [G.8]: a vertex kind with a gluon leg
and a second quark or gluon leg carries a power of `g_s` (counterterm orders `≥ 1`); no kind has two
gluon legs and a quark leg; a kind with two quark legs carries a power of `g_s` or has exactly two
legs (the current and its counterterms). -/
theorem VertexKind.countP_facts (k : VertexKind nf) {sig : Multiset (FieldKind nf)}
    (hsig : k.signature = some sig) (hct : ∀ j, k.ctOrder = some j → 1 ≤ j) :
    (1 ≤ sig.countP (· = .gluon) →
        2 ≤ sig.countP (fun x => x.quarkLike = true ∨ x = .gluon) → 0 < k.gPower) ∧
      (2 ≤ sig.countP (· = .gluon) → 1 ≤ sig.countP (fun x => x.quarkLike = true) → False) ∧
      (2 ≤ sig.countP (fun x => x.quarkLike = true) → 0 < k.gPower ∨ Multiset.card sig = 2) := by
  cases k with
  | pdfOp a =>
    cases a <;> simp only [VertexKind.signature, Option.some.injEq] at hsig <;> subst hsig <;>
      simp only [Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero,
        Multiset.countP_zero] <;>
      simp [FieldKind.quarkLike, VertexKind.gPower]
  | target => simp [VertexKind.signature] at hsig
  | _ =>
    simp only [VertexKind.signature, Option.some.injEq] at hsig
    subst hsig
    simp only [VertexKind.ctOrder, Option.some.injEq, forall_eq'] at hct
    simp only [Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero,
      Multiset.countP_zero]
    simp [FieldKind.quarkLike, VertexKind.gPower] <;> omega

/-- **[R.15c.1.h35] Leg counts by `g_s` power** [G.7], [G.8], [G.9a]: a vertex kind other than
`pdfOp` (counterterm orders `≥ 1`) without a power of `g_s` is a photon vertex; a photon vertex
has two legs; a kind with at most one power of `g_s` has at most three legs. -/
theorem VertexKind.gPower_facts (k : VertexKind nf) {sig : Multiset (FieldKind nf)}
    (hsig : k.signature = some sig) (hct : ∀ j, k.ctOrder = some j → 1 ≤ j)
    (hpdf : ∀ a, k ≠ .pdfOp a) :
    (k.gPower = 0 → k.photonFlavor.isSome) ∧ (k.photonFlavor.isSome → Multiset.card sig = 2) ∧
      (k.gPower ≤ 1 → Multiset.card sig ≤ 3) := by
  cases k with
  | pdfOp a => exact absurd rfl (hpdf a)
  | target => simp [VertexKind.signature] at hsig
  | _ =>
    simp only [VertexKind.signature, Option.some.injEq] at hsig
    subst hsig
    simp only [VertexKind.ctOrder, Option.some.injEq, forall_eq'] at hct
    simp [VertexKind.gPower] <;> omega

namespace FGraph

variable {G : FGraph nf}

/-- **[R.15c.1.h30] Counting legs through the signature** [G.16]: for a vertex `v` of a
well-formed graph with signature `sig` (not a `pdfOp` vertex), a set of half-edges at `v` whose
species satisfy `p` has at most `countP p sig` elements. -/
theorem card_le_countP (hwf : G.WellFormed) {v : Fin G.nV} {sig : Multiset (FieldKind nf)}
    (hsig : (G.kind v).signature = some sig) (hpdf : ∀ a, G.kind v ≠ .pdfOp a)
    (p : FieldKind nf → Prop) [DecidablePred p] (s : Finset (Fin G.nH))
    (hs : ∀ h ∈ s, G.vtx h = v ∧ p (G.field h)) : s.card ≤ sig.countP p := by
  rcases hwf.signature v sig hsig with h | ⟨a, ha, -⟩
  · rw [← h, Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨h1, h2⟩ := hs x hx
    exact Finset.mem_filter.mpr ⟨by simp [halfEdgesAt, h1], h2⟩
  · exact absurd ha (hpdf a)

/-- **[R.15c.1.h31] Isolated vertices:** if every half-edge at `v` has its partner at `v`, every
vertex reachable from `v` is `v`; in a connected graph, `v` is the only vertex. -/
theorem eq_of_isolated (hwf : G.WellFormed) {v : Fin G.nV}
    (hv : ∀ h, G.vtx h = v → G.vtx (G.pair h) = v) (w : Fin G.nV) : w = v := by
  have key : ∀ w, Relation.ReflTransGen
      (fun a b => ∃ h, G.vtx h = a ∧ G.vtx (G.pair h) = b) v w → w = v := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨h, h1, h2⟩ := hbc
      subst ih
      rw [← h2]
      exact hv h h1
  exact key w (hwf.connected v w)

end FGraph

/-- **[R.15c.1.h33] A two-element list:** a list of length two containing distinct `a` and `b`
contains nothing else. -/
theorem _root_.List.eq_or_eq_of_length_eq_two {α : Type*} {l : List α} (hl : l.length = 2)
    {a b h : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hh : h ∈ l) : h = a ∨ h = b := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hh
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hh with rfl | rfl <;> simp_all

namespace GE

/-- **[R.15c.1.h32] No quark self-energy at `gPower ≤ 1`:** in a well-formed cut graph with a
target vertex and no `pdfOp` vertex, a `.selfEnergy` entry of [GE.19a] `uvSubsOf R` (any routing
`R`) forces two distinct vertices carrying a power of `g_s`. -/
theorem two_le_card_gPower_of_selfEnergy {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (htgt : ∃ t, Γ.g.kind t = .target) (hpdf : ∀ v a, Γ.g.kind v ≠ .pdfOp a)
    (R : MomentumRouting Γ) {e : UVSub Γ} (he : e ∈ uvSubsOf R) (hk : e.kind = .selfEnergy) :
    2 ≤ (Finset.univ.filter fun v => 0 < (Γ.g.kind v).gPower).card := by
  classical
  -- the two lines of the loop
  obtain ⟨a, b, hca, hcb, hqa, hgb, hS, hTa, hTb⟩ : ∃ a b : Fin Γ.g.nH,
      R.loopCoeff a e.loop ≠ 0 ∧ R.loopCoeff b e.loop ≠ 0 ∧
      (Γ.g.field a).quarkLike = true ∧ Γ.g.field b = .gluon ∧
      (∀ h, R.loopCoeff h e.loop ≠ 0 →
        h = a ∨ h = Γ.g.pair a ∨ h = b ∨ h = Γ.g.pair b) ∧
      (Γ.g.kind (Γ.g.vtx a) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target) ∧
      (Γ.g.kind (Γ.g.vtx b) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .target) := by
    unfold uvSubsOf at he
    obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
    dsimp only at hu
    set L := (List.finRange Γ.g.nH).filter
      (fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0) with hL
    have hmem : ∀ h, h ∈ L ↔ h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 := by
      intro h
      simp [hL]
    split_ifs at hu with h1 h2 h3 <;> first | (simp at hu; done) | cases Option.some.inj hu
    all_goals try (simp at hk; done)
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and, beq_iff_eq]
      at h1
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h2
    obtain ⟨⟨hlen, a, haL, hqa⟩, b, hbL, hgb⟩ := h2
    have hab : a ≠ b := by
      rintro rfl
      rw [hgb] at hqa
      simp at hqa
    have key : ∀ h, R.loopCoeff h u ≠ 0 → h < Γ.g.pair h → h = a ∨ h = b := fun h hc hlt =>
      List.eq_or_eq_of_length_eq_two hlen haL hbL hab ((hmem h).mpr ⟨hlt, hc⟩)
    refine ⟨a, b, ((hmem a).mp haL).2, ((hmem b).mp hbL).2, hqa, hgb, ?_, ?_, ?_⟩
    · intro h hh
      rcases lt_trichotomy h (Γ.g.pair h) with hlt | heq | hgt
      · rcases key h hh hlt with rfl | rfl <;> simp
      · exact absurd heq.symm (hwf.no_external h)
      · have hc' : R.loopCoeff (Γ.g.pair h) u ≠ 0 := by
          rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]
          exact hh
        have hlt' : Γ.g.pair h < Γ.g.pair (Γ.g.pair h) := by rwa [Γ.g.pair_invol]
        rcases key _ hc' hlt' with h' | h'
        · exact Or.inr (Or.inl (by rw [← h', Γ.g.pair_invol]))
        · exact Or.inr (Or.inr (Or.inr (by rw [← h', Γ.g.pair_invol])))
    · exact h1.1 a haL
    · exact h1.1 b hbL
  set u := e.loop
  -- conservation: a line of the loop at `v` has a partner line of the loop at `v`
  have cons2 : ∀ h0, R.loopCoeff h0 u ≠ 0 →
      ∃ h1, h1 ≠ h0 ∧ Γ.g.vtx h1 = Γ.g.vtx h0 ∧ R.loopCoeff h1 u ≠ 0 := by
    intro h0 hc
    by_contra hno
    push Not at hno
    have hsum := congrFun (R.cons_loop (Γ.g.vtx h0)) u
    rw [Finset.sum_apply, Finset.sum_eq_single h0, Pi.zero_apply] at hsum
    · exact hc hsum
    · intro h1 hh1 hne
      exact hno h1 hne (by simpa [FGraph.halfEdgesAt] using hh1)
    · intro hn
      simp [FGraph.halfEdgesAt] at hn
  have hqpa : (Γ.g.field (Γ.g.pair a)).quarkLike = true := by
    rw [hwf.dual]
    revert hqa
    cases Γ.g.field a <;> simp [FieldKind.dual, FieldKind.quarkLike]
  have hgpb : Γ.g.field (Γ.g.pair b) = .gluon := by rw [hwf.dual, hgb]; rfl
  have hcpa : R.loopCoeff (Γ.g.pair a) u ≠ 0 := by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hca
  have hcpb : R.loopCoeff (Γ.g.pair b) u ≠ 0 := by
    rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hcb
  have hQG : ∀ h, R.loopCoeff h u ≠ 0 →
      (Γ.g.field h).quarkLike = true ∨ Γ.g.field h = .gluon := by
    intro h hh
    rcases hS h hh with rfl | rfl | rfl | rfl
    · exact Or.inl hqa
    · exact Or.inl hqpa
    · exact Or.inr hgb
    · exact Or.inr hgpb
  -- a vertex where a gluon line of the loop ends carries a power of `g_s`
  have gpos : ∀ h0, Γ.g.field h0 = .gluon → R.loopCoeff h0 u ≠ 0 →
      Γ.g.kind (Γ.g.vtx h0) ≠ .target → 0 < (Γ.g.kind (Γ.g.vtx h0)).gPower := by
    intro h0 hg hc hT
    obtain ⟨h1, hne, hv, hc1⟩ := cons2 h0 hc
    obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ hT
    have F := VertexKind.countP_facts _ hsig (hwf.ct_pos _)
    apply F.1
    · have := FGraph.card_le_countP hwf hsig (hpdf _) (· = .gluon) {h0} (by simp [hg])
      simpa using this
    · have := FGraph.card_le_countP hwf hsig (hpdf _)
        (fun x => x.quarkLike = true ∨ x = .gluon) {h0, h1} (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨rfl, Or.inr hg⟩
          · exact ⟨hv, hQG _ hc1⟩)
      rwa [Finset.card_pair hne.symm] at this
  have two : ∀ x y : Fin Γ.g.nV, x ≠ y → 0 < (Γ.g.kind x).gPower →
      0 < (Γ.g.kind y).gPower → 2 ≤ (Finset.univ.filter fun v => 0 < (Γ.g.kind v).gPower).card :=
    fun x y hxy hx hy => by
      calc 2 = ({x, y} : Finset _).card := (Finset.card_pair hxy).symm
        _ ≤ _ := Finset.card_le_card (by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simpa)
  have gx := gpos b hgb hcb hTb.1
  have gx' := gpos (Γ.g.pair b) hgpb hcpb hTb.2
  by_cases hxx : Γ.g.vtx b = Γ.g.vtx (Γ.g.pair b)
  swap
  · exact two _ _ hxx gx gx'
  -- the gluon line is a tadpole at `x`
  set x := Γ.g.vtx b with hx
  obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ hTb.1
  have F := VertexKind.countP_facts _ hsig (hwf.ct_pos _)
  have hg2 : 2 ≤ sig.countP (· = .gluon) := by
    have := FGraph.card_le_countP hwf hsig (hpdf _) (· = .gluon) {b, Γ.g.pair b} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨rfl, hgb⟩
      · exact ⟨hxx.symm, hgpb⟩)
    rwa [Finset.card_pair (hwf.no_external b).symm] at this
  have hya : Γ.g.vtx a ≠ x := by
    intro hax
    refine F.2.1 hg2 ?_
    have := FGraph.card_le_countP hwf hsig (hpdf _) (fun x => x.quarkLike = true) {a}
      (by simp [hax, hqa])
    simpa using this
  have hypa : Γ.g.vtx (Γ.g.pair a) ≠ x := by
    intro hax
    refine F.2.1 hg2 ?_
    have := FGraph.card_le_countP hwf hsig (hpdf _) (fun x => x.quarkLike = true)
      {Γ.g.pair a} (by simp [hax, hqpa])
    simpa using this
  -- the quark line is a tadpole at `y = vtx a`
  have hpa : Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx a := by
    obtain ⟨h1, hne, hv, hc1⟩ := cons2 a hca
    rcases hS h1 hc1 with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hv
    · exact absurd hv.symm hya
    · exact absurd (hv.symm.trans hxx.symm) hya
  obtain ⟨sigy, hsigy, -⟩ := VertexKind.signature_card_le _ hTa.1
  have Fy := VertexKind.countP_facts _ hsigy (hwf.ct_pos _)
  have hq2 : 2 ≤ sigy.countP (fun x => x.quarkLike = true) := by
    have := FGraph.card_le_countP hwf hsigy (hpdf _) (fun x => x.quarkLike = true)
      {a, Γ.g.pair a} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨rfl, hqa⟩
      · exact ⟨hpa, hqpa⟩)
    rwa [Finset.card_pair (hwf.no_external a).symm] at this
  rcases Fy.2.2 hq2 with hgy | hcard
  · exact two _ _ hya.symm gx hgy
  -- `y` is a two-leg vertex: isolated, so it is the only vertex, against the target
  exfalso
  have hcardH : (Γ.g.halfEdgesAt (Γ.g.vtx a)).card = 2 := by
    rcases hwf.signature _ sigy hsigy with h | ⟨c, hc, -⟩
    · rw [← hcard, ← h, Multiset.card_map, Finset.card_val]
    · exact absurd hc (hpdf _ c)
  have hsub : ({a, Γ.g.pair a} : Finset _) ⊆ Γ.g.halfEdgesAt (Γ.g.vtx a) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [FGraph.halfEdgesAt, hpa]
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [hcardH, Finset.card_pair (hwf.no_external a).symm])
  have hiso : ∀ h, Γ.g.vtx h = Γ.g.vtx a → Γ.g.vtx (Γ.g.pair h) = Γ.g.vtx a := by
    intro h hh
    have : h ∈ ({a, Γ.g.pair a} : Finset _) := by
      rw [heq]; simp [FGraph.halfEdgesAt, hh]
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact hpa
    · rw [Γ.g.pair_invol]
  obtain ⟨t, ht⟩ := htgt
  exact hTa.1 (FGraph.eq_of_isolated hwf hiso t ▸ ht)

/-- **[R.15c.1.h36] Two vertices with a power of `g_s`** give `gPower ≥ 2` [G.12]. -/
theorem two_le_gPower_of_ne {G : FGraph nf} {x y : Fin G.nV} (hxy : x ≠ y)
    (hx : 0 < (G.kind x).gPower) (hy : 0 < (G.kind y).gPower) : 2 ≤ G.gPower := by
  classical
  calc 2 ≤ ∑ v ∈ ({x, y} : Finset _), (G.kind v).gPower := by
        rw [Finset.sum_pair hxy]; omega
    _ ≤ ∑ v, (G.kind v).gPower :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = G.gPower := rfl

/-- **[R.15c.1.h37] No current-vertex UV entry at `gPower ≤ 1`:** a DIS cut graph with
`gPower ≤ 1` has no `.vertex` entry in [GE.19a] `uvSubsOf R` (any routing `R`). The loop's three
uncut lines off the target would have to end on the photon vertex `C` of one line and on the one
vertex `N` carrying `g_s` (the other photon vertex is on the other side of the cut), and `C`, `N`
have only `2 + 3 < 6` legs. -/
theorem uvSub_kind_ne_vertex {Γ : CutGraph nf} (hdis : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (R : MomentumRouting Γ) {e : UVSub Γ} (he : e ∈ uvSubsOf R) : e.kind ≠ .vertex := by
  classical
  intro hkv
  have hwf := hdis.wf
  -- the loop's half-edges
  obtain ⟨hnt, hside, hcard6, h0, hc0, hph0⟩ :
      (∀ h, R.loopCoeff h e.loop ≠ 0 → Γ.g.kind (Γ.g.vtx h) ≠ .target) ∧
      (∀ h, R.loopCoeff h e.loop ≠ 0 → Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h))) ∧
      6 ≤ (Finset.univ.filter fun h => R.loopCoeff h e.loop ≠ 0).card ∧
      ∃ h0, R.loopCoeff h0 e.loop ≠ 0 ∧ (Γ.g.kind (Γ.g.vtx h0)).photonFlavor.isSome := by
    unfold uvSubsOf at he
    obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp he
    dsimp only at hu
    set L := (List.finRange Γ.g.nH).filter
      (fun h => decide (h < Γ.g.pair h) && R.loopCoeff h u != 0) with hL
    have hmem : ∀ h, h ∈ L ↔ h < Γ.g.pair h ∧ R.loopCoeff h u ≠ 0 := by
      intro h
      simp [hL]
    split_ifs at hu with h1 h2 h3 <;> first | (simp at hu; done) | cases Option.some.inj hu
    all_goals try (simp at hkv; done)
    simp only [Bool.or_eq_true, List.any_eq_true, not_or, not_exists, not_and, beq_iff_eq]
      at h1
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.or_eq_true,
      Option.isSome_iff_exists] at h3
    obtain ⟨hlen, c, hcL, hcC⟩ := h3
    have hpc : ∀ h, R.loopCoeff h u ≠ 0 → R.loopCoeff (Γ.g.pair h) u ≠ 0 := fun h hh => by
      rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh
    -- every half-edge of the loop is a line of `L` or the partner of one
    have hLor : ∀ h, R.loopCoeff h u ≠ 0 → h ∈ L ∨ Γ.g.pair h ∈ L := by
      intro h hh
      rcases lt_trichotomy h (Γ.g.pair h) with hlt | heq | hgt
      · exact Or.inl ((hmem h).mpr ⟨hlt, hh⟩)
      · exact absurd heq.symm (hwf.no_external h)
      · exact Or.inr ((hmem _).mpr ⟨by rwa [Γ.g.pair_invol], hpc h hh⟩)
    refine ⟨fun h hh => ?_, fun h hh => ?_, ?_, ?_⟩
    · rcases hLor h hh with hL' | hL'
      · exact (h1.1 h hL').1
      · have := (h1.1 _ hL').2
        rwa [Γ.g.pair_invol] at this
    · have key : ∀ h ∈ L, Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := by
        intro h hL'
        have hcut := h1.2 h hL'
        have hnt := h1.1 h hL'
        simp only [Canon.isCut, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and,
          not_not] at hcut
        exact hcut hnt
      rcases hLor h hh with hL' | hL'
      · exact key h hL'
      · have := key _ hL'
        rw [Γ.g.pair_invol] at this
        exact this.symm
    · have hnd : L.Nodup := (List.nodup_finRange _).filter _
      have hinj : Function.Injective Γ.g.pair := fun x y hxy => by
        rw [← Γ.g.pair_invol x, hxy, Γ.g.pair_invol]
      have hdisj : Disjoint L.toFinset (L.toFinset.image Γ.g.pair) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
        rw [List.mem_toFinset] at hx hy
        have h1 := ((hmem _).mp hx).1
        have h2 := ((hmem _).mp hy).1
        rw [Γ.g.pair_invol] at h1
        exact absurd (h1.trans h2) (lt_irrefl _)
      calc 6 = (L.toFinset ∪ L.toFinset.image Γ.g.pair).card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
              List.toFinset_card_of_nodup hnd, hlen]
        _ ≤ _ := Finset.card_le_card (by
            intro x hx
            simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_image] at hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hx with hx | ⟨y, hy, rfl⟩
            · exact ((hmem x).mp hx).2
            · exact hpc y ((hmem y).mp hy).2)
    · have hcc := ((hmem c).mp hcL).2
      rcases hcC with ⟨f, hf⟩ | ⟨f, hf⟩
      · exact ⟨c, hcc, by rw [hf]; rfl⟩
      · exact ⟨Γ.g.pair c, hpc c hcc, by rw [hf]; rfl⟩
  set u := e.loop
  -- local facts
  have hpdf : ∀ v a, Γ.g.kind v ≠ .pdfOp a := hdis.no_pdfOp
  have htgt : ∃ t, Γ.g.kind t = .target := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hdis.one_target ▸ Nat.one_pos)
    exact ⟨t, (Finset.mem_filter.mp ht).2⟩
  have hle1 : ∀ v, (Γ.g.kind v).gPower ≤ 1 := fun v => (Γ.g.gPower_kind_le v).trans hk
  have hone : ∀ x y, 0 < (Γ.g.kind x).gPower → 0 < (Γ.g.kind y).gPower → x = y := by
    intro x y hx hy
    by_contra hxy
    have := two_le_gPower_of_ne hxy hx hy
    omega
  have hcardH : ∀ v sig, (Γ.g.kind v).signature = some sig →
      (Γ.g.halfEdgesAt v).card = Multiset.card sig := by
    intro v sig hsig
    rcases hwf.signature v sig hsig with h | ⟨c, hc, -⟩
    · rw [← h, Multiset.card_map, Finset.card_val]
    · exact absurd hc (hpdf _ c)
  have hphoton : ∀ x y, (Γ.g.kind x).photonFlavor.isSome → (Γ.g.kind y).photonFlavor.isSome →
      x ≠ y → Γ.side x ≠ Γ.side y := by
    obtain ⟨f, f', v, w, hvw, -, -, hsv, hsw, huniq⟩ := hdis.currents
    intro x y hx hy hxy
    obtain ⟨fx, hfx⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨fy, hfy⟩ := Option.isSome_iff_exists.mp hy
    rcases huniq x fx hfx with rfl | rfl <;> rcases huniq y fy hfy with rfl | rfl
    · exact absurd rfl hxy
    · rw [hsv, hsw]; decide
    · rw [hsv, hsw]; decide
    · exact absurd rfl hxy
  have cons2 : ∀ h0, R.loopCoeff h0 u ≠ 0 →
      ∃ h1, h1 ≠ h0 ∧ Γ.g.vtx h1 = Γ.g.vtx h0 ∧ R.loopCoeff h1 u ≠ 0 := by
    intro h0 hc
    by_contra hno
    push Not at hno
    have hsum := congrFun (R.cons_loop (Γ.g.vtx h0)) u
    rw [Finset.sum_apply, Finset.sum_eq_single h0, Pi.zero_apply] at hsum
    · exact hc hsum
    · intro h1 hh1 hne
      exact hno h1 hne (by simpa [FGraph.halfEdgesAt] using hh1)
    · intro hn
      simp [FGraph.halfEdgesAt] at hn
  -- a loop line at a photon vertex ends on a vertex carrying `g_s`, on the same side
  have P : ∀ h, R.loopCoeff h u ≠ 0 → (Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome →
      0 < (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).gPower := by
    intro h hh hph
    obtain ⟨h1, hne, hv, -⟩ := cons2 h hh
    obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ (hnt h hh)
    have F := VertexKind.gPower_facts _ hsig (hwf.ct_pos _) (hpdf _)
    have hsub : ({h, h1} : Finset _) ⊆ Γ.g.halfEdgesAt (Γ.g.vtx h) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [FGraph.halfEdgesAt, hv]
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [hcardH _ _ hsig, F.2.1 hph, Finset.card_pair hne.symm])
    have hY : Γ.g.vtx (Γ.g.pair h) ≠ Γ.g.vtx h := by
      intro hY
      have hm : Γ.g.pair h ∈ ({h, h1} : Finset _) := by
        rw [heq]; simp [FGraph.halfEdgesAt, hY]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hwf.no_external h hm
      · obtain ⟨t, ht⟩ := htgt
        refine hnt h hh (FGraph.eq_of_isolated hwf (v := Γ.g.vtx h) (fun z hz => ?_) t ▸ ht)
        have : z ∈ ({h, h1} : Finset _) := by rw [heq]; simp [FGraph.halfEdgesAt, hz]
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hY
        · rw [← hm, Γ.g.pair_invol]
    by_contra hg
    obtain ⟨sigY, hsigY, -⟩ := VertexKind.signature_card_le _
      (by have := hnt _ (by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hh)
          exact this)
    have FY := VertexKind.gPower_facts _ hsigY (hwf.ct_pos _) (hpdf _)
    exact hphoton _ _ hph (FY.1 (by omega)) hY.symm (hside h hh)
  -- every half-edge of the loop sits at `C` or at `N`
  set C := Γ.g.vtx h0
  set N := Γ.g.vtx (Γ.g.pair h0)
  have hN := P h0 hc0 hph0
  have hCN : Γ.side N = Γ.side C := (hside h0 hc0).symm
  have hsub : (Finset.univ.filter fun h => R.loopCoeff h u ≠ 0) ⊆
      Γ.g.halfEdgesAt C ∪ Γ.g.halfEdgesAt N := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [Finset.mem_union, FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hg : 0 < (Γ.g.kind (Γ.g.vtx h)).gPower
    · exact Or.inr (hone _ _ hg hN)
    obtain ⟨sig, hsig, -⟩ := VertexKind.signature_card_le _ (hnt h hh)
    have F := VertexKind.gPower_facts _ hsig (hwf.ct_pos _) (hpdf _)
    have hph := F.1 (by omega)
    by_contra hno
    push Not at hno
    have hN' := P h hh hph
    have := hone _ _ hN' hN
    exact hphoton _ _ hph hph0 hno.1 (by rw [hside h hh, this, hCN])
  obtain ⟨sigC, hsigC, -⟩ := VertexKind.signature_card_le _ (hnt h0 hc0)
  obtain ⟨sigN, hsigN, -⟩ := VertexKind.signature_card_le _
    (hnt _ (by rw [R.pair_loop, Pi.neg_apply, neg_ne_zero]; exact hc0))
  have FC := VertexKind.gPower_facts _ hsigC (hwf.ct_pos _) (hpdf _)
  have FN := VertexKind.gPower_facts _ hsigN (hwf.ct_pos _) (hpdf _)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hcardH _ _ hsigC, hcardH _ _ hsigN, FC.2.1 hph0] at this
  have := FN.2.2 (hle1 _)
  omega

/-- **[R.15c.1.h39] Tree shape from the target rows:** if no nonzero loop-space vector `c` is
annihilated by every target half-edge ([GE.E27f] `targetRows` has trivial kernel over `ℚ`), the
routing has no hard direction [GE.E27d] and full target rank, so [GE.E27g] `hardShape R = .tree`. -/
theorem hardShape_eq_tree_of_ker {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (hker : ∀ c : Fin Γ.g.loops → ℚ, (∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      ∑ k, (R.loopCoeff h k : ℚ) * c k = 0) → c = 0) : hardShape R = .tree := by
  classical
  have hdirs : hardDirs R = [] := by
    unfold hardDirs
    rw [List.filter_eq_nil_iff]
    intro c hc hann
    have hc0 : c ≠ 0 := by
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with ⟨j, rfl⟩ | ⟨j, k, hjk, rfl | rfl⟩
      · intro h
        have := congrFun h j
        simp at this
      all_goals
        intro h
        have := congrFun h j
        simp [ne_of_lt hjk] at this
    apply hc0
    have := hker (fun k => (c k : ℚ)) (by
      intro h hh
      simp only [annihTarget, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
        bne_iff_ne, ne_eq, beq_iff_eq] at hann
      rcases hann h trivial with h1 | h1
      · exact absurd hh h1
      · exact_mod_cast h1)
    funext k
    have hk := congrFun this k
    simpa using hk
  have hrank : (targetRows R).rank = Γ.g.loops := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun m hm => hker m fun h hh => ?_)
    have := congrFun hm h
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, targetRows, hh] using this
  unfold hardShape
  rw [hdirs]
  simp [hrank]

end GE

end DISFact
