import DISFact.Assembly.HardKernelAntiChain

/-!
# The open quark chain of the reversed graph (P4.h13.g)

If the open chain [GE.E24] of a graph is `h₀, …, h_k`, the open chain of the reversed graph is `pair h_k, …, pair h₀`.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.g1]** Of two quark-like half-edges at the target, one a quark, the other one is the only antiquark. -/
theorem eq_of_length_two {l : List (Fin Γ.g.nH)} (hl : l.length = 2) {a b e : Fin Γ.g.nH} (ha : a ∈ l) (hb : b ∈ l) (he : e ∈ l)
    (hab : a ≠ b) (hae : a ≠ e) : e = b := by
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb he
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;> simp_all

/-- **[P4.h13.g1a]** A quark step leads to a half-edge at the far vertex, which is not the target. -/
theorem vtx_of_nextQuark {a b : Fin Γ.g.nH} (h : nextQuark (Γ := Γ) a = some b) :
    Γ.g.vtx b = Γ.g.vtx (Γ.g.pair a) ∧ Γ.g.kind (Γ.g.vtx b) ≠ .target ∧ ∃ f, Γ.g.field a = .quark f ∧ Γ.g.field b = .quark f := by
  unfold nextQuark at h
  dsimp only at h
  split_ifs at h with hT
  cases hf : Γ.g.field a with
  | quark f =>
    rw [hf] at h
    have hm := List.mem_of_getElem? h
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
    exact ⟨hm.1, by rw [hm.1]; exact hT, f, rfl, hm.2⟩
  | _ => rw [hf] at h; simp at h

/-- **[P4.h13.g1b]** Every element of a chain after the first is reached by a step. -/
theorem exists_step {α : Type*} {R : α → α → Prop} : ∀ {l : List α} {a : α}, List.IsChain R (a :: l) → ∀ x ∈ l, ∃ y ∈ a :: l, R y x
  | [], _, _, _, hx => by simp at hx
  | b :: l, a, hc, x, hx => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, by simp, h1⟩
    · obtain ⟨y, hy, hr⟩ := exists_step h2 x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

/-- **[P4.h13.g1b]** The length of a walk along the quark flow. -/
theorem length_walkQuark_le : ∀ (n : ℕ) (h : Fin Γ.g.nH), (walkQuark (Γ := Γ) n h).length ≤ n
  | 0, _ => by simp [walkQuark]
  | n + 1, h => by
    unfold walkQuark
    cases nextQuark (Γ := Γ) h with
    | none => simp
    | some h' => simpa using length_walkQuark_le n h'

/-- **[P4.h13.g1b]** A search with a unique solution finds it. -/
theorem find?_eq_some_unique {α : Type*} {p : α → Bool} {l : List α} {a : α} (ha : a ∈ l) (hp : p a = true)
    (hu : ∀ e ∈ l, p e = true → e = a) : l.find? p = some a := by
  cases h : l.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.1 h a ha)
  | some b => rw [hu b (List.mem_of_find?_eq_some h) (List.find?_some h)]

/-- **[P4.h13.g1c]** A quark. -/
def isQ : FieldKind nf → Bool
  | .quark _ => true
  | _ => false

/-- **[P4.h13.g1c]** A quark or antiquark. -/
def isQQ : FieldKind nf → Bool
  | .quark _ | .antiquark _ => true
  | _ => false

/-- **[P4.h13.g1c]** A species allowed at the target, `b` the test for gluons. -/
def legOK (b : Bool) : FieldKind nf → Bool
  | .quark _ | .antiquark _ => true
  | .gluon => b
  | _ => false

/-- **[P4.h13.g1c]** The kinds of the vertices on the chain. -/
def chainKind : VertexKind nf → Bool
  | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
  | _ => false

/-- **[P4.h13.g1c]** The test for quarks and antiquarks is self-dual. -/
theorem isQQ_dual (k : FieldKind nf) : isQQ k.dual = isQQ k := by cases k <;> rfl

/-- **[P4.h13.g1c]** The test for target species is self-dual. -/
theorem legOK_dual (b : Bool) (k : FieldKind nf) : legOK b k.dual = legOK b k := by cases k <;> rfl

/-- **[P4.h13.g1d]** The test of [GE.E24] for the chain `h₀, l`. -/
def chainTest (Γ : CutGraph nf) (t : Term Γ) (vT : Fin Γ.g.nV) (h0 : Fin Γ.g.nH) (l : List (Fin Γ.g.nH)) : Bool :=
  ((hList Γ vT).filter fun h => isQQ (Γ.g.field h)).length == 2 &&
    ((hList Γ vT).all fun h => legOK (!(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)) (Γ.g.field h)) &&
    t.pairProj.isEmpty && t.kin.pdf.isNone &&
    (match (h0 :: l).getLast? with | some hk => Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) == .target | none => false) &&
    (List.finRange Γ.g.nV).all fun v => Γ.g.kind v == .target || (l.any (fun h => Γ.g.vtx h == v) && chainKind (Γ.g.kind v))

/-- **[P4.h13.g1d]** [GE.E24] in terms of the tests above. -/
theorem openChain_eq (t : Term Γ) : openChain t =
    match (List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target with
    | none => none
    | some vT => match (hList Γ vT).find? fun h => isQ (Γ.g.field h) with
      | none => none
      | some h0 => if chainTest Γ t vT h0 (walkQuark (Γ := Γ) Γ.g.nH h0) = true then some (h0 :: walkQuark (Γ := Γ) Γ.g.nH h0)
        else none := by
  rfl

/-- **[P4.h13.g1e]** The parts of [GE.E24]. -/
theorem openChain_some {t : Term Γ} {hs : List (Fin Γ.g.nH)} (h : openChain t = some hs) : ∃ vT h0,
    (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT ∧
    (hList Γ vT).find? (fun h => isQ (Γ.g.field h)) = some h0 ∧
    chainTest Γ t vT h0 (walkQuark (Γ := Γ) Γ.g.nH h0) = true ∧ hs = h0 :: walkQuark (Γ := Γ) Γ.g.nH h0 := by
  rw [openChain_eq] at h
  split at h
  · cases h
  · next vT hvT =>
    split at h
    · cases h
    · next h0 hh0 =>
      split_ifs at h with hc
      exact ⟨vT, h0, hvT, hh0, hc, (Option.some.inj h).symm⟩

/-- **[P4.h13.g2] The open chain [GE.E24] of the reversed graph.** -/
theorem openChain_rev (hwf : Γ.g.WellFormed) (hop : ∀ v a, Γ.g.kind v ≠ .pdfOp a)
    (hone : ∀ v w, Γ.g.kind v = .target → Γ.g.kind w = .target → v = w) {t : Term Γ} {t' : Term Γ.rev}
    (hpp : t'.pairProj = []) (hpdf : t'.kin.pdf = none) {hs : List (Fin Γ.g.nH)} (h : openChain t = some hs) :
    openChain t' = some (hs.reverse.map Γ.g.pair) := by
  have hdd : ∀ k : FieldKind nf, k.dual.dual = k := fun k => by cases k <;> rfl
  obtain ⟨vT, h0, hvT, hh0, hc, rfl⟩ := openChain_some h
  have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  have m0 : Γ.g.vtx h0 = vT := by simpa [hList] using List.mem_of_find?_eq_some hh0
  have f0 := List.find?_some hh0
  simp only [chainTest, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, -⟩, -⟩, c3⟩, c4⟩ := hc
  set l := walkQuark (Γ := Γ) Γ.g.nH h0 with hl
  have hch : List.IsChain (fun a b => nextQuark (Γ := Γ) a = some b) (h0 :: l) := isChain_walkQuark _ _
  -- the last half-edge
  obtain ⟨hk, hlast⟩ : ∃ hk, (h0 :: l).getLast? = some hk := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
  rw [hlast] at c3
  dsimp only at c3
  have hkT : Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) = .target := by simpa using c3
  obtain ⟨l', hr⟩ : ∃ l', (h0 :: l).reverse.map Γ.g.pair = Γ.g.pair hk :: l' := by
    have hh : ((h0 :: l).reverse.map Γ.g.pair).head? = some (Γ.g.pair hk) := by
      rw [List.head?_map, List.head?_reverse, hlast]; rfl
    exact ⟨_, (List.cons_head?_tail (by rw [hh]; rfl)).symm⟩
  have hkc : hk ∈ h0 :: l := List.mem_of_getLast? hlast
  have hq : ∀ e ∈ h0 :: l, ∃ f, Γ.g.field e = .quark f := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · revert f0; cases Γ.g.field e <;> simp [isQ]
    · obtain ⟨y, -, hy⟩ := exists_step hch e he
      obtain ⟨-, -, f, -, h⟩ := vtx_of_nextQuark hy
      exact ⟨f, h⟩
  have hkv : Γ.g.vtx (Γ.g.pair hk) = vT := hone _ _ hkT hT
  obtain ⟨fk, hfk⟩ := hq hk hkc
  have hpk : Γ.g.field (Γ.g.pair hk) = .antiquark fk := by rw [hwf.dual, hfk]; rfl
  obtain ⟨f0', hf0⟩ := hq h0 (by simp)
  have hmem : ∀ e, Γ.g.vtx e = vT → e ∈ hList Γ vT := fun e he => by simp [hList, he]
  have hk0 : h0 ≠ Γ.g.pair hk := fun e => by rw [← e, hf0] at hpk; cases hpk
  have hwalk : walkQuark (Γ := Γ.rev) Γ.g.nH (Γ.g.pair hk) = l' :=
    walkQuark_rev hwf hop hch (by rw [m0]; exact hT) (length_walkQuark_le _ _) hr
  -- the first half-edge of the reversed chain
  have hfind : (hList Γ.rev vT).find? (fun h => isQ (Γ.rev.g.field h)) = some (Γ.g.pair hk) := by
    refine find?_eq_some_unique (hmem _ hkv) ?_ ?_
    · change isQ (Γ.g.field (Γ.g.pair hk)).dual = true
      rw [hpk]; rfl
    · intro e he hp
      change isQ (Γ.g.field e).dual = true at hp
      obtain ⟨g, hg⟩ : ∃ g, Γ.g.field e = .antiquark g := by
        revert hp; cases Γ.g.field e <;> simp [FieldKind.dual, isQ]
      refine eq_of_length_two (by simpa using c1) (a := h0) (b := Γ.g.pair hk) ?_ ?_ ?_ hk0 ?_
      · exact List.mem_filter.2 ⟨hmem _ m0, by rw [hf0]; rfl⟩
      · exact List.mem_filter.2 ⟨hmem _ hkv, by rw [hpk]; rfl⟩
      · exact List.mem_filter.2 ⟨he, by rw [hg]; rfl⟩
      · rintro rfl; rw [hf0] at hg; cases hg
  have hlast' : (Γ.g.pair hk :: l').getLast? = some (Γ.g.pair h0) := by rw [← hr]; simp
  have hon : ∀ v, (l.any fun h => Γ.g.vtx h == v) = true → (l'.any fun h => Γ.g.vtx h == v) = true := by
    intro v hv
    obtain ⟨x, hx, hxv⟩ := List.any_eq_true.1 hv
    obtain ⟨y, hy, hyx⟩ := exists_step hch x hx
    obtain ⟨s1, s2, -⟩ := vtx_of_nextQuark hyx
    have hm : Γ.g.pair y ∈ Γ.g.pair hk :: l' := by
      rw [← hr]; exact List.mem_map_of_mem (List.mem_reverse.2 hy)
    rcases List.mem_cons.1 hm with e | hm
    · rw [s1, e] at s2; exact absurd hkT s2
    · exact List.any_eq_true.2 ⟨_, hm, by rw [← s1]; exact hxv⟩
  have hvT' : ((List.finRange Γ.rev.g.nV).find? fun v => Γ.rev.g.kind v == .target) = some vT := hvT
  have hwalk' : walkQuark (Γ := Γ.rev) Γ.rev.g.nH (Γ.g.pair hk) = l' := hwalk
  rw [hr, openChain_eq, hvT']
  dsimp only
  rw [hfind]
  dsimp only
  rw [hwalk']
  refine ite_eq_left ?_
  simp only [chainTest, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have : (fun h => isQQ (Γ.rev.g.field h)) = fun h => isQQ (Γ.g.field h) := funext fun h => isQQ_dual _
    rw [this]; exact c1
  · refine List.all_eq_true.2 fun h hh => ?_
    exact (legOK_dual _ (Γ.g.field h)).trans (List.all_eq_true.1 c2 h hh)
  · rw [hpp]; rfl
  · rw [hpdf]; rfl
  · rw [hlast']
    change (Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h0))) == .target) = true
    rw [Γ.g.pair_invol, m0, hT]; rfl
  · refine List.all_eq_true.2 fun v hv => ?_
    have := List.all_eq_true.1 c4 v hv
    simp only [Bool.or_eq_true, Bool.and_eq_true] at this ⊢
    exact this.imp id fun ⟨a, b⟩ => ⟨hon v a, b⟩

/-- **[P4.h13.g3]** The open chain of a term without pair projections and operators depends on the graph only. -/
theorem openChain_congr_kin {t s : Term Γ} (h1 : t.pairProj = []) (h2 : t.kin.pdf = none) (k1 : s.pairProj = [])
    (k2 : s.kin.pdf = none) : openChain t = openChain s := by
  rw [openChain_eq, openChain_eq]
  simp only [chainTest, h1, h2, k1, k2]

/-- **[P4.h13.g4]** If a graph has no open chain, neither has the reversed graph. -/
theorem openChain_rev_none (hwf : Γ.g.WellFormed) (hop : ∀ v a, Γ.g.kind v ≠ .pdfOp a)
    (hone : ∀ v w, Γ.g.kind v = .target → Γ.g.kind w = .target → v = w) {t : Term Γ} {t' : Term Γ.rev}
    (h1 : t.pairProj = []) (h2 : t.kin.pdf = none) (k1 : t'.pairProj = []) (k2 : t'.kin.pdf = none)
    (h : openChain t = none) : openChain t' = none := by
  by_contra hne
  obtain ⟨hs, hhs⟩ := Option.ne_none_iff_exists'.1 hne
  let s : Term Γ.rev.rev := Term.base t.kin (revRouting (revRouting t.route))
  have hs' : openChain s ≠ none := by
    rw [openChain_rev (Γ := Γ.rev) (CutGraph.wellFormed_rev hwf hop) hop hone (t := t') (t' := s) rfl h2 hhs]; simp
  have key : ∀ {Δ : CutGraph nf}, Δ = Γ → ∀ s : Term Δ, s.pairProj = [] → s.kin.pdf = none → openChain s = none := by
    rintro Δ rfl s a b
    rw [openChain_congr_kin a b h1 h2, h]
  exact hs' (key Γ.rev_rev s rfl h2)

end DISFact.GE
