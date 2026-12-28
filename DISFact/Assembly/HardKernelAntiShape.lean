import DISFact.Assembly.HardKernelAntiOpen
import DISFact.Assembly.HardKernelAntiColour

/-!
# The quark line of an order-two DIS graph with a quark target (P4.h13.k)

If the open chain [GE.E24] exists, it passes every vertex other than the target once. For order two its vertices are two currents and two
quark–gluon vertices joined by a gluon, or two currents and a `ctQuark`, or a current and a `ctCurrent`.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.k1]** A target leg of a quark target [G.37]. -/
theorem leg_cases {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h : Fin Γ.g.nH} (hT : Γ.g.kind (Γ.g.vtx h) = .target) :
    (Γ.g.field h = .quark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = true) ∨
      (Γ.g.field h = .antiquark f ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = false) := by
  have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈ (↑(((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target).map
      fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) : Multiset (FieldKind nf × Bool)) :=
    List.mem_map.2 ⟨h, List.mem_filter.2 ⟨List.mem_finRange h, by simp [hT]⟩, rfl⟩
  rw [show (↑(((List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target).map
      fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) : Multiset (FieldKind nf × Bool)) = _ from hl] at hm
  simpa [Prod.ext_iff, Parton.toField, FieldKind.dual] using hm

/-- **[P4.h13.k2]** A chain of an injective step whose first element is not reached has no repetition. -/
theorem nodup_of_isChain {α : Type*} {R : α → α → Prop} (hi : ∀ x y z, R x z → R y z → x = y) {l : List α} {a : α}
    (hc : List.IsChain R (a :: l)) (ha : ∀ x, ¬ R x a) : (a :: l).Nodup := by
  have hs := List.isChain_iff_getElem.1 hc
  have key : ∀ i j (hj : j < (a :: l).length) (hij : i < j), (a :: l)[i]'(hij.trans hj) ≠ (a :: l)[j] := by
    intro i
    induction i with
    | zero =>
      intro j hj hij e
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have := hs j hj
      exact ha _ (e.symm ▸ this : R _ ((a :: l)[0]))
    | succ i ih =>
      intro j hj hij e
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have h1 := hs i (by omega)
      have h2 := hs j hj
      exact ih j (by omega) (by omega) (hi _ _ _ (e ▸ h1 : R _ ((a :: l)[j.succ])) h2)
  rw [List.nodup_iff_injective_getElem]
  intro x y e
  rcases lt_trichotomy x.1 y.1 with h | h | h
  · exact absurd e (key _ _ y.2 h)
  · exact Fin.ext h
  · exact absurd e.symm (key _ _ x.2 h)

/-- **[P4.h13.k3]** The open chain of a graph with a quark target: it starts at the target, all its half-edges are quarks of flavour `f`, and it
passes every other vertex once. -/
structure QChain (Γ : CutGraph nf) (f : Fin nf) (h0 : Fin Γ.g.nH) (l : List (Fin Γ.g.nH)) : Prop where
  chain : List.IsChain (fun a b => nextQuark (Γ := Γ) a = some b) (h0 :: l)
  tgt : Γ.g.kind (Γ.g.vtx h0) = .target
  quark : ∀ h ∈ h0 :: l, Γ.g.field h = .quark f
  inner : ∀ h ∈ l, Γ.g.kind (Γ.g.vtx h) ≠ .target
  nodup : (l.map Γ.g.vtx).Nodup
  cover : ∀ v, Γ.g.kind v ≠ .target → v ∈ l.map Γ.g.vtx
  kinds : ∀ h ∈ l, chainKind (Γ.g.kind (Γ.g.vtx h)) = true
  last : ∀ hk, (h0 :: l).getLast? = some hk → Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) = .target
  walk : l = walkQuark (Γ := Γ) Γ.g.nH h0

/-- **[P4.h13.k3]** A DIS graph has one target vertex. -/
theorem target_unique (hD : Γ.IsDIS) : ∀ v w, Γ.g.kind v = .target → Γ.g.kind w = .target → v = w := by
  intro v w hv hw
  have h := hD.one_target
  exact Finset.card_le_one.1 h.le v (by simp [CutGraph.verticesOfKind, hv]) w
    (by simp [CutGraph.verticesOfKind, hw])

/-- **[P4.h13.k4]** The step [GE.E12] is injective. -/
theorem nextQuark_inj (hD : Γ.IsDIS) (a b c : Fin Γ.g.nH) (ha : nextQuark (Γ := Γ) a = some c) (hb : nextQuark (Γ := Γ) b = some c) :
    a = b := by
  have h1 := nextQuark_rev hD.wf hD.no_pdfOp ha
  have h2 := nextQuark_rev hD.wf hD.no_pdfOp hb
  have h3 := congrArg Γ.g.pair (Option.some.inj (h1.symm.trans h2))
  rwa [Γ.g.pair_invol, Γ.g.pair_invol] at h3

/-- **[P4.h13.k4]** A vertex off the target has at most one outgoing quark of a flavour. -/
theorem quark_unique (hD : Γ.IsDIS) {f : Fin nf} {a b : Fin Γ.g.nH} (hv : Γ.g.vtx a = Γ.g.vtx b) (hT : Γ.g.kind (Γ.g.vtx a) ≠ .target)
    (ha : Γ.g.field a = .quark f) (hb : Γ.g.field b = .quark f) : a = b := by
  have hc := count_quark_le_one hD.wf hD.no_pdfOp hT f
  have h1 := findField_eq_of_count rfl ha hc
  have h2 := findField_eq_of_count hv.symm hb hc
  exact Option.some.inj (h1.symm.trans h2)

/-- **[P4.h13.k5a]** The open chain [GE.E24] as in [P4.h13.k3]. -/
theorem qChain_of_openChain (hD : Γ.IsDIS) {f : Fin nf} (hl : ∀ h g, Γ.g.kind (Γ.g.vtx h) = .target → Γ.g.field h = .quark g → g = f) {t : Term Γ} {hs : List (Fin Γ.g.nH)}
    (h : openChain t = some hs) : ∃ h0 l, hs = h0 :: l ∧ QChain Γ f h0 l := by
  obtain ⟨vT, h0, hvT, hh0, hc, rfl⟩ := openChain_some h
  refine ⟨h0, _, rfl, ?_⟩
  have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  have m0 : Γ.g.vtx h0 = vT := by simpa [hList] using List.mem_of_find?_eq_some hh0
  have f0 := List.find?_some hh0
  simp only [chainTest, Bool.and_eq_true] at hc
  obtain ⟨⟨-, c3⟩, c4⟩ := hc
  have hT0 : Γ.g.kind (Γ.g.vtx h0) = .target := by rw [m0]; exact hT
  have hf0 : Γ.g.field h0 = .quark f := by
    cases hg : Γ.g.field h0 with
    | quark g => rw [hl h0 g hT0 hg]
    | _ => rw [hg] at f0; cases f0
  have hch : List.IsChain (fun a b => nextQuark (Γ := Γ) a = some b) (h0 :: walkQuark (Γ := Γ) Γ.g.nH h0) := isChain_walkQuark _ _
  set l := walkQuark (Γ := Γ) Γ.g.nH h0 with hwl
  have hq : ∀ {l : List (Fin Γ.g.nH)} {a : Fin Γ.g.nH}, List.IsChain (fun a b => nextQuark (Γ := Γ) a = some b) (a :: l) →
      Γ.g.field a = .quark f → ∀ x ∈ a :: l, Γ.g.field x = .quark f := by
    intro l
    induction l with
    | nil => intro a _ ha x hx; rw [List.mem_singleton.1 hx]; exact ha
    | cons b l ih =>
      intro a hc ha x hx
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · obtain ⟨-, -, g, h3, h4⟩ := vtx_of_nextQuark h1
        exact ih h2 (by rw [h4, ← h3, ha]) x hx
  have hinner : ∀ h ∈ l, Γ.g.kind (Γ.g.vtx h) ≠ .target := by
    intro h hh
    obtain ⟨y, -, hy⟩ := exists_step hch h hh
    exact (vtx_of_nextQuark hy).2.1
  have hon : ∀ v, Γ.g.kind v ≠ .target → ∃ h ∈ l, Γ.g.vtx h = v ∧ chainKind (Γ.g.kind v) = true := by
    intro v hv
    have := List.all_eq_true.1 c4 v (List.mem_finRange v)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at this
    rcases this with h | ⟨⟨h, h1, h2⟩, h3⟩
    exacts [absurd h hv, ⟨h, h1, h2, h3⟩]
  have hnd : (h0 :: l).Nodup := nodup_of_isChain (nextQuark_inj hD) hch fun x hx => (vtx_of_nextQuark hx).2.1 hT0
  exact
    { chain := hch
      tgt := hT0
      quark := hq hch hf0
      inner := hinner
      nodup := (List.nodup_cons.1 hnd).2.map_on fun x hx y hy e =>
        quark_unique hD e (hinner x hx) (hq hch hf0 x (by simp [hx])) (hq hch hf0 y (by simp [hy]))
      cover := fun v hv => by
        obtain ⟨h, h1, h2, -⟩ := hon v hv
        exact List.mem_map.2 ⟨h, h1, h2⟩
      kinds := fun h hh => by
        obtain ⟨-, -, -, h3⟩ := hon _ (hinner h hh)
        exact h3
      last := fun hk hlast => by rw [hlast] at c3; simpa using c3
      walk := hwl }

/-- **[P4.h13.k5]** A sum over the vertices is a sum over the chain. -/
theorem QChain.sum_eq {f : Fin nf} {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)} (Q : QChain Γ f h0 l) (F : VertexKind nf → ℕ) (hF : F .target = 0) :
    ∑ v, F (Γ.g.kind v) = (l.map fun h => F (Γ.g.kind (Γ.g.vtx h))).sum := by
  classical
  have h1 : ∑ v ∈ (l.map Γ.g.vtx).toFinset, F (Γ.g.kind v) = ∑ v, F (Γ.g.kind v) :=
    Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
      by_cases hk : Γ.g.kind v = .target
      · rw [hk, hF]
      · exact absurd (List.mem_toFinset.2 (Q.cover v hk)) hv
  rw [← h1, List.sum_toFinset _ Q.nodup, List.map_map]
  rfl

/-- **[P4.h13.k6]** Code of a kind on the chain: `0` for `qqg`, `1` for `current`, `2` for `ctQuark`, `3` for `ctCurrent`. -/
def code : VertexKind nf → Fin 4
  | .qqg _ => 0
  | .current _ => 1
  | .ctQuark _ _ => 2
  | _ => 3

/-- **[P4.h13.k6]** The codes of the chains of order two. -/
def orderTwoCodes : List (List (Fin 4)) :=
  [[1, 1, 0, 0], [0, 0, 1, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 0, 1], [0, 1, 1, 0], [2, 1, 1], [1, 2, 1], [1, 1, 2], [1, 3], [3, 1]]

/-- **[P4.h13.k6]** Codes of total order two with two photons are in the list. -/
theorem mem_orderTwoCodes : ∀ c : List (Fin 4), (c.map ![1, 0, 2, 2]).sum = 2 → (c.map ![0, 1, 0, 1]).sum = 2 → c ∈ orderTwoCodes
  | [], h, _ => by simp at h
  | [a], h, h' => by revert a; decide
  | [a, b], h, h' => by revert a b; decide
  | [a, b, c], h, h' => by revert a b c; decide
  | [a, b, c, d], h, h' => by revert a b c d; decide
  | a :: b :: c :: d :: e :: l, h, h' => by
    have k : ∀ x : Fin 4, 1 ≤ ![1, 0, 2, 2] x + ![0, 1, 0, 1] x := by decide
    have ha := k a; have hb := k b; have hc := k c; have hd := k d; have he := k e
    simp only [List.map_cons, List.sum_cons] at h h'
    omega

/-- **[P4.h13.k7]** The codes of the chain of an order-two DIS graph. -/
theorem QChain.codes (hD : Γ.IsDIS) (h2 : Γ.g.gPower = 2) {f : Fin nf} {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)} (Q : QChain Γ f h0 l) :
    l.map (fun h => code (Γ.g.kind (Γ.g.vtx h))) ∈ orderTwoCodes := by
  classical
  have hg : (l.map fun h => (Γ.g.kind (Γ.g.vtx h)).gPower).sum = 2 := (Q.sum_eq _ rfl).symm.trans h2
  have hle : ∀ h ∈ l, (Γ.g.kind (Γ.g.vtx h)).gPower ≤ 2 := fun h hh => by
    rw [← hg]; exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun h => (Γ.g.kind (Γ.g.vtx h)).gPower) hh)
  have hct : ∀ v j, (Γ.g.kind v).ctOrder = some j → 1 ≤ j := fun v j => hD.wf.ct_pos v j
  obtain ⟨g, g', v, w, hvw, hv, hw, -, -, hu⟩ := hD.currents
  have hp : ∑ v, (if (Γ.g.kind v).photonFlavor.isSome then 1 else 0) = 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ {v, w}) fun u _ h => by
      refine ite_eq_right fun hs => h ?_
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      simpa using hu u x hx, Finset.sum_pair hvw, hv, hw]
    rfl
  rw [Q.sum_eq (fun k => if k.photonFlavor.isSome then 1 else 0) rfl] at hp
  refine mem_orderTwoCodes _ ?_ ?_
  · rw [List.map_map]
    refine (congrArg List.sum (List.map_congr_left fun h hh => ?_)).trans hg
    have h1 := Q.kinds h hh
    have h3 := hle h hh
    have h4 := hct (Γ.g.vtx h)
    dsimp only [Function.comp]
    cases hk : Γ.g.kind (Γ.g.vtx h) <;> rw [hk] at h1 h3 h4 <;> cases h1
    · rfl
    · rfl
    all_goals
      have := h4 _ rfl
      simp only [VertexKind.gPower] at h3
      simp only [code, VertexKind.gPower]
      change 2 = _
      omega
  · rw [List.map_map]
    refine (congrArg List.sum (List.map_congr_left fun h hh => ?_)).trans hp
    have h1 := Q.kinds h hh
    dsimp only [Function.comp]
    cases hk : Γ.g.kind (Γ.g.vtx h) <;> rw [hk] at h1 <;> first | rfl | cases h1

/-! ### Half-edges on the chain -/

/-- **[P4.h13.k7]** The species at a vertex of a DIS graph. -/
theorem fields_eq_signature (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {s : Multiset (FieldKind nf)} (hs : (Γ.g.kind v).signature = some s) :
    (Γ.g.halfEdgesAt v).val.map Γ.g.field = s := by
  rcases hD.wf.signature v s hs with h | ⟨a, ha, -⟩
  exacts [h, absurd ha (hD.no_pdfOp v a)]

/-- **[P4.h13.k7]** The species of a half-edge is in the signature of its vertex. -/
theorem field_mem_signature (hD : Γ.IsDIS) {h : Fin Γ.g.nH} {s : Multiset (FieldKind nf)} (hs : (Γ.g.kind (Γ.g.vtx h)).signature = some s) :
    Γ.g.field h ∈ s := by
  rw [← fields_eq_signature hD hs]
  exact Multiset.mem_map_of_mem _ (by simp [FGraph.halfEdgesAt])

/-- **[P4.h13.k8]** Every quark half-edge off the target is on the chain. -/
theorem QChain.mem (hD : Γ.IsDIS) {f : Fin nf} {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)} (Q : QChain Γ f h0 l) {h : Fin Γ.g.nH}
    (hT : Γ.g.kind (Γ.g.vtx h) ≠ .target) {g : Fin nf} (hf : Γ.g.field h = .quark g) : h ∈ l := by
  obtain ⟨x, hx, hv⟩ := List.mem_map.1 (Q.cover _ hT)
  have hxq := Q.quark x (by simp [hx])
  have hk := Q.kinds x hx
  have hgf : g = f := by
    have key : ∀ k : VertexKind nf, chainKind k = true → ∃ s, k.signature = some s ∧ ∀ a b, FieldKind.quark a ∈ s → FieldKind.quark b ∈ s → a = b := by
      intro k hk
      cases k <;> first
        | (simp [chainKind] at hk; done)
        | (refine ⟨_, rfl, fun a b ha hb => ?_⟩
           simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, FieldKind.quark.injEq, reduceCtorEq, or_false] at ha hb
           rw [ha, hb])
    obtain ⟨s, hs, hu⟩ := key _ hk
    have h1 := field_mem_signature hD hs
    have h2 := field_mem_signature hD (h := h) (by rw [← hv]; exact hs)
    rw [hxq] at h1; rw [hf] at h2
    exact hu _ _ h2 h1
  subst hgf
  rw [← quark_unique hD hv (Q.inner x hx) hxq hf]
  exact hx

/-- **[P4.h13.k9]** No quark walk returns to its start. -/
theorem QChain.acyclic (hD : Γ.IsDIS) {f : Fin nf} {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)} (Q : QChain Γ f h0 l) (h : Fin Γ.g.nH) :
    h ∉ walkQuark (Γ := Γ) Γ.g.nH h := by
  intro hm
  have hc := isChain_walkQuark (Γ := Γ) Γ.g.nH h
  set w := walkQuark (Γ := Γ) Γ.g.nH h
  have hp : ∀ x ∈ w, ∃ y ∈ w, nextQuark (Γ := Γ) y = some x := by
    intro x hx
    obtain ⟨y, hy, h1⟩ := exists_step hc x hx
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [⟨_, hm, h1⟩, ⟨y, hy, h1⟩]
  have hs := List.isChain_iff_getElem.1 Q.chain
  have key : ∀ i (hi : i < (h0 :: l).length), (h0 :: l)[i] ∉ w := by
    intro i
    induction i with
    | zero =>
      intro _ hx
      obtain ⟨y, -, h1⟩ := hp _ hx
      exact (vtx_of_nextQuark h1).2.1 Q.tgt
    | succ i ih =>
      intro hi hx
      obtain ⟨y, hy, h1⟩ := hp _ hx
      exact ih (by omega) (nextQuark_inj hD _ _ _ (hs i hi) h1 ▸ hy)
  obtain ⟨y, -, h1⟩ := hp _ hm
  obtain ⟨-, h2, g, -, h3⟩ := vtx_of_nextQuark h1
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.mem_cons_of_mem h0 (Q.mem hD h2 h3))
  exact key i hi (he ▸ hm)

/-- **[P4.h13.k10]** No sign [GE.E12b] if the chain never steps from the right to the left of the cut. -/
theorem QChain.closedFermionLoops (hD : Γ.IsDIS) {f : Fin nf} {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)} (Q : QChain Γ f h0 l) (a : Bool)
    (hs : ∀ h ∈ l, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target → Γ.side (Γ.g.vtx h) = a → Γ.side (Γ.g.vtx (Γ.g.pair h)) = !a → False) :
    closedFermionLoops (Γ := Γ) = 0 := by
  refine closedFermionLoops_eq_zero_of_oneWay (a := a) (Q.acyclic hD) (List.all_eq_true.2 fun h _ => ?_)
  have hop : isPdfOp (Γ := Γ) (Γ.g.vtx (Γ.g.pair h)) = false := by
    cases hk : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) with
    | pdfOp b => exact absurd hk (hD.no_pdfOp _ b)
    | _ => simp [isPdfOp, hk]
  cases hf : Γ.g.field h with
  | quark g =>
    simp only [hop, Bool.not_false, Bool.true_or, Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq,
      beq_eq_false_iff_ne, ne_eq]
    by_contra hne
    push Not at hne
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hne
    exact hs h (Q.mem hD h1 hf) h2 h3 h4
  | _ => rfl

/-! ### The gluon line -/

/-- **[P4.h13.k10]** A gluon half-edge is at a quark–gluon vertex. -/
theorem kind_of_gluon (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)}
    (Q : QChain Γ f h0 l) {h : Fin Γ.g.nH} (hg : Γ.g.field h = .gluon) : ∃ g, Γ.g.kind (Γ.g.vtx h) = .qqg g := by
  have hT : Γ.g.kind (Γ.g.vtx h) ≠ .target := fun hT => by
    rcases leg_cases hl hT with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [hg] at h1 <;> cases h1
  obtain ⟨x, hx, hv⟩ := List.mem_map.1 (Q.cover _ hT)
  have hk := Q.kinds x hx
  rw [hv] at hk
  cases hkk : Γ.g.kind (Γ.g.vtx h) with
  | qqg g => exact ⟨g, rfl⟩
  | current g => have := field_mem_signature hD (h := h) (by rw [hkk]; rfl); rw [hg] at this; simp at this
  | ctCurrent g j => have := field_mem_signature hD (h := h) (by rw [hkk]; rfl); rw [hg] at this; simp at this
  | ctQuark g j => have := field_mem_signature hD (h := h) (by rw [hkk]; rfl); rw [hg] at this; simp at this
  | _ => rw [hkk] at hk; cases hk

/-- **[P4.h13.k11]** The gluon line of a chain with two quark–gluon vertices. -/
theorem gluon_line (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)}
    (Q : QChain Γ f h0 l) {v w : Fin Γ.g.nV} (hv : ∃ g, Γ.g.kind v = .qqg g)
    (hu : ∀ u g, Γ.g.kind u = .qqg g → u = v ∨ u = w) :
    ∃ r, gluonReps (Γ := Γ) = [r] ∧ Γ.g.field r = .gluon ∧ r < Γ.g.pair r ∧
      ((Γ.g.vtx r = v ∧ Γ.g.vtx (Γ.g.pair r) = w) ∨ (Γ.g.vtx r = w ∧ Γ.g.vtx (Γ.g.pair r) = v)) ∧
      findField Γ (Γ.g.vtx r) .gluon 0 = some r ∧ findField Γ (Γ.g.vtx (Γ.g.pair r)) .gluon 0 = some (Γ.g.pair r) := by
  have hcount : ∀ u g, Γ.g.kind u = .qqg g → ((Γ.g.halfEdgesAt u).val.map Γ.g.field).count .gluon = 1 := by
    intro u g hk
    rw [fields_eq_signature hD (s := {.quark g, .antiquark g, .gluon}) (by rw [hk]; rfl)]
    simp
  have hff : ∀ h, Γ.g.field h = .gluon → findField Γ (Γ.g.vtx h) .gluon 0 = some h := by
    intro h hh
    obtain ⟨g, hk⟩ := kind_of_gluon hD hl Q hh
    exact findField_eq_of_count rfl hh (hcount _ g hk).le
  have hex : ∀ u g, Γ.g.kind u = .qqg g → ∃ h, Γ.g.vtx h = u ∧ Γ.g.field h = .gluon := by
    intro u g hk
    have : 0 < ((Γ.g.halfEdgesAt u).val.map Γ.g.field).count .gluon := by rw [hcount u g hk]; exact one_pos
    obtain ⟨h, h1, h2⟩ := Multiset.mem_map.1 (Multiset.count_pos.1 this)
    exact ⟨h, by simpa [FGraph.halfEdgesAt] using h1, h2⟩
  have hpg : ∀ h, Γ.g.field h = .gluon → Γ.g.field (Γ.g.pair h) = .gluon := fun h hh => by rw [hD.wf.dual, hh]; rfl
  have hne : ∀ h, Γ.g.field h = .gluon → Γ.g.vtx h ≠ Γ.g.vtx (Γ.g.pair h) := by
    intro h hh e
    have h1 := hff h hh
    have h2 := hff _ (hpg h hh)
    rw [e, h2] at h1
    exact hD.wf.no_external h (Option.some.inj h1)
  have hin : ∀ h, Γ.g.field h = .gluon → Γ.g.vtx h = v ∨ Γ.g.vtx h = w := fun h hh => by
    obtain ⟨g, hk⟩ := kind_of_gluon hD hl Q hh
    exact hu _ g hk
  obtain ⟨g1, hv⟩ := hv
  obtain ⟨a, hav, hag⟩ := hex v g1 hv
  have hpw : Γ.g.vtx (Γ.g.pair a) = w := by
    rcases hin _ (hpg a hag) with h | h
    · exact absurd (hav.trans h.symm) (hne a hag)
    · exact h
  have hall : ∀ h, Γ.g.field h = .gluon → h = a ∨ h = Γ.g.pair a := by
    intro h hh
    rcases hin h hh with e | e
    · left
      have h1 := hff h hh
      have h2 := hff a hag
      rw [e] at h1; rw [hav, h1] at h2
      exact Option.some.inj h2
    · right
      have h1 := hff h hh
      have h2 := hff _ (hpg a hag)
      rw [e] at h1; rw [hpw, h1] at h2
      exact Option.some.inj h2
  obtain ⟨r, hr, hlt, hrv⟩ : ∃ r, (r = a ∨ r = Γ.g.pair a) ∧ r < Γ.g.pair r ∧
      ((Γ.g.vtx r = v ∧ Γ.g.vtx (Γ.g.pair r) = w) ∨ (Γ.g.vtx r = w ∧ Γ.g.vtx (Γ.g.pair r) = v)) := by
    rcases lt_or_gt_of_ne (hD.wf.no_external a).symm with h | h
    · exact ⟨a, .inl rfl, h, .inl ⟨hav, hpw⟩⟩
    · exact ⟨_, .inr rfl, by rw [Γ.g.pair_invol]; exact h, .inr ⟨hpw, by rw [Γ.g.pair_invol]; exact hav⟩⟩
  have hrg : Γ.g.field r = .gluon := by rcases hr with rfl | rfl; exacts [hag, hpg a hag]
  refine ⟨r, ?_, hrg, hlt, hrv, hff r hrg, hff _ (hpg r hrg)⟩
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_singleton r)).2 fun x => ?_)
  rw [List.mem_filter, List.mem_singleton]
  constructor
  · rintro ⟨-, hx⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    rcases hall x hx.2 with rfl | rfl <;> rcases hr with rfl | rfl <;> try rfl
    · rw [Γ.g.pair_invol] at hlt; exact absurd (hx.1.trans hlt) (lt_irrefl _)
    · rw [Γ.g.pair_invol] at hx; exact absurd (hx.1.trans hlt) (lt_irrefl _)
  · rintro rfl
    exact ⟨List.mem_finRange _, by simp [hlt, hrg]⟩

/-- **[P4.h13.k12]** No gluon line without a quark–gluon vertex. -/
theorem gluonReps_nil (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h0 : Fin Γ.g.nH} {l : List (Fin Γ.g.nH)}
    (Q : QChain Γ f h0 l) (hu : ∀ u g, Γ.g.kind u ≠ .qqg g) : gluonReps (Γ := Γ) = [] := by
  refine List.filter_eq_nil_iff.2 fun h _ hh => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨g, hk⟩ := kind_of_gluon hD hl Q hh.2
  exact hu _ g hk

end DISFact.GE
