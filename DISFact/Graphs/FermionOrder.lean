import DISFact.Graphs.RelabelValue

/-!
# Fermion-ordering sign of the target factor (Q-IDFERM (a))

The sign [GE.E11m] of the open quark chains does not depend on the labels when the slot order is
transported, and flips when two neighbouring identical quark legs are exchanged. There it
compensates the
exchange sign [G.29g] of the target amplitude ([GE.E11s1]), for all graphs whose open chains cover
the
quark legs [GE.E11s].
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Labelling independence of the chains -/

/-- **[GE.E11h1]** [GE.E11h] is `nextQuark` [GE.E12] off the PDF operators if the far vertex has at
most one
outgoing quark half-edge of the flavour. -/
theorem signNext_eq_nextQuark (h : Fin Γ.g.nH) (hop : isPdfOp (Γ.g.vtx (Γ.g.pair h)) = false)
    (hu : ∀ f, ((hList Γ (Γ.g.vtx (Γ.g.pair h))).filter
      fun h' => Γ.g.field h' = .quark f).length ≤ 1) : signNext h = nextQuark h := by
  have hz : ∀ l : List (Fin Γ.g.nH), l.length ≤ 1 → uniqElem l = l[0]? := by
    intro l hl
    match l, hl with
    | [], _ => rfl
    | [x], _ => rfl
  unfold signNext nextQuark
  by_cases ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
  · have : (List.finRange Γ.g.nH).filter (signStep h) = [] :=
      List.filter_eq_nil_iff.mpr fun x _ => by simp [signStep, ht]
    simp [this, ht, uniqElem]
  · cases hf : Γ.g.field h with
    | quark f =>
      have : (List.finRange Γ.g.nH).filter (signStep h) =
          (hList Γ (Γ.g.vtx (Γ.g.pair h))).filter fun h' => Γ.g.field h' = .quark f := by
        rw [hList, List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        rw [Bool.eq_iff_iff]
        simp [signStep, ht, hf, hop, and_comm]
      simp only [this, ht, ite_false, findField]
      exact hz _ (hu f)
    | _ =>
      have : (List.finRange Γ.g.nH).filter (signStep h) = [] :=
        List.filter_eq_nil_iff.mpr fun x _ => by simp [signStep, hf]
      simp [this, ht, uniqElem]

/-- **[GE.E11g1]** The single element does not depend on the order. -/
theorem uniqElem_perm {α : Type*} {l l' : List α} (h : l.Perm l') : uniqElem l = uniqElem l' := by
  match l, l', h with
  | [], _, h => rw [h.nil_eq]
  | [x], _, h => rw [h.singleton_eq]
  | _ :: _ :: _, [], h => simpa using h.length_eq
  | _ :: _ :: _, [_], h => simpa using h.length_eq
  | _ :: _ :: _, _ :: _ :: _, _ => rfl

/-- **[GE.E11g2]** The single element of an image. -/
theorem uniqElem_map {α β : Type*} (g : α → β) (l : List α) :
    uniqElem (l.map g) = (uniqElem l).map g := by
  match l with
  | [] => rfl
  | [x] => rfl
  | _ :: _ :: _ => rfl

/-- **[GE.E11g3]** The single element belongs to the list. -/
theorem mem_of_uniqElem {α : Type*} {l : List α} {x : α} (h : uniqElem l = some x) : x ∈ l := by
  match l, h with
  | [y], h => simpa [uniqElem, eq_comm] using h

/-- **[GE.E11j2]** Membership in the list of open chains. -/
theorem mem_legChains {vT : Fin Γ.g.nV} {c : Fin Γ.g.nH × Fin Γ.g.nH} :
    c ∈ legChains vT ↔ (Γ.g.vtx c.1 = vT ∧ ∃ f, Γ.g.field c.1 = .quark f) ∧
      c.2 = Γ.g.pair (signEnd Γ.g.nH c.1) ∧ Γ.g.vtx c.2 = vT := by
  have hq : ∀ a : Fin Γ.g.nH, ((match Γ.g.field a with | .quark _ => true | _ => false) = true) ↔
      ∃ f, Γ.g.field a = .quark f := fun a => by cases Γ.g.field a <;> simp
  unfold legChains
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h2⟩
    obtain ⟨h3, h4⟩ := List.mem_filter.mp ha
    exact ⟨⟨by simpa [hList] using h3, (hq a).mp h4⟩, rfl, by simpa using h2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨c.1, List.mem_filter.mpr ⟨by simpa [hList] using h1, (hq _).mpr h2⟩,
      Prod.ext rfl h3.symm⟩, by simpa using h4⟩

/-- **[GE.E11j3]** No chain occurs twice. -/
theorem legChains_nodup (vT : Fin Γ.g.nV) : (legChains vT).Nodup :=
  ((((List.nodup_finRange _).filter _).filter _).map
    fun _ _ h => congrArg Prod.fst h).filter _

section Relabel

variable (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))

/-- **[GE.E11f1]** Steps transport along a relabelling. -/
theorem signStep_relabel (h h' : Fin Γ.g.nH) :
    signStep (Γ := Γ.relabel σV σH) (σH h) (σH h') = signStep h h' := by
  have hop : ∀ v, isPdfOp (Γ := Γ.relabel σV σH) (σV v) = isPdfOp v := fun v => by
    unfold isPdfOp; rw [relabel_kind]
  have hv : ∀ v w : Fin Γ.g.nV, ((σV v : Fin (Γ.relabel σV σH).g.nV) == σV w) = (v == w) :=
    fun v w => by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact σV.injective.eq_iff
  unfold signStep
  simp only [relabel_pair, relabel_vtx, relabel_field, relabel_kind, hop, bne]
  exact congrArg (fun b : Bool => ((!Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == VertexKind.target) &&
    (match Γ.g.field h with | .quark _ => true | _ => false) &&
    (if isPdfOp (Γ.g.vtx (Γ.g.pair h)) then isPdfOp (Γ.g.vtx h') && !b else b) &&
    decide (Γ.g.field h' = Γ.g.field h))) (hv _ _)

/-- **[GE.E11h2]** The next quark half-edge transports along a relabelling, on every graph. -/
theorem signNext_relabel (h : Fin Γ.g.nH) :
    signNext (Γ := Γ.relabel σV σH) (σH h) = (signNext h).map σH := by
  unfold signNext
  rw [← uniqElem_map]
  refine uniqElem_perm ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map σH.injective)).mpr fun y => ?_)
  obtain ⟨z, rfl⟩ := σH.surjective y
  rw [List.mem_map_of_injective σH.injective]
  exact List.mem_filter.trans ((and_congr
    (iff_of_true (List.mem_finRange _) (List.mem_finRange _))
    (iff_of_eq (congrArg (· = true) (signStep_relabel σV σH h z)))).trans List.mem_filter.symm)

/-- **[GE.E11i1]** The last quark half-edge transports along a relabelling. -/
theorem signEnd_relabel (n : ℕ) (h : Fin Γ.g.nH) :
    signEnd (Γ := Γ.relabel σV σH) n (σH h) = σH (signEnd n h) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have e := signNext_relabel σV σH h
    cases hn : signNext h with
    | none =>
      rw [hn] at e
      simp only [signEnd, hn]
      erw [e]
      rfl
    | some h' =>
      rw [hn] at e
      simp only [signEnd, hn]
      erw [e]
      exact ih h'

/-- **[GE.E11j1]** The open chains transport along a relabelling, up to their order. -/
theorem legChains_relabel_perm (vT : Fin Γ.g.nV) :
    (legChains (Γ := Γ.relabel σV σH) (σV vT)).Perm
      ((legChains vT).map (Prod.map σH σH)) := by
  refine (List.perm_ext_iff_of_nodup (legChains_nodup (Γ := Γ.relabel σV σH) (σV vT)) ((legChains_nodup vT).map
    (σH.injective.prodMap σH.injective))).mpr fun y => ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := (σH.surjective.prodMap σH.surjective) y
  refine (mem_legChains (Γ := Γ.relabel σV σH)).trans (Iff.trans ?_
    ((List.mem_map_of_injective (σH.injective.prodMap σH.injective)).trans mem_legChains).symm)
  have e : (Γ.relabel σV σH).g.pair (signEnd (Γ := Γ.relabel σV σH) Γ.g.nH (σH a)) =
      σH (Γ.g.pair (signEnd Γ.g.nH a)) := by
    rw [signEnd_relabel]; exact relabel_pair Γ σV σH _
  refine and_congr (and_congr ?_ ?_) (and_congr ?_ ?_)
  · exact (Eq.congr_left (relabel_vtx Γ σV σH a)).trans σV.injective.eq_iff
  · exact exists_congr fun f => Eq.congr_left (relabel_field Γ σV σH a)
  · exact (Eq.congr_right e).trans σH.injective.eq_iff
  · exact (Eq.congr_left (relabel_vtx Γ σV σH b)).trans σV.injective.eq_iff

end Relabel

/-- **[GE.E11l1]** The number of crossings does not depend on the order of the chains. -/
theorem chainCrossings_perm {α : Type*} [DecidableEq α] (hs : List α) {cs cs' : List (α × α)}
    (h : cs.Perm cs') : chainCrossings hs cs = chainCrossings hs cs' :=
  ((h.product h).filter _).length_eq

/-- **[GE.E11l2]** The number of crossings is invariant under an injective renaming. -/
theorem chainCrossings_map {α β : Type*} [DecidableEq α] [DecidableEq β] (g : α → β)
    (hg : Function.Injective g) (hs : List α) (cs : List (α × α)) :
    chainCrossings (hs.map g) (cs.map (Prod.map g g)) = chainCrossings hs cs := by
  have hi : ∀ x, (hs.map g).idxOf (g x) = hs.idxOf x := fun x => by
    induction hs with
    | nil => rfl
    | cons a l ih => simp [List.idxOf_cons, ih, hg.beq_eq]
  have hp : (cs.map (Prod.map g g)).product (cs.map (Prod.map g g)) =
      (cs.product cs).map (Prod.map (Prod.map g g) (Prod.map g g)) := by
    simp only [List.product, List.flatMap_map, List.map_flatMap, List.map_map]
    rfl
  unfold chainCrossings
  rw [hp, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp [chainsCross, hi]

/-- **[GE.E11m1]** The ordering sign transports along a relabelling that transports the slot order.
-/
theorem fermionOrderSign_relabel (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (vT : Fin Γ.g.nV)
    (h : targetFactorEdges t' (σV vT) = (targetFactorEdges t vT).map σH) :
    fermionOrderSign t' (σV vT) = fermionOrderSign t vT := by
  unfold fermionOrderSign
  rw [h]
  erw [chainCrossings_perm _ (legChains_relabel_perm σV σH vT)]
  exact congrArg (fun n => (-1 : ℂ) ^ n) (chainCrossings_map σH σH.injective _ (legChains vT))

/-! ### Exchange of two neighbouring slots -/

/-- **[GE.E11o]** A sign over the elements with a property, as a product. -/
theorem neg_one_pow_length_filter {α : Type*} (p : α → Bool) (l : List α) :
    (-1 : ℂ) ^ (l.filter p).length = (l.map fun x => if p x then (-1 : ℂ) else 1).prod := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih, pow_succ]

/-- **[GE.E11o1]** Positions after the exchange of two neighbouring slots. -/
theorem idxOf_swap {α : Type*} [DecidableEq α] (l₁ l₂ : List α) {a b : α}
    (hn : (l₁ ++ a :: b :: l₂).Nodup) (x : α) :
    (l₁ ++ b :: a :: l₂).idxOf x = if x = a then l₁.length + 1 else if x = b then l₁.length
      else (l₁ ++ a :: b :: l₂).idxOf x := by
  have hab : a ≠ b := by
    have := (List.nodup_append.mp hn).2.1
    simp at this; tauto
  have ha : a ∉ l₁ := fun h => (List.nodup_append.mp hn).2.2 a h a (by simp) rfl
  have hb : b ∉ l₁ := fun h => (List.nodup_append.mp hn).2.2 b h b (by simp) rfl
  by_cases hxa : x = a
  · subst hxa
    simp [List.idxOf_append, ha, hab.symm, add_comm]
  · by_cases hxb : x = b
    · subst hxb
      simp [List.idxOf_append, hb, hxa]
    · have e1 : (a == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxa)
      have e2 : (b == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxb)
      simp only [List.idxOf_append, List.idxOf_cons, hxa, hxb, e1, e2, ite_false]

/-- **[GE.E11o2]** The exchange of two neighbouring slots changes only their own order. -/
theorem idxOf_swap_lt {α : Type*} [DecidableEq α] (l₁ l₂ : List α) {a b : α}
    (hn : (l₁ ++ a :: b :: l₂).Nodup) {x y : α} (h1 : ¬ (x = a ∧ y = b)) (h2 : ¬ (x = b ∧ y = a)) :
    ((l₁ ++ b :: a :: l₂).idxOf x < (l₁ ++ b :: a :: l₂).idxOf y) ↔
      ((l₁ ++ a :: b :: l₂).idxOf x < (l₁ ++ a :: b :: l₂).idxOf y) := by
  have hab : a ≠ b := by
    have := (List.nodup_append.mp hn).2.1
    simp at this; tauto
  have ha : a ∉ l₁ := fun h => (List.nodup_append.mp hn).2.2 a h a (by simp) rfl
  have hb : b ∉ l₁ := fun h => (List.nodup_append.mp hn).2.2 b h b (by simp) rfl
  have pa : (l₁ ++ a :: b :: l₂).idxOf a = l₁.length := by simp [List.idxOf_append, ha]
  have pb : (l₁ ++ a :: b :: l₂).idxOf b = l₁.length + 1 := by
    simp [List.idxOf_append, hb, hab, add_comm]
  have inj : ∀ z w, w ∈ l₁ ++ a :: b :: l₂ → z ≠ w →
      (l₁ ++ a :: b :: l₂).idxOf z ≠ (l₁ ++ a :: b :: l₂).idxOf w := fun z w hw hne he =>
    hne ((List.idxOf_inj hw).mp he.symm).symm
  have na : ∀ z, z ≠ a → (l₁ ++ a :: b :: l₂).idxOf z ≠ l₁.length := fun z hz =>
    pa ▸ inj z a (by simp) hz
  have nb : ∀ z, z ≠ b → (l₁ ++ a :: b :: l₂).idxOf z ≠ l₁.length + 1 := fun z hz =>
    pb ▸ inj z b (by simp) hz
  rw [idxOf_swap l₁ l₂ hn x, idxOf_swap l₁ l₂ hn y]
  by_cases xa : x = a
  · subst xa
    by_cases ya : y = x
    · subst ya; simp
    · have yb : y ≠ b := fun h => h1 ⟨rfl, h⟩
      have := na y ya; have := nb y yb
      simp only [ya, yb, ite_true, ite_false, pa]; omega
  · by_cases xb : x = b
    · subst xb
      have ya : y ≠ a := fun h => h2 ⟨rfl, h⟩
      by_cases yb : y = x
      · subst yb; simp
      · have := na y ya; have := nb y yb
        simp only [xa, ya, yb, ite_true, ite_false, pb]; omega
    · have := na x xa; have := nb x xb
      by_cases ya : y = a
      · subst ya; simp only [xa, xb, ite_true, ite_false, pa]; omega
      · by_cases yb : y = b
        · subst yb; simp only [xa, xb, ya, ite_true, ite_false, pb]; omega
        · simp only [xa, xb, ya, yb, ite_false]

/-- **[GE.E11o3]** Crossings of a pair of chains are unchanged when the two exchanged slots are not
both ends of the pair. -/
theorem chainsCross_swap {α : Type*} [DecidableEq α] (l₁ l₂ : List α) {a b : α}
    (hn : (l₁ ++ a :: b :: l₂).Nodup) (c c' : α × α)
    (h : ¬ ((a = c.1 ∨ a = c.2 ∨ a = c'.1 ∨ a = c'.2) ∧
      (b = c.1 ∨ b = c.2 ∨ b = c'.1 ∨ b = c'.2))) :
    chainsCross (l₁ ++ b :: a :: l₂) c c' = chainsCross (l₁ ++ a :: b :: l₂) c c' := by
  have key : ∀ x y, (x = c.1 ∨ x = c.2 ∨ x = c'.1 ∨ x = c'.2) →
      (y = c.1 ∨ y = c.2 ∨ y = c'.1 ∨ y = c'.2) → _ := fun x y hx hy =>
    idxOf_swap_lt l₁ l₂ hn (x := x) (y := y)
      (fun e => h ⟨e.1 ▸ hx, e.2 ▸ hy⟩) (fun e => h ⟨e.2 ▸ hy, e.1 ▸ hx⟩)
  unfold chainsCross
  refine decide_eq_decide.mpr ?_
  simp only [min_lt_iff, lt_min_iff, max_lt_iff, lt_max_iff]
  rw [key c.1 c'.1 (by simp) (by simp), key c.1 c'.2 (by simp) (by simp),
    key c.2 c'.1 (by simp) (by simp), key c.2 c'.2 (by simp) (by simp),
    key c'.1 c.1 (by simp) (by simp), key c'.1 c.2 (by simp) (by simp),
    key c'.2 c.1 (by simp) (by simp), key c'.2 c.2 (by simp) (by simp)]

/-- **[GE.E11o4] The crossing sign flips** under the exchange of two neighbouring slots that are
both
starts or both returns of two different chains. -/
theorem chainCrossings_swap {α : Type*} [DecidableEq α] (l₁ l₂ : List α) {a b : α}
    (hn : (l₁ ++ a :: b :: l₂).Nodup) (cs : List (α × α)) (hcs : cs.Nodup)
    (hd : ∀ c ∈ cs, ∀ c' ∈ cs, c.1 ≠ c'.2) (h1 : ∀ c ∈ cs, ∀ c' ∈ cs, c.1 = c'.1 → c = c')
    (h2 : ∀ c ∈ cs, ∀ c' ∈ cs, c.2 = c'.2 → c = c')
    (hm : ∀ c ∈ cs, c.1 ∈ l₁ ++ a :: b :: l₂ ∧ c.2 ∈ l₁ ++ a :: b :: l₂)
    {c₀ c₁ : α × α} (m₀ : c₀ ∈ cs) (m₁ : c₁ ∈ cs)
    (hab : (c₀.1 = a ∧ c₁.1 = b) ∨ (c₀.2 = a ∧ c₁.2 = b)) :
    (-1 : ℂ) ^ chainCrossings (l₁ ++ b :: a :: l₂) cs =
      -(-1 : ℂ) ^ chainCrossings (l₁ ++ a :: b :: l₂) cs := by
  have ne : a ≠ b := by
    have := (List.nodup_append.mp hn).2.1
    simp at this; tauto
  have hne : c₀ ≠ c₁ := by
    rintro rfl
    rcases hab with h | h <;> exact ne (h.1.symm.trans h.2)
  have pa : (l₁ ++ a :: b :: l₂).idxOf a = l₁.length := by
    have ha : a ∉ l₁ := fun h => (List.nodup_append.mp hn).2.2 a h a (by simp) rfl
    simp [List.idxOf_append, ha]
  have pb : (l₁ ++ a :: b :: l₂).idxOf b = l₁.length + 1 := by
    have hb : b ∉ l₁ := fun h => (List.nodup_append.mp hn).2.2 b h b (by simp) rfl
    simp [List.idxOf_append, hb, ne, add_comm]
  have inj : ∀ z w, w ∈ l₁ ++ a :: b :: l₂ → z ≠ w →
      (l₁ ++ a :: b :: l₂).idxOf z ≠ (l₁ ++ a :: b :: l₂).idxOf w := fun z w hw hne he =>
    hne ((List.idxOf_inj hw).mp he.symm).symm
  let χ (l : List α) (x : (α × α) × (α × α)) : ℂ := if chainsCross l x.1 x.2 then -1 else 1
  have hprod : ∀ l, (-1 : ℂ) ^ chainCrossings l cs = ∏ x ∈ (cs.product cs).toFinset, χ l x :=
    fun l => by
      rw [chainCrossings, neg_one_pow_length_filter]
      exact (List.prod_toFinset _ (hcs.product hcs)).symm
  have hpair : (χ (l₁ ++ b :: a :: l₂) (c₀, c₁) * χ (l₁ ++ a :: b :: l₂) (c₀, c₁)) *
      (χ (l₁ ++ b :: a :: l₂) (c₁, c₀) * χ (l₁ ++ a :: b :: l₂) (c₁, c₀)) = -1 := by
    have p := idxOf_swap l₁ l₂ hn
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have q0 : c₀.2 ≠ c₀.1 := (hd _ m₀ _ m₀).symm
      have q1 : c₀.2 ≠ c₁.1 := (hd _ m₁ _ m₀).symm
      have r0 : c₁.2 ≠ c₀.1 := (hd _ m₀ _ m₁).symm
      have r1 : c₁.2 ≠ c₁.1 := (hd _ m₁ _ m₁).symm
      have s := inj _ _ (hm _ m₁).2 fun h => hne (h2 _ m₀ _ m₁ h)
      have t0 := inj _ _ (hm _ m₀).1 q0
      have t1 := inj _ _ (hm _ m₁).1 q1
      have t2 := inj _ _ (hm _ m₀).1 r0
      have t3 := inj _ _ (hm _ m₁).1 r1
      simp only [χ, chainsCross, p, ite_true, ite_eq_right ne.symm, ite_eq_right q0, ite_eq_right q1, ite_eq_right r0,
        ite_eq_right r1, decide_eq_true_eq, pa, pb] at *
      generalize (l₁ ++ c₀.1 :: c₁.1 :: l₂).idxOf c₀.2 = x at *
      generalize (l₁ ++ c₀.1 :: c₁.1 :: l₂).idxOf c₁.2 = y at *
      generalize l₁.length = i at *
      split_ifs <;> first | (exfalso; omega) | norm_num
    · have q0 : c₀.1 ≠ c₀.2 := hd _ m₀ _ m₀
      have q1 : c₀.1 ≠ c₁.2 := hd _ m₀ _ m₁
      have r0 : c₁.1 ≠ c₀.2 := hd _ m₁ _ m₀
      have r1 : c₁.1 ≠ c₁.2 := hd _ m₁ _ m₁
      have s := inj _ _ (hm _ m₁).1 fun h => hne (h1 _ m₀ _ m₁ h)
      have t0 := inj _ _ (hm _ m₀).2 q0
      have t1 := inj _ _ (hm _ m₁).2 q1
      have t2 := inj _ _ (hm _ m₀).2 r0
      have t3 := inj _ _ (hm _ m₁).2 r1
      simp only [χ, chainsCross, p, ite_true, ite_eq_right ne.symm, ite_eq_right q0, ite_eq_right q1, ite_eq_right r0,
        ite_eq_right r1, decide_eq_true_eq, pa, pb] at *
      generalize (l₁ ++ c₀.2 :: c₁.2 :: l₂).idxOf c₀.1 = x at *
      generalize (l₁ ++ c₀.2 :: c₁.2 :: l₂).idxOf c₁.1 = y at *
      generalize l₁.length = i at *
      split_ifs <;> first | (exfalso; omega) | norm_num
  have hsq : ∀ l x, χ l x * χ l x = 1 := fun l x => by
    simp only [χ]; split_ifs <;> norm_num
  have uniq : ∀ c ∈ cs, (a = c.1 ∨ a = c.2 → c = c₀) ∧ (b = c.1 ∨ b = c.2 → c = c₁) := by
    intro c hc
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨fun h => h.elim (fun h => h1 _ hc _ m₀ (h.symm.trans ha.symm))
        fun h => absurd (ha.trans h) (hd _ m₀ _ hc),
        fun h => h.elim (fun h => h1 _ hc _ m₁ (h.symm.trans hb.symm))
        fun h => absurd (hb.trans h) (hd _ m₁ _ hc)⟩
    · exact ⟨fun h => h.elim (fun h => absurd (h.symm.trans ha.symm) (hd _ hc _ m₀))
        fun h => h2 _ hc _ m₀ (h.symm.trans ha.symm),
        fun h => h.elim (fun h => absurd (h.symm.trans hb.symm) (hd _ hc _ m₁))
        fun h => h2 _ hc _ m₁ (h.symm.trans hb.symm)⟩
  have hrat : ∏ x ∈ (cs.product cs).toFinset,
      χ (l₁ ++ b :: a :: l₂) x * χ (l₁ ++ a :: b :: l₂) x = -1 := by
    rw [Finset.prod_eq_mul (c₀, c₁) (c₁, c₀) (fun h => hne (congrArg Prod.fst h)), hpair]
    · rintro ⟨c, c'⟩ hx ⟨n1, n2⟩
      obtain ⟨hc, hc'⟩ := List.pair_mem_product.mp (List.mem_toFinset.mp hx)
      have e : χ (l₁ ++ b :: a :: l₂) (c, c') = χ (l₁ ++ a :: b :: l₂) (c, c') := by
        simp only [χ]
        rw [chainsCross_swap l₁ l₂ hn c c']
        rintro ⟨ha, hb⟩
        have ha' : c = c₀ ∨ c' = c₀ := by
          rcases ha with h | h | h | h
          exacts [.inl ((uniq c hc).1 (.inl h)), .inl ((uniq c hc).1 (.inr h)),
            .inr ((uniq c' hc').1 (.inl h)), .inr ((uniq c' hc').1 (.inr h))]
        have hb' : c = c₁ ∨ c' = c₁ := by
          rcases hb with h | h | h | h
          exacts [.inl ((uniq c hc).2 (.inl h)), .inl ((uniq c hc).2 (.inr h)),
            .inr ((uniq c' hc').2 (.inl h)), .inr ((uniq c' hc').2 (.inr h))]
        rcases ha' with rfl | rfl <;> rcases hb' with h | h
        · exact hne h
        · exact n1 (by rw [h])
        · exact n2 (by rw [h])
        · exact hne h
      rw [e, hsq]
    · exact fun h => absurd (List.mem_toFinset.mpr (List.pair_mem_product.mpr ⟨m₀, m₁⟩)) h
    · exact fun h => absurd (List.mem_toFinset.mpr (List.pair_mem_product.mpr ⟨m₁, m₀⟩)) h
  rw [Finset.prod_mul_distrib, ← hprod, ← hprod] at hrat
  have hs2 : (-1 : ℂ) ^ chainCrossings (l₁ ++ a :: b :: l₂) cs *
      (-1 : ℂ) ^ chainCrossings (l₁ ++ a :: b :: l₂) cs = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (-1 : ℂ) ^ chainCrossings (l₁ ++ a :: b :: l₂) cs * hrat -
    (-1 : ℂ) ^ chainCrossings (l₁ ++ b :: a :: l₂) cs * hs2

/-! ### Exchange of two neighbouring target slots -/

/-- **[GE.E11q]** Congruence of an amplitude along an equality of leg lists. -/
theorem amp_congr_legs (amp : TargetLegAmplitude nf) {l l' : List (FieldKind nf × Bool)}
    (e : l = l') (m : Fin l.length → LC) (m' : Fin l'.length → LC)
    (s : (j : Fin l.length) → (l.get j).1.spinIdx) (s' : (j : Fin l'.length) → (l'.get j).1.spinIdx)
    (c : (j : Fin l.length) → (l.get j).1.colorIdx)
    (c' : (j : Fin l'.length) → (l'.get j).1.colorIdx)
    (hm : ∀ j, m j = m' (Fin.cast (congrArg List.length e) j))
    (hs : ∀ j, HEq (s j) (s' (Fin.cast (congrArg List.length e) j)))
    (hc : ∀ j, HEq (c j) (c' (Fin.cast (congrArg List.length e) j))) :
    amp l m s c = amp l' m' s' c' := by
  subst e
  congr 1
  · funext j; exact hm j
  · funext j; exact eq_of_heq (hs j)
  · funext j; exact eq_of_heq (hc j)

/-- **[GE.E11q1] Exchange law of the target amplitude on half-edges:** the exchange of two
neighbouring
half-edges of equal species and side gives the sign [G.29f] ([G.29g]). -/
theorem targetFactorOn_swap (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (l₁ l₂ : List (Fin Γ.g.nH)) (a b : Fin Γ.g.nH) (hf : Γ.g.field a = Γ.g.field b)
    (hsd : Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side (Γ.g.vtx (Γ.g.pair b))) :
    targetFactorOn t σ ℓ (l₁ ++ b :: a :: l₂) =
      (Γ.g.field a).exchangeSign * targetFactorOn t σ ℓ (l₁ ++ a :: b :: l₂) := by
  let lab : Fin Γ.g.nH → FieldKind nf × Bool := fun h =>
    (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))
  have hlab : lab a = lab b := Prod.ext hf hsd
  have e : (l₁ ++ b :: a :: l₂).map lab = (l₁ ++ a :: b :: l₂).map lab := by
    simp only [List.map_append, List.map_cons, hlab]
  let s : TargetLegSwap ((l₁ ++ a :: b :: l₂).map lab) :=
    { i := ⟨l₁.length, by simp⟩
      j := ⟨l₁.length + 1, by simp⟩
      distinct := by simp
      identical := by
        simp only [List.get_eq_getElem, List.getElem_map]
        rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]
        simpa using hlab }
  have hg : ∀ (j : Fin ((l₁ ++ a :: b :: l₂).map lab).length) (h1 : j.val < (l₁ ++ b :: a :: l₂).length)
      (h2 : (s.perm j).val < (l₁ ++ a :: b :: l₂).length),
      (l₁ ++ b :: a :: l₂)[j.val]'h1 = (l₁ ++ a :: b :: l₂)[(s.perm j).val]'h2 := by
    intro j h1 h2
    have hv : (s.perm j).val = if j.val = l₁.length then l₁.length + 1
        else if j.val = l₁.length + 1 then l₁.length else j.val := by
      rw [TargetLegSwap.perm, Equiv.swap_apply_def]
      simp only [s, Fin.ext_iff]
      split_ifs <;> rfl
    simp only [hv]
    rcases lt_trichotomy j.val l₁.length with h | h | h
    · have n1 : j.val ≠ l₁.length := by omega
      have n2 : j.val ≠ l₁.length + 1 := by omega
      simp [n1, n2, List.getElem_append_left, h]
    · simp [h, List.getElem_append_right]
    · by_cases h' : j.val = l₁.length + 1
      · simp [h', List.getElem_append_right]
      · have n1 : j.val ≠ l₁.length := by omega
        obtain ⟨m, hm⟩ : ∃ m, j.val = l₁.length + (m + 2) := ⟨j.val - l₁.length - 2, by omega⟩
        simp [hm, List.getElem_append_right]
  have hsi : (((l₁ ++ a :: b :: l₂).map lab).get s.i).1 = Γ.g.field a := by
    simp only [List.get_eq_getElem, List.getElem_map, s]
    rw [List.getElem_append_right (by simp)]
    simp [lab]
  have hl : ∀ j : Fin ((l₁ ++ a :: b :: l₂).map lab).length, j.val < (l₁ ++ b :: a :: l₂).length :=
    fun j => by have := j.isLt; simpa using this
  have hl' : ∀ j : Fin ((l₁ ++ a :: b :: l₂).map lab).length, j.val < (l₁ ++ a :: b :: l₂).length :=
    fun j => by have := j.isLt; simpa using this
  rw [← hsi]
  unfold targetFactorOn
  dsimp only
  refine (amp_congr_legs _ e _ _ _ _ _ _ ?_ ?_ ?_).trans (t.kin.T.amp_exchange _ s _ _ _)
  · intro j
    exact congrArg (fun h => if t.blobMap = some h then blobMapMom t.kin.q
        (if Γ.side (Γ.g.vtx (Γ.g.pair h)) then t.vertexMom h ℓ else lcNeg (t.vertexMom h ℓ))
      else (if Γ.side (Γ.g.vtx (Γ.g.pair h)) then t.vertexMom h ℓ else lcNeg (t.vertexMom h ℓ)))
      (hg (Fin.cast (congrArg List.length e) j) (hl _) (hl' _))
  · intro j
    refine (cast_heq _ _).trans (HEq.trans ?_ ((cast_heq _ _).trans (cast_heq _ _)).symm)
    exact congr_arg_heq (fun x => (σ x).1) (hg (Fin.cast (congrArg List.length e) j) (hl _) (hl' _))
  · intro j
    refine (cast_heq _ _).trans (HEq.trans ?_ ((cast_heq _ _).trans (cast_heq _ _)).symm)
    exact congr_arg_heq (fun x => toColorIdx (Γ.g.field x) (σ x).2)
      (hg (Fin.cast (congrArg List.length e) j) (hl _) (hl' _))

/-- **[GE.E11r]** Equal ordering keys mean equal species and side. -/
theorem field_side_of_key_eq {a b : Fin Γ.g.nH}
    (h : targetLegOrderKey (Γ := Γ) a = targetLegOrderKey b) :
    Γ.g.field a = Γ.g.field b ∧
      Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side (Γ.g.vtx (Γ.g.pair b)) := by
  unfold targetLegOrderKey at h
  generalize Γ.side (Γ.g.vtx (Γ.g.pair a)) = s at *
  generalize Γ.side (Γ.g.vtx (Γ.g.pair b)) = s' at *
  generalize Γ.g.field a = x at *
  generalize Γ.g.field b = y at *
  have hq : ∀ f : Fin nf, f.val < nf := fun f => f.isLt
  cases x <;> cases y <;> cases s <;> cases s' <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, reduceCtorEq, false_and, and_false, and_true,
      FieldKind.quark.injEq, FieldKind.antiquark.injEq, Fin.ext_iff] at h ⊢ <;>
    first
    | omega
    | (rename_i f; have := hq f; omega)
    | (rename_i f g; have := hq f; have := hq g; omega)

/-- **[GE.E11s] The open chains cover the quark legs:** every quark leg of the target starts a
chain, every
antiquark leg is the return of exactly one chain. -/
structure LegChainsComplete (vT : Fin Γ.g.nV) : Prop where
  start : ∀ h f, Γ.g.vtx h = vT → Γ.g.field h = .quark f → ∃ c ∈ legChains vT, c.1 = h
  ret : ∀ h f, Γ.g.vtx h = vT → Γ.g.field h = .antiquark f → ∃ c ∈ legChains vT, c.2 = h
  inj : ∀ c ∈ legChains vT, ∀ c' ∈ legChains vT, c.2 = c'.2 → c = c'
  anti : ∀ c ∈ legChains vT, ∃ f, Γ.g.field c.2 = .antiquark f

/-- **[GE.E11s1] The target factor does not see the order of two neighbouring identical legs:** the
crossing
sign compensates the sign [G.29g] of the amplitude. -/
theorem signedTargetFactorOn_swap (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) {vT : Fin Γ.g.nV}
    (hc : LegChainsComplete vT) (l₁ l₂ : List (Fin Γ.g.nH)) (a b : Fin Γ.g.nH)
    (hl : (l₁ ++ a :: b :: l₂).Perm (hList Γ vT))
    (hk : targetLegOrderKey (Γ := Γ) a = targetLegOrderKey b) :
    (-1 : ℂ) ^ chainCrossings (l₁ ++ b :: a :: l₂) (legChains vT) *
        targetFactorOn t σ ℓ (l₁ ++ b :: a :: l₂) =
      (-1 : ℂ) ^ chainCrossings (l₁ ++ a :: b :: l₂) (legChains vT) *
        targetFactorOn t σ ℓ (l₁ ++ a :: b :: l₂) := by
  obtain ⟨hf, hs⟩ := field_side_of_key_eq hk
  have hn : (l₁ ++ a :: b :: l₂).Nodup := hl.nodup_iff.mpr ((List.nodup_finRange _).filter _)
  have hv : ∀ x ∈ l₁ ++ a :: b :: l₂, Γ.g.vtx x = vT := fun x hx => by
    simpa [hList] using hl.mem_iff.mp hx
  have hva := hv a (by simp)
  have hvb := hv b (by simp)
  have hq : ∀ c ∈ legChains vT, ∃ f, Γ.g.field c.1 = .quark f := fun c h =>
    (mem_legChains.mp h).1.2
  have hd : ∀ c ∈ legChains vT, ∀ c' ∈ legChains vT, c.1 ≠ c'.2 := fun c h c' h' he => by
    obtain ⟨f, hf⟩ := hq c h
    obtain ⟨g, hg⟩ := hc.anti c' h'
    rw [he, hg] at hf
    cases hf
  have h1 : ∀ c ∈ legChains vT, ∀ c' ∈ legChains vT, c.1 = c'.1 → c = c' := fun c h c' h' he =>
    Prod.ext he (by rw [(mem_legChains.mp h).2.1, (mem_legChains.mp h').2.1, he])
  have hm : ∀ c ∈ legChains vT, c.1 ∈ l₁ ++ a :: b :: l₂ ∧ c.2 ∈ l₁ ++ a :: b :: l₂ :=
    fun c h => ⟨hl.mem_iff.mpr (mem_hList_of_mem_legChains h).1,
      hl.mem_iff.mpr (mem_hList_of_mem_legChains h).2⟩
  have flip := fun {c₀ c₁} m₀ m₁ hab => chainCrossings_swap l₁ l₂ hn (legChains vT)
    (legChains_nodup vT) hd h1 hc.inj hm (c₀ := c₀) (c₁ := c₁) m₀ m₁ hab
  have stay (hna : (Γ.g.field a).exchangeSign = 1) (h1 : ∀ f, Γ.g.field a ≠ .quark f)
      (h2 : ∀ f, Γ.g.field a ≠ .antiquark f) :
      chainCrossings (l₁ ++ b :: a :: l₂) (legChains vT) =
        chainCrossings (l₁ ++ a :: b :: l₂) (legChains vT) := by
    unfold chainCrossings
    refine congrArg _ (List.filter_congr fun x hx => ?_)
    obtain ⟨y, y'⟩ := x
    obtain ⟨m, m'⟩ := List.pair_mem_product.mp hx
    refine chainsCross_swap l₁ l₂ hn _ _ fun h => ?_
    obtain ⟨f1, e1⟩ := hq _ m
    obtain ⟨f2, e2⟩ := hq _ m'
    obtain ⟨f3, e3⟩ := hc.anti _ m
    obtain ⟨f4, e4⟩ := hc.anti _ m'
    rcases h.1 with h | h | h | h
    · exact h1 f1 (h ▸ e1)
    · exact h2 f3 (h ▸ e3)
    · exact h1 f2 (h ▸ e2)
    · exact h2 f4 (h ▸ e4)
  rw [targetFactorOn_swap t σ ℓ l₁ l₂ a b hf hs]
  cases hfa : Γ.g.field a with
  | quark f =>
    obtain ⟨c₀, m₀, e₀⟩ := hc.start a f hva hfa
    obtain ⟨c₁, m₁, e₁⟩ := hc.start b f hvb (hf ▸ hfa)
    rw [flip m₀ m₁ (.inl ⟨e₀, e₁⟩)]
    simp [FieldKind.exchangeSign]
  | antiquark f =>
    obtain ⟨c₀, m₀, e₀⟩ := hc.ret a f hva hfa
    obtain ⟨c₁, m₁, e₁⟩ := hc.ret b f hvb (hf ▸ hfa)
    rw [flip m₀ m₁ (.inr ⟨e₀, e₁⟩)]
    simp [FieldKind.exchangeSign]
  | _ => rw [stay (by rw [hfa]; rfl) (by simp [hfa]) (by simp [hfa])]; simp [FieldKind.exchangeSign]

/-- **[GE.E11t]** A function of lists that does not see the exchange of neighbours of equal key
takes the
same value on two lists sorted by the key with the same elements. -/
theorem eq_of_sorted_perm {α β : Type*} (key : α → ℕ) (F : List α → β) (L₀ : List α)
    (hF : ∀ l₁ l₂ a b, (l₁ ++ a :: b :: l₂).Perm L₀ → key a = key b →
      F (l₁ ++ b :: a :: l₂) = F (l₁ ++ a :: b :: l₂)) :
    ∀ l l' pre : List α, l.Perm l' → l.Pairwise (fun a b => key a ≤ key b) →
      l'.Pairwise (fun a b => key a ≤ key b) → (pre ++ l).Perm L₀ → F (pre ++ l) = F (pre ++ l') := by
  have front : ∀ (u v pre : List α) (a : α), (∀ x ∈ u, key x = key a) →
      (pre ++ (u ++ a :: v)).Perm L₀ → F (pre ++ (u ++ a :: v)) = F (pre ++ a :: (u ++ v)) := by
    intro u
    induction u with
    | nil => intros; rfl
    | cons x u ih =>
      intro v pre a hk hp
      have h1 := ih v (pre ++ [x]) a (fun y hy => hk y (List.mem_cons_of_mem _ hy))
        (by simpa using hp)
      have h2 : (pre ++ a :: x :: (u ++ v)).Perm L₀ := by
        refine List.Perm.trans ((List.Perm.refl pre).append ?_) hp
        exact (List.Perm.swap x a _).trans (List.perm_middle.symm.cons x)
      have h3 := hF pre (u ++ v) a x h2 (hk x (by simp)).symm
      simpa using h1.trans (by simpa using h3)
  intro l
  induction l with
  | nil => intro l' pre h _ _ _; rw [h.nil_eq]
  | cons a l ih =>
    intro l' pre h hs hs' hp
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (h.mem_iff.mp (List.mem_cons_self (a := a) (l := l)))
    have h' : l.Perm (u ++ v) := (h.trans List.perm_middle).cons_inv
    have hu : ∀ x ∈ u, key x = key a := fun x hx =>
      le_antisymm ((List.pairwise_append.mp hs').2.2 x hx a (by simp))
        ((List.pairwise_cons.mp hs).1 x (h'.mem_iff.mpr (List.mem_append_left _ hx)))
    have hs2 : (u ++ v).Pairwise fun a b => key a ≤ key b :=
      hs'.sublist ((List.Sublist.refl u).append (List.sublist_cons_self a v))
    have h1 := ih (u ++ v) (pre ++ [a]) h' (List.pairwise_cons.mp hs).2 hs2 (by simpa using hp)
    rw [front u v pre a hu (((List.Perm.refl pre).append h).symm.trans hp)]
    simpa using h1

/-! ### The graph of Q-IDFERM -/

/-- **[GE.E11v] The graph of Q-IDFERM** at one flavour: vertices target, left photon, right photon,
left and right
quark-gluon vertex; target half-edges `0` (quark to the left photon), `1` (quark to the left gluon
vertex), `2` (from the right gluon vertex), `3` (from the right photon). -/
def idFermGraph : CutGraph 1 where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 4, 4, 3, 3, 2, 2, 3, 4]
      kind := ![.target, .current 0, .current 0, .qqg 0, .qqg 0]
      pair := ![4, 8, 7, 11, 0, 6, 5, 2, 1, 10, 9, 3, 13, 12]
      pair_invol := by decide
      field := ![.quark 0, .quark 0, .antiquark 0, .antiquark 0, .antiquark 0, .quark 0,
        .antiquark 0, .quark 0, .antiquark 0, .quark 0, .antiquark 0, .quark 0, .gluon, .gluon] }
  side := ![true, true, false, true, false]

/-- **[GE.E11v1]** The exchange of the two left target half-edges of [GE.E11v], a relabelling of
the graph. -/
def idFermSwap : CutGraph 1 :=
  idFermGraph.relabel (Equiv.refl (Fin 5)) (Equiv.swap (0 : Fin 14) (1 : Fin 14))

/-- **[GE.E11v2]** The slot order [GE.E11] of a target with three or more legs whose half-edges are
already
sorted. -/
theorem targetFactorEdges_of_sorted (t : Term Γ) (vT : Fin Γ.g.nV) (hl : 3 ≤ (hList Γ vT).length)
    (hs : (hList Γ vT).Pairwise fun a b => targetLegOrderKey (Γ := Γ) a ≤ targetLegOrderKey b) :
    targetFactorEdges t vT = hList Γ vT := by
  simp only [targetFactorEdges, hl, ite_true]
  exact List.mergeSort_of_pairwise (hs.imp fun h => decide_eq_true h)

/-- **[GE.E11v3]** The two chains of [GE.E11v] cross once. -/
theorem idFermGraph_crossings :
    chainCrossings (hList idFermGraph (0 : Fin 5)) (legChains (Γ := idFermGraph) (0 : Fin 5)) = 1 := by
  decide

/-- **[GE.E11v4]** After the exchange of the labels of the two left legs the chains do not cross. -/
theorem idFermSwap_crossings :
    chainCrossings (hList idFermSwap (0 : Fin 5)) (legChains (Γ := idFermSwap) (0 : Fin 5)) = 0 := by
  decide

/-- **[GE.E11v5] The sign flips:** the ordering sign is `−1` for every term of the graph of
Q-IDFERM and `+1` for
every term of its relabelling. -/
theorem idFerm_sign_flips (t : Term idFermGraph) (t' : Term idFermSwap) :
    fermionOrderSign t (0 : Fin 5) = -1 ∧ fermionOrderSign t' (0 : Fin 5) = 1 := by
  constructor
  · unfold fermionOrderSign
    rw [targetFactorEdges_of_sorted t (0 : Fin 5) (by decide) (by decide), idFermGraph_crossings,
      pow_one]
  · unfold fermionOrderSign
    rw [targetFactorEdges_of_sorted t' (0 : Fin 5) (by decide) (by decide), idFermSwap_crossings,
      pow_zero]

end DISFact.GE
