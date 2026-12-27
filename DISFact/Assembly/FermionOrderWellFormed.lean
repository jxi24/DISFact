import DISFact.Assembly.FermionOrderRelabel

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### The open chains cover the quark legs of well-formed graphs -/

/-- **[GE.E11h3]** What a step to a unique next half-edge says. -/
theorem signNext_spec {h h' : Fin Γ.g.nH} (e : signNext h = some h') :
    (∃ f, Γ.g.field h = .quark f ∧ Γ.g.field h' = .quark f) ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target ∧ Γ.g.kind (Γ.g.vtx h') ≠ .target ∧
      (if isPdfOp (Γ.g.vtx (Γ.g.pair h)) then
        isPdfOp (Γ.g.vtx h') = true ∧ Γ.g.vtx h' ≠ Γ.g.vtx (Γ.g.pair h)
      else Γ.g.vtx h' = Γ.g.vtx (Γ.g.pair h)) := by
  have hs := (List.mem_filter.mp (mem_of_uniqElem e)).2
  simp only [signStep, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  refine ⟨?_, h1, ?_, ?_⟩
  · cases hf : Γ.g.field h with
    | quark f => exact ⟨f, rfl, h4.trans hf⟩
    | _ => simp [hf] at h2
  · split at h3
    · intro ht
      simp [isPdfOp, ht] at h3
    · rwa [beq_iff_eq.mp h3]
  · split at h3 <;> rename_i ho
    · simpa [ho] using h3
    · simpa [ho] using h3

/-- **[GE.E11h4]** The next half-edge from a unique candidate. -/
theorem signNext_eq_some {h h' : Fin Γ.g.nH} {f : Fin nf} (hf : Γ.g.field h = .quark f)
    (hf' : Γ.g.field h' = .quark f) (ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target)
    (hv : if isPdfOp (Γ.g.vtx (Γ.g.pair h)) then
        isPdfOp (Γ.g.vtx h') = true ∧ Γ.g.vtx h' ≠ Γ.g.vtx (Γ.g.pair h)
      else Γ.g.vtx h' = Γ.g.vtx (Γ.g.pair h))
    (hu : ∀ x, Γ.g.field x = .quark f → (if isPdfOp (Γ.g.vtx (Γ.g.pair h)) then
        isPdfOp (Γ.g.vtx x) = true ∧ Γ.g.vtx x ≠ Γ.g.vtx (Γ.g.pair h)
      else Γ.g.vtx x = Γ.g.vtx (Γ.g.pair h)) → x = h') : signNext h = some h' := by
  have hs : ∀ x, signStep h x = true ↔ Γ.g.field x = .quark f ∧
      (if isPdfOp (Γ.g.vtx (Γ.g.pair h)) then
        isPdfOp (Γ.g.vtx x) = true ∧ Γ.g.vtx x ≠ Γ.g.vtx (Γ.g.pair h)
      else Γ.g.vtx x = Γ.g.vtx (Γ.g.pair h)) := fun x => by
    simp only [signStep, hf, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    split <;> simp [ht, and_comm]
  have hp : ((List.finRange Γ.g.nH).filter (signStep h)).Perm [h'] := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr fun x => ?_
    rw [List.mem_filter, hs, List.mem_singleton]
    exact ⟨fun hx => hu x hx.2.1 hx.2.2, fun hx => hx ▸ ⟨List.mem_finRange _, hf', hv⟩⟩
  rw [signNext, uniqElem_perm hp]
  rfl

/-- **[GE.E11p]** The half-edge after exactly `n` steps, if the chain is that long. -/
def signIter : ℕ → Fin Γ.g.nH → Option (Fin Γ.g.nH)
  | 0, h => some h
  | n + 1, h => (signNext h).bind (signIter n)

/-- **[GE.E11p1]** The last step taken last. -/
theorem signIter_succ (n : ℕ) (h : Fin Γ.g.nH) :
    signIter (n + 1) h = (signIter n h).bind signNext := by
  induction n generalizing h with
  | zero => cases e : signNext h <;> simp [signIter, e]
  | succ n ih =>
    rw [signIter]
    cases e : signNext h with
    | none => simp [signIter, e]
    | some h' => simp only [signIter, e, Option.bind_some] at ih ⊢; exact ih h'

/-- **[GE.E11p2]** The chain end is reached after some number of steps, and the chain stops there
unless
the steps ran out. -/
theorem signEnd_spec (n : ℕ) (h : Fin Γ.g.nH) :
    (∃ m, signIter m h = some (signEnd n h)) ∧
      (signIter n h = none → signNext (signEnd n h) = none) := by
  induction n generalizing h with
  | zero => exact ⟨⟨0, rfl⟩, fun h => by simp [signIter] at h⟩
  | succ n ih =>
    cases e : signNext h with
    | none => exact ⟨⟨0, by simp [signIter, signEnd, e]⟩, fun _ => by simp [signEnd, e]⟩
    | some h' =>
      obtain ⟨⟨m, hm⟩, h2⟩ := ih h'
      exact ⟨⟨m + 1, by simp [signIter, signEnd, e, hm]⟩, fun hn => by
        simp only [signIter, signEnd, e, Option.bind_some] at hn ⊢; exact h2 hn⟩

/-- **[GE.E11s2] Chains cover the quark legs** when every quark line ending off the target has a
next line, every
quark line starting off the target has a previous one, and steps are injective. -/
theorem legChainsComplete_of_steps {vT : Fin Γ.g.nV} (hT : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hd : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hnext : ∀ h f, Γ.g.field h = .quark f → Γ.g.vtx (Γ.g.pair h) ≠ vT → ∃ h', signNext h = some h')
    (hinj : ∀ h₁ h₂ h' : Fin Γ.g.nH, signNext h₁ = some h' → signNext h₂ = some h' → h₁ = h₂)
    (hpred : ∀ h' f, Γ.g.field h' = .quark f → Γ.g.vtx h' ≠ vT → ∃ h, signNext h = some h') :
    LegChainsComplete vT := by
  classical
  have pinj : Function.Injective Γ.g.pair := fun a b h => by
    rw [← Γ.g.pair_invol a, h, Γ.g.pair_invol]
  -- injectivity of the iterates on starts at the target
  have itInj : ∀ n m (s u x : Fin Γ.g.nH), Γ.g.vtx s = vT → Γ.g.vtx u = vT →
      signIter n s = some x → signIter m u = some x → n = m ∧ s = u := by
    intro n
    induction n with
    | zero =>
      intro m s u x hs hu h1 h2
      cases m with
      | zero => exact ⟨rfl, by simp only [signIter, Option.some.injEq] at h1 h2; rw [h1, h2]⟩
      | succ m =>
        rw [signIter_succ] at h2
        obtain ⟨y, _, hy⟩ := Option.bind_eq_some_iff.mp h2
        simp only [signIter, Option.some.injEq] at h1
        exact absurd ((hT _).mpr (h1 ▸ hs)) (signNext_spec hy).2.2.1
    | succ n ih =>
      intro m s u x hs hu h1 h2
      rw [signIter_succ] at h1
      obtain ⟨y, hy1, hy⟩ := Option.bind_eq_some_iff.mp h1
      cases m with
      | zero =>
        simp only [signIter, Option.some.injEq] at h2
        exact absurd ((hT _).mpr (h2 ▸ hu)) (signNext_spec hy).2.2.1
      | succ m =>
        rw [signIter_succ] at h2
        obtain ⟨z, hz1, hz⟩ := Option.bind_eq_some_iff.mp h2
        obtain ⟨e1, e2⟩ := ih m s u y hs hu hy1 (hinj _ _ _ hz hy ▸ hz1)
        exact ⟨congrArg _ e1, e2⟩
  have stop : ∀ s, Γ.g.vtx s = vT → signIter Γ.g.nH s = none := by
    intro s hs
    by_contra hne
    have all : ∀ k, k ≤ Γ.g.nH → ∃ x, signIter k s = some x := by
      intro k hk
      by_contra hk'
      have h0 : signIter k s = none := Option.eq_none_iff_forall_ne_some.mpr fun x hx => hk' ⟨x, hx⟩
      have : ∀ j, signIter (k + j) s = none := fun j => by
        induction j with
        | zero => exact h0
        | succ j ih => rw [← add_assoc, signIter_succ, ih]; rfl
      exact hne (by have := this (Γ.g.nH - k); rwa [Nat.add_sub_cancel' hk] at this)
    choose g hg using all
    have hi : Function.Injective fun k : Fin (Γ.g.nH + 1) => g k (Nat.lt_succ_iff.mp k.2) :=
      fun a b hab => Fin.ext (itInj _ _ s s _ hs hs (hg a _) (by
        have h := hg b (Nat.lt_succ_iff.mp b.2)
        dsimp only at hab
        rwa [← hab] at h)).1
    have := Fintype.card_le_of_injective _ hi
    simp at this
  have iterQ : ∀ n s x f, Γ.g.field s = .quark f → signIter n s = some x →
      Γ.g.field x = .quark f := by
    intro n
    induction n with
    | zero => intro s x f hf h; simp only [signIter, Option.some.injEq] at h; exact h ▸ hf
    | succ n ih =>
      intro s x f hf h
      rw [signIter_succ] at h
      obtain ⟨y, hy1, hy⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨g, g1, g2⟩, _⟩ := signNext_spec hy
      have := ih s y f hf hy1
      rw [g1] at this
      rw [g2, this]
  let Q : Finset (Fin Γ.g.nH) := Finset.univ.filter fun h => ∃ f, Γ.g.field h = .quark f
  let S := Q.filter fun h => Γ.g.vtx h = vT
  let E := Q.filter fun h => Γ.g.vtx (Γ.g.pair h) = vT
  have endE : ∀ s ∈ S, signEnd Γ.g.nH s ∈ E := by
    intro s hs
    obtain ⟨hq, hv⟩ := Finset.mem_filter.mp hs
    obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨⟨m, hm⟩, h2⟩ := signEnd_spec Γ.g.nH s
    have hfe := iterQ m s _ f hf hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hfe⟩, ?_⟩
    by_contra hne
    obtain ⟨h', hh⟩ := hnext _ f hfe hne
    rw [h2 (stop s hv)] at hh
    cases hh
  have endInj : ∀ s ∈ S, ∀ u ∈ S, signEnd Γ.g.nH s = signEnd Γ.g.nH u → s = u := by
    intro s hs u hu h
    obtain ⟨m, hm⟩ := (signEnd_spec Γ.g.nH s).1
    obtain ⟨m', hm'⟩ := (signEnd_spec Γ.g.nH u).1
    exact (itInj m m' s u _ (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hu).2 hm
      (h ▸ hm')).2
  have card : E.card ≤ S.card := by
    have h1 : (Q.filter fun h => ¬ Γ.g.vtx h = vT).card ≤
        (Q.filter fun h => ¬ Γ.g.vtx (Γ.g.pair h) = vT).card := by
      have hp : ∀ h' ∈ Q.filter (fun h => ¬ Γ.g.vtx h = vT), ∃ h, signNext h = some h' :=
        fun h' hh => by
          obtain ⟨hq, hv⟩ := Finset.mem_filter.mp hh
          obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hq).2
          exact hpred h' f hf hv
      choose g hg using hp
      refine Finset.card_le_card_of_injOn (fun h' => if hh : h' ∈ Q.filter
        (fun h => ¬ Γ.g.vtx h = vT) then g h' hh else h') (fun h' hh => ?_) fun a ha b hb hab => ?_
      · have hh' := Finset.mem_coe.mp hh
        simp only [dite_eq_left hh']
        obtain ⟨⟨f, h1, _⟩, h2, _⟩ := signNext_spec (hg h' hh')
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, f, h1⟩, fun h => h2 ((hT _).mpr h)⟩)
      · have ha' := Finset.mem_coe.mp ha
        have hb' := Finset.mem_coe.mp hb
        simp only [dite_eq_left ha', dite_eq_left hb'] at hab
        have h := hg a ha'
        rw [hab, hg b hb'] at h
        exact (Option.some.inj h).symm
    have h2 := Finset.card_filter_add_card_filter_not (s := Q) (fun h => Γ.g.vtx h = vT)
    have h3 := Finset.card_filter_add_card_filter_not (s := Q) (fun h => Γ.g.vtx (Γ.g.pair h) = vT)
    simp only [S, E]
    omega
  have mem : ∀ s ∈ S, (s, Γ.g.pair (signEnd Γ.g.nH s)) ∈ legChains vT := fun s hs =>
    mem_legChains.mpr ⟨⟨(Finset.mem_filter.mp hs).2,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2⟩, rfl,
      (Finset.mem_filter.mp (endE s hs)).2⟩
  have memS : ∀ c ∈ legChains vT, c.1 ∈ S := fun c hc => by
    obtain ⟨⟨h1, h2⟩, _⟩ := mem_legChains.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, h1⟩
  have himg : S.image (signEnd Γ.g.nH) = E :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr endE)
      (card.trans_eq (Finset.card_image_of_injOn fun a ha b hb h => endInj a ha b hb h).symm)
  refine ⟨fun h f hv hf => ⟨_, mem h ?_, rfl⟩, fun h f hv hf => ?_, fun c hc c' hc' h => ?_,
    fun c hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf⟩, hv⟩
  · have hE : Γ.g.pair h ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, f, by rw [hd, hf]; rfl⟩, by rw [Γ.g.pair_invol]; exact hv⟩
    rw [← himg] at hE
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hE
    exact ⟨_, mem s hs, by simp only [he, Γ.g.pair_invol]⟩
  · have e1 := (mem_legChains.mp hc).2.1
    have e2 := (mem_legChains.mp hc').2.1
    exact Prod.ext (endInj _ (memS c hc) _ (memS c' hc') (pinj (e1.symm.trans (h.trans e2)))) h
  · obtain ⟨f, hf⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (endE _ (memS c hc))).1).2
    exact ⟨f, by rw [(mem_legChains.mp hc).2.1, hd, hf]; rfl⟩

/-- **[GE.E11s3]** Off the target and the PDF operators, a vertex of a well-formed graph has as
many outgoing
quark as antiquark half-edges of each flavour, at most one. -/
theorem quark_slots_of_wellFormed (hw : Γ.g.WellFormed) {v : Fin Γ.g.nV}
    (ht : Γ.g.kind v ≠ .target) (ho : isPdfOp v = false) (f : Fin nf) :
    (Finset.univ.filter fun h => Γ.g.vtx h = v ∧ Γ.g.field h = .quark f).card =
        (Finset.univ.filter fun h => Γ.g.vtx h = v ∧ Γ.g.field h = .antiquark f).card ∧
      (Finset.univ.filter fun h => Γ.g.vtx h = v ∧ Γ.g.field h = .quark f).card ≤ 1 := by
  classical
  have hc : ∀ x, (Finset.univ.filter fun h => Γ.g.vtx h = v ∧ Γ.g.field h = x).card =
      ((Γ.g.halfEdgesAt v).val.map Γ.g.field).count x := fun x => by
    rw [Multiset.count_map, ← Finset.filter_filter]
    change Multiset.card (Multiset.filter (fun h => Γ.g.field h = x) (Γ.g.halfEdgesAt v).val) = _
    exact congrArg Multiset.card (Multiset.filter_congr fun h _ => ⟨Eq.symm, Eq.symm⟩)
  have hsig := hw.signature v
  rw [hc, hc]
  generalize (Γ.g.halfEdgesAt v).val.map Γ.g.field = M at *
  unfold isPdfOp at ho
  cases hk : Γ.g.kind v <;> simp only [hk, ne_eq, not_true_eq_false, reduceCtorEq] at ht ho <;>
    (rcases hsig _ (by rw [hk]; rfl) with h | ⟨a, ha, _⟩
     · subst h
       simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
         FieldKind.quark.injEq, FieldKind.antiquark.injEq, reduceCtorEq, ite_false]
       first | (split_ifs <;> simp) | simp
     · rw [hk] at ha; cases ha)

/-- **[GE.E11s4] Chains cover the quark legs of a well-formed graph** with one target, if every
parton
half-edge at a PDF operator has a unique partner, of the dual species, at the other operators (void
without
operators). -/
theorem legChainsComplete_of_wellFormed (hw : Γ.g.WellFormed) {vT : Fin Γ.g.nV}
    (hT : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hop : ∀ e, isPdfOp (Γ.g.vtx e) = true → Γ.g.field e ≠ .eikonal →
      ∃ g, (isPdfOp (Γ.g.vtx g) = true ∧ Γ.g.vtx g ≠ Γ.g.vtx e) ∧ Γ.g.field g = (Γ.g.field e).dual ∧
        ∀ x, isPdfOp (Γ.g.vtx x) = true → Γ.g.vtx x ≠ Γ.g.vtx e → Γ.g.field x ≠ .eikonal → x = g) :
    LegChainsComplete vT := by
  classical
  have pinv := Γ.g.pair_invol
  have one : ∀ (x : FieldKind nf) v, (Finset.univ.filter fun h => Γ.g.vtx h = v ∧
      Γ.g.field h = x).card ≤ 1 → ∀ a b, Γ.g.vtx a = v → Γ.g.field a = x → Γ.g.vtx b = v →
      Γ.g.field b = x → a = b := fun x v h a b a1 a2 b1 b2 =>
    Finset.card_le_one.mp h a (by simp [a1, a2]) b (by simp [b1, b2])
  have ex : ∀ (x : FieldKind nf) v, 0 < (Finset.univ.filter fun h => Γ.g.vtx h = v ∧
      Γ.g.field h = x).card → ∃ a, Γ.g.vtx a = v ∧ Γ.g.field a = x := fun x v h => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  have pos : ∀ (x : FieldKind nf) v a, Γ.g.vtx a = v → Γ.g.field a = x →
      0 < (Finset.univ.filter fun h => Γ.g.vtx h = v ∧ Γ.g.field h = x).card :=
    fun x v a h1 h2 => Finset.card_pos.mpr ⟨a, by simp [h1, h2]⟩
  refine legChainsComplete_of_steps hT hw.dual ?_ ?_ ?_
  · intro h f hf hv
    have ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := fun e => hv ((hT _).mp e)
    have hp : Γ.g.field (Γ.g.pair h) = .antiquark f := by rw [hw.dual, hf]; rfl
    cases ho : isPdfOp (Γ.g.vtx (Γ.g.pair h)) with
    | true =>
      obtain ⟨g, g1, g2, g3⟩ := hop _ ho (by simp [hp])
      rw [hp] at g2
      exact ⟨g, signNext_eq_some hf g2 ht (by simpa [ho] using g1) fun x hx hx' => by
        rw [ite_eq_left ho] at hx'
        exact g3 x hx'.1 hx'.2 (by simp [hx])⟩
    | false =>
      obtain ⟨c1, c2⟩ := quark_slots_of_wellFormed hw ht ho f
      obtain ⟨g, g1, g2⟩ := ex (.quark f) _ (c1 ▸ pos _ _ _ rfl hp)
      exact ⟨g, signNext_eq_some hf g2 ht (by simpa [ho] using g1) fun x hx hx' =>
        one _ _ c2 x g (by simpa [ho] using hx') hx g1 g2⟩
  · intro h₁ h₂ h' e₁ e₂
    obtain ⟨⟨f, f1, f2⟩, t1, _, v1⟩ := signNext_spec e₁
    obtain ⟨⟨g, g1, g2⟩, _, _, v2⟩ := signNext_spec e₂
    obtain rfl : f = g := by rw [f2] at g2; exact FieldKind.quark.inj g2
    have p1 : Γ.g.field (Γ.g.pair h₁) = .antiquark f := by rw [hw.dual, f1]; rfl
    have p2 : Γ.g.field (Γ.g.pair h₂) = .antiquark f := by rw [hw.dual, g1]; rfl
    suffices h : Γ.g.pair h₁ = Γ.g.pair h₂ by rw [← pinv h₁, h, pinv]
    cases o1 : isPdfOp (Γ.g.vtx (Γ.g.pair h₁)) <;> cases o2 : isPdfOp (Γ.g.vtx (Γ.g.pair h₂)) <;>
      simp only [o1, o2, ite_true, ite_false, Bool.false_eq_true] at v1 v2
    · obtain ⟨c1, c2⟩ := quark_slots_of_wellFormed hw t1 o1 f
      exact one _ _ (c1 ▸ c2) _ _ rfl p1 (v2.symm.trans v1) p2
    · rw [v1, o1] at v2; exact absurd v2.1 (by simp)
    · rw [v2, o2] at v1; exact absurd v1.1 (by simp)
    · obtain ⟨g, _, _, g3⟩ := hop h' v1.1 (by simp [f2])
      exact (g3 _ o1 v1.2.symm (by simp [p1])).trans (g3 _ o2 v2.2.symm (by simp [p2])).symm
  · intro h' f hf hv
    have ht : Γ.g.kind (Γ.g.vtx h') ≠ .target := fun e => hv ((hT _).mp e)
    cases ho : isPdfOp (Γ.g.vtx h') with
    | true =>
      obtain ⟨g, g1, g2, _⟩ := hop h' ho (by simp [hf])
      rw [hf] at g2
      obtain ⟨k, _, _, k3⟩ := hop g g1.1 (by simp [g2, FieldKind.dual])
      have hg : isPdfOp (Γ.g.vtx (Γ.g.pair (Γ.g.pair g))) = true := by rw [pinv]; exact g1.1
      refine ⟨Γ.g.pair g, signNext_eq_some (f := f) (by rw [hw.dual, g2]; rfl) hf ?_ ?_ ?_⟩
      · rw [pinv]; intro e; have := g1.1; simp [isPdfOp, e] at this
      · rw [ite_eq_left hg, pinv]; exact ⟨ho, g1.2.symm⟩
      · intro x hx hx'
        rw [ite_eq_left hg, pinv] at hx'
        exact (k3 x hx'.1 hx'.2 (by simp [hx])).trans (k3 h' ho g1.2.symm (by simp [hf])).symm
    | false =>
      obtain ⟨c1, c2⟩ := quark_slots_of_wellFormed hw ht ho f
      obtain ⟨g, g1, g2⟩ := ex (.antiquark f) _ (c1 ▸ pos _ _ _ rfl hf)
      have hg : ¬ isPdfOp (Γ.g.vtx (Γ.g.pair (Γ.g.pair g))) = true := by rw [pinv, g1, ho]; simp
      refine ⟨Γ.g.pair g, signNext_eq_some (f := f) (by rw [hw.dual, g2]; rfl) hf ?_ ?_ ?_⟩
      · rw [pinv, g1]; exact ht
      · rw [ite_eq_right hg, pinv, g1]
      · intro x hx hx'
        rw [ite_eq_right hg, pinv, g1] at hx'
        exact one _ _ c2 x h' hx' hx rfl hf

/-- **[GE.E11s5]** The chains cover the quark legs of every graph with the clauses [G.20d] of a DIS
graph. -/
theorem legChainsComplete_of_isDISBase (h : Γ.IsDISBase) {vT : Fin Γ.g.nV}
    (hT : Γ.g.kind vT = .target) : LegChainsComplete vT := by
  refine legChainsComplete_of_wellFormed h.wf (fun v => ⟨fun hv => ?_, fun hv => hv ▸ hT⟩) ?_
  · exact Finset.card_le_one.mp h.one_target.le v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) vT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  · intro e he
    unfold isPdfOp at he
    split at he
    · rename_i a ha; exact absurd ha (h.no_pdfOp _ a)
    · cases he

/-- **[GE.E11s6]** The chains cover the quark legs of every PDF graph [G.21]. -/
theorem legChainsComplete_of_isPDF {a : Parton nf} (h : Γ.IsPDF a) {vT : Fin Γ.g.nV}
    (hT : Γ.g.kind vT = .target) : LegChainsComplete vT := by
  classical
  refine legChainsComplete_of_wellFormed h.wf (fun v => ⟨fun hv => ?_, fun hv => hv ▸ hT⟩) ?_
  · exact Finset.card_le_one.mp h.one_target.le v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) vT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  obtain ⟨v, w, hvw, kv, kw, sv, sw, hall⟩ := h.ops
  have isop : ∀ u, isPdfOp u = true ↔ u = v ∨ u = w := fun u => by
    constructor
    · intro hu
      unfold isPdfOp at hu
      split at hu
      · rename_i b hb; exact hall u b hb
      · cases hu
    · rintro (rfl | rfl) <;> simp [isPdfOp, kv, kw]
  have one : ∀ u, Γ.g.kind u = .pdfOp a → ∃ g, Γ.g.vtx g = u ∧ Γ.g.field g ≠ .eikonal ∧
      ∀ x, Γ.g.vtx x = u → Γ.g.field x ≠ .eikonal → x = g := fun u hu => by
    have hc : (Finset.univ.filter fun h => Γ.g.vtx h = u ∧ Γ.g.field h ≠ .eikonal).card = 1 := by
      have e : (Finset.univ.filter fun h => Γ.g.vtx h = u ∧ Γ.g.field h ≠ .eikonal).card =
          ((Γ.g.halfEdgesAt u).val.map Γ.g.field).countP (· ≠ .eikonal) := by
        rw [Multiset.countP_map, ← Finset.filter_filter]; rfl
      rw [e]
      obtain ⟨s, hs⟩ : ∃ s, (Γ.g.kind u).signature = some s := by rw [hu]; cases a <;> exact ⟨_, rfl⟩
      rcases h.wf.signature u s hs with h1 | ⟨b, hb, h1⟩
      · rw [h1]; rw [hu] at hs
        cases a <;> (cases hs; simp [Multiset.insert_eq_cons, Multiset.countP_cons,
          ← Multiset.cons_zero])
      · rw [h1]
        cases b <;> simp [Multiset.insert_eq_cons, Multiset.countP_cons, ← Multiset.cons_zero,
          Parton.toField, FieldKind.dual]
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
    have hm : ∀ x, x ∈ (Finset.univ.filter fun h => Γ.g.vtx h = u ∧ Γ.g.field h ≠ .eikonal) ↔
        x = g := fun x => by rw [hg, Finset.mem_singleton]
    obtain ⟨g1, g2⟩ := (Finset.mem_filter.mp ((hm g).mpr rfl)).2
    exact ⟨g, g1, g2, fun x h1 h2 => (hm x).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)⟩
  have dd : ∀ x : FieldKind nf, x.dual.dual = x := fun x => by cases x <;> rfl
  intro e he hne
  rcases (isop _).mp he with h1 | h1
  · obtain ⟨g, g1, g2, g3⟩ := one w kw
    refine ⟨g, ⟨(isop _).mpr (.inr g1), by rw [g1, h1]; exact hvw.symm⟩, ?_, fun x hx hx' hx2 =>
      g3 x (((isop _).mp hx).resolve_left fun h => hx' (h.trans h1.symm)) hx2⟩
    rw [h.op_orient g (g1 ▸ kw) g2, h.op_orient e (h1 ▸ kv) hne, g1, h1, sv, sw]
    simp [dd]
  · obtain ⟨g, g1, g2, g3⟩ := one v kv
    refine ⟨g, ⟨(isop _).mpr (.inl g1), by rw [g1, h1]; exact hvw⟩, ?_, fun x hx hx' hx2 =>
      g3 x (((isop _).mp hx).resolve_right fun h => hx' (h.trans h1.symm)) hx2⟩
    rw [h.op_orient g (g1 ▸ kv) g2, h.op_orient e (h1 ▸ kw) hne, g1, h1, sv, sw]
    simp

/-- **[GE.E11u1]** [GE.E11u] for DIS graphs: the target factor does not depend on the labelling. -/
theorem targetFactor_unrelabel_of_isDISBase (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (h : Γ.IsDISBase) {vT : Fin Γ.g.nV}
    (hT : Γ.g.kind vT = .target) (hlen : 3 ≤ (hList Γ vT).length) :
    targetFactor (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (σV vT) = targetFactor (Term.base k R.unrelabel) σ L vT :=
  targetFactor_unrelabel_of_complete σV σH k R σ L vT hlen (legChainsComplete_of_isDISBase h hT)

/-- **[GE.E11u2]** [GE.E11u] for PDF graphs: the target factor does not depend on the labelling. -/
theorem targetFactor_unrelabel_of_isPDF {a : Parton nf} (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (σ : Assign Γ) (L : FullLoop (Γ.relabel σV σH)) (h : Γ.IsPDF a) {vT : Fin Γ.g.nV}
    (hT : Γ.g.kind vT = .target) (hlen : 3 ≤ (hList Γ vT).length) :
    targetFactor (Term.base k R) (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L
        (σV vT) = targetFactor (Term.base k R.unrelabel) σ L vT :=
  targetFactor_unrelabel_of_complete σV σH k R σ L vT hlen (legChainsComplete_of_isPDF h hT)

end DISFact.GE
