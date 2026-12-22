import DISFact.Graphs.BridgeGggFour

/-!
# The shape of a one-`ggg` chain from `IsDIS` (B85 (A), [GE.15.g10])

The combinatorial hypothesis `GggShape` [GE.15.g6] of the `d = 4` bridge [GE.15.g8] follows from
`Γ.IsDIS` and `openChainG t = some hs` [GE.E24g1], when there is no counterterm vertex, one
three-gluon vertex and one inner gluon line.
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

/-- **[GE.15.g10]** The conditions of [GE.E24g1], as propositions. -/
theorem openChainG_facts {t : Term Γ} {hs : List (Fin Γ.g.nH)} (hoc : openChainG t = some hs) :
    ∃ h0, hs = h0 :: walkQuark Γ.g.nH h0 ∧ Γ.g.kind (Γ.g.vtx h0) = .target ∧
      (∃ f, Γ.g.field h0 = .quark f) ∧
      ((hList Γ (Γ.g.vtx h0)).filter fun h => (Γ.g.field h).quarkLike).length = 2 ∧
      (∀ h, Γ.g.vtx h = Γ.g.vtx h0 → (Γ.g.field h).quarkLike = true ∨ Γ.g.field h = .gluon) ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair ((walkQuark Γ.g.nH h0).getLastD h0))) = .target ∧
      (∃ v, Γ.g.kind v = .ggg) ∧
      ∀ v, Γ.g.kind v ≠ .target →
        ((∃ q ∈ walkQuark Γ.g.nH h0, Γ.g.vtx q = v) ∧
          ((∃ f, Γ.g.kind v = .current f ∨ Γ.g.kind v = .qqg f) ∨ (Γ.g.kind v).ctOrder ≠ none)) ∨
        gggTargetFed (fun w => (walkQuark Γ.g.nH h0).any fun h => Γ.g.vtx h == w) v = true := by
  unfold openChainG at hoc
  split at hoc
  · exact absurd hoc (by simp)
  rename_i vT hvT
  split at hoc
  · exact absurd hoc (by simp)
  rename_i h0 hh0
  dsimp only at hoc
  split_ifs at hoc with hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨h2, hall⟩, -⟩, -⟩, hlast⟩, hany⟩, hv⟩ := hc
  have hkT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  have hv0 : Γ.g.vtx h0 = vT := by simpa [hList] using List.mem_of_find?_eq_some hh0
  subst hv0
  have hql : (fun h => (Γ.g.field h).quarkLike) = fun h : Fin Γ.g.nH =>
      match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false := by
    funext h
    cases Γ.g.field h <;> rfl
  refine ⟨h0, (Option.some.inj hoc).symm, hkT, ?_, ?_, fun h hh => ?_, ?_, ?_, fun v hvt => ?_⟩
  · have := List.find?_some hh0
    cases hf : Γ.g.field h0 <;> simp [hf] at this
    exact ⟨_, rfl⟩
  · rw [hql]
    exact beq_iff_eq.1 h2
  · have := List.all_eq_true.1 hall h (by simp [hList, hh])
    cases hf : Γ.g.field h <;> simp [hf, FieldKind.quarkLike] at this ⊢
  · rw [List.getLast?_cons] at hlast
    rw [List.getLastD_eq_getLast?]
    exact beq_iff_eq.1 hlast
  · obtain ⟨v, -, h⟩ := List.any_eq_true.1 hany
    exact ⟨v, beq_iff_eq.1 h⟩
  · have h := List.all_eq_true.1 hv v (List.mem_finRange v)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.tail_cons] at h
    rcases h with (h | ⟨h, h'⟩) | h
    · exact absurd h hvt
    · refine Or.inl ⟨by simpa using h, ?_⟩
      cases hk : Γ.g.kind v <;> simp [hk, VertexKind.ctOrder] at h' ⊢
    · exact Or.inr h

/-- **[GE.15.g10]** Quark slots of a `current f` or `qqg f` vertex (as [R.15c.1.h247], without a
bound on the order); its other half-edges are gluons of a `qqg` vertex. -/
theorem quark_slots_of_kind (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {f : Fin nf}
    (hc : Γ.g.kind v = .current f ∨ Γ.g.kind v = .qqg f) :
    (∀ h k g, Γ.g.vtx h = v → Γ.g.vtx k = v → Γ.g.field h = .quark g →
        (∃ g', Γ.g.field k = .quark g') → g = f ∧ h = k) ∧
      (∀ h k g, Γ.g.vtx h = v → Γ.g.vtx k = v → Γ.g.field h = .antiquark g →
        (∃ g', Γ.g.field k = .antiquark g') → g = f ∧ h = k) ∧
      ∀ h, Γ.g.vtx h = v → (Γ.g.field h).quarkLike = true ∨
        Γ.g.field h = .gluon ∧ Γ.g.kind v = .qqg f := by
  have key : ((Γ.g.halfEdgesAt v).val.map Γ.g.field).Nodup ∧ ∀ h, Γ.g.vtx h = v →
      Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f ∨
        Γ.g.field h = .gluon ∧ Γ.g.kind v = .qqg f := by
    rcases hc with hc | hc <;>
    · rcases hD.wf.signature v _ (by rw [hc]; rfl) with hs | ⟨b, h, _⟩
      · refine ⟨by rw [hs]; simp, fun h hh => ?_⟩
        have hf := Multiset.mem_map_of_mem Γ.g.field
          (show h ∈ (Γ.g.halfEdgesAt v).val by simp [FGraph.halfEdgesAt, hh])
        rw [hs] at hf
        simpa [hc] using hf
      · exact (hD.no_pdfOp _ _ h).elim
  have hinj := Multiset.inj_on_of_nodup_map key.1
  have hm (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = v) : h ∈ (Γ.g.halfEdgesAt v).val := by
    simp [FGraph.halfEdgesAt, hh]
  refine ⟨fun h k g hh hk hg ⟨g', hg'⟩ => ?_, fun h k g hh hk hg ⟨g', hg'⟩ => ?_, fun h hh => ?_⟩
  · have h1 := key.2 h hh
    have h2 := key.2 k hk
    simp only [hg, hg', FieldKind.quark.injEq, reduceCtorEq, false_and, or_false] at h1 h2
    exact ⟨h1, hinj h (hm h hh) k (hm k hk) (by rw [hg, hg', h1, h2])⟩
  · have h1 := key.2 h hh
    have h2 := key.2 k hk
    simp only [hg, hg', FieldKind.antiquark.injEq, reduceCtorEq, false_and, or_false,
      false_or] at h1 h2
    exact ⟨h1, hinj h (hm h hh) k (hm k hk) (by rw [hg, hg', h1, h2])⟩
  · rcases key.2 h hh with h | h | h
    · simp [h, FieldKind.quarkLike]
    · simp [h, FieldKind.quarkLike]
    · exact Or.inr h

/-- **[GE.15.g10]** Consecutive half-edges of a quark walk are walk steps. -/
theorem nextQuark_of_mem_zip (n : ℕ) (h : Fin Γ.g.nH) :
    ∀ x ∈ (h :: walkQuark n h).zip (walkQuark n h), nextQuark x.1 = some x.2 := by
  induction n generalizing h with
  | zero => simp [walkQuark]
  | succ n ih =>
    cases hs : nextQuark h with
    | none => simp [walkQuark, hs]
    | some k =>
      intro x hx
      simp only [walkQuark, hs, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs
      · exact ih k x hx

/-- **[GE.15.g10]** A quark walk with injective steps has no repeated edge if it does not return to
its start (as [R.15c.1.h196]). -/
theorem walkQuark_nodup_of_inj
    (hinj : ∀ h k q : Fin Γ.g.nH, nextQuark h = some q → nextQuark k = some q → h = k) (n : ℕ)
    {h : Fin Γ.g.nH} (hh : h ∉ walkQuark n h) : (h :: walkQuark n h).Nodup := by
  induction n generalizing h with
  | zero => simp [walkQuark]
  | succ n ih =>
    cases hs : nextQuark h with
    | none => simp [walkQuark, hs]
    | some k =>
      rw [walkQuark, hs] at hh ⊢
      refine List.nodup_cons.mpr ⟨hh, ih fun hk' => ?_⟩
      obtain ⟨p, hp, hps⟩ := walkQuark_exists_pred n hk'
      exact hh (hinj _ _ _ hps hs ▸ hp)

/-- **[GE.15.g10]** Three entries of which two pass a test: the index of the third. -/
theorem exists_third_of_filter {α : Type*} (p : α → Bool) (a b c : α)
    (h : ([a, b, c].filter p).length = 2) :
    ∃ j : Fin 3, p (![a, b, c] j) = false ∧ ∀ i, i ≠ j → p (![a, b, c] i) = true := by
  cases ha : p a <;> cases hb : p b <;> cases hc : p c <;> simp [List.filter, ha, hb, hc] at h
  · exact ⟨0, ha, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨1, hb, fun i hi => by fin_cases i <;> simp_all⟩
  · exact ⟨2, hc, fun i hi => by fin_cases i <;> simp_all⟩

/-- **[GE.15.g10]** Three distinct entries form an injective family. -/
theorem injective_of_nodup_three {α : Type*} {a b c : α} (h : [a, b, c].Nodup) :
    Function.Injective ![a, b, c] :=
  List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using h)

/-- **[GE.15.g10]** Quarks and antiquarks carry a spin label. -/
theorem isSpinful_of_quarkLike {f : FieldKind nf} (h : f.quarkLike = true) :
    isSpinful f = true := by
  cases f <;> first | rfl | simp [FieldKind.quarkLike] at h

/-- **[GE.15.g10]** Gluons carry a spin label. -/
theorem isSpinful_of_gluon {f : FieldKind nf} (h : f = .gluon) : isSpinful f = true := by
  subst h; rfl

/-- **[GE.15.g10]** Two half-edges with the same representative are equal or paired. -/
theorem eq_or_pair_of_min_eq {x y : Fin Γ.g.nH}
    (h : min x (Γ.g.pair x) = min y (Γ.g.pair y)) : x = y ∨ x = Γ.g.pair y := by
  rcases min_choice x (Γ.g.pair x) with h1 | h1 <;>
    rcases min_choice y (Γ.g.pair y) with h2 | h2 <;> rw [h1, h2] at h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr (by rw [← h, Γ.g.pair_invol])
  · exact Or.inl (by rw [← Γ.g.pair_invol x, h, Γ.g.pair_invol])

set_option maxHeartbeats 1000000 in
-- one combinatorial proof with all 30 fields of `GggShape`
/-- **[GE.15.g10] The shape [GE.15.g6] from `IsDIS`:** a DIS graph in the scope of [GE.E24g1] with no
counterterm vertex, one three-gluon vertex and one inner gluon line has the shape `GggShape`. -/
theorem exists_gggShape (hD : Γ.IsDIS) {t : Term Γ} {hs : List (Fin Γ.g.nH)}
    (hoc : openChainG t = some hs) (hct : ∀ v, (Γ.g.kind v).ctOrder = none)
    (hone : ∀ v w, Γ.g.kind v = .ggg → Γ.g.kind w = .ggg → v = w)
    (hin : (innerGluonReps (Γ := Γ)).length = 1) :
    ∃ h0 vT vG gV e tl hL hR, hs = h0 :: walkQuark Γ.g.nH h0 ∧
      GggShape Γ h0 vT vG gV e tl hL hR := by
  classical
  obtain ⟨h0, hhs, hT0, ⟨f0, hf0⟩, h2, hTf, hstop, ⟨vG, hvG⟩, hV⟩ := openChainG_facts hoc
  obtain ⟨vT', hT'⟩ := hD.exists_target
  have hT (v : Fin Γ.g.nV) (hv : Γ.g.kind v = .target) : v = Γ.g.vtx h0 :=
    ((hT' v).1 hv).trans ((hT' _).1 hT0).symm
  have hdual := hD.wf.dual
  have hinv := Γ.g.pair_invol
  set W := walkQuark Γ.g.nH h0 with hW
  -- vertices off the target
  have hfed (v : Fin Γ.g.nV) (h : gggTargetFed (fun w => W.any fun h => Γ.g.vtx h == w) v = true) :
      Γ.g.kind v = .ggg ∧ (hList Γ v).length = 3 ∧
      ((hList Γ v).filter fun h => Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target).length = 2 ∧
      ∀ h, Γ.g.vtx h = v → Γ.g.field h = .gluon ∧
        (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
          ∃ q ∈ W, Γ.g.vtx q = Γ.g.vtx (Γ.g.pair h)) := by
    simp only [gggTargetFed, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨h.1.1.1, h.1.1.2, h.1.2, fun k hk => ?_⟩
    have := List.all_eq_true.1 h.2 k (by simp [hList, hk])
    simpa using this
  have hK (v : Fin Γ.g.nV) (hv : Γ.g.kind v ≠ .target) :
      ((∃ q ∈ W, Γ.g.vtx q = v) ∧ ∃ f, Γ.g.kind v = .current f ∨ Γ.g.kind v = .qqg f) ∨
        (Γ.g.kind v = .ggg ∧ ∀ h, Γ.g.vtx h = v → Γ.g.field h = .gluon) := by
    rcases hV v hv with ⟨h1, h⟩ | h
    · exact Or.inl ⟨h1, h.resolve_right (fun h => h (hct v))⟩
    · exact Or.inr ⟨(hfed v h).1, fun k hk => ((hfed v h).2.2.2 k hk).1⟩
  have hQ (h : Fin Γ.g.nH) (hq : (Γ.g.field h).quarkLike = true)
      (hv : Γ.g.kind (Γ.g.vtx h) ≠ .target) : (∃ q ∈ W, Γ.g.vtx q = Γ.g.vtx h) ∧
        ∃ f, Γ.g.kind (Γ.g.vtx h) = .current f ∨ Γ.g.kind (Γ.g.vtx h) = .qqg f := by
    refine (hK _ hv).resolve_right fun h' => ?_
    simp [h'.2 h rfl, FieldKind.quarkLike] at hq
  -- steps of the walk
  have hN (p q : Fin Γ.g.nH) (hpq : nextQuark p = some q) : ∃ f, Γ.g.field p = .quark f ∧
      Γ.g.field q = .quark f ∧ Γ.g.vtx q = Γ.g.vtx (Γ.g.pair p) ∧
      Γ.g.kind (Γ.g.vtx q) ≠ .target ∧ findField Γ (Γ.g.vtx q) (.quark f) 0 = some q ∧
      findField Γ (Γ.g.vtx q) (.antiquark f) 0 = some (Γ.g.pair p) ∧
      (Γ.g.kind (Γ.g.vtx q) = .current f ∨ Γ.g.kind (Γ.g.vtx q) = .qqg f) := by
    obtain ⟨hv, f, hf⟩ := nextQuark_spec' p q hpq
    have hnt : Γ.g.kind (Γ.g.vtx (Γ.g.pair p)) ≠ .target := by
      intro h
      simp [nextQuark, h] at hpq
    have hff : findField Γ (Γ.g.vtx (Γ.g.pair p)) (.quark f) 0 = some q := by
      simpa [nextQuark, hnt, hf] using hpq
    have hap : Γ.g.field (Γ.g.pair p) = .antiquark f := by rw [hdual, hf]; rfl
    obtain ⟨-, g, hg⟩ := hQ (Γ.g.pair p) (by simp [hap, FieldKind.quarkLike]) hnt
    obtain ⟨-, ha, -⟩ := quark_slots_of_kind hD hg
    obtain rfl := (ha _ _ f rfl rfl hap ⟨f, hap⟩).1
    rw [hv]
    exact ⟨f, hf, (findField_spec' _ _ _ hff).2, rfl, hnt, hff,
      findField_zero_of_unique rfl hap fun k hk hkf => (ha k _ f hk rfl hkf ⟨f, hap⟩).2, hg⟩
  have hinj (h k q : Fin Γ.g.nH) (hh : nextQuark h = some q) (hk : nextQuark k = some q) :
      h = k := by
    obtain ⟨f, -, hf, -, -, -, h1, -⟩ := hN h q hh
    obtain ⟨g, -, hg, -, -, -, h3, -⟩ := hN k q hk
    obtain rfl : f = g := by simpa [hf] using hg
    exact (Function.Involutive.injective hinv) (Option.some.inj (h1.symm.trans h3))
  have hWs (q : Fin Γ.g.nH) (hq : q ∈ W) : ∃ p ∈ h0 :: W, nextQuark p = some q :=
    walkQuark_exists_pred _ hq
  have hWt (q : Fin Γ.g.nH) (hq : q ∈ W) : Γ.g.kind (Γ.g.vtx q) ≠ .target := by
    obtain ⟨p, -, hp⟩ := hWs q hq
    obtain ⟨_, -, -, -, h, -⟩ := hN p q hp
    exact h
  have hAq (q : Fin Γ.g.nH) (hq : q ∈ h0 :: W) : ∃ f, Γ.g.field q = .quark f := by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨f0, hf0⟩
    · obtain ⟨p, -, hp⟩ := hWs q hq
      obtain ⟨f, -, h, -⟩ := hN p q hp
      exact ⟨f, h⟩
  have h0W : h0 ∉ W := fun h => hWt h0 h hT0
  have hnd : (h0 :: W).Nodup := walkQuark_nodup_of_inj hinj _ h0W
  have hvinj (q r : Fin Γ.g.nH) (hq : q ∈ W) (hr : ∃ g, Γ.g.field r = .quark g)
      (h : Γ.g.vtx r = Γ.g.vtx q) : r = q := by
    obtain ⟨p, -, hp⟩ := hWs q hq
    obtain ⟨f, -, hf, -, -, -, -, hk⟩ := hN p q hp
    obtain ⟨g, hg⟩ := hr
    exact ((quark_slots_of_kind hD hk).1 r q g h rfl hg ⟨f, hf⟩).2
  -- the target's quark legs
  set k := W.getLastD h0 with hkdef
  have hlast : (h0 :: W).getLast? = some k := by
    rw [List.getLast?_cons, hkdef, List.getLastD_eq_getLast?]
  have hkm : k ∈ h0 :: W := List.mem_of_getLast? hlast
  obtain ⟨fk, hfk⟩ := hAq k hkm
  have hpk : Γ.g.field (Γ.g.pair k) = .antiquark fk := by rw [hdual, hfk]; rfl
  have hTq (h : Fin Γ.g.nH) (hh : Γ.g.kind (Γ.g.vtx h) = .target)
      (hq : (Γ.g.field h).quarkLike = true) : h = h0 ∨ h = Γ.g.pair k := by
    set l := (hList Γ (Γ.g.vtx h0)).filter fun h => (Γ.g.field h).quarkLike with hl
    have hlnd : l.Nodup := ((List.nodup_finRange _).filter _).filter _
    have hm (x : Fin Γ.g.nH) (hx : Γ.g.kind (Γ.g.vtx x) = .target)
        (hxq : (Γ.g.field x).quarkLike = true) : x ∈ l := by
      simp [hl, hList, hT _ hx, hxq]
    have hne : h0 ≠ Γ.g.pair k := fun e => by rw [e, hpk] at hf0; cases hf0
    have hsub : ({h0, Γ.g.pair k} : Finset (Fin Γ.g.nH)) ⊆ l.toFinset := by
      intro x hx
      rw [List.mem_toFinset]
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hm _ hT0 (by simp [hf0, FieldKind.quarkLike])
      · rw [Finset.mem_singleton.1 hx]
        exact hm _ hstop (by simp [hpk, FieldKind.quarkLike])
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hlnd, h2, Finset.card_pair hne])
    have : h ∈ ({h0, Γ.g.pair k} : Finset (Fin Γ.g.nH)) := by
      rw [heq, List.mem_toFinset]; exact hm h hh hq
    simpa using this
  have hmemQ (q : Fin Γ.g.nH) (hq : ∃ g, Γ.g.field q = .quark g) : q ∈ h0 :: W := by
    obtain ⟨g, hg⟩ := hq
    have hql : (Γ.g.field q).quarkLike = true := by simp [hg, FieldKind.quarkLike]
    by_cases ht : Γ.g.kind (Γ.g.vtx q) = .target
    · rcases hTq q ht hql with rfl | rfl
      · exact List.mem_cons_self
      · rw [hpk] at hg; cases hg
    · obtain ⟨⟨r, hr, hrv⟩, -⟩ := hQ q hql ht
      exact List.mem_cons_of_mem _ (hvinj r q hr ⟨g, hg⟩ hrv.symm ▸ hr)
  -- the three-gluon vertex
  have hvGt : Γ.g.kind vG ≠ .target := by simp [hvG]
  have hGW : ¬ ∃ q ∈ W, Γ.g.vtx q = vG := by
    rintro ⟨q, hq, hqv⟩
    obtain ⟨g, hg⟩ := hAq q (List.mem_cons_of_mem _ hq)
    have := (hK vG hvGt).resolve_left (by simp [hvG])
    simp [this.2 q hqv] at hg
  obtain ⟨-, h3, h2', hGg⟩ := hfed vG ((hV vG hvGt).resolve_left fun h => hGW h.1)
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.1 h3
  have hmG (x : Fin Γ.g.nH) : Γ.g.vtx x = vG ↔ x ∈ [a, b, c] := by
    rw [← habc]; simp [hList]
  have hndG : [a, b, c].Nodup := habc ▸ (List.nodup_finRange _).filter _
  rw [habc] at h2'
  obtain ⟨j, hj, hj'⟩ := exists_third_of_filter _ a b c h2'
  set e : Fin 3 → Fin Γ.g.nH := ![a, b, c] with he
  have hev (i : Fin 3) : Γ.g.vtx (e i) = vG := (hmG _).2 (by fin_cases i <;> simp [he])
  have hegl (i : Fin 3) : Γ.g.field (e i) = .gluon := (hGg _ (hev i)).1
  have hff (i : ℕ) : findField Γ vG .gluon i = [a, b, c][i]? := by
    unfold findField
    rw [List.filter_eq_self.2 fun x hx => by
      simpa using (hGg x (by simpa [hList] using hx)).1, habc]
  have hslots : GggSlots vG (e j) e := by
    refine ⟨?_, fun i => ?_, j, rfl⟩
    · exact injective_of_nodup_three hndG
    · fin_cases i <;> simp [slotHE, slotField, hff, he]
  set gV := e j with hgV
  have hgVt : Γ.g.kind (Γ.g.vtx (Γ.g.pair gV)) ≠ .target := by simpa using hj
  have hpg (g : Fin Γ.g.nH) (hg : Γ.g.field g = .gluon) : Γ.g.field (Γ.g.pair g) = .gluon := by
    rw [hdual, hg]; rfl
  obtain ⟨fg, hfg⟩ : ∃ f, Γ.g.kind (Γ.g.vtx (Γ.g.pair gV)) = .qqg f := by
    obtain ⟨q, hq, hqv⟩ := (hGg gV (hev j)).2.resolve_left hgVt
    obtain ⟨p, -, hp⟩ := hWs q hq
    obtain ⟨f, -, -, -, -, -, -, hk⟩ := hN p q hp
    rw [hqv] at hk
    rcases (quark_slots_of_kind hD hk).2.2 _ rfl with h | h
    · have h' : Γ.g.field (Γ.g.pair gV) = .gluon := hpg _ (hegl j)
      simp [h', FieldKind.quarkLike] at h
    · exact ⟨f, h.2⟩
  -- gluon lines
  set tl : List (Fin Γ.g.nH) := (List.finRange Γ.g.nH).filter fun g =>
    Γ.g.field g = .gluon ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .target with htl
  have hmtl (g : Fin Γ.g.nH) : g ∈ tl ↔
      Γ.g.field g = .gluon ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .target := by simp [htl]
  have htlt (g : Fin Γ.g.nH) (hg : g ∈ tl) : Γ.g.kind (Γ.g.vtx g) ≠ .target := by
    have := hD.wf.no_target_selfloop _ ((hmtl g).1 hg).2
    rwa [hinv] at this
  have hgVn : Γ.g.kind (Γ.g.vtx gV) ≠ .target := by rw [hev j]; exact hvGt
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.1 hin
  have hrep (g : Fin Γ.g.nH) (hg : Γ.g.field g = .gluon) (h1 : Γ.g.kind (Γ.g.vtx g) ≠ .target)
      (h4 : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .target) : min g (Γ.g.pair g) = r := by
    have hm : min g (Γ.g.pair g) ∈ innerGluonReps (Γ := Γ) := by
      rcases lt_or_gt_of_ne (hD.wf.no_external g).symm with h | h
      · rw [min_eq_left h.le]
        simp [innerGluonReps, gluonReps, h, hg, h1, h4]
      · rw [min_eq_right h.le]
        simp [innerGluonReps, gluonReps, hinv, h, hpg g hg, h1, h4]
    rw [hr] at hm
    simpa using hm
  have hrV := hrep gV (hegl j) hgVn hgVt
  have hinner (g : Fin Γ.g.nH) (hg : Γ.g.field g = .gluon) (h1 : Γ.g.kind (Γ.g.vtx g) ≠ .target)
      (h4 : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .target) : g = gV ∨ g = Γ.g.pair gV :=
    eq_or_pair_of_min_eq ((hrep g hg h1 h4).trans hrV.symm)
  -- every half-edge is quark-like or a gluon
  have hsp (h : Fin Γ.g.nH) : (Γ.g.field h).quarkLike = true ∨ Γ.g.field h = .gluon := by
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · exact hTf h (hT _ ht)
    · rcases hK _ ht with ⟨-, f, hf⟩ | h'
      · exact ((quark_slots_of_kind hD hf).2.2 h rfl).imp id And.left
      · exact Or.inr (h'.2 h rfl)
  -- the junctions
  have hJ (x : Fin Γ.g.nH) : x ∈ chainJunctions h0 W ↔
      x ∈ W ∨ ∃ p ∈ (h0 :: W).dropLast, Γ.g.pair p = x := by
    rw [(chainJunctions_perm h0 W).mem_iff, List.mem_append, List.mem_map]
  have hJA (p : Fin Γ.g.nH) (hp : p ∈ (h0 :: W).dropLast) :
      (∃ f, Γ.g.field (Γ.g.pair p) = .antiquark f) ∧
        Γ.g.kind (Γ.g.vtx (Γ.g.pair p)) ≠ .target := by
    obtain ⟨q, hq⟩ := walkQuark_next_of_mem_dropLast _ hp
    obtain ⟨f, hf, -, hv, ht, -⟩ := hN p q hq
    exact ⟨⟨f, by rw [hdual, hf]; rfl⟩, hv ▸ ht⟩
  have hJq (x : Fin Γ.g.nH) (hx : x ∈ chainJunctions h0 W) :
      (Γ.g.field x).quarkLike = true ∧ Γ.g.kind (Γ.g.vtx x) ≠ .target := by
    rcases (hJ x).1 hx with hx | ⟨p, hp, rfl⟩
    · obtain ⟨f, hf⟩ := hAq x (List.mem_cons_of_mem _ hx)
      exact ⟨by simp [hf, FieldKind.quarkLike], hWt x hx⟩
    · obtain ⟨⟨f, hf⟩, ht⟩ := hJA p hp
      exact ⟨by simp [hf, FieldKind.quarkLike], ht⟩
  -- the two currents
  obtain ⟨f1, f2, vL, vR, -, hvL, hvR, hsL, hsR, hcu⟩ := hD.currents
  have hcurv (v : Fin Γ.g.nV) (f : Fin nf) (hv : (Γ.g.kind v).photonFlavor = some f) :
      ∃ q ∈ W, Γ.g.vtx q = v ∧ ∃ f, Γ.g.kind v = .current f := by
    have ht : Γ.g.kind v ≠ .target := by intro h; simp [h] at hv
    rcases hK v ht with ⟨⟨q, hq, hqv⟩, g, hg | hg⟩ | h
    · exact ⟨q, hq, hqv, g, hg⟩
    · simp [hg] at hv
    · simp [h.1] at hv
  obtain ⟨hL, hLm, hLv, hLc⟩ := hcurv vL f1 hvL
  obtain ⟨hR, hRm, hRv, hRc⟩ := hcurv vR f2 hvR
  have hglq (x : Fin Γ.g.nH) (hx : x ∈ h0 :: W) : Γ.g.field x ≠ .gluon := by
    obtain ⟨f, hf⟩ := hAq x hx
    simp [hf]
  have hgVtl : gV ∉ tl := fun h => hgVt ((hmtl _).1 h).2
  have htlnd : tl.Nodup := (List.nodup_finRange _).filter _
  have hA (x : Fin Γ.g.nH) : x ∈ (h0 :: W) ++ gV :: tl ↔ x ∈ h0 :: W ∨ x = gV ∨ x ∈ tl := by
    rw [List.mem_append, List.mem_cons (a := x) (b := gV)]
  refine ⟨h0, Γ.g.vtx h0, vG, gV, e, tl, hL, hR, hhs, ?_⟩
  refine
    { dual := hdual
      noext := hD.wf.no_external
      kindT := hT0
      kindG := hvG
      nodupV := ?_
      coverV := fun v => ?_
      slots := hslots
      slotsT := fun i hi => (hmtl _).2 ⟨hegl i, by simpa using hj' i fun h => hi (h ▸ rfl)⟩
      gVf := hegl j
      gVv := hev j
      gCk := ⟨fg, hfg⟩
      gCs := findField_gluon_of_emission hD.wf _ (hpg _ (hegl j)) (Or.inl ⟨fg, hfg⟩)
      tlp := fun g hg => ⟨((hmtl g).1 hg).1, ((hmtl g).1 hg).2, htlt g hg⟩
      startT := hT0
      startF := ⟨f0, hf0⟩
      stop := hstop
      step := fun x hx => ?_
      lineNodup := ?_
      lineCover := fun h hh => ?_
      free := ?_
      freeNodup := ?_
      inner := by rw [hr, hrV]
      hLm := hLm
      hRm := hRm
      hLs := by rw [hLv, hsL]
      hRs := by rw [hRv, hsR]
      hLc := by rw [hLv]; exact hLc
      hRc := by rw [hRv]; exact hRc
      hcur := fun h hh ⟨f, hf⟩ => ?_ }
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ?_⟩⟩
    · rw [List.mem_cons, not_or]
      refine ⟨fun h => hvGt (h ▸ hT0), fun h => ?_⟩
      obtain ⟨q, hq, hqv⟩ := List.mem_map.1 h
      exact hWt q hq (hqv ▸ hT0)
    · exact fun h => hGW (List.mem_map.1 h)
    · exact (List.nodup_cons.1 hnd).2.map_on fun x hx y hy hxy =>
        hvinj y x hy (hAq x (List.mem_cons_of_mem _ hx)) hxy
  · by_cases hv : Γ.g.kind v = .target
    · rw [hT v hv]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_cons.2 ?_)
      rcases hK v hv with ⟨h, -⟩ | h
      · exact Or.inr (List.mem_map.2 h)
      · exact Or.inl (hone _ _ h.1 hvG)
  · obtain ⟨f, -, h1, -, -, h4, h5, hk⟩ := hN x.1 x.2 (nextQuark_of_mem_zip _ _ x hx)
    refine ⟨f, h1, h4, h5, hk.imp id fun hk => ⟨hk, ?_⟩⟩
    obtain ⟨g, hgv, hgf, hgs⟩ := findField_gluon_of_qqg hD hk
    refine ⟨g, hgs, ?_⟩
    by_cases ht : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .target
    · exact Or.inr ((hmtl g).2 ⟨hgf, ht⟩)
    · refine Or.inl ((hinner g hgf (by simp [hgv, hk]) ht).resolve_left fun h => ?_)
      rw [← hgv, h, hev j, hvG] at hk
      cases hk
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) ?_
    · refine (eq_or_pair_of_min_eq hxy).resolve_right fun h => ?_
      rw [hA] at hx hy
      rcases hy with hy | rfl | hy
      · obtain ⟨f, hf⟩ := hAq y hy
        have hx' : Γ.g.field x = .antiquark f := by rw [h, hdual, hf]; rfl
        rcases hx with hx | rfl | hx
        · obtain ⟨g, hg⟩ := hAq x hx
          simp [hg] at hx'
        · exact absurd ((hegl j).symm.trans hx') (by simp)
        · simp [((hmtl x).1 hx).1] at hx'
      · have hx' : Γ.g.field x = .gluon := h ▸ hpg _ (hegl j)
        rcases hx with hx | hx | hx
        · exact hglq x hx hx'
        · exact hD.wf.no_external _ (h.symm.trans hx)
        · have := ((hmtl x).1 hx).2
          rw [h, hinv] at this
          exact hgVn this
      · have hx' : Γ.g.field x = .gluon := h ▸ hpg _ ((hmtl y).1 hy).1
        have hxt : Γ.g.kind (Γ.g.vtx x) = .target := h ▸ ((hmtl y).1 hy).2
        rcases hx with hx | rfl | hx
        · exact hglq x hx hx'
        · exact hgVn hxt
        · exact htlt x hx hxt
    · refine List.nodup_append.2 ⟨hnd, List.nodup_cons.2 ⟨hgVtl, htlnd⟩, ?_⟩
      rintro x hx y hy rfl
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hglq _ hx (hegl j)
      · exact hglq _ hx ((hmtl _).1 hy).1
  · have hcov : h ∈ (h0 :: W) ++ gV :: tl ∨ Γ.g.pair h ∈ (h0 :: W) ++ gV :: tl := by
      rw [hA, hA]
      rcases hsp h with hq | hg
      · cases hf : Γ.g.field h <;> simp [hf, FieldKind.quarkLike] at hq
        · exact Or.inl (Or.inl (hmemQ h ⟨_, hf⟩))
        · exact Or.inr (Or.inl (hmemQ _ ⟨_, by rw [hdual, hf]; rfl⟩))
      · by_cases h1 : Γ.g.kind (Γ.g.vtx h) = .target
        · exact Or.inr (Or.inr (Or.inr ((hmtl _).2 ⟨hpg h hg, by rwa [hinv]⟩)))
        · by_cases h4 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
          · exact Or.inl (Or.inr (Or.inr ((hmtl _).2 ⟨hg, h4⟩)))
          · rcases hinner h hg h1 h4 with h5 | h5
            · exact Or.inl (Or.inr (Or.inl h5))
            · exact Or.inr (Or.inr (Or.inl (by rw [h5, hinv])))
    rcases hcov with hc | hc
    · exact List.mem_map.2 ⟨h, hc, min_eq_left hh.le⟩
    · exact List.mem_map.2 ⟨_, hc, by rw [hinv, min_eq_right hh.le]⟩
  · ext x
    simp only [freeHE, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨hxt, -⟩
      rcases hsp x with hq | hg
      · refine Or.inr (Or.inr (Or.inr ((hJ x).2 ?_)))
        cases hf : Γ.g.field x <;> simp [hf, FieldKind.quarkLike] at hq
        · refine Or.inl ((List.mem_cons.1 (hmemQ x ⟨_, hf⟩)).resolve_left fun h => ?_)
          exact hxt (h ▸ hT0)
        · refine Or.inr ⟨Γ.g.pair x, List.mem_dropLast_of_mem_of_ne_getLast?
            (hmemQ _ ⟨_, by rw [hdual, hf]; rfl⟩) fun h => hxt ?_, hinv x⟩
          rw [hlast] at h
          rw [← hinv x, Option.some.inj h]
          exact hstop
      · by_cases h4 : Γ.g.kind (Γ.g.vtx (Γ.g.pair x)) = .target
        · exact Or.inl ((hmtl x).2 ⟨hg, h4⟩)
        · rcases hinner x hg hxt h4 with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
    · rintro (hx | rfl | rfl | hx)
      · exact ⟨htlt x hx, isSpinful_of_gluon ((hmtl x).1 hx).1⟩
      · exact ⟨hgVn, isSpinful_of_gluon (hegl j)⟩
      · exact ⟨hgVt, isSpinful_of_gluon (hpg _ (hegl j))⟩
      · exact ⟨(hJq x hx).2, isSpinful_of_quarkLike (hJq x hx).1⟩
  · have hJg (x : Fin Γ.g.nH) (hx : x ∈ chainJunctions h0 W) : Γ.g.field x ≠ .gluon := by
      intro h
      have := (hJq x hx).1
      simp [h, FieldKind.quarkLike] at this
    have hpV : Γ.g.pair gV ∉ tl := fun h => hgVn (by simpa [hinv] using ((hmtl _).1 h).2)
    refine List.nodup_append.2 ⟨htlnd, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨fun h =>
      hJg _ h (hpg _ (hegl j)), ?_⟩⟩, ?_⟩
    · rw [List.mem_cons, not_or]
      exact ⟨(hD.wf.no_external gV).symm, fun h => hJg _ h (hegl j)⟩
    · rw [(chainJunctions_perm h0 W).nodup_iff, List.nodup_append]
      refine ⟨(List.nodup_cons.1 hnd).2, (hnd.sublist (List.dropLast_sublist _)).map
        (Function.Involutive.injective hinv), ?_⟩
      rintro x hx y hy rfl
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hy
      obtain ⟨⟨f, hf⟩, -⟩ := hJA p hp
      obtain ⟨g, hg⟩ := hAq x (List.mem_cons_of_mem _ hx)
      rw [hpx, hg] at hf
      cases hf
    · rintro x hx y hy rfl
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hgVtl hx
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hpV hx
        · exact hJg _ hy ((hmtl _).1 hx).1
  · have hq := hAq h (List.mem_cons_of_mem _ hh)
    rcases hcu (Γ.g.vtx h) f (by simp [hf]) with h1 | h1
    · exact Or.inl (hvinj hL h hLm hq (h1.trans hLv.symm))
    · exact Or.inr (hvinj hR h hRm hq (h1.trans hRv.symm))

/-- **[GE.15.g10] The `d = 4` bridge for DIS graphs with one target-fed three-gluon vertex:**
[GE.15.g8] with the shape derived from `IsDIS` ([GE.15.g10] `exists_gggShape`), for every gauge
parameter. Scope: no counterterm vertex, one `ggg` vertex, one inner gluon line. -/
theorem preIntegrandGD_four_eq_of_isDIS (hD : Γ.IsDIS) (t : Term Γ) {hs : List (Fin Γ.g.nH)}
    (hoc : openChainG t = some hs) (hct : ∀ v, (Γ.g.kind v).ctOrder = none)
    (hone : ∀ v w, Γ.g.kind v = .ggg → Γ.g.kind w = .ggg → v = w)
    (hin : (innerGluonReps (Γ := Γ)).length = 1) (L : FullLoop Γ) (η : ℝ) :
    preIntegrandGD t ⟨0, L, 0, true⟩ η 4 = preIntegrand t L η := by
  obtain ⟨h0, vT, vG, gV, e, tl, hL, hR, rfl, S⟩ := exists_gggShape hD hoc hct hone hin
  exact preIntegrandGD_four_eq S t hoc L η

end GE

end DISFact
