import DISFact.Assembly.RelabelGluon

/-!
# [R.15a.3.p2.v59q]–[R.15a.3.p2.v59t] The chain matrices when the gluon representative flips (V6)

For a graph with one gluon line, not at the target (`OneGluonLine`), the chain matrix [GE.E24l] and
the matrix of the hard part of the chain [GE.E24x] of a term of `Γ.relabel σV σH` equal those of
the pulled-back term, whichever end of the gluon line is the representative in the relabelled graph.
The signs of the gauge term cancel because both ends of the gluon are on the chain (`hsg`).
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v59q]** One gluon line, with representative `r`, and it is not at the target. -/
structure OneGluonLine (Γ : CutGraph nf) (r : Fin Γ.g.nH) : Prop where
  inner : innerGluonReps (Γ := Γ) = [r]
  tgt : tgtGluonReps (Γ := Γ) = []
  sym : ∀ h, Γ.g.field h = .gluon → Γ.g.field (Γ.g.pair h) = .gluon
  fix : ∀ h, Γ.g.pair h ≠ h

/-- **[R.15a.3.p2.v59q]** Membership in the inner gluon representatives [GE.E24k]. -/
theorem mem_innerGluonReps_iff {Γ : CutGraph nf} (h : Fin Γ.g.nH) :
    h ∈ innerGluonReps (Γ := Γ) ↔ h < Γ.g.pair h ∧ Γ.g.field h = .gluon ∧
      Γ.g.kind (Γ.g.vtx h) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := by
  simp only [innerGluonReps, gluonReps, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, and_assoc]

/-- **[R.15a.3.p2.v59q]** Membership in the target gluon representatives [GE.E24j]. -/
theorem mem_tgtGluonReps_iff {Γ : CutGraph nf} (h : Fin Γ.g.nH) :
    h ∈ tgtGluonReps (Γ := Γ) ↔ h < Γ.g.pair h ∧ Γ.g.field h = .gluon ∧
      (Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) := by
  simp only [tgtGluonReps, gluonReps, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, and_assoc]

/-- **[R.15a.3.p2.v59q]** Facts on the gluon line of `r`. -/
theorem OneGluonLine.facts {r : Fin Γ.g.nH} (ho : OneGluonLine Γ r) :
    (Γ.g.field r = .gluon ∧ Γ.g.kind (Γ.g.vtx r) ≠ .target ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair r)) ≠ .target) ∧
      ∀ h, Γ.g.field h = .gluon → h = r ∨ h = Γ.g.pair r := by
  have hr := (mem_innerGluonReps_iff r).1 (by rw [ho.inner]; exact List.mem_singleton_self r)
  refine ⟨hr.2, ?_⟩
  have key : ∀ h, Γ.g.field h = .gluon → h < Γ.g.pair h → h = r := by
    intro h hg hl
    by_cases hT : Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
    · have := (mem_tgtGluonReps_iff h).2 ⟨hl, hg, hT⟩
      rw [ho.tgt] at this
      exact absurd this List.not_mem_nil
    · have := (mem_innerGluonReps_iff h).2 ⟨hl, hg, not_or.1 hT⟩
      rwa [ho.inner, List.mem_singleton] at this
  intro h hg
  rcases lt_or_gt_of_ne (ho.fix h).symm with hl | hl
  · exact .inl (key h hg hl)
  · refine .inr ?_
    rw [← key (Γ.g.pair h) (ho.sym h hg) (by rwa [Γ.g.pair_invol]), Γ.g.pair_invol]

/-- **[R.15a.3.p2.v59q]** A duplicate-free list with one member. -/
theorem eq_singleton_of_mem_iff {α : Type*} {l : List α} (hn : l.Nodup) {a : α}
    (h : ∀ x, x ∈ l ↔ x = a) : l = [a] :=
  List.perm_singleton.1
    ((List.perm_ext_iff_of_nodup hn (List.nodup_singleton a)).2 (by simpa using h))

/-- **[R.15a.3.p2.v59q] The representative of the gluon line in the relabelled graph:** the image of
`r` or of `pair r`. -/
theorem OneGluonLine.relabel {r : Fin Γ.g.nH} (ho : OneGluonLine Γ r) :
    ∃ r' : Fin Γ.g.nH, (r' = σH r ∨ r' = σH (Γ.g.pair r)) ∧
      innerGluonReps (Γ := Γ.relabel σV σH) = [r'] ∧ tgtGluonReps (Γ := Γ.relabel σV σH) = [] := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ho.facts
  have hm : ∀ a : Fin Γ.g.nH, σH a ∈ innerGluonReps (Γ := Γ.relabel σV σH) ↔
      σH a < σH (Γ.g.pair a) ∧ Γ.g.field a = .gluon ∧
        Γ.g.kind (Γ.g.vtx a) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target := by
    intro a
    refine (mem_innerGluonReps_iff (Γ := Γ.relabel σV σH) (σH a)).trans ?_
    rw [relabel_pair, relabel_field, relabel_vtx, relabel_vtx, relabel_kind, relabel_kind]
    exact Iff.rfl
  have ht : tgtGluonReps (Γ := Γ.relabel σV σH) = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    obtain ⟨a, rfl⟩ := σH.surjective x
    have := (mem_tgtGluonReps_iff (Γ := Γ.relabel σV σH) (σH a)).1 hx
    rw [relabel_pair, relabel_field, relabel_vtx, relabel_vtx, relabel_kind, relabel_kind] at this
    rcases h4 a this.2.1 with rfl | rfl
    · exact this.2.2.elim h2 h3
    · rw [Γ.g.pair_invol] at this
      exact this.2.2.elim h3 h2
  have hn : (innerGluonReps (Γ := Γ.relabel σV σH)).Nodup :=
    ((List.nodup_finRange _).filter _).filter _
  have hne : σH r ≠ σH (Γ.g.pair r) := fun h => ho.fix r (σH.injective h).symm
  rcases lt_or_gt_of_ne hne with hl | hl
  · refine ⟨σH r, .inl rfl, eq_singleton_of_mem_iff hn fun x => ?_, ht⟩
    obtain ⟨a, rfl⟩ := σH.surjective x
    refine (hm a).trans ⟨fun h => ?_, fun h => ?_⟩
    · rcases h4 a h.2.1 with rfl | rfl
      · rfl
      · have := h.1
        rw [Γ.g.pair_invol] at this
        exact absurd this hl.asymm
    · obtain rfl := σH.injective h
      exact ⟨hl, h1, h2, h3⟩
  · refine ⟨σH (Γ.g.pair r), .inr rfl, eq_singleton_of_mem_iff hn fun x => ?_, ht⟩
    obtain ⟨a, rfl⟩ := σH.surjective x
    refine (hm a).trans ⟨fun h => ?_, fun h => ?_⟩
    · rcases h4 a h.2.1 with rfl | rfl
      · exact absurd h.1 hl.asymm
      · rfl
    · obtain rfl := σH.injective h
      refine ⟨?_, ho.sym r h1, h3, ?_⟩ <;> rw [Γ.g.pair_invol]
      exacts [hl, h2]

/-- **[R.15a.3.p2.v59r]** The conditions on a term under which its gluon line can be read at either
end: no residue rule, one momentum substitution on the gluon line, no transverse numerator, at most
one K-gluon mark. -/
structure FlipTerm (t : Term (Γ.relabel σV σH)) (r : Fin Γ.g.nH) : Prop where
  res : ∀ h, t.res h = none
  lsub : t.unrelabel.lsub (Γ.g.pair r) = t.unrelabel.lsub r
  gnum : ∀ h, t.unrelabel.gnum h ≠ .transverse
  mark : ¬ (t.unrelabel.gnum r = .kGluon ∧ t.unrelabel.gnum (Γ.g.pair r) = .kGluon)

/-- **[R.15a.3.p2.v59r] The gluon terms at the two representatives are related**, in the
orientation of [R.15a.3.p2.v59n]. -/
theorem gluonTermsD_oriented (t : Term (Γ.relabel σV σH)) {r r' : Fin Γ.g.nH}
    (ho : OneGluonLine Γ r) (hf : FlipTerm t r) (hr' : r' = σH r ∨ r' = σH (Γ.g.pair r))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (e : Equiv.Perm ℕ) :
    List.Forall₂ (fun x z => ∃ y, EntRel e x y ∧ Oriented σH r r' y z)
      (gluonTermsD t.unrelabel H.unrelabel η r)
      (gluonTermsD (Γ := Γ.relabel σV σH) t H η r') := by
  obtain ⟨⟨-, h2, h3⟩, -⟩ := ho.facts
  rcases hr' with rfl | rfl
  · rw [gluonTermsD_unrelabel_term]
    exact (gluonTermsD_refl e _ _ η r hf.gnum).imp fun x z h => ⟨z, h, .inl ⟨rfl, rfl⟩⟩
  · rw [gluonTermsD_unrelabel_term]
    have h := gluonTermsD_pair e t.unrelabel H.unrelabel η r hf.lsub hf.gnum hf.mark h2 h3
    rw [List.forall₂_map_right_iff] at h
    exact h.imp fun x z h => ⟨swapEnds z, h, .inr ⟨rfl, rfl⟩⟩

/-- **[R.15a.3.p2.v59s]** Sums over related lists of related flat lines. -/
theorem FRel.flatMap {α β : Type*} {R : α → β → Prop} {e : Equiv.Perm ℕ} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {F : α → List (FTerm (Fin 4 → ℂ))}
    {F' : β → List (FTerm (Fin 4 → ℂ))} (hF : ∀ a b, R a b → FRel e 1 (F a) (F' b)) :
    FRel e 1 (l.flatMap F) (l'.flatMap F') := by
  induction h with
  | nil => exact FRel.refl _ (by simp)
  | cons ha _ ih =>
    simp only [List.flatMap_cons]
    exact (hF _ _ ha).append ih

/-- **[R.15a.3.p2.v59s]** Choices for one gluon line. -/
theorem sections_one_flatMap {α β γ : Type*} (l : List α) (g : α → β) (F : List β → List γ) :
    ([l.map g].sections).flatMap F = l.flatMap fun x => F [g x] := by
  induction l with
  | nil => simp [List.sections]
  | cons a l ih => simp_all [List.sections]

/-- **[R.15a.3.p2.v59s]** With `s = 1` every sign along the chain is `1`. -/
theorem chainSg_one (hs : List (Fin Γ.g.nH)) : ∀ c ∈ chainSg (Γ := Γ) 1 hs, c = 1 := by
  cases hs with
  | nil => simp [chainSg]
  | cons h0 rest =>
    intro c hc
    simp only [chainSg, vSg, ite_self, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, or_self] at hc
    rcases hc with ⟨_, _, h⟩ | h <;> exact h

/-- **[R.15a.3.p2.v59s]** The vertices of a chain on which [R.15a.3.p2.v59n] applies: photon
vertices and the two ends of the gluon line of `r`. -/
def ChainVerts (r : Fin Γ.g.nH) (hs : List (Fin Γ.g.nH)) : Prop :=
  ∀ ho ∈ hs.tail,
    (∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f ∧ findField Γ (Γ.g.vtx ho) .gluon 0 = none) ∨
    ∃ f g, Γ.g.kind (Γ.g.vtx ho) = .qqg f ∧ findField Γ (Γ.g.vtx ho) .gluon 0 = some g ∧
      (r = g ∨ Γ.g.pair r = g) ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .eikonalG

/-- **[R.15a.3.p2.v59t]** A label permutation that moves `r` to `r'` and fixes the photon label. -/
theorem exists_label_perm (r r' : Fin Γ.g.nH) :
    ∃ e : Equiv.Perm ℕ, e r = r' ∧ e Γ.g.nH = Γ.g.nH :=
  ⟨Equiv.swap (r : ℕ) (r' : ℕ), Equiv.swap_apply_left _ _,
    Equiv.swap_apply_of_ne_of_ne r.2.ne' r'.2.ne'⟩

/-- **[R.15a.3.p2.v59t]** The chain matrix [GE.E24l] with one inner gluon line and no target gluon. -/
theorem chainMatTD_one {Γ : CutGraph nf} (u : Term Γ) {r : Fin Γ.g.nH}
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = []) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    chainMatTD u H η d pm hs μT = flatMatD H d
      ((gluonTermsD u H η r).flatMap fun x => chainLineD u H η pm hs [(r, x)]) := by
  unfold chainMatTD
  rw [hi, ht]
  simp only [List.map_cons, List.map_nil, List.append_nil, sections_one_flatMap]

/-- **[R.15a.3.p2.v59t]** The matrix [GE.E24x] with one inner gluon line and no target gluon. -/
theorem pairHardMatD_one {Γ : CutGraph nf} (u : Term Γ) {r : Fin Γ.g.nH}
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = []) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) :
    pairHardMatD u H η d pm hs μT = flatMatD H d
      ((gluonTermsD u H η r).flatMap fun x => pairHardLineD u H η pm hs [(r, x)]) := by
  unfold pairHardMatD
  rw [hi, ht]
  simp only [List.map_cons, List.map_nil, List.append_nil, sections_one_flatMap]

/-- **[R.15a.3.p2.v59t]** The chain factors at two choices related as in [R.15a.3.p2.v59r]: signs
of one factor `s = ±1`, equal coefficients. -/
theorem chainElemsD_oriented (t : Term (Γ.relabel σV σH)) (hres : ∀ h, t.res h = none)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode) {r r' : Fin Γ.g.nH}
    {e : Equiv.Perm ℕ} (he : e r = r') (he0 : e Γ.g.nH = Γ.g.nH) (hr : Γ.g.pair r ≠ r)
    (hs : List (Fin Γ.g.nH))
    (hff : ∀ v, findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv : ChainVerts r hs) {x z : ℂ × GEnd × GEnd}
    (h : ∃ y, EntRel e x y ∧ Oriented σH r r' y z) :
    z.1 = x.1 ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ERel e (chainSg (Γ := Γ) s hs) (chainElemsD t.unrelabel H.unrelabel η pm hs [(r, x)])
        (chainElemsD (Γ := Γ.relabel σV σH) t H η pm (hs.map σH) [(r', z)]) := by
  obtain ⟨y, ⟨s, hs1, hc, h1, h2⟩, hz⟩ := h
  refine ⟨?_, s, hs1, chainElemsD_rel t hres H η pm h1 h2 hz he he0 hr hs hff hv⟩
  rcases hz with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact hc

/-- **[R.15a.3.p2.v59t]** Scaled products of related factors with total sign `1`. -/
theorem ERel.line {e : Equiv.Perm ℕ} {S A A'} (h : ERel e S A A') (hS : S.prod = 1) {a b : ℂ}
    (hab : b = a) : FRel e 1 (fsmul a (A.foldr fmul fone)) (fsmul b (A'.foldr fmul fone)) := by
  subst hab
  have := h.foldr
  rw [hS] at this
  exact this.smul' _

/-- **[R.15a.3.p2.v59t] The chain matrix [GE.E24l] transports** along a relabelling of a graph with
one gluon line, whichever end is the representative (`r = 2` scheme). -/
theorem chainMatTD_unrelabel_oneGluon (t : Term (Γ.relabel σV σH)) {r : Fin Γ.g.nH}
    (ho : OneGluonLine Γ r) (hf : FlipTerm t r) (H : HardSplit (Γ.relabel σV σH))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (hff : ∀ v, findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv : ChainVerts r hs) (hsg : (chainSg (Γ := Γ) (-1) hs).prod = 1)
    (μT μT' : Fin Γ.g.nH → Fin 4) :
    chainMatTD (Γ := Γ.relabel σV σH) t H η d pm (hs.map σH) μT =
      chainMatTD t.unrelabel H.unrelabel η d pm hs μT' := by
  obtain ⟨r', hr', hi, ht⟩ := ho.relabel (σV := σV) (σH := σH)
  obtain ⟨e, he, he0⟩ := exists_label_perm r r'
  refine (chainMatTD_one (Γ := Γ.relabel σV σH) t hi ht H η d pm _ μT).trans
    (Eq.trans ?_ (chainMatTD_one t.unrelabel ho.inner ho.tgt H.unrelabel η d pm hs μT').symm)
  refine (FRel.flatMatD H.unrelabel H hx hx rfl d one_ne_zero (FRel.flatMap (e := e)
    (gluonTermsD_oriented t ho hf hr' H η e) fun x z h => ?_)).trans (one_smul _ _)
  obtain ⟨hc, s, hs1, hE⟩ := chainElemsD_oriented t hf.res H η pm he he0 (ho.fix r) hs hff hv h
  refine hE.line ?_ (congrArg (fun c : ℂ => [c].prod) hc)
  rcases hs1 with h | h <;> rw [h]
  · exact List.prod_eq_one (chainSg_one hs)
  · exact hsg

/-- **[R.15a.3.p2.v59t] The matrix of the hard part of the chain [GE.E24x] transports** along a
relabelling of a graph with one gluon line, whichever end is the representative. -/
theorem pairHardMatD_unrelabel_oneGluon (t : Term (Γ.relabel σV σH)) {r : Fin Γ.g.nH}
    (ho : OneGluonLine Γ r) (hf : FlipTerm t r) (H : HardSplit (Γ.relabel σV σH))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (hff : ∀ v, findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv : ChainVerts r hs) (hsg : (((chainSg (Γ := Γ) (-1) hs).drop 1).dropLast).prod = 1)
    (μT μT' : Fin Γ.g.nH → Fin 4) :
    pairHardMatD (Γ := Γ.relabel σV σH) t H η d pm (hs.map σH) μT =
      pairHardMatD t.unrelabel H.unrelabel η d pm hs μT' := by
  obtain ⟨r', hr', hi, ht⟩ := ho.relabel (σV := σV) (σH := σH)
  obtain ⟨e, he, he0⟩ := exists_label_perm r r'
  refine (pairHardMatD_one (Γ := Γ.relabel σV σH) t hi ht H η d pm _ μT).trans
    (Eq.trans ?_ (pairHardMatD_one t.unrelabel ho.inner ho.tgt H.unrelabel η d pm hs μT').symm)
  refine (FRel.flatMatD H.unrelabel H hx hx rfl d one_ne_zero (FRel.flatMap (e := e)
    (gluonTermsD_oriented t ho hf hr' H η e) fun x z h => ?_)).trans (one_smul _ _)
  obtain ⟨hc, s, hs1, hE⟩ := chainElemsD_oriented t hf.res H η pm he he0 (ho.fix r) hs hff hv h
  refine (hE.drop 1).dropLast.line ?_ (congrArg (fun c : ℂ => [c].prod) hc)
  rcases hs1 with h | h <;> rw [h]
  · exact List.prod_eq_one fun c hc =>
      chainSg_one hs c (List.mem_of_mem_drop (List.mem_of_mem_dropLast hc))
  · exact hsg

end DISFact.GE
