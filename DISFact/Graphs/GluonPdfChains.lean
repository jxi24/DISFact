import DISFact.Graphs.GluonPdfWilson
import DISFact.Graphs.GluonPdfChoices

/-! # [G.38] Transport of fermion walks in the gluon PDF -/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf} (v : Equiv.Perm (Fin Γ.g.nV))
  (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[GE.E12]** At most one outgoing quark of a given flavour at a
non-target vertex, including the dual PDF convention. -/
private theorem quark_bound (wf : Γ.g.WellFormed) (x : Fin Γ.g.nV)
    (hx : Γ.g.kind x ≠ .target) (f : Fin nf) :
    ((Γ.g.halfEdgesAt x).val.map Γ.g.field).count (.quark f) ≤ 1 := by
  obtain ⟨s,hs⟩ : ∃ s, (Γ.g.kind x).signature = some s := by
    cases h : Γ.g.kind x <;> try exact ⟨_,rfl⟩
    · rename_i a; cases a <;> exact ⟨_,rfl⟩
    · exact (hx h).elim
  obtain h | ⟨a,_,h⟩ := wf.signature x s hs
  · rw [h]
    cases hk : Γ.g.kind x
    case pdfOp a =>
      cases a <;> (simp [hk,VertexKind.signature] at hs; rw [← hs]; simp [Multiset.count_cons])
      grind
    all_goals simp [hk,VertexKind.signature] at hs
    all_goals rw [← hs]; simp [Multiset.count_cons]
    all_goals grind
  · rw [h,Multiset.insert_eq_cons,Multiset.count_cons]
    simp; grind

/-- **[GE.E12]** The outgoing quark lookup is independent of slot order. -/
private theorem quark_lookup (wf : Γ.g.WellFormed) (x : Fin Γ.g.nV)
    (hx : Γ.g.kind x ≠ .target) (f : Fin nf) :
    findField (Γ.relabel v e) (v x) (.quark f) 0 = (findField Γ x (.quark f) 0).map e := by
  by_cases h : ((Γ.g.halfEdgesAt x).val.map Γ.g.field).count (.quark f) = 0
  · have hz := List.length_eq_zero_iff.mp ((pdf_slot_count (Γ := Γ) x (.quark f)).trans h)
    have hp := pdf_slots_perm (Γ := Γ) v e x (.quark f)
    rw [hz] at hp
    unfold findField
    erw [hz,List.perm_nil.mp hp]
    rfl
  · exact pdf_slot_unique v e x _ (by have := quark_bound wf x hx f; omega)

/-- **[GE.E12]** A step along a fermion chain transports even when the
walk stops at the target or at a missing slot. -/
theorem nextQuark_relabel (wf : Γ.g.WellFormed) (h : Fin Γ.g.nH) :
    nextQuark (Γ := Γ.relabel v e) (e h) = (nextQuark h).map e := by
  unfold nextQuark
  simp only [relabel_pair,relabel_vtx,relabel_kind,relabel_field]
  split
  · rfl
  · rename_i hx
    cases Γ.g.field h <;> try rfl
    exact quark_lookup v e wf _ hx _

/-- **[GE.E12a]** The full bounded walk transports for any step budget. -/
theorem walkQuark_relabel (wf : Γ.g.WellFormed) (n : ℕ) (h : Fin Γ.g.nH) :
    walkQuark (Γ := Γ.relabel v e) n (e h) = (walkQuark n h).map e := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    simp only [walkQuark]
    erw [nextQuark_relabel v e wf]
    cases nextQuark h with
    | none => rfl
    | some i => exact congrArg (e i :: ·) (ih i)

/-- **[GE.E12b]** The first-return cycle at a specified start transports. -/
theorem gluonPdfCycle_relabel (wf : Γ.g.WellFormed) (h : Fin Γ.g.nH) :
    gluonPdfCycle (Γ.relabel v e) (e h) = (gluonPdfCycle Γ h).map e := by
  unfold gluonPdfCycle
  erw [walkQuark_relabel v e wf,List.takeWhile_map]
  have hp : (fun i => i != e h) ∘ e = fun i => i != h := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [e.injective.eq_iff]
  erw [hp]
  rfl

/-- **[GE.E24q]** Spin labels at both target ends of an open chain transport. -/
theorem chainEntryD_relabel (σ : Assign Γ) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hs : List (Fin Γ.g.nH)) :
    chainEntryD M (fun i => σ (e.symm i) : Assign (Γ.relabel v e)) (hs.map e) =
      chainEntryD M σ hs := by
  have hs' (i : Fin Γ.g.nH) :
      spin4 ((Γ.relabel v e).g.field (e i)) (σ (e.symm (e i))).1 =
      spin4 (Γ.g.field i) (σ i).1 := by
    change spin4 (Γ.g.field (e.symm (e i))) (σ (e.symm (e i))).1 = _
    rw [Equiv.symm_apply_apply]
  unfold chainEntryD
  erw [List.head?_map,List.getLast?_map]
  cases hs.head? <;> cases hs.getLast? <;> try rfl
  rename_i i j
  change M (spin4 ((Γ.relabel v e).g.field ((Γ.relabel v e).g.pair (e j)))
    (σ (e.symm ((Γ.relabel v e).g.pair (e j)))).1) _ = _
  erw [relabel_pair,hs',hs']

/-- **[GE.E22]** The bare propagator needs only its routed momenta,
regulated coefficients and common squared length. -/
theorem quarkLineD_relabel_bare (t : Term Γ) (u : Term (Γ.relabel v e))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (η : ℝ)
    (tr : ∀ i, t.res i = none) (ur : ∀ i, u.res i = none)
    (ti : ∀ i, t.ins i = 1) (ui : ∀ i, u.ins i = 1)
    (hl : J.lsq = H.lsq)
    (hm : ∀ i, u.propMom (e i) J.loops = t.propMom i H.loops)
    (hc : ∀ i, ltCoeff u J.dir (e i) = ltCoeff t H.dir i)
    (i : Fin Γ.g.nH) : quarkLineD u J η (e i) = quarkLineD t H η i := by
  have ui' (j : Fin Γ.g.nH) := ui (e j)
  have ur' (j : Fin Γ.g.nH) := ur (e j)
  simp only [quarkLineD,relabel_pair,relabel_vtx,relabel_kind,relabel_side,
    isCut_relabel,tr,ur',ti,ui',sqD,momLine,hl,hm,hc]
  have select (b : Bool) (j k : Fin Γ.g.nH) :
      (if b then e j else e k : Fin (Γ.relabel v e).g.nH) = e (if b then j else k) := by
    cases b <;> rfl
  erw [select,hm,hc]

/-- **[GE.E24q]** The contribution from one start, including the check
that the path actually returns to the target. -/
noncomputable def pdfPathEntry (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (net : GluonNetResult Γ) (h : Fin Γ.g.nH) : ℂ :=
  let hs := h :: walkQuark (Γ := Γ) Γ.g.nH h
  let last := hs.getLast?.getD h
  if Γ.g.kind (Γ.g.vtx (Γ.g.pair last)) == .target then
    chainEntryD (gluonPdfChain t H η d net hs false) σ hs
  else 0

/-- **[GE.E24q]** Open paths transport whenever their matrix does. -/
theorem pdfPathEntry_relabel (wf : Γ.g.WellFormed)
    (t : Term Γ) (u : Term (Γ.relabel v e)) (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (d : ℂ) (σ : Assign Γ) (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (h : Fin Γ.g.nH)
    (hm : let hs := h :: walkQuark (Γ := Γ) Γ.g.nH h
          gluonPdfChain u J η d b (hs.map e) false = gluonPdfChain t H η d a hs false) :
    pdfPathEntry u J η d (fun i => σ (e.symm i)) b (e h) = pdfPathEntry t H η d σ a h := by
  unfold pdfPathEntry
  erw [walkQuark_relabel v e wf,← List.map_cons]
  have last (hs : List (Fin Γ.g.nH)) :
      (hs.map e).getLast?.getD (e h) = e (hs.getLast?.getD h) := by
    rw [List.getLast?_map]
    cases hs.getLast? <;> rfl
  dsimp only at hm
  dsimp only
  erw [last,relabel_pair,relabel_vtx,relabel_kind,hm,chainEntryD_relabel v e σ]
  rfl

/-- **[GE.E24q]** The quark starts at the target, without any ordering
assumption on the target's repeated legs. -/
def pdfStarts (Γ : CutGraph nf) : List (Fin Γ.g.nH) :=
  ((List.finRange Γ.g.nH).filter fun h =>
    match Γ.g.field h with | .quark _ => true | _ => false).filter fun h =>
      Γ.g.kind (Γ.g.vtx h) == .target

/-- **[GE.E24q]** The list of open paths transports up to permutation. -/
theorem pdfStarts_relabel :
    (pdfStarts (Γ.relabel v e)).Perm ((pdfStarts Γ).map e) := by
  unfold pdfStarts
  refine (List.perm_ext_iff_of_nodup (((List.nodup_finRange _).filter _).filter _)
    ((((List.nodup_finRange _).filter _).filter _).map e.injective)).mpr fun y => ?_
  obtain ⟨i,rfl⟩ := e.surjective y
  rw [List.mem_map_of_injective e.injective]
  erw [List.mem_filter,List.mem_filter,List.mem_filter,List.mem_filter,relabel_field,relabel_vtx,relabel_kind]
  simp only [List.mem_finRange]

/-- **[GE.E24q]** In the absence of a returning walk, no trace occurs. -/
theorem fermions_open (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (net : GluonNetResult Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h) :
    gluonPdfFermions t H η d σ net =
      ((pdfStarts Γ).map (pdfPathEntry t H η d σ net)).prod := by
  have empty (xs : List (Fin Γ.g.nH)) :
      (xs.filter fun h =>
        let w := walkQuark (Γ := Γ) Γ.g.nH h
        w.contains h && w.all (fun j => decide (h ≤ j))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro h _
    simp [ha h]
  unfold gluonPdfFermions
  dsimp only
  rw [empty,List.map_nil,List.prod_nil,mul_one]
  rfl

/-- **[GE.E12b]** Absence of closed quark walks is label independent. -/
theorem no_return_relabel (wf : Γ.g.WellFormed)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h) :
    ∀ h : Fin (Γ.relabel v e).g.nH,
      h ∉ walkQuark (Γ := Γ.relabel v e) (Γ.relabel v e).g.nH h := by
  intro h
  obtain ⟨i,rfl⟩ := e.surjective h
  erw [walkQuark_relabel v e wf,List.mem_map_of_injective e.injective]
  exact ha i

/-- **[GE.E24q]** Reindex the full fermion product on graphs without
closed quark walks. Only matrices at actual target starts are required. -/
theorem gluonPdfFermions_relabel_open (wf : Γ.g.WellFormed)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (t : Term Γ) (u : Term (Γ.relabel v e)) (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (d : ℂ) (σ : Assign Γ) (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (hm : ∀ h ∈ pdfStarts Γ, let hs := h :: walkQuark (Γ := Γ) Γ.g.nH h
                             gluonPdfChain u J η d b (hs.map e) false =
                               gluonPdfChain t H η d a hs false) :
    gluonPdfFermions u J η d (fun i => σ (e.symm i)) b = gluonPdfFermions t H η d σ a := by
  rw [fermions_open u J η d (fun i => σ (e.symm i)) b (no_return_relabel v e wf ha),
    fermions_open t H η d σ a ha]
  refine ((pdfStarts_relabel v e).map _).prod_eq.trans ?_
  refine (congrArg List.prod List.map_map).trans ?_
  exact congrArg List.prod (List.map_congr_left fun h hh =>
    pdfPathEntry_relabel v e wf t u H J η d σ a b h (hm h hh))

/-- **[GE.E24f]** A vector or absent slot is unchanged by choice of
component representative. Only a shared metric can change its name. -/
theorem GluonNet.Transport.slot_eq {Δ : CutGraph nf} {p : Fin Γ.g.nH ≃ Fin Δ.g.nH}
    {a : GluonNetResult Γ} {b : GluonNetResult Δ} (h : GluonNet.Transport p a b)
    (i : Fin Γ.g.nH) (free : ∀ k, a.slot i ≠ some [(1,[.idx k])]) :
    b.slot (p i) = a.slot i := by
  obtain ⟨_,_,_,_,hs⟩ := h
  obtain ⟨s,ha,hb⟩ := hs i
  rw [ha,hb]
  cases s with
  | none => rfl
  | some x =>
    cases x with
    | slot => exact (free _ ha).elim
    | vec => rfl

/-- **[GE.E24f]** Transport a quark vertex whose incident gluon has
a resolved vector or an absent slot. -/
theorem gluonPdfQuarkVertex_relabel (wf : Γ.g.WellFormed)
    (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (ht : GluonNet.Transport (Δ := Γ.relabel v e) e a b) (x : Fin Γ.g.nV) (f : Fin nf)
    (hx : Γ.g.kind x = .qqg f)
    (free : ∀ i, findField Γ x .gluon 0 = some i → ∀ k, a.slot i ≠ some [(1,[.idx k])]) :
    gluonPdfQuarkVertex b (v x) = gluonPdfQuarkVertex a x := by
  have sig : (Γ.g.kind x).signature =
      some ({.quark f,.antiquark f,.gluon} : Multiset (FieldKind nf)) := by rw [hx]; rfl
  obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
  case inr => rw [hx] at bad; cases bad
  unfold gluonPdfQuarkVertex
  rw [pdf_slot_unique (Γ := Γ) v e x .gluon (by simp [hs])]
  cases hi : findField Γ x .gluon 0 with
  | none => rfl
  | some i =>
    simp only [Option.map_some,relabel_side]
    erw [ht.slot_eq i (free i hi)]

/-- **[GE.E24g]** A chain matrix is unchanged if its propagators and
inserted vertices agree. The initial target contributes no vertex. -/
theorem gluonPdfChain_relabel (t : Term Γ) (u : Term (Γ.relabel v e))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (he : J.extra = H.extra) (hl : J.lsq = H.lsq)
    (hs : List (Fin Γ.g.nH)) (closed : Bool)
    (line : ∀ i ∈ hs, quarkLineD u J η (e i) = quarkLineD t H η i)
    (vertex : ∀ i ∈ hs, (closed || Γ.g.kind (Γ.g.vtx i) != .target) = true →
      gluonPdfQuarkVertex b (v (Γ.g.vtx i)) = gluonPdfQuarkVertex a (Γ.g.vtx i)) :
    gluonPdfChain u J η d b (hs.map e) closed = gluonPdfChain t H η d a hs closed := by
  have flat (xs : GluonNetLine) : flatMatD J d xs = flatMatD H d xs := by
    unfold flatMatD
    rw [he,hl]
  unfold gluonPdfChain
  dsimp only
  erw [flat,← List.map_reverse,List.flatMap_map]
  apply congrArg (flatMatD H d)
  apply congrArg (List.foldr fmul fone)
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_reverse.mp hi
  simp only [relabel_vtx,relabel_kind]
  erw [line i h]
  split
  · rename_i hcond
    rw [vertex i h hcond]
  · rfl

/-- **[GE.E12a]** Each subsequent step is an outgoing quark. -/
private theorem walk_field (n : ℕ) (i j : Fin Γ.g.nH)
    (hj : j ∈ walkQuark (Γ := Γ) n i) : ∃ f, Γ.g.field j = .quark f := by
  induction n generalizing i with
  | zero => simp [walkQuark] at hj
  | succ n ih =>
    rw [walkQuark] at hj
    cases hn : nextQuark (Γ := Γ) i with
    | none => simp [hn] at hj
    | some k =>
      rw [hn] at hj
      rcases List.mem_cons.mp hj with rfl|h
      · dsimp only [nextQuark] at hn
        split at hn
        · contradiction
        · split at hn <;> try contradiction
          unfold findField at hn
          exact ⟨_,of_decide_eq_true (List.mem_filter.mp (List.mem_of_getElem? hn)).2⟩
      · exact ih k h

/-- **[G.38]** The vertex guard used in the staged bare evaluator. -/
def pdfKinds (Γ : CutGraph nf) : Prop :=
  ∀ x, match Γ.g.kind x with
    | .target | .qqg _ | .ggg | .eikonalG | .pdfOp .gluon => True
    | _ => False

/-- **[GE.E24f]** Every outgoing quark away from the target in this
scope belongs to a quark-gluon vertex. -/
private theorem quark_kind (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (i : Fin Γ.g.nH) (f : Fin nf) (hi : Γ.g.field i = .quark f)
    (hnt : Γ.g.kind (Γ.g.vtx i) ≠ .target) :
    ∃ g, Γ.g.kind (Γ.g.vtx i) = .qqg g := by
  let x := Γ.g.vtx i
  have hm : FieldKind.quark f ∈ (Γ.g.halfEdgesAt x).val.map Γ.g.field :=
    Multiset.mem_map.mpr ⟨i,by simp [FGraph.halfEdgesAt,x],hi⟩
  have h := hk x
  change Γ.g.kind x ≠ .target at hnt
  change ∃ g, Γ.g.kind x = .qqg g
  cases hx : Γ.g.kind x <;> rw [hx] at h <;> try contradiction
  case qqg g => exact ⟨g,rfl⟩
  case pdfOp a =>
    cases a <;> try contradiction
    have sig : (Γ.g.kind x).signature = some ({.gluon,.eikonal} : Multiset (FieldKind nf)) :=
      by rw [hx]; rfl
    obtain hs | ⟨a,ha,hs⟩ := wf.signature x _ sig
    · simp [hs] at hm
    · rw [hx] at ha
      cases ha
      simp [hs,Parton.toField,FieldKind.dual] at hm
  all_goals
    obtain ⟨s,hs⟩ : ∃ s, (Γ.g.kind x).signature = some s := by rw [hx]; exact ⟨_,rfl⟩
    obtain hh | ⟨_,bad,_⟩ := wf.signature x s hs
    · simp [hx,VertexKind.signature] at hs
      simp [hh,← hs] at hm
    · rw [hx] at bad; contradiction


open Chain.Dummy

/-- **[GE.E24f]** The gluon slot can carry a shared dummy index. Its
coupling and side are independent of the index name. -/
theorem gluonPdfQuarkVertex_rename (wf : Γ.g.WellFormed)
    (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e)) (p : Equiv.Perm ℕ)
    (slot : ∀ i, b.slot (e i) = (a.slot i).map (List.map (term p)))
    (x : Fin Γ.g.nV) (f : Fin nf) (hx : Γ.g.kind x = .qqg f) :
    gluonPdfQuarkVertex b (v x) = (gluonPdfQuarkVertex a x).map (term p) := by
  have sig : (Γ.g.kind x).signature =
      some ({.quark f,.antiquark f,.gluon} : Multiset (FieldKind nf)) := by rw [hx]; rfl
  obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
  case inr => rw [hx] at bad; cases bad
  unfold gluonPdfQuarkVertex
  rw [pdf_slot_unique (Γ := Γ) v e x .gluon (by simp [hs])]
  cases hi : findField Γ x .gluon 0 with
  | none => rfl
  | some i =>
    simp only [Option.map_some,relabel_side]
    erw [slot i]
    cases a.slot i with
    | none => rfl
    | some u => exact fsmul_rename p _ u

/-- **[GE.E24g]** Arbitrarily crossed shared indices are allowed. The
matrix at a specified start is unchanged, for both paths and cycles. -/
theorem gluonPdfChain_rename (k : Kin nf) (R : MomentumRouting Γ)
    (S : MomentumRouting (Γ.relabel v e)) (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (d : ℂ) (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (p : Equiv.Perm ℕ) (he : J.extra = H.extra) (hl : J.lsq = H.lsq)
    (hs : List (Fin Γ.g.nH)) (closed : Bool)
    (line : ∀ i ∈ hs, quarkLineD (Term.base k S) J η (e i) = quarkLineD (Term.base k R) H η i)
    (vertex : ∀ i ∈ hs, (closed || Γ.g.kind (Γ.g.vtx i) != .target) = true →
      gluonPdfQuarkVertex b (v (Γ.g.vtx i)) =
        (gluonPdfQuarkVertex a (Γ.g.vtx i)).map (term p)) :
    gluonPdfChain (Term.base k S) J η d b (hs.map e) closed =
      gluonPdfChain (Term.base k R) H η d a hs closed := by
  have flat (xs : GluonNetLine) : flatMatD J d xs = flatMatD H d xs := by
    unfold flatMatD
    rw [he,hl]
  unfold gluonPdfChain
  dsimp only
  erw [flat,← List.map_reverse,List.flatMap_map]
  conv => rhs; rw [← flatMatD_rename p,← fold_rename,List.map_flatMap]
  apply congrArg (flatMatD H d)
  apply congrArg (List.foldr fmul fone)
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_reverse.mp hi
  simp only [relabel_vtx,relabel_kind]
  erw [line i h]
  split
  · rename_i hcond
    rw [vertex i h hcond]
    simp only [List.map_cons,List.map_nil,quarkLineD_fixed]
  · simp only [List.map_cons,List.map_nil,quarkLineD_fixed]

/-- **[G.38]** The fermion factor of a bare term transports on open
chains with arbitrary shared metric slots. This includes arbitrary numbers of
paths and arbitrary relabellings of the target endpoints. -/
theorem gluonPdfFermions_shared (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (k : Kin nf) (R : MomentumRouting Γ) (S : MomentumRouting (Γ.relabel v e))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (p : Equiv.Perm ℕ)
    (slot : ∀ i, b.slot (e i) = (a.slot i).map (List.map (term p)))
    (he : J.extra = H.extra) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i) :
    gluonPdfFermions (Term.base k S) J η d (fun i => σ (e.symm i)) b =
      gluonPdfFermions (Term.base k R) H η d σ a := by
  apply gluonPdfFermions_relabel_open v e wf ha
  intro h hh
  apply gluonPdfChain_rename v e k R S H J η d a b p he hl
  · exact fun i _ => quarkLineD_relabel_bare v e _ _ _ _ _ (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hl hm hc i
  intro i hi hnt
  simp at hnt
  rcases List.mem_cons.mp hi with rfl|hmem
  · exact (hnt (beq_iff_eq.mp (List.mem_filter.mp hh).2)).elim
  obtain ⟨f,hf⟩ := walk_field _ _ _ hmem
  obtain ⟨g,hg⟩ := quark_kind wf hk i f hf hnt
  exact gluonPdfQuarkVertex_rename v e wf a b p slot _ g hg

/-- **[G.38]** The fermion factor of a bare term transports on open
chains without shared metric slots. This includes arbitrary numbers of
paths and arbitrary relabellings of the target endpoints. -/
theorem gluonPdfFermions_bare_open (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (k : Kin nf) (R : MomentumRouting Γ) (S : MomentumRouting (Γ.relabel v e))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (ht : GluonNet.Transport (Δ := Γ.relabel v e) e a b)
    (free : ∀ i m, a.slot i ≠ some [(1,[.idx m])])
    (he : J.extra = H.extra) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i) :
    gluonPdfFermions (Term.base k S) J η d (fun i => σ (e.symm i)) b =
      gluonPdfFermions (Term.base k R) H η d σ a := by
  apply gluonPdfFermions_relabel_open v e wf ha
  intro h hh
  apply gluonPdfChain_relabel v e _ _ _ _ _ _ _ _ he hl
  · exact fun i _ => quarkLineD_relabel_bare v e _ _ _ _ _ (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hl hm hc i
  intro i hi hnt
  simp at hnt
  rcases List.mem_cons.mp hi with rfl|hmem
  · exact (hnt (beq_iff_eq.mp (List.mem_filter.mp hh).2)).elim
  obtain ⟨f,hf⟩ := walk_field _ _ _ hmem
  obtain ⟨g,hg⟩ := quark_kind wf hk i f hf hnt
  exact gluonPdfQuarkVertex_relabel v e wf a b ht _ g hg (fun j _ => free j)

open GluonNet in
/-- **[G.38]** Reindex the complete resolution sum for bare open chains
without shared indices. The restriction on slots is tested only on
successful contractions, before relabelling. -/
theorem resolutionSum_bare_open (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (k : Kin nf) (R : MomentumRouting Γ) (S : MomentumRouting (Γ.relabel v e))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ)
    (he : J.extra = H.extra) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i)
    {xs ys : List (Fin Γ.g.nH)} {vs ls vs' ls' : List (Piece Γ.g.nH)}
    {V L V' L' : List (List (Piece Γ.g.nH))}
    (h : ys.Perm (xs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls')
    (hv : blocks (signature e) V = blocks (signature (Equiv.refl _)) V')
    (hp : blocks (signature e) L = blocks (signature (Equiv.refl _)) L')
    (free : ∀ z ∈ V.sections.product L.sections, ∀ net,
      contract? H d xs (vs ++ z.1) (ls ++ z.2) = some net →
      ∀ i m, net.slot i ≠ some [(1,[.idx m])]) :
    resolutionSum H d xs vs ls V L (gluonPdfFermions (Term.base k R) H η d σ) =
      resolutionSum J d ys vs' ls' V' L'
        (gluonPdfFermions (Term.base k S) J η d (fun i => σ (e.symm i))) := by
  apply resolutionSum_relabel_on v e H J hl d h a b hv hp
  intro z hz x y hxy ht
  exact (gluonPdfFermions_bare_open v e wf hk ha k R S H J η d σ x y ht
    (free z hz x hxy) he hl hm hc).symm

open GluonNet in
/-- **[G.38]** Reindex the complete resolution sum for bare open chains
with shared indices. External vectors are fixed under renaming. -/
theorem resolutionSum_shared (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (k : Kin nf) (R : MomentumRouting Γ) (S : MomentumRouting (Γ.relabel v e))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ)
    (he : J.extra = H.extra) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i)
    {xs ys : List (Fin Γ.g.nH)} {vs ls vs' ls' : List (Piece Γ.g.nH)}
    {V L V' L' : List (List (Piece Γ.g.nH))}
    (h : ys.Perm (xs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls')
    (hv : blocks (signature e) V = blocks (signature (Equiv.refl _)) V')
    (hp : blocks (signature e) L = blocks (signature (Equiv.refl _)) L')
    (fixed : ∀ z ∈ V.sections.product L.sections,
      FixedEnds ((vs ++ z.1) ++ (ls ++ z.2))) :
    resolutionSum H d xs vs ls V L (gluonPdfFermions (Term.base k R) H η d σ) =
      resolutionSum J d ys vs' ls' V' L'
        (gluonPdfFermions (Term.base k S) J η d (fun i => σ (e.symm i))) := by
  apply resolutionSum_relabel_pairs v e H J hl d h a b hv hp
  intro z hz z' hw hw' x y hx hy _
  obtain ⟨p,slot⟩ := contract_rename v e H J d h hw hw' (fixed z hz) hx hy
  exact (gluonPdfFermions_shared v e wf hk ha k R S H J η d σ x y p slot he hl hm hc).symm

namespace GluonNet

/-- **[G.38]** The ports on which the evaluator performs its contraction. -/
def pdfPorts (Γ : CutGraph nf) : List (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).filter fun h =>
    Γ.g.field h == .gluon && !(Γ.g.kind (Γ.g.vtx h) == .target)

/-- **[G.38]** Arbitrary relabelling reorders the active ports. -/
theorem pdfPorts_relabel :
    (pdfPorts (Γ.relabel v e)).Perm ((pdfPorts Γ).map e) := by
  unfold pdfPorts
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map e.injective)).mpr fun y => ?_
  obtain ⟨i,rfl⟩ := e.surjective y
  rw [List.mem_map_of_injective e.injective]
  erw [List.mem_filter,List.mem_filter,relabel_field,relabel_vtx,relabel_kind]
  simp only [List.mem_finRange]

/-- **[G.38]** Lift pointwise transport at the ports to a wiring relation. -/
private theorem ports_wiring
    (f g : Fin Γ.g.nH → List (Piece Γ.g.nH))
    (h : ∀ i, g (e i) = (f i).map (Piece.rename e)) :
    Wiring e ((pdfPorts Γ).flatMap f) ((pdfPorts (Γ.relabel v e)).flatMap g) := by
  apply Wiring.of_perm
  refine ((pdfPorts_relabel v e).flatMap_right g).trans ?_
  erw [List.flatMap_map,List.map_flatMap]
  exact List.Perm.of_eq (List.flatMap_congr fun i _ => h i)

/-- **[G.38]** Quark slot markers and Wilson vectors transport together. -/
theorem pdfFixedVertex_relabel :
    Wiring e ((pdfPorts Γ).flatMap (fixedVertex Γ))
      ((pdfPorts (Γ.relabel v e)).flatMap (fixedVertex (Γ.relabel v e))) := by
  apply ports_wiring v e
  intro i
  unfold fixedVertex
  simp only [relabel_vtx,relabel_kind,relabel_side]
  cases Γ.g.kind (Γ.g.vtx i) <;> rfl

/-- **[G.38]** The covariant target basis follows its assigned spin under
any relabelling, independently of the number of target legs. -/
theorem pdfTargetEnd_relabel (σ : Assign Γ) :
    Wiring e ((pdfPorts Γ).flatMap (targetEnd Γ fun i => spin4 (Γ.g.field i) (σ i).1))
      ((pdfPorts (Γ.relabel v e)).flatMap (targetEnd (Γ.relabel v e) fun j =>
        spin4 ((Γ.relabel v e).g.field j) (σ (e.symm j)).1)) := by
  apply ports_wiring v e
  intro i
  have spin (j : Fin Γ.g.nH) :
      spin4 ((Γ.relabel v e).g.field (e j)) (σ (e.symm (e j))).1 =
      spin4 (Γ.g.field j) (σ j).1 := by
    change spin4 (Γ.g.field (e.symm (e j))) (σ (e.symm (e j))).1 = _
    rw [Equiv.symm_apply_apply]
  unfold targetEnd
  simp only [relabel_pair,relabel_vtx,relabel_kind]
  erw [spin]
  split
  · rw [Equiv.symm_apply_apply]; rfl
  · rfl

end GluonNet
end DISFact.GE
