import DISFact.Graphs.GluonPdfChains

/-! # [G.38] Closed quark walks in the order-two gluon PDF -/

namespace DISFact.GE.GluonCycles

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The specified pair consumes all powers of the coupling. -/
theorem exhaust (power : Γ.g.gPower ≤ 2)
    {x y : Fin Γ.g.nV} (ne : x ≠ y) (hx : (Γ.g.kind x).gPower = 1)
    (hy : (Γ.g.kind y).gPower = 1) (z : Fin Γ.g.nV) (hz : (Γ.g.kind z).gPower ≠ 0) :
    z = x ∨ z = y := by
  by_contra! h
  have le : (∑ i ∈ ({z,x,y} : Finset _), (Γ.g.kind i).gPower) ≤ Γ.g.gPower :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  simp [h.1,h.2,ne,hx,hy] at le
  omega

/-- **[G.38]** A unique field occurrence determines its half-edge. -/
theorem unique {x : Fin Γ.g.nV} {f : FieldKind nf} {i j : Fin Γ.g.nH}
    (hc : ((Γ.g.halfEdgesAt x).val.map Γ.g.field).count f = 1)
    (hi : Γ.g.vtx i = x) (hj : Γ.g.vtx j = x)
    (fi : Γ.g.field i = f) (fj : Γ.g.field j = f) : i = j := by
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp ((pdf_slot_count (Γ := Γ) x f).trans hc)
  have eq (b : Fin Γ.g.nH) (hv : Γ.g.vtx b = x) (hf : Γ.g.field b = f) : b = a := by
    have hm : b ∈ (hList Γ x).filter (fun u => Γ.g.field u = f) := by simp [hList,hv,hf]
    simpa [ha] using hm
  exact (eq i hi fi).trans (eq j hj fj).symm

/-- **[G.38]** Membership in the vertex signature. -/
theorem incident {x : Fin Γ.g.nV} {i : Fin Γ.g.nH} (hi : Γ.g.vtx i = x) :
    Γ.g.field i ∈ (Γ.g.halfEdgesAt x).val.map Γ.g.field :=
  Multiset.mem_map.mpr ⟨i,by simp [FGraph.halfEdgesAt,hi],rfl⟩

/-- **[G.38]** The three slots of a quark vertex. -/
theorem slots (wf : Γ.g.WellFormed) {x : Fin Γ.g.nV} {f : Fin nf}
    (hx : Γ.g.kind x = .qqg f) :
    (Γ.g.halfEdgesAt x).val.map Γ.g.field = {.quark f,.antiquark f,.gluon} := by
  have sig : (Γ.g.kind x).signature =
      some ({.quark f,.antiquark f,.gluon} : Multiset (FieldKind nf)) := by rw [hx]; rfl
  obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
  · exact hs
  · rw [hx] at bad; cases bad

/-- **[G.38]** Every successor at an ordinary vertex has the incoming
flavour and determines the vertex of the paired end. -/
private theorem step (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    {i j : Fin Γ.g.nH} (h : nextQuark (Γ := Γ) i = some j) :
    Γ.g.vtx j = Γ.g.vtx (Γ.g.pair i) ∧ ∃ f, Γ.g.field i = .quark f ∧
      Γ.g.field j = .quark f ∧ Γ.g.kind (Γ.g.vtx j) = .qqg f := by
  dsimp only [nextQuark] at h
  split at h
  · contradiction
  · rename_i ht
    split at h <;> try contradiction
    rename_i f hf
    unfold findField at h
    obtain ⟨hv,hj⟩ := List.mem_filter.mp (List.mem_of_getElem? h)
    simp [hList] at hv
    replace hj := of_decide_eq_true hj
    obtain ⟨g,hg⟩ := quark_kind wf hk j f hj (by rw [hv]; exact ht)
    have m := incident (Γ := Γ) (i := j) rfl
    simp [slots wf hg,hj] at m
    subst g
    exact ⟨hv,f,hf,hj,hg⟩

/-- **[G.38]** A visited half-edge has a predecessor. -/
private theorem pred (n : ℕ) {i j : Fin Γ.g.nH} (h : j ∈ walkQuark (Γ := Γ) n i) :
    ∃ a, nextQuark (Γ := Γ) a = some j ∧ (a = i ∨ a ∈ walkQuark (Γ := Γ) n i) := by
  induction n generalizing i with
  | zero => simp [walkQuark] at h
  | succ n ih =>
    cases he : nextQuark (Γ := Γ) i with
    | none => simp [walkQuark,he] at h
    | some b =>
      simp only [walkQuark,he,List.mem_cons] at h ⊢
      rcases h with rfl|h
      · exact ⟨i,he,.inl rfl⟩
      obtain ⟨a,ha,hm⟩ := ih h
      exact ⟨a,ha,.inr hm⟩


/-- **[G.38]** With no emission vertex every eikonal line is the cut. -/
theorem cut (pdf : Γ.IsPDF .gluon) (hn : ∀ x, Γ.g.kind x ≠ .eikonalG)
    (i : Fin Γ.g.nH) (hi : Γ.g.field i = .eikonal) : Γ.IsCutEikonal i := by
  obtain ⟨_,a,b,_,_,_,hor,hp,hb⟩ := pdf.wilson_paths i hi
  have eq : a = b := by
    cases hp with
    | refl => rfl
    | tail _ h => exact (hn _ h.2.2.1).elim
  subst b
  rcases hor with rfl | h
  · exact hb
  rw [h] at hb
  obtain ⟨⟨h₁,h₂,h₃⟩,_⟩ := hb
  rw [Γ.g.pair_invol] at h₂ h₃
  exact ⟨⟨h₂,h₁,Ne.symm h₃⟩,hi⟩

/-- **[G.38]** When all Wilson lines are cut, a nonempty set of
ordinary vertices with only zero-order neighbours outside must touch
the target. An operator can only go back along its unique gluon. -/
theorem touches (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (X : Finset (Fin Γ.g.nV)) (nonempty : X.Nonempty)
    (hn : ∀ x, Γ.g.kind x ≠ .eikonalG)
    (out : ∀ h, Γ.g.vtx h ∈ X → Γ.g.vtx (Γ.g.pair h) ∉ X →
      (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).gPower = 0)
    (good : ∀ x ∈ X, Γ.LegVertexOK x) :
    ∃ h, Γ.g.vtx h ∈ X ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target := by
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp pdf.one_target
  have tgt : Γ.g.kind t = .target :=
    (Finset.mem_filter.mp (show t ∈ Γ.verticesOfKind .target by rw [ht]; simp)).2
  by_contra! bad
  have invariant (z) (p : Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
      Γ.g.vtx (Γ.g.pair h) = b ∧ ¬Γ.IsCutEikonal h) x z) :
      z ∈ X ∨ (Γ.g.kind z = .pdfOp .gluon ∧ ∃ i, Γ.g.vtx i = z ∧
        Γ.g.field i = .gluon ∧ Γ.g.vtx (Γ.g.pair i) ∈ X) := by
    induction p with
    | refl => exact .inl hx
    | @tail a b _ edge ih =>
      obtain ⟨h,rfl,rfl,nc⟩ := edge
      have he : Γ.g.field h ≠ .eikonal := fun he => nc (cut pdf hn h he)
      rcases ih with ha | ⟨op,i,hi,hg,hm⟩
      · by_cases hb : Γ.g.vtx (Γ.g.pair h) ∈ X
        · exact .inl hb
        have hn' := bad h ha
        have zero := out h ha hb
        have types := hk (Γ.g.vtx (Γ.g.pair h))
        have op : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .pdfOp .gluon := by
          cases hv : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) <;>
            rw [hv] at zero types <;> try contradiction
          case pdfOp a => cases a <;> first | contradiction | rfl
        have ne : Γ.g.field (Γ.g.pair h) ≠ .eikonal := by
          rw [pdf.wf.dual]
          cases hh : Γ.g.field h <;> simp [FieldKind.dual]; exact he hh
        have g := pdf.op_orient _ op ne
        split at g <;> exact .inr ⟨op,_,rfl,g,by rw [Γ.g.pair_invol]; exact ha⟩
      · have g := pdf.op_orient h op he
        have sig : (Γ.g.kind (Γ.g.vtx h)).signature =
            some ({.gluon,.eikonal} : Multiset (FieldKind nf)) := by rw [op]; rfl
        have one : ((Γ.g.halfEdgesAt (Γ.g.vtx h)).val.map Γ.g.field).count .gluon = 1 := by
          obtain hs | ⟨a,ha,hs⟩ := pdf.wf.signature _ _ sig
          · simp [hs]
          · rw [op] at ha
            cases ha
            simp [hs,Parton.toField,FieldKind.dual]
        have eq := unique (Γ := Γ) one hi rfl hg (by split at g <;> exact g)
        exact .inl (eq ▸ hm)
  rcases invariant t (pdf.wilson_reach x t tgt) with h|⟨h,_⟩
  · exact (good t h).1 tgt
  rw [tgt] at h
  contradiction

/-- **[G.38]** A quark two-cycle is a forbidden single-leg correction
when the coupling order is at most two. -/
private theorem no_two (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (power : Γ.g.gPower ≤ 2) {i j : Fin Γ.g.nH}
    (hij : nextQuark (Γ := Γ) i = some j) (hji : nextQuark (Γ := Γ) j = some i)
    (ne : Γ.g.vtx i ≠ Γ.g.vtx j) : False := by
  obtain ⟨vj,f,fi,fj,kj⟩ := step pdf.wf hk hij
  obtain ⟨vi,g,_,fi',ki⟩ := step pdf.wf hk hji
  rw [fi] at fi'
  cases fi'
  let X : Finset (Fin Γ.g.nV) := {Γ.g.vtx i,Γ.g.vtx j}
  have mi : Γ.g.vtx i ∈ X := by simp [X]
  have mj : Γ.g.vtx j ∈ X := by simp [X]
  have kind (x) (hx : x ∈ X) : Γ.g.kind x = .qqg f := by
    simp [X] at hx
    rcases hx with rfl|rfl <;> assumption
  have good (x) (hx : x ∈ X) : Γ.LegVertexOK x := by
    simp [CutGraph.LegVertexOK,kind x hx,VertexKind.photonFlavor]
  have out (x) (hx : x ∉ X) : (Γ.g.kind x).gPower = 0 := by
    by_contra hz
    apply hx
    simp only [X,Finset.mem_insert,Finset.mem_singleton]
    exact exhaust (Γ := Γ) power ne (by rw [ki];rfl) (by rw [kj];rfl) x hz
  have hn (x) : Γ.g.kind x ≠ .eikonalG := by
    by_cases hx : x ∈ X
    · exact (good x hx).2.2.2
    intro he
    have h := out x hx
    rw [he] at h
    contradiction
  obtain ⟨t,mt,ht⟩ := touches pdf hk X ⟨_,mi⟩ hn (fun _ _ => out _) good
  have exit (h) (m : Γ.g.vtx h ∈ X) (hm : Γ.g.vtx (Γ.g.pair h) ∉ X) :
      Γ.g.field h = .gluon := by
    have sig := slots pdf.wf (kind _ m)
    have inc := incident (Γ := Γ) (i := h) rfl
    simp [sig] at inc
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at m
    rcases inc with q|q|q
    · have one : ((Γ.g.halfEdgesAt (Γ.g.vtx h)).val.map Γ.g.field).count (.quark f) = 1 :=
        by simp [sig]
      rcases m with a|a
      · have e := unique (Γ := Γ) one rfl a.symm q fi
        exact (hm (by rw [e,← vj]; exact mj)).elim
      · have e := unique (Γ := Γ) one rfl a.symm q fj
        exact (hm (by rw [e,← vi]; exact mi)).elim
    · have one : ((Γ.g.halfEdgesAt (Γ.g.vtx h)).val.map Γ.g.field).count (.antiquark f) = 1 :=
        by simp [sig]
      rcases m with a|a
      · have e := unique (Γ := Γ) one rfl (a.trans vi).symm q (by rw [pdf.wf.dual,fj];rfl)
        exact (hm (by rw [e,Γ.g.pair_invol]; exact mj)).elim
      · have e := unique (Γ := Γ) one rfl (a.trans vj).symm q (by rw [pdf.wf.dual,fi];rfl)
        exact (hm (by rw [e,Γ.g.pair_invol]; exact mi)).elim
    · exact q
  have ex (h h') (m : Γ.g.vtx h ∈ X) (n : Γ.g.vtx h' ∈ X)
      (mh : Γ.g.vtx (Γ.g.pair h) ∉ X) (nh : Γ.g.vtx (Γ.g.pair h') ∉ X)
      (eq : Γ.g.vtx h = Γ.g.vtx h') : h = h' :=
    unique (Γ := Γ) (x := Γ.g.vtx h) (f := .gluon)
      (by simp [slots pdf.wf (kind _ m)]) rfl eq.symm (exit h m mh) (exit h' n nh)
  have nt : Γ.g.vtx (Γ.g.pair t) ∉ X := fun h => (good _ h).1 ht
  apply pdf.no_target_leg X
  refine ⟨good,⟨_,mi,?_⟩,⟨t,mt,ht⟩,?_⟩
  · intro z hz
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact .refl
    · exact .single ⟨mj,mi,j,rfl,vi.symm⟩
  · rintro h h' ⟨m,mh,hn⟩ ⟨n,nh,hn'⟩
    have d : Γ.g.vtx h ≠ Γ.g.vtx t := fun e => hn (by rw [ex h t m mt mh nt e]; exact ht)
    have d' : Γ.g.vtx h' ≠ Γ.g.vtx t := fun e => hn' (by rw [ex h' t n mt nh nt e]; exact ht)
    apply ex h h' m n mh nh
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at m n mt
    grind

/-- **[G.38]** A returning walk in the staged order-two scope must be
a tadpole. Thus changing the half-edge order cannot rotate the trace. -/
theorem self_return (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ) (power : Γ.g.gPower ≤ 2)
    (i : Fin Γ.g.nH) (hi : i ∈ walkQuark (Γ := Γ) Γ.g.nH i) :
    nextQuark (Γ := Γ) i = some i := by
  obtain ⟨a,ha,hm⟩ := pred _ hi
  rcases hm with rfl|hm
  · exact ha
  obtain ⟨_,hpre,_⟩ := pred _ hm
  obtain ⟨_,f,fa,fi,ki⟩ := step pdf.wf hk ha
  obtain ⟨_,g,_,fa',ka⟩ := step pdf.wf hk hpre
  rw [fa] at fa'
  cases fa'
  have eq (x y : Fin Γ.g.nH) (fx : Γ.g.field x = .quark f) (fy : Γ.g.field y = .quark f)
      (kx : Γ.g.kind (Γ.g.vtx x) = .qqg f) (he : Γ.g.vtx x = Γ.g.vtx y) : x = y :=
    unique (Γ := Γ) (x := Γ.g.vtx x) (by simp [slots pdf.wf kx]) rfl he.symm fx fy
  by_cases ne : Γ.g.vtx i = Γ.g.vtx a
  · rw [eq _ _ fi fa ki ne] at ha ⊢; exact ha
  have suc : ∃ j, nextQuark (Γ := Γ) i = some j := by
    cases hn : nextQuark (Γ := Γ) i with
    | some j => exact ⟨j,rfl⟩
    | none =>
      have empty (n : ℕ) : walkQuark (Γ := Γ) n i = [] := by cases n <;> simp [walkQuark,hn]
      simp [empty] at hi
  obtain ⟨j,hj⟩ := suc
  obtain ⟨_,g,fi',fj,kj⟩ := step pdf.wf hk hj
  rw [fi] at fi'
  cases fi'
  rcases exhaust (Γ := Γ) power ne (by rw [ki];rfl) (by rw [ka];rfl)
      (Γ.g.vtx j) (by rw [kj];exact one_ne_zero) with h|h
  · rwa [eq _ _ fj fi kj h] at hj
  · rw [eq _ _ fj fa kj h] at hj
    exact (no_two pdf hk power hj ha ne).elim

/-- **[G.38]** A self-loop walk consists only of its start. -/
private theorem repeat_only {i : Fin Γ.g.nH} (h : nextQuark (Γ := Γ) i = some i)
    (n : ℕ) (j : Fin Γ.g.nH) (hj : j ∈ walkQuark (Γ := Γ) n i) : j = i := by
  induction n with
  | zero => simp [walkQuark] at hj
  | succ n ih =>
    simp only [walkQuark,h,List.mem_cons] at hj
    exact hj.elim id ih

/-- **[G.38]** Closed chain starts as used by the evaluator. -/
def starts (Γ : CutGraph nf) : List (Fin Γ.g.nH) :=
  ((List.finRange Γ.g.nH).filter fun h =>
    match Γ.g.field h with | .quark _ => true | _ => false).filter fun h =>
      let w := walkQuark (Γ := Γ) Γ.g.nH h
      w.contains h && w.all (fun j => decide (h ≤ j))

/-- **[G.38]** Minimality is automatic for the one-vertex cycles allowed
by the order and target-leg restrictions. -/
private theorem mem_start (single : ∀ i : Fin Γ.g.nH,
    i ∈ walkQuark (Γ := Γ) Γ.g.nH i → nextQuark (Γ := Γ) i = some i) (i : Fin Γ.g.nH) :
    i ∈ starts Γ ↔ i ∈ walkQuark (Γ := Γ) Γ.g.nH i := by
  simp only [starts,List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,
    List.contains_iff_mem,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun h => h.2.1,fun h => ⟨?_,h,?_⟩⟩
  · have hi := single i h
    dsimp only [nextQuark] at hi
    split at hi
    · contradiction
    split at hi <;> try contradiction
    rename_i f hf
    rw [hf]
  · intro j hj
    rw [repeat_only (single i h) _ j hj]

/-- **[G.38]** The least-edge convention selects corresponding starts. -/
theorem starts_perm (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ) (power : Γ.g.gPower ≤ 2) :
    (starts (Γ.relabel v e)).Perm ((starts Γ).map e) := by
  have nd (Δ : CutGraph nf) : (starts Δ).Nodup :=
    ((List.nodup_finRange _).filter _).filter _
  have single (i : Fin (Γ.relabel v e).g.nH)
      (h : i ∈ walkQuark (Γ := Γ.relabel v e) (Γ.relabel v e).g.nH i) :
      nextQuark (Γ := Γ.relabel v e) i = some i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    erw [walkQuark_relabel v e pdf.wf,List.mem_map_of_injective e.injective] at h
    erw [nextQuark_relabel v e pdf.wf,self_return pdf hk power j h]
    rfl
  refine (List.perm_ext_iff_of_nodup (nd (Γ.relabel v e)) ((nd Γ).map e.injective)).mpr fun y => ?_
  obtain ⟨j,rfl⟩ := e.surjective y
  erw [mem_start single,List.mem_map_of_injective e.injective,
    mem_start (self_return pdf hk power),walkQuark_relabel v e pdf.wf,
    List.mem_map_of_injective e.injective]
  rfl

/-- **[G.38]** A trace has a single quark propagator and a single vertex. -/
private theorem cycle_single (i : Fin Γ.g.nH) (h : nextQuark (Γ := Γ) i = some i) :
    gluonPdfCycle Γ i = [i] := by
  have aux (n : ℕ) : (walkQuark (Γ := Γ) n i).takeWhile (· != i) = [] := by
    cases n <;> simp [walkQuark,h]
  rw [gluonPdfCycle,aux]

/-- **[G.38]** Split the actual fermion factor into the two products. -/
private theorem products (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (a : GluonNetResult Γ) :
    gluonPdfFermions t H η d σ a =
      ((pdfStarts Γ).map (pdfPathEntry t H η d σ a)).prod *
      ((starts Γ).map fun i => Matrix.trace
        (gluonPdfChain t H η d a (gluonPdfCycle Γ i) true)).prod := rfl

set_option maxHeartbeats 600000 in
/-- **[G.38]** Open entries and closed traces transport simultaneously,
without a no-return assumption or a cyclicity hypothesis. -/
theorem fermions (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ) (power : Γ.g.gPower ≤ 2)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e)) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (d : ℂ) (σ : Assign Γ)
    (a : GluonNetResult Γ) (b : GluonNetResult (Γ.relabel v e))
    (p : Equiv.Perm ℕ) (slot : ∀ i, b.slot (e i) = (a.slot i).map (List.map (Chain.Dummy.term p))) :
    gluonPdfFermions (Term.base k S) J η d (fun i => σ (e.symm i)) b =
      gluonPdfFermions (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ a := by
  let H : HardSplit Γ := ⟨J.dir,J.loops,J.lsq,J.extra⟩
  have line (i : Fin Γ.g.nH) : quarkLineD (Term.base k S) J η (e i) =
      quarkLineD (Term.base k S.unrelabel) H η i :=
    quarkLineD_relabel_bare v e (Term.base k S.unrelabel) (Term.base k S) H J η (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) i
  refine (products (Term.base k S) J η d (fun i => σ (e.symm i)) b).trans
    ((congrArg₂ (fun x y : ℂ => x * y) ?_ ?_).trans
      (products (Term.base k S.unrelabel) H η d σ a).symm)
  · refine ((pdfStarts_relabel v e).map _).prod_eq.trans ?_
    refine (congrArg List.prod List.map_map).trans ?_
    apply congrArg List.prod
    apply List.map_congr_left
    intro h hh
    refine pdfPathEntry_relabel v e pdf.wf (Term.base k S.unrelabel) (Term.base k S) H J η d σ a b h ?_
    apply gluonPdfChain_rename v e k S.unrelabel S H J η d a b p rfl rfl
    · exact fun i _ => line i
    intro i hi hnt
    simp at hnt
    rcases List.mem_cons.mp hi with rfl|hmem
    · exact (hnt (beq_iff_eq.mp (List.mem_filter.mp hh).2)).elim
    obtain ⟨_,hstep,_⟩ := pred _ hmem
    obtain ⟨_,f,_,_,hf⟩ := step pdf.wf hk hstep
    exact gluonPdfQuarkVertex_rename v e pdf.wf a b p slot _ f hf
  · refine ((starts_perm v e pdf hk power).map _).prod_eq.trans ?_
    refine (congrArg List.prod List.map_map).trans ?_
    apply congrArg List.prod
    apply List.map_congr_left
    intro i hi
    have hs := self_return pdf hk power i ((mem_start (self_return pdf hk power) i).mp hi)
    obtain ⟨_,f,_,_,hf⟩ := step pdf.wf hk hs
    dsimp only [Function.comp]
    erw [gluonPdfCycle_relabel v e pdf.wf,cycle_single i hs]
    apply congrArg Matrix.trace
    apply gluonPdfChain_rename v e k S.unrelabel S H J η d a b p rfl rfl
    · exact fun j _ => line j
    intro j hj _
    rw [List.mem_singleton.mp hj]
    exact gluonPdfQuarkVertex_rename v e pdf.wf a b p slot _ f hf

end DISFact.GE.GluonCycles
