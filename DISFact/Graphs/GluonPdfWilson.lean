import DISFact.Graphs.GluonPdfPre
import DISFact.Graphs.LegSymmetry

/-! # [G.21b] Colour transport for a labelled adjoint Wilson path -/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf} (v : Equiv.Perm (Fin Γ.g.nV))
  (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.21b]** Count one species at a vertex before choosing an order. -/
private theorem pdf_slot_count (x : Fin Γ.g.nV) (f : FieldKind nf) :
    ((hList Γ x).filter fun h => Γ.g.field h = f).length =
      ((Γ.g.halfEdgesAt x).val.map Γ.g.field).count f := by
  rw [Multiset.count_map, FGraph.halfEdgesAt, Fin.univ_def]
  simp [hList, eq_comm]

/-- **[G.21b]** Transport the list of slots of one species up to permutation. -/
private theorem pdf_slots_perm (x : Fin Γ.g.nV) (f : FieldKind nf) :
    ((hList (Γ.relabel v e) (v x)).filter fun h => (Γ.relabel v e).g.field h = f).Perm
      (((hList Γ x).filter fun h => Γ.g.field h = f).map e) := by
  refine ((hList_relabel_perm Γ v e x).filter _).trans ?_
  erw [List.filter_map]
  refine List.Perm.of_eq (congrArg _ (List.filter_congr fun h _ => ?_))
  change decide (Γ.g.field (e.symm (e h)) = f) = _
  rw [Equiv.symm_apply_apply]

/-- **[G.21b]** A unique slot is independent of list order. -/
private theorem pdf_slot_unique (x : Fin Γ.g.nV) (f : FieldKind nf)
    (one : ((Γ.g.halfEdgesAt x).val.map Γ.g.field).count f = 1) :
    findField (Γ.relabel v e) (v x) f 0 = (findField Γ x f 0).map e := by
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp ((pdf_slot_count (Γ := Γ) x f).trans one)
  have hp := pdf_slots_perm (Γ := Γ) v e x f
  rw [ha] at hp
  unfold findField
  rw [ha, List.perm_singleton.mp hp]
  rfl

/-- **[G.21b]** Choose the other eikonal leg independently of the slot order. -/
theorem gluon_eikNext_relabel (wf : Γ.g.WellFormed) (h : Fin Γ.g.nH)
    (he : Γ.g.field h = .eikonal) :
    eikNext (Γ := Γ.relabel v e) (e h) = (eikNext (Γ := Γ) h).map e := by
  let x := Γ.g.vtx (Γ.g.pair h)
  dsimp only [eikNext]
  erw [relabel_pair, relabel_vtx, relabel_kind]
  by_cases hx : Γ.g.kind x = .eikonalG
  · rw [ite_eq_left hx, ite_eq_left hx]
    have sig : (Γ.g.kind x).signature =
        some ({.eikonal,.eikonal,.gluon} : Multiset (FieldKind nf)) := by rw [hx]; rfl
    obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
    case inr => rw [hx] at bad; cases bad
    have len := pdf_slot_count (Γ := Γ) x .eikonal
    simp [hs] at len
    obtain ⟨a,b,hab⟩ := List.length_eq_two.mp len
    have hit : Γ.g.pair h = a ∨ Γ.g.pair h = b := by
      have hm : Γ.g.pair h ∈ ((hList Γ x).filter fun y => Γ.g.field y = .eikonal) := by
        simp [x, hList, wf.dual, he, FieldKind.dual]
      simpa [hab] using hm
    have hp := pdf_slots_perm (Γ := Γ) v e x .eikonal
    rw [hab] at hp
    unfold findField
    rcases List.perm_pair.mp hp with h'|h' <;> rw [h',hab]
    · change (if e a = e (Γ.g.pair h) then some (e b) else some (e a)) =
        (if a = Γ.g.pair h then some b else some a).map e
      simp only [e.injective.eq_iff]; split <;> rfl
    · change (if e b = e (Γ.g.pair h) then some (e a) else some (e b)) =
        (if a = Γ.g.pair h then some b else some a).map e
      simp only [e.injective.eq_iff]
      rcases hit with ha|hb <;> split_ifs <;> simp only [Option.map_some] <;> congr 2 <;> grind
  · rw [ite_eq_right hx, ite_eq_right hx]; rfl

/-- **[GE.E25]** Transport an adjoint index through the dependent assignment. -/
private theorem pdf_adj_label (σ : Assign Γ) (i : Fin Γ.g.nH) :
    adjOf ((Γ.relabel v e).g.field (e i)) (σ (e.symm (e i))).2 =
      adjOf (Γ.g.field i) (σ i).2 := by
  change adjOf (Γ.g.field (e.symm (e i))) (σ (e.symm (e i))).2 = _
  rw [Equiv.symm_apply_apply]

/-- **[G.21b]** Colour and successor of a Wilson step commute with renaming,
including when the reached vertex is not a Wilson emission. -/
theorem wilsonAdvance_relabel (wf : Γ.g.WellFormed) (σ : Assign Γ) (i : Fin Γ.g.nH) :
    wilsonAdvance (fun h => σ (e.symm h) : Assign (Γ.relabel v e)) (e i) =
      (wilsonAdvance σ i).map fun p => (p.1,e p.2) := by
  unfold wilsonAdvance
  erw [relabel_field]
  by_cases he : Γ.g.field i = .eikonal
  · rw [ite_eq_left he, ite_eq_left he, gluon_eikNext_relabel v e wf i he]
    erw [relabel_pair, relabel_vtx]
    let x := Γ.g.vtx (Γ.g.pair i)
    by_cases hx : Γ.g.kind x = .eikonalG
    · have sig : (Γ.g.kind x).signature =
          some ({.eikonal,.eikonal,.gluon} : Multiset (FieldKind nf)) := by rw [hx]; rfl
      obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
      case inr => rw [hx] at bad; cases bad
      rw [pdf_slot_unique (Γ := Γ) v e x .gluon (by simp [hs])]
      cases eikNext (Γ := Γ) i <;> cases findField Γ x .gluon 0 <;>
        simp only [Option.map_some, Option.map_none, pdf_adj_label] <;> rfl
    · have hn : eikNext (Γ := Γ) i = none := by
        dsimp only [eikNext]
        rw [ite_eq_right hx]
      rw [hn]
      rfl
  · rw [ite_eq_right he, ite_eq_right he]; rfl

/-- **[G.21b]** Transport the entire ordered emission word, for any
well-formed graph with a gluon operator at the specified half-edge. -/
theorem wilsonPathColors_relabel (wf : Γ.g.WellFormed) (σ : Assign Γ) (i : Fin Γ.g.nH)
    (hi : Γ.g.kind (Γ.g.vtx i) = .pdfOp .gluon) :
    wilsonPathColors (fun h => σ (e.symm h) : Assign (Γ.relabel v e)) (e i) =
      wilsonPathColors σ i := by
  refine wilsonPathColors_transport (Δ := Γ.relabel v e) σ (fun h => σ (e.symm h))
    e (isCut_relabel Γ v e)
    (wilsonAdvance_relabel v e wf σ) i ?_
  erw [relabel_vtx]
  apply pdf_slot_unique
  have sig : (Γ.g.kind (Γ.g.vtx i)).signature =
      some ({.gluon,.eikonal} : Multiset (FieldKind nf)) := by rw [hi]; rfl
  obtain hs | ⟨a,ha,hs⟩ := wf.signature _ _ sig
  · simp [hs]
  · rw [hi] at ha
    cases ha
    simp [hs, Parton.toField, FieldKind.dual]

/-- **[GE.E25]** The full adjoint cut factor is invariant at any emission
order, for arbitrary vertex and half-edge permutations. -/
theorem wilsonColor_relabel (wf : Γ.g.WellFormed) (σ : Assign Γ) (i j : Fin Γ.g.nH)
    (hi : Γ.g.kind (Γ.g.vtx i) = .pdfOp .gluon)
    (hj : Γ.g.kind (Γ.g.vtx j) = .pdfOp .gluon) :
    wilsonColor (fun h => σ (e.symm h) : Assign (Γ.relabel v e)) (e i) (e j) =
      wilsonColor σ i j := by
  unfold wilsonColor
  rw [wilsonPathColors_relabel v e wf σ i hi, wilsonPathColors_relabel v e wf σ j hj,
    pdf_adj_label v e σ i, pdf_adj_label v e σ j]

/-- **[GE.E25]** Transport a fundamental colour through a dependent assignment. -/
private theorem pdf_fund_label (σ : Assign Γ) (i : Fin Γ.g.nH) :
    col3 ((Γ.relabel v e).g.field (e i)) (σ (e.symm (e i))).2 =
      col3 (Γ.g.field i) (σ i).2 := by
  change col3 (Γ.g.field (e.symm (e i))) (σ (e.symm (e i))).2 = _
  rw [Equiv.symm_apply_apply]

/-- **[GE.E25]** All non-cubic vertex colours transport separately.
At a three-gluon vertex the colour and Lorentz signs must travel together. -/
theorem gluonPdfVertexColor_relabel (wf : Γ.g.WellFormed) (σ : Assign Γ)
    (x : Fin Γ.g.nV) (hx : Γ.g.kind x ≠ .ggg) :
    gluonPdfVertexColor (fun h => σ (e.symm h) : Assign (Γ.relabel v e)) (v x) =
      gluonPdfVertexColor σ x := by
  dsimp only [gluonPdfVertexColor]
  erw [relabel_kind]
  cases hk : Γ.g.kind x <;> try rfl
  case ggg => exact (hx hk).elim
  case qqg f =>
    have sig : (Γ.g.kind x).signature =
        some ({.quark f,.antiquark f,.gluon} : Multiset (FieldKind nf)) := by rw [hk]; rfl
    obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
    case inr => rw [hk] at bad; cases bad
    dsimp only
    rw [pdf_slot_unique (Γ := Γ) v e x (.quark f) (by simp [hs]),
      pdf_slot_unique (Γ := Γ) v e x (.antiquark f) (by simp [hs]),
      pdf_slot_unique (Γ := Γ) v e x .gluon (by simp [hs])]
    cases findField Γ x (.quark f) 0 <;> cases findField Γ x (.antiquark f) 0 <;>
      cases findField Γ x .gluon 0 <;>
      simp only [Option.map_some, Option.map_none, pdf_adj_label, pdf_fund_label]
  case pdfOp a => cases a <;> rfl

open GluonNet

/-- **[G.38]** Evaluate the actual colour and Lorentz slots at a cubic
vertex against a linear test on the remaining tensor. -/
noncomputable def cubicTest (t : Term Γ) (H : HardSplit Γ) (σ : Assign Γ)
    (φ : Probe Γ.g.nH) (x : Fin Γ.g.nV) : ℂ :=
  gluonPdfVertexColor σ x * ((gggTermsD t H x).map fun term =>
    match term with
    | (γ, (a,b), c, .lin u) => γ * probeLine φ a b c u
    | _ => 0).sum

/-- **[G.38]** Read the three slots at the vertex in the order of hList. -/
private theorem cubicTest_slots (t : Term Γ) (H : HardSplit Γ) (σ : Assign Γ)
    (φ : Probe Γ.g.nH) (x : Fin Γ.g.nV) (hx : Γ.g.kind x = .ggg) (a b c : Fin Γ.g.nH)
    (hs : ((hList Γ x).filter fun i => Γ.g.field i = .gluon) = [a,b,c]) :
    cubicTest t H σ φ x = probeCubic t H x
      (fun i => adjOf (Γ.g.field i) (σ i).2) φ a b c := by
  let l := (hList Γ x).filter fun i => Γ.g.field i = .gluon
  have ha : slotHE Γ x [.gluon,.gluon,.gluon] 0 = some a := by
    change l[0]? = some a
    rw [show l = _ from hs]; rfl
  have hb : slotHE Γ x [.gluon,.gluon,.gluon] 1 = some b := by
    change l[1]? = some b
    rw [show l = _ from hs]; rfl
  have hc : slotHE Γ x [.gluon,.gluon,.gluon] 2 = some c := by
    change l[2]? = some c
    rw [show l = _ from hs]; rfl
  simp only [cubicTest, gluonPdfVertexColor, hx, gggTermsD, ha, hb, hc, probeCubic]
  rfl

/-- **[G.38]** Cyclic rotations and transpositions suffice for an
arbitrary permutation of three different half-edges. -/
private theorem cubicTest_perm {α : Type} (F : α → α → α → ℂ)
    (rot : ∀ a b c, F a b c = F b c a) (sw : ∀ a b c, F a b c = F b a c)
    (a b c i j k : α) (perm : [i,j,k].Perm [a,b,c]) (nd : [i,j,k].Nodup) :
    F i j k = F a b c := by
  have hi := perm.mem_iff.mp (show i ∈ [i,j,k] by simp)
  have hj := perm.mem_iff.mp (show j ∈ [i,j,k] by simp)
  have hk := perm.mem_iff.mp (show k ∈ [i,j,k] by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj hk
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨ij,ik⟩,jk,_⟩ := nd
  symm
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> first
      | contradiction
      | rfl
      | exact rot _ _ _
      | exact (rot _ _ _).symm
      | exact sw _ _ _
      | exact (rot _ _ _).trans (sw _ _ _)
      | exact (rot _ _ _).symm.trans (sw _ _ _)

set_option maxHeartbeats 600000 in
/-- **[G.38]** Transport of the actual ordered three-gluon slots, including
the sign of the colour tensor. The test on the other ports is pulled
back along the permutation on the unordered metric pair and vector slot. -/
theorem cubicTest_relabel (wf : Γ.g.WellFormed) (σ : Assign Γ) (x : Fin Γ.g.nV)
    (hx : Γ.g.kind x = .ggg) (k : Kin nf) (R : MomentumRouting (Γ.relabel v e))
    (H : HardSplit (Γ.relabel v e)) (φ ψ : Probe Γ.g.nH)
    (pull : ∀ a b c w, ψ (min (e a) (e b)) (max (e a) (e b)) (e c) w =
        φ (min a b) (max a b) c w) :
    cubicTest (Term.base k R) H (fun i => σ (e.symm i)) ψ (v x) =
      cubicTest (Term.base k R.unrelabel) ⟨H.dir,H.loops,H.lsq,H.extra⟩ σ φ x := by
  have sig : (Γ.g.kind x).signature =
      some ({.gluon,.gluon,.gluon} : Multiset (FieldKind nf)) := by rw [hx]; rfl
  obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
  case inr => rw [hx] at bad; cases bad
  have len := pdf_slot_count (Γ := Γ) x .gluon
  simp [hs] at len
  obtain ⟨a,b,c,habc⟩ := List.length_eq_three.mp len
  have hp := pdf_slots_perm (Γ := Γ) v e x .gluon
  erw [habc, List.map_cons, List.map_cons, List.map_cons, List.map_nil] at hp
  obtain ⟨i,j,l,hijl⟩ := List.length_eq_three.mp hp.length_eq
  have nd : [i,j,l].Nodup := by
    rw [← hijl]
    exact ((List.nodup_finRange _).filter _).filter _
  rw [hijl] at hp
  let τ : Assign (Γ.relabel v e) := fun y => σ (e.symm y)
  let col := fun y => adjOf ((Γ.relabel v e).g.field y) (τ y).2
  have hx' := (relabel_kind Γ v e x).trans hx
  erw [cubicTest_slots _ _ _ _ _ hx' _ _ _ hijl, cubicTest_slots _ _ _ _ _ hx _ _ _ habc]
  have perm := cubicTest_perm _ (probeCubic_rotate (Term.base k R) H (v x) col ψ)
    (probeCubic_swap (Term.base k R) H (v x) col ψ) _ _ _ _ _ _ hp nd
  refine perm.trans ?_
  have lp (r s z : Fin Γ.g.nH) (u : GluonNetLine) :
      probeLine (n := (Γ.relabel v e).g.nH) ψ (e r) (e s) (e z) u = probeLine φ r s z u := by
    change probeLine (n := Γ.g.nH) ψ (e r) (e s) (e z) u = _
    unfold probeLine
    simp only [pull]
  have vl (y : Fin Γ.g.nH) : vtxLine (Term.base k R) H (e y) =
      vtxLine (Term.base k R.unrelabel) ⟨H.dir,H.loops,H.lsq,H.extra⟩ y := rfl
  simp only [probeCubic, col, τ, pdf_adj_label, gggTermsAt, relabel_side, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, vl, lp]

end DISFact.GE
