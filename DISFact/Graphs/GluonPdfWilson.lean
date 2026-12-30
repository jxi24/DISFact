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

end DISFact.GE
