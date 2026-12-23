import DISFact.Graphs.GluonPDFWire

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** A cubic gluon vertex has a third half-edge outside any
specified pair. All incident fields are gluons. -/
theorem cubic_spare (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg)
    (x y : Fin Γ.g.nH) :
    (Γ.g.halfEdgesAt u).card = 3 ∧
    (∀ h, Γ.g.vtx h = u → Γ.g.field h = .gluon) ∧
    ∃ i, Γ.g.vtx i = u ∧ i ≠ x ∧ i ≠ y := by
  have sig : (Γ.g.halfEdgesAt u).val.map Γ.g.field = {.gluon, .gluon, .gluon} := by
    rcases ok.wf.signature u {.gluon, .gluon, .gluon} (by rw [hu]; rfl) with
      hc | eq | ⟨_, eq, _⟩
    · have bad := hc.1
      rw [hu] at bad
      contradiction
    · exact eq
    · rw [hu] at eq
      contradiction
  have size : (Γ.g.halfEdgesAt u).card = 3 := by
    rw [Finset.card_def, ← Multiset.card_map Γ.g.field, sig]
    simp
  refine ⟨size, ?_, ?_⟩
  · intro h vh
    have mem : h ∈ (Γ.g.halfEdgesAt u).val := by
      change h ∈ Γ.g.halfEdgesAt u
      simp [FGraph.halfEdgesAt, vh]
    have hm := Multiset.mem_map_of_mem Γ.g.field mem
    simpa [sig] using hm
  · have lt : ({x,y} : Finset _).card < (Γ.g.halfEdgesAt u).card := by
      rw [size]
      rcases Finset.card_pair_eq_one_or_two (a := x) (b := y) with h | h <;> omega
    obtain ⟨i, hi, ne⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ne
    exact ⟨i, (Finset.mem_filter.mp hi).2, ne⟩

/-- **[G.38]** A target leg opposite the cubic vertex must land on the
contact on that side. No other interaction can occur at this order. -/
theorem cubic_contact_target (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (opp : Γ.side v ≠ Γ.side u) :
    ∃ b, Γ.g.vtx b = v ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target := by
  obtain ⟨k, _, only⟩ := one_contact_vertex ok order count
  have uk : u = k := by
    by_contra ne
    have z := only u ne
    simp [hu, VertexKind.gPower] at z
  subst k
  obtain ⟨l, r, _, _, sl, sr, targets⟩ := gluon_legs legs
  have external : ∃ e, Γ.g.kind (Γ.g.vtx e) = .target ∧
      Γ.side (Γ.g.vtx (Γ.g.pair e)) = Γ.side v := by
    cases sv : Γ.side v
    · exact ⟨r, (targets r).mpr (.inr rfl), sr⟩
    · exact ⟨l, (targets l).mpr (.inl rfl), sl⟩
  obtain ⟨e, te, se⟩ := external
  refine ⟨Γ.g.pair e, ?_, by rw [Γ.g.pair_invol, te]⟩
  have ne : Γ.g.vtx (Γ.g.pair e) ≠ u := by
    intro eq
    rw [eq] at se
    exact opp se.symm
  have op := (free_vertex ok _ (only _ ne)).resolve_left (ok.wf.no_target_selfloop e te)
  obtain ⟨x, y, _, _, _, sx, sy, ops⟩ := ok.ops
  rcases ops _ .gluon op with wx | wy <;> rcases ops v .gluon hv.1 with vx | vy
  · exact wx.trans vx.symm
  · rw [wx, vy, sx, sy] at se
    contradiction
  · rw [wy, vx, sx, sy] at se
    contradiction
  · exact wy.trans vy.symm

/-- **[G.38]** Two target attachments on the same side have the same
half-edge label, since the partonic target has one leg on each side. -/
theorem same_target_leg (legs : partonicTreeLegs Γ .gluon) (a b : Fin Γ.g.nH)
    (ta : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) = .target)
    (tb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target)
    (side : Γ.side (Γ.g.vtx a) = Γ.side (Γ.g.vtx b)) : a = b := by
  obtain ⟨l, r, _, _, sl, sr, targets⟩ := gluon_legs legs
  have eq : Γ.g.pair a = Γ.g.pair b := by
    have same : Γ.side (Γ.g.vtx (Γ.g.pair (Γ.g.pair a))) =
        Γ.side (Γ.g.vtx (Γ.g.pair (Γ.g.pair b))) := by rw [Γ.g.pair_invol, Γ.g.pair_invol, side]
    rcases (targets _).mp ta with al | ar <;> rcases (targets _).mp tb with bl | br
    · exact al.trans bl.symm
    · rw [al, br, sl, sr] at same
      contradiction
    · rw [ar, bl, sr, sl] at same
      contradiction
    · exact ar.trans br.symm
  rw [← Γ.g.pair_invol a, eq, Γ.g.pair_invol]

/-- **[G.38]** In the real branch where the cubic vertex meets the
target and the opposite contact, its remaining leg must run uncut to
the linear operator. Neither of those two latter labels is supplied. -/
theorem cubic_from_cut (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (v : Fin Γ.g.nV) (hv : Γ.g.IsGluonContact v) (c ext : Fin Γ.g.nH)
    (vc : Γ.g.vtx c = v) (cut : Γ.IsCut c)
    (hu : Γ.g.kind (Γ.g.vtx ext) = .ggg)
    (te : Γ.g.kind (Γ.g.vtx (Γ.g.pair ext)) = .target)
    (first : Γ.g.vtx (Γ.g.pair c) = Γ.g.vtx ext) :
    ∃ p : RealThreePorts Γ, p.s.c = c ∧ p.ext = ext := by
  have opp := cut.2.2
  rw [vc, first] at opp
  obtain ⟨b, vb, tb⟩ := cubic_contact_target ok legs order count _ _ hu hv opp
  obtain ⟨size, fields, i, vi, ni, ne⟩ := cubic_spare ok _ hu (Γ.g.pair c) ext
  have ce : Γ.g.pair c ≠ ext := by
    intro eq
    rw [← eq, Γ.g.pair_invol, vc, hv.1] at te
    contradiction
  have away : Γ.g.vtx (Γ.g.pair i) ≠ Γ.g.vtx ext := by
    intro e
    have cover : ({i, Γ.g.pair c, ext} : Finset _) = Γ.g.halfEdgesAt (Γ.g.vtx ext) := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp [FGraph.halfEdgesAt, vi, first]
      · rw [size, Finset.card_triple_eq_three_iff.mpr ⟨ni, ne, ce⟩]
    have mem : Γ.g.pair i ∈ Γ.g.halfEdgesAt (Γ.g.vtx ext) := by simp [FGraph.halfEdgesAt, e]
    rw [← cover] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h
    · exact ok.wf.no_external _ h
    · have eq : i = c := by rw [← Γ.g.pair_invol i, h, Γ.g.pair_invol]
      exact opp (by rw [← vc, ← eq, vi])
    · rw [← h, Γ.g.pair_invol, vi, hu] at te
      contradiction
  have nt : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target :=
    fun t => ne (same_target_leg legs i ext t te (congrArg Γ.side vi))
  obtain ⟨k, _, only⟩ := one_contact_vertex ok order count
  have uk : Γ.g.vtx ext = k := by
    by_contra n
    have z := only _ n
    simp [hu, VertexKind.gPower] at z
  have linear := (free_vertex ok _ (only _ (by rw [← uk]; exact away))).resolve_left nt
  have nv : Γ.g.vtx (Γ.g.pair i) ≠ v := by
    intro eq
    have fb : Γ.g.field b = .gluon := by
      apply ok.op_orient b (by rw [vb, hv.1])
      exact fun e => (cubic_wire ok order count _ hu b e).1.2.1 tb
    obtain ⟨s, sb⟩ := target_slots (Γ := Γ) hv b vb fb
    have fc : Γ.g.field c = .gluon := by rw [← Γ.g.pair_invol c, ok.wf.dual, fields _ first]; rfl
    have sc : c = s.c := (s.cases_gluon _ vc fc).resolve_left (by
      intro h
      rw [h, sb] at first
      rw [first, hu] at tb
      contradiction)
    rcases s.cases_gluon _ eq (by rw [ok.wf.dual, fields _ vi]; rfl) with h | h
    · rw [← sb, ← h, Γ.g.pair_invol, vi, hu] at tb
      contradiction
    · exact ni (by rw [sc, ← h, Γ.g.pair_invol])
  have side : Γ.side (Γ.g.vtx i) = Γ.side (Γ.g.vtx (Γ.g.pair i)) := by
    obtain ⟨x, y, _, _, _, sx, sy, ops⟩ := ok.ops
    rw [vi]
    rcases ops v .gluon hv.1 with vx | vy <;> rcases ops _ .gluon linear with wx | wy <;> grind
  obtain ⟨p, _, sc, _, pe⟩ := partonic_cubic_ports ok legs order count v hv b c i ext vb vc
    tb te (by rw [vi, hu]) (first.trans vi.symm) vi.symm linear side
  exact ⟨p, sc, pe⟩

/-- **[G.38]** The real example requires only its contact cut and the
target attachment at the cubic vertex to recover all ports. -/
theorem realCubic_from_cut :
    ∃ p : RealThreePorts realCubic, p.s.c = 3 ∧ p.ext = 9 := by
  have order := realCubic_order_two
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at order
  have hc : realCubic.g.gluonContacts = {1} := by
    ext v
    simp only [FGraph.gluonContacts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact realCubic_slots v
  exact cubic_from_cut realCubic_valid (by unfold partonicTreeLegs; decide) order.2
    (by rw [hc, Finset.card_singleton]) 1 ((realCubic_slots 1).mpr rfl) 3 9 rfl
    (by unfold CutGraph.IsCut; decide) rfl rfl rfl

end DISFact.GluonPDF
