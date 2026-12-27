import DISFact.Graphs.GluonPDFIncidence

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** With one contact and a three-gluon vertex at order two,
the Wilson path of Collins (7.43) has no emission vertex. Every eikonal
segment is therefore cut and connects the two operators. -/
theorem cubic_wire (ok : Γ.IsGluonPDF)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg)
    (a : Fin Γ.g.nH) (ha : Γ.g.field a = .eikonal) :
    Γ.IsCut a ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) = .pdfOp .gluon := by
  obtain ⟨k, _, only⟩ := one_contact_vertex ok order count
  have uk : u = k := by
    by_contra ne
    have z := only u ne
    simp [hu, VertexKind.gPower] at z
  subst k
  have step (h j) (s : Γ.WilsonStep h j) : False := by
    have em := s.2.2.1
    by_cases e : Γ.g.vtx (Γ.g.pair h) = u
    · rw [e, hu] at em
      contradiction
    · have z := only _ e
      simp [em, VertexKind.gPower] at z
  have cut : Γ.IsCut a := by
    obtain ⟨_, near, stop, _, _, _, edge, path, hc⟩ := ok.wilson_paths a ha
    rcases path.cases_tail with e | ⟨j, _, s⟩
    · subst stop
      rcases edge with rfl | rfl
      · exact hc.1
      · have h := hc.1
        unfold CutGraph.IsCut at h
        rw [Γ.g.pair_invol] at h
        exact ⟨h.2.1, h.1, Ne.symm h.2.2⟩
    · exact (step _ _ s).elim
  refine ⟨cut, ?_⟩
  have away : Γ.g.vtx (Γ.g.pair a) ≠ u := by
    intro e
    have mem : Γ.g.pair a ∈ (Γ.g.halfEdgesAt u).val := by
      change Γ.g.pair a ∈ Γ.g.halfEdgesAt u
      simp [FGraph.halfEdgesAt, e]
    have hm := Multiset.mem_map_of_mem Γ.g.field mem
    rw [ok.wf.dual, ha] at hm
    rcases ok.wf.signature u {.gluon, .gluon, .gluon} (by rw [hu]; rfl) with
      hc | eq | ⟨_, eq, _⟩
    · have bad := hc.1
      rw [hu] at bad
      contradiction
    · simp [eq, FieldKind.dual] at hm
    · rw [hu] at eq
      contradiction
  exact (free_vertex ok _ (only _ away)).resolve_left cut.2.1

/-- **[G.38]** A second operator opposite the unique contact is linear.
The Wilson edge must end there, independent of the half-edge labels. -/
theorem cubic_linear_wire (ok : Γ.IsGluonPDF)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v w : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (hw : Γ.g.kind w = .pdfOp .gluon) (opp : Γ.side v ≠ Γ.side w) :
    ¬ Γ.g.IsGluonContact w ∧
    ∀ a, Γ.g.vtx a = v → Γ.g.field a = .eikonal → Γ.g.vtx (Γ.g.pair a) = w := by
  classical
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp count
    have unique (j) (hj : Γ.g.IsGluonContact j) : j = x := by
      have mem : j ∈ Γ.g.gluonContacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rwa [hx, Finset.mem_singleton] at mem
    exact opp (congrArg Γ.side ((unique v hv).trans (unique w h).symm))
  · intro a va ha
    obtain ⟨cut, hp⟩ := cubic_wire ok order count u hu a ha
    have diff := cut.2.2
    rw [va] at diff
    obtain ⟨x, y, _, _, _, _, _, ops⟩ := ok.ops
    rcases ops v .gluon hv.1 with vx | vy <;>
      rcases ops w .gluon hw with wx | wy <;>
      rcases ops _ .gluon hp with px | py <;> grind

/-- **[G.38]** Extract the real cubic ports from attachment data alone.
The field labels, linearity and Wilson pairing follow from the sector. -/
theorem cubic_ports (ok : Γ.IsGluonPDF)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (v : Fin Γ.g.nV) (hv : Γ.g.IsGluonContact v) (b c i ext : Fin Γ.g.nH)
    (vb : Γ.g.vtx b = v) (vc : Γ.g.vtx c = v)
    (tb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target)
    (te : Γ.g.kind (Γ.g.vtx (Γ.g.pair ext)) = .target)
    (cubic : Γ.g.kind (Γ.g.vtx i) = .ggg)
    (first : Γ.g.vtx (Γ.g.pair c) = Γ.g.vtx i)
    (third : Γ.g.vtx ext = Γ.g.vtx i)
    (linear : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) = .pdfOp .gluon)
    (opp : Γ.side v ≠ Γ.side (Γ.g.vtx i))
    (side : Γ.side (Γ.g.vtx i) = Γ.side (Γ.g.vtx (Γ.g.pair i))) :
    ∃ p : RealThreePorts Γ, p.s.b = b ∧ p.s.c = c ∧ p.i = i ∧ p.ext = ext := by
  obtain ⟨single, wire⟩ := cubic_linear_wire ok order count _ _ _ cubic hv linear
    (by rw [← side]; exact opp)
  refine realThree_of_incidence ok v hv b c i ext vb ?_ vc ?_ tb te cubic first third
    linear single wire side
  · apply ok.op_orient b (by rw [vb, hv.1])
    exact fun e => (cubic_wire ok order count _ cubic b e).1.2.1 tb
  · apply ok.op_orient c (by rw [vc, hv.1])
    intro e
    have h := (cubic_wire ok order count _ cubic c e).2
    rw [first, cubic] at h
    contradiction

/-- **[G.38]** Recover the explicit example without supplying any
Wilson slot or proof of linearity. -/
theorem realCubic_wire_ports :
    ∃ p : RealThreePorts realCubic, p.s.b = 2 ∧ p.s.c = 3 ∧ p.i = 8 ∧ p.ext = 9 := by
  have order := realCubic_order_two
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at order
  have hc : realCubic.g.gluonContacts = {1} := by
    ext v
    simp only [FGraph.gluonContacts, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact realCubic_slots v
  exact cubic_ports realCubic_valid order.2 (by rw [hc, Finset.card_singleton]) 1
    ((realCubic_slots 1).mpr rfl) 2 3 8 9 rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

/-- **[G.38]** Distinct vertices fed by the two partonic gluon legs
necessarily lie on opposite sides of the cut. -/
theorem target_opposite (legs : partonicTreeLegs Γ .gluon)
    (b e : Fin Γ.g.nH)
    (tb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target)
    (te : Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) = .target)
    (ne : Γ.g.vtx b ≠ Γ.g.vtx e) :
    Γ.side (Γ.g.vtx b) ≠ Γ.side (Γ.g.vtx e) := by
  obtain ⟨l, r, _, _, sl, sr, targets⟩ := gluon_legs legs
  have label (h j : Fin Γ.g.nH) (eq : Γ.g.pair h = j) : h = Γ.g.pair j := by
    rw [← eq, Γ.g.pair_invol]
  rcases (targets _).mp tb with bl | br <;> rcases (targets _).mp te with el | er
  · exact (ne (by rw [label _ _ bl, label _ _ el])).elim
  · rw [label _ _ bl, label _ _ er, sl, sr]
    decide
  · rw [label _ _ br, label _ _ el, sr, sl]
    decide
  · exact (ne (by rw [label _ _ br, label _ _ er])).elim

/-- **[G.38]** For a partonic gluon target the attachments determine
the cut orientation. Only the internal line must be on one side. -/
theorem partonic_cubic_ports (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (v : Fin Γ.g.nV) (hv : Γ.g.IsGluonContact v) (b c i ext : Fin Γ.g.nH)
    (vb : Γ.g.vtx b = v) (vc : Γ.g.vtx c = v)
    (tb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) = .target)
    (te : Γ.g.kind (Γ.g.vtx (Γ.g.pair ext)) = .target)
    (cubic : Γ.g.kind (Γ.g.vtx i) = .ggg)
    (first : Γ.g.vtx (Γ.g.pair c) = Γ.g.vtx i)
    (third : Γ.g.vtx ext = Γ.g.vtx i)
    (linear : Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) = .pdfOp .gluon)
    (side : Γ.side (Γ.g.vtx i) = Γ.side (Γ.g.vtx (Γ.g.pair i))) :
    ∃ p : RealThreePorts Γ, p.s.b = b ∧ p.s.c = c ∧ p.i = i ∧ p.ext = ext := by
  have ne : Γ.g.vtx b ≠ Γ.g.vtx ext := by
    intro eq
    have h := hv.1
    rw [← vb, eq, third, cubic] at h
    contradiction
  have opp := target_opposite legs b ext tb te ne
  rw [vb, third] at opp
  exact cubic_ports ok order count v hv b c i ext vb vc tb te cubic first third linear opp side

end DISFact.GluonPDF
