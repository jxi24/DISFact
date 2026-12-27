import DISFact.Graphs.GluonPDFExternal
import DISFact.Graphs.RelabelValue

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** View a left-oriented cut from either specified side,
keeping the original representative and dual species explicit. -/
theorem cut_on_side (ok : Γ.IsGluonPDF) (h : Fin Γ.g.nH)
    (cut : Γ.IsCut h) (left : Γ.side (Γ.g.vtx h) = true)
    (f : FieldKind nf) (self : f.dual = f) (field : Γ.g.field h = f) (s : Bool) :
    ∃ k, Γ.IsCut k ∧ Γ.side (Γ.g.vtx k) = s ∧ Γ.g.field k = f ∧
      h = if s then k else Γ.g.pair k := by
  cases s
  · refine ⟨Γ.g.pair h, ?_, ?_, by rw [ok.wf.dual, field, self], ?_⟩
    · unfold CutGraph.IsCut
      rw [Γ.g.pair_invol]
      exact ⟨cut.2.1, cut.1, Ne.symm cut.2.2⟩
    · have ne := cut.2.2
      rw [left] at ne
      cases e : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp_all
    · simp [Γ.g.pair_invol]
  · exact ⟨h, cut, left, field, rfl⟩

/-- **[G.38]** Orient a specified self-dual cut for GE.E14 and G.38.E3. -/
theorem cut_to_left (ok : Γ.IsGluonPDF) (h : Fin Γ.g.nH)
    (cut : Γ.IsCut h) (f : FieldKind nf) (self : f.dual = f) (field : Γ.g.field h = f)
    (v : Fin Γ.g.nV) (atV : Γ.g.vtx h = v) :
    let k := if Γ.side v then h else Γ.g.pair h
    Canon.isCut Γ k = true ∧ Γ.side (Γ.g.vtx k) = true ∧ Γ.g.field k = f := by
  have diff := cut.2.2
  rw [atV] at diff
  cases s : Γ.side v
  · have paired : Γ.IsCut (Γ.g.pair h) := by
      unfold CutGraph.IsCut
      rw [Γ.g.pair_invol]
      exact ⟨cut.2.1, cut.1, Ne.symm cut.2.2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using paired
    · change Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
      rw [s] at diff
      cases e : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp_all
    · change Γ.g.field (Γ.g.pair h) = f
      rw [ok.wf.dual, field, self]
  · refine ⟨?_, ?_, field⟩
    · simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using cut
    · change Γ.side (Γ.g.vtx h) = true
      rw [atV, s]

/-- **[G.38]** There is only one PDF operator on each side. -/
theorem operator_same_side (ok : Γ.IsGluonPDF) (v w : Fin Γ.g.nV)
    (pv : Γ.g.kind v = .pdfOp .gluon) (pw : Γ.g.kind w = .pdfOp .gluon)
    (same : Γ.side v = Γ.side w) : v = w := by
  obtain ⟨x, y, _, _, _, sx, sy, ops⟩ := ok.ops
  rcases ops _ .gluon pv with a | a <;> rcases ops _ .gluon pw with b | b
  · exact a.trans b.symm
  · rw [a, b, sx, sy] at same
    contradiction
  · rw [a, b, sy, sx] at same
    contradiction
  · exact a.trans b.symm

/-- **[G.38]** On the side opposite the cubic interaction every
non-target half-edge is incident to the operator on that side. -/
theorem cubic_alone (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (u v : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (pv : Γ.g.kind v = .pdfOp .gluon)
    (opp : Γ.side u ≠ Γ.side v) (k : Fin Γ.g.nH)
    (nt : Γ.g.kind (Γ.g.vtx k) ≠ .target) (same : Γ.side (Γ.g.vtx k) = Γ.side v) :
    Γ.g.vtx k = v := by
  obtain ⟨x, _, only⟩ := one_contact_vertex ok order count
  have ux : u = x := by
    by_contra ne
    have z := only u ne
    simp [hu, VertexKind.gPower] at z
  have away : Γ.g.vtx k ≠ x := by
    intro e
    rw [e, ← ux] at same
    exact opp same
  exact operator_same_side ok _ _ ((free_vertex ok _ (only _ away)).resolve_left nt) pv same

/-- **[G.38.E3]** With the only interaction cubic, the production
measurement finds exactly the Wilson partner of the contact. -/
theorem cubic_measure (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (u v : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v) (s : ContactSlots Γ v) :
    pdfCutLine Γ = some (if Γ.side v then s.a else Γ.g.pair s.a) := by
  have va : Γ.g.vtx s.a = v := by
    have mem : s.a ∈ (Γ.g.halfEdgesAt v).val := by rw [s.cover]; simp
    change s.a ∈ Γ.g.halfEdgesAt v at mem
    simpa [FGraph.halfEdgesAt] using mem
  have cut := (cubic_wire ok order count u hu s.a s.ha).1
  obtain ⟨hc, hs, hf⟩ := cut_to_left ok s.a cut .eikonal rfl s.ha v va
  unfold pdfCutLine
  refine find?_eq_some_of_unique (List.mem_finRange _) ?_ ?_
  · simp [hc, hs, hf]
  intro h _ test
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  have ch : Γ.IsCut h := by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using test.1.1
  obtain ⟨k, _, side, fk, eq⟩ := cut_on_side ok h ch test.1.2 .eikonal rfl test.2 (Γ.side v)
  have op := (cubic_wire ok order count u hu (Γ.g.pair k) (by rw [ok.wf.dual, fk]; rfl)).2
  rw [Γ.g.pair_invol] at op
  have vk := operator_same_side ok _ _ op hv.1 side
  have mem : k ∈ (Γ.g.halfEdgesAt v).val := by
    change k ∈ Γ.g.halfEdgesAt v
    simp [FGraph.halfEdgesAt, vk]
  rw [s.cover] at mem
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at mem
  rcases mem with b | c | a
  · rw [b, s.hb] at fk
    contradiction
  · rw [c, s.hc] at fk
    contradiction
  · rw [eq, a]

/-- **[G.38]** The real cubic branch has exactly one physical cut,
with the orientation used by the routed real integral. -/
theorem RealThreePorts.select (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) :
    pdfCutLine Γ = some (if Γ.side r.v then r.s.a else Γ.g.pair r.s.a) ∧
    cutReps (Γ := Γ) = [if Γ.side r.v then r.s.c else Γ.g.pair r.s.c] := by
  refine ⟨cubic_measure ok order count _ _ r.cubic r.contact r.s, ?_⟩
  obtain ⟨hc, hs, hf⟩ := cut_to_left ok r.s.c r.physical .gluon rfl r.s.hc r.v r.s.free.1
  have opp := r.physical.2.2
  rw [r.s.free.1, r.first] at opp
  unfold cutReps
  refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
  · simp [hc, hs, hf]
  intro h mem test
  have fh := cut_gluon ok legs order count h (List.mem_filter.mpr ⟨mem, test⟩)
  simp only [Bool.and_eq_true] at test
  have ch : Γ.IsCut h := by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using test.1.1
  obtain ⟨k, ck, side, fk, eq⟩ := cut_on_side ok h ch test.1.2 .gluon rfl fh (Γ.side r.v)
  have vk := cubic_alone ok order count _ _ r.cubic r.contact.1 (Ne.symm opp) k ck.1 side
  rcases r.s.cases_gluon k vk fk with b | c
  · exact (ck.2.1 (by rw [b, r.target])).elim
  · rw [eq, c]

/-- **[G.38]** The virtual cubic branch has no physical cut. The only
gluon at the opposite operator is already paired to the target. -/
theorem VirtualThree.select (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) :
    pdfCutLine Γ = some (if Γ.side r.v then r.s.a else Γ.g.pair r.s.a) ∧
    cutReps (Γ := Γ) = [] := by
  refine ⟨cubic_measure ok order count _ _ r.cubic r.contact r.s, ?_⟩
  apply (virtual_iff ok legs order count).mpr
  rintro ⟨h, ch, left, fh⟩
  obtain ⟨cut, op⟩ := cubic_wire ok order count r.u r.cubic r.s.a r.s.ha
  have va : Γ.g.vtx r.s.a = r.v := by
    have mem : r.s.a ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
    change r.s.a ∈ Γ.g.halfEdgesAt r.v at mem
    simpa [FGraph.halfEdgesAt] using mem
  have opp := cut.2.2
  rw [va] at opp
  have single := (cubic_linear_wire ok order count r.u r.v _ r.cubic r.contact op opp).1
  obtain ⟨j, unique⟩ := linear_label ok _ op single
  obtain ⟨e, te, ve, _⟩ := r.target_color ok legs order count
  obtain ⟨l, b, fl, fb, _, _, targets⟩ := gluon_legs legs
  have fe : Γ.g.field e = .gluon := by
    rcases (targets e).mp te with a | a
    · rw [a, fl]
    · rw [a, fb]
  have ej := unique _ ve (by rw [ok.wf.dual, fe]; rfl)
  obtain ⟨k, ck, side, fk, _⟩ :=
    cut_on_side ok h ch left .gluon rfl fh (Γ.side (Γ.g.vtx (Γ.g.pair r.s.a)))
  have vk := cubic_alone ok order count _ _ r.cubic op (by rw [r.same]; exact opp) k ck.1 side
  exact ck.2.1 (by rw [unique k vk fk, ← ej, Γ.g.pair_invol, te])

end DISFact.GluonPDF
