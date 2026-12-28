import DISFact.Graphs.GluonPDFWilsonRouting
import DISFact.Graphs.GluonPDFVirtualRule

namespace DISFact.GluonPDF.VirtualThree

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf} (r : VirtualThree Γ)

/-- **[G.38]** The Wilson line and one target leg exhaust the linear
operator. In outgoing conventions their rows on the far ends are opposite. -/
theorem linear_target_of_attachment {u v : Fin Γ.g.nV}
    (cubic : Γ.g.kind u = .ggg) (contact : Γ.g.IsGluonContact v) (s : ContactSlots Γ v)
    (target : ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair s.a))
    (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1) :
    Γ.g.loops = 2 ∧ ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair s.a) ∧
      ∀ R : MomentumRouting Γ, R.loopCoeff a = -R.loopCoeff s.a := by
  obtain ⟨cut, op⟩ := cubic_wire ok order count u cubic s.a s.ha
  have mem : s.a ∈ (Γ.g.halfEdgesAt v).val := by rw [s.cover]; simp
  change s.a ∈ Γ.g.halfEdgesAt v at mem
  have va := (Finset.mem_filter.mp mem).2
  have opp := cut.2.2
  rw [va] at opp
  have single := (cubic_linear_wire ok order count _ _ _ cubic contact op opp).1
  obtain ⟨a, ta, same⟩ := target
  refine ⟨RealThreePorts.cubic_loop_count ok legs order count _ _ _ contact s
    cubic op single, a, ta, same, ?_⟩
  intro R
  have ne : Γ.g.pair a ≠ Γ.g.pair s.a := by
    intro eq
    have e : a = s.a := by rw [← Γ.g.pair_invol a, eq, Γ.g.pair_invol]
    rw [e, va, contact.1] at ta
    contradiction
  have slots : Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair s.a)) =
      {Γ.g.pair a, Γ.g.pair s.a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro h mh
      simp only [Finset.mem_insert, Finset.mem_singleton] at mh
      rcases mh with e | e <;> simp [FGraph.halfEdgesAt, e, same]
    · rw [Finset.card_pair ne, RealThreePorts.linear_card ok _ op single]
  have cons := R.cons_loop (Γ.g.vtx (Γ.g.pair s.a))
  rw [slots, Finset.sum_pair ne, R.pair_loop, R.pair_loop] at cons
  funext j
  have e := congrFun cons j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at e
  simp only [Pi.neg_apply]
  omega

/-- **[G.38]** The Wilson line and one target leg exhaust the linear
operator. In outgoing conventions their rows on the far ends are opposite. -/
theorem linear_target (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1) :
    Γ.g.loops = 2 ∧ ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair r.s.a) ∧
      ∀ R : MomentumRouting Γ, R.loopCoeff a = -R.loopCoeff r.s.a := by
  obtain ⟨a, ta, same, _⟩ := r.target_color ok legs order count
  exact linear_target_of_attachment r.cubic r.contact r.s ⟨a, ta, same⟩ ok legs order count

/-- **[G.38]** Every eikonal line in this sector is the contact's
Wilson line, irrespective of the side used to label it. -/
theorem only_wire_of_contact {u v : Fin Γ.g.nV}
    (cubic : Γ.g.kind u = .ggg) (contact : Γ.g.IsGluonContact v) (s : ContactSlots Γ v)
    (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (h : Fin Γ.g.nH)
    (fh : Γ.g.field h = .eikonal) : h = s.a ∨ h = Γ.g.pair s.a := by
  have unique (k : Fin Γ.g.nH) (fk : Γ.g.field k = .eikonal)
      (side : Γ.side (Γ.g.vtx k) = Γ.side v) : k = s.a := by
    have op := (cubic_wire ok order count _ cubic (Γ.g.pair k)
      (by rw [ok.wf.dual, fk]; rfl)).2
    rw [Γ.g.pair_invol] at op
    have vk := operator_same_side ok _ _ op contact.1 side
    have mem : k ∈ (Γ.g.halfEdgesAt v).val := by
      change k ∈ Γ.g.halfEdgesAt v
      simp [FGraph.halfEdgesAt, vk]
    rw [s.cover] at mem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at mem
    rcases mem with b | c | a
    · rw [b, s.hb] at fk; contradiction
    · rw [c, s.hc] at fk; contradiction
    · exact a
  by_cases side : Γ.side (Γ.g.vtx h) = Γ.side v
  · exact .inl (unique h fh side)
  have diff := (cubic_wire ok order count _ cubic h fh).1.2.2
  have opp : Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side v := by
    cases a : Γ.side (Γ.g.vtx h) <;> cases b : Γ.side v <;>
      cases c : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp_all
  have paired := unique (Γ.g.pair h) (by rw [ok.wf.dual, fh]; rfl) opp
  exact .inr (by rw [← paired, Γ.g.pair_invol])

/-- **[G.38]** Every eikonal line in this sector is the contact's
Wilson line, irrespective of the side used to label it. -/
theorem only_wire (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (h : Fin Γ.g.nH)
    (fh : Γ.g.field h = .eikonal) : h = r.s.a ∨ h = Γ.g.pair r.s.a := by
  exact only_wire_of_contact r.cubic r.contact r.s ok order count h fh

/-- **[G.38]** The virtual graph has a pinned target and exactly one
hard direction. Its pivot is the coordinate away from the Wilson line. -/
theorem pinned_shape_of_attachment {u v : Fin Γ.g.nV}
    (cubic : Γ.g.kind u = .ggg) (contact : Γ.g.IsGluonContact v) (s : ContactSlots Γ v)
    (target : ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair s.a))
    (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (q : LC) :
    ∃ R l k L j, routing Γ = some R ∧ externalPoint R q = some (l, k, L) ∧
      hardShape R = .one j (Pi.single j 1) := by
  obtain ⟨two, a, ta, _, row⟩ := linear_target_of_attachment cubic contact s target ok legs order count
  have cut := (cubic_wire ok order count _ cubic s.a s.ha).1
  obtain ⟨R, hr, ⟨i, wire⟩, _⟩ := wilson_coordinate ok s.a ⟨cut, s.ha⟩
  have wi : R.loopCoeff s.a = Pi.single i 1 ∨ R.loopCoeff s.a = -Pi.single i 1 := by
    have axis := R.coord_loop i
    rcases wire with w | w
    · rw [w] at axis; exact .inl axis
    · rw [w, R.pair_loop] at axis
      exact .inr (by rw [← axis, neg_neg])
  have rows (h) (th : Γ.g.kind (Γ.g.vtx h) = .target) :
      R.loopCoeff h = Pi.single i 1 ∨ R.loopCoeff h = -Pi.single i 1 := by
    rcases target_rows ok legs R a h ta th with e | e <;>
      rcases wi with w | w <;> simp [e, row, w]
  obtain ⟨l, k, L, pin⟩ := pin_of_unit legs R q (by
    intro h th _
    refine ⟨i, ?_⟩
    rcases rows h th with e | e <;> simp [e])
  have other (n : ℕ) (hn : n = 2) : ∀ b : Fin n, ∃ j, b ≠ j := by subst n; decide
  obtain ⟨j, ne⟩ := other _ two i
  have ordinary : eikCoord R j = false := by
    by_cases f : Γ.g.field (R.coord j) = .eikonal
    · have z : R.loopCoeff s.a j = 0 := by
        rcases wi with e | e <;> simp [e, Ne.symm ne]
      have one : R.loopCoeff (R.coord j) j = 1 := by simp [R.coord_loop]
      rcases only_wire_of_contact cubic contact s ok order count _ f with eq | eq
      · rw [eq, z] at one; contradiction
      · rw [eq, R.pair_loop, Pi.neg_apply, z, neg_zero] at one; contradiction
    · simp [eikCoord, f]
  refine ⟨R, l, k, L, j, hr, pin, hardShape_of_hardDirs R _ j
    (hardDirs_of_rows legs R two i j ne rows) ?_ ?_⟩
  · intro k hk
    by_cases eq : k = j
    · exact eq.symm ▸ ordinary
    · simp [eq] at hk
  refine find?_eq_some_of_unique (List.mem_finRange j) (by simp [ordinary]) ?_
  intro b _ hb
  by_contra h
  simp [h] at hb

/-- **[G.38]** The virtual graph has a pinned target and exactly one
hard direction. Its pivot is the coordinate away from the Wilson line. -/
theorem pinned_shape (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (q : LC) :
    ∃ R l k L j, routing Γ = some R ∧ externalPoint R q = some (l, k, L) ∧
      hardShape R = .one j (Pi.single j 1) := by
  obtain ⟨a, ta, same, _⟩ := r.target_color ok legs order count
  exact pinned_shape_of_attachment r.cubic r.contact r.s ⟨a, ta, same⟩ ok legs order count q

end DISFact.GluonPDF.VirtualThree
