import DISFact.Graphs.GluonPDFWilsonRouting
import DISFact.Graphs.GluonPDFVirtualRule

namespace DISFact.GluonPDF.VirtualThree

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf} (r : VirtualThree Γ)

/-- **[G.38]** The Wilson line and one target leg exhaust the linear
operator. In outgoing conventions their rows on the far ends are opposite. -/
theorem linear_target (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1) :
    Γ.g.loops = 2 ∧ ∃ a, Γ.g.kind (Γ.g.vtx a) = .target ∧
      Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx (Γ.g.pair r.s.a) ∧
      ∀ R : MomentumRouting Γ, R.loopCoeff a = -R.loopCoeff r.s.a := by
  obtain ⟨cut, op⟩ := cubic_wire ok order count r.u r.cubic r.s.a r.s.ha
  have mem : r.s.a ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
  change r.s.a ∈ Γ.g.halfEdgesAt r.v at mem
  have va := (Finset.mem_filter.mp mem).2
  have opp := cut.2.2
  rw [va] at opp
  have single := (cubic_linear_wire ok order count _ _ _ r.cubic r.contact op opp).1
  obtain ⟨a, ta, same, _⟩ := r.target_color ok legs order count
  refine ⟨RealThreePorts.cubic_loop_count ok legs order count _ _ _ r.contact r.s
    r.cubic op single, a, ta, same, ?_⟩
  intro R
  have ne : Γ.g.pair a ≠ Γ.g.pair r.s.a := by
    intro eq
    have e : a = r.s.a := by rw [← Γ.g.pair_invol a, eq, Γ.g.pair_invol]
    rw [e, va, r.contact.1] at ta
    contradiction
  have slots : Γ.g.halfEdgesAt (Γ.g.vtx (Γ.g.pair r.s.a)) =
      {Γ.g.pair a, Γ.g.pair r.s.a} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro h mh
      simp only [Finset.mem_insert, Finset.mem_singleton] at mh
      rcases mh with e | e <;> simp [FGraph.halfEdgesAt, e, same]
    · rw [Finset.card_pair ne, RealThreePorts.linear_card ok _ op single]
  have cons := R.cons_loop (Γ.g.vtx (Γ.g.pair r.s.a))
  rw [slots, Finset.sum_pair ne, R.pair_loop, R.pair_loop] at cons
  funext j
  have e := congrFun cons j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at e
  simp only [Pi.neg_apply]
  omega

/-- **[G.38]** Every eikonal line in this sector is the contact's
Wilson line, irrespective of the side used to label it. -/
theorem only_wire (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (h : Fin Γ.g.nH)
    (fh : Γ.g.field h = .eikonal) : h = r.s.a ∨ h = Γ.g.pair r.s.a := by
  have unique (k : Fin Γ.g.nH) (fk : Γ.g.field k = .eikonal)
      (side : Γ.side (Γ.g.vtx k) = Γ.side r.v) : k = r.s.a := by
    have op := (cubic_wire ok order count _ r.cubic (Γ.g.pair k)
      (by rw [ok.wf.dual, fk]; rfl)).2
    rw [Γ.g.pair_invol] at op
    have vk := operator_same_side ok _ _ op r.contact.1 side
    have mem : k ∈ (Γ.g.halfEdgesAt r.v).val := by
      change k ∈ Γ.g.halfEdgesAt r.v
      simp [FGraph.halfEdgesAt, vk]
    rw [r.s.cover] at mem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at mem
    rcases mem with b | c | a
    · rw [b, r.s.hb] at fk; contradiction
    · rw [c, r.s.hc] at fk; contradiction
    · exact a
  by_cases side : Γ.side (Γ.g.vtx h) = Γ.side r.v
  · exact .inl (unique h fh side)
  have diff := (cubic_wire ok order count _ r.cubic h fh).1.2.2
  have opp : Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side r.v := by
    cases a : Γ.side (Γ.g.vtx h) <;> cases b : Γ.side r.v <;>
      cases c : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp_all
  have paired := unique (Γ.g.pair h) (by rw [ok.wf.dual, fh]; rfl) opp
  exact .inr (by rw [← paired, Γ.g.pair_invol])

/-- **[G.38]** The virtual graph has a pinned target and exactly one
hard direction. Its pivot is the coordinate away from the Wilson line. -/
theorem pinned_shape (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (q : LC) :
    ∃ R l k L j, routing Γ = some R ∧ externalPoint R q = some (l, k, L) ∧
      hardShape R = .one j (Pi.single j 1) := by
  obtain ⟨two, a, ta, _, row⟩ := r.linear_target ok legs order count
  have cut := (cubic_wire ok order count _ r.cubic r.s.a r.s.ha).1
  obtain ⟨R, hr, ⟨i, wire⟩, _⟩ := wilson_coordinate ok r.s.a ⟨cut, r.s.ha⟩
  have wi : R.loopCoeff r.s.a = Pi.single i 1 ∨ R.loopCoeff r.s.a = -Pi.single i 1 := by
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
    · have z : R.loopCoeff r.s.a j = 0 := by
        rcases wi with e | e <;> simp [e, Ne.symm ne]
      have one : R.loopCoeff (R.coord j) j = 1 := by simp [R.coord_loop]
      rcases r.only_wire ok order count _ f with eq | eq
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

end DISFact.GluonPDF.VirtualThree
