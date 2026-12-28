import DISFact.Graphs.GluonPDFTadpoleRouting

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The spare leg of a cubic tadpole ends at the contact.
The linear operator already uses its sole gluon for the target. -/
theorem cubicLoop_contact (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (h : Fin Γ.g.nH) (vh : Γ.g.vtx h = u) (vp : Γ.g.vtx (Γ.g.pair h) = u)
    (j : Fin Γ.g.nH) (vj : Γ.g.vtx j = u) (jh : j ≠ h) (jp : j ≠ Γ.g.pair h) :
    Γ.g.vtx (Γ.g.pair j) = v := by
  have away : Γ.g.vtx (Γ.g.pair j) ≠ u := by
    intro e
    have mem : Γ.g.pair j ∈ Γ.g.halfEdgesAt u := by simp [FGraph.halfEdgesAt, e]
    rw [cubicLoop_slots ok u hu h vh vp j vj jh jp] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with a | a | a
    · exact ok.wf.no_external j a
    · exact jp (by rw [← a, Γ.g.pair_invol])
    · exact jh (by rw [← Γ.g.pair_invol j, a, Γ.g.pair_invol])
  have nt : Γ.g.kind (Γ.g.vtx (Γ.g.pair j)) ≠ .target := by
    intro t
    exact cubicLoop_not_target ok u hu h vh vp _ t (by rw [Γ.g.pair_invol, vj])
  obtain ⟨x, _, only⟩ := one_contact_vertex ok order count
  have ux : u = x := by
    by_contra ne
    have z := only u ne
    simp [hu, VertexKind.gPower] at z
  subst x
  have op := (free_vertex ok _ (only _ away)).resolve_left nt
  by_cases same : Γ.side v = Γ.side (Γ.g.vtx (Γ.g.pair j))
  · exact operator_same_side ok _ _ op hv.1 same.symm
  obtain ⟨s⟩ := contactSlots_exist hv
  have va : Γ.g.vtx s.a = v := by
    have m : s.a ∈ (Γ.g.halfEdgesAt v).val := by rw [s.cover]; simp
    change s.a ∈ Γ.g.halfEdgesAt v at m
    exact (Finset.mem_filter.mp m).2
  obtain ⟨single, wire⟩ := cubic_linear_wire ok order count u v _ hu hv op same
  obtain ⟨e, te, ve⟩ := cubicLoop_attachment ok u hu h vh vp legs order count v s
  rw [wire s.a va s.ha] at ve
  obtain ⟨l, r, fl, fr, _, _, targets⟩ := gluon_legs legs
  have fe : Γ.g.field e = .gluon := by
    rcases (targets e).mp te with a | a
    · rw [a, fl]
    · rw [a, fr]
  obtain ⟨i, unique⟩ := linear_label ok _ op single
  have fj := (cubic_spare ok u hu h (Γ.g.pair h)).2.1 j vj
  have ei := unique _ ve (by rw [ok.wf.dual, fe]; rfl)
  have ji := unique _ rfl (by rw [ok.wf.dual, fj]; rfl)
  have eq : j = e := by rw [← Γ.g.pair_invol j, ji, ← ei, Γ.g.pair_invol]
  rw [← eq, vj, hu] at te
  contradiction

/-- **[G.38]** The two vertex sides select the entire physical cut list.
The unique representative, when present, has zero loop row in every routing. -/
theorem cubicLoop_select (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u) :
    (Γ.side u = Γ.side v ∧ cutReps (Γ := Γ) = []) ∨
    (Γ.side u ≠ Γ.side v ∧ ∃ k, cutReps (Γ := Γ) = [k] ∧
      ∀ R : MomentumRouting Γ, R.loopCoeff k = 0) := by
  obtain ⟨h, vh, vp⟩ := loop
  obtain ⟨_, _, j, vj, jh, jp⟩ := cubic_spare ok u hu h (Γ.g.pair h)
  have edge := cubicLoop_contact ok legs order count u v hu hv h vh vp j vj jh jp
  have cross : Γ.IsCut j ↔ Γ.side u ≠ Γ.side v := by
    simp [CutGraph.IsCut, vj, edge, hu, hv.1]
  obtain ⟨s⟩ := contactSlots_exist hv
  rcases cubicLoop_cuts ok u hu h vh vp legs order count v hv s j vj jh jp with
    ⟨nc, cuts⟩ | ⟨cut, cuts⟩
  · exact .inl ⟨by by_contra ne; exact nc (cross.mpr ne), cuts⟩
  refine .inr ⟨cross.mp cut, _, cuts, ?_⟩
  intro R
  have row := cubicLoop_third_row ok u hu h vh vp j vj jh jp R
  split <;> simp [R.pair_loop, row]

/-- **[G.38]** A singleton physical cut on a cubic tadpole contributes no
loop momentum, independently of the orientation chosen by the evaluator. -/
theorem cubicLoop_singleton_row (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (k : Fin Γ.g.nH) (cut : cutReps (Γ := Γ) = [k])
    (R : MomentumRouting Γ) : R.loopCoeff k = 0 := by
  rcases cubicLoop_select ok legs order count u v hu hv loop with
    ⟨_, nil⟩ | ⟨_, b, cuts, row⟩
  · rw [cut] at nil
    contradiction
  · have eq : k = b := by simpa using cut.symm.trans cuts
    rw [eq, row]

/-- **[G.38]** A zero loop row forces the physical Jacobian guard to
fail before the regulator or numerator is used. -/
theorem pdfReal_zero_row (D : DimReg) (t : Term Γ) (L : FullLoop Γ)
    (c : Fin Γ.g.loops → ℤ) (w k : Fin Γ.g.nH)
    (num : HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ)
    (row : t.route.loopCoeff k = 0) : pdfReal D t L c w k num z ε = 0 := by
  simp [pdfReal, row]

/-- **[G.38]** For every cubic tadpole the real selector has no admissible
direction. On a singleton cut the direct production integral is zero for
every regulator, term and numerator. -/
theorem cubicLoop_real_selection (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (kin : Kin nf) (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin num z ε = none ∧
    ∀ (D : DimReg) (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w k : Fin Γ.g.nH),
      cutReps (Γ := Γ) = [k] → pdfReal D t L c w k (num t) z ε = 0 := by
  have row := cubicLoop_singleton_row ok legs order count u v hu hv loop
  constructor
  · unfold realBaseIntegral
    split
    · rename_i R w k _ _ cut
      rw [realDirection_zero_row R w k (row k cut R)]
      split <;> first | contradiction | rfl
    · rfl
  intro D t L c w k cut
  exact pdfReal_zero_row D t L c w k (num t) z ε (row k cut t.route)

/-- **[G.38]** The linear gluon evaluator vanishes whenever its selected
physical line has zero loop row. This applies for any partonic target and
requires no assumption about radial scaling or the operator numerator. -/
theorem linearGluonPDF_zero_row (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (G : CutGraph th.nf) (μ : ℝ) (ε : ℂ)
    (row : ∀ (R : MomentumRouting G), routing G = some R →
      ∀ k, cutReps (Γ := G) = [k] → R.loopCoeff k = 0) :
    linearGluonPDF th D ct a G μ ε = 0 := by
  classical
  unfold linearGluonPDF
  split <;> try rfl
  split <;> try rfl
  rename_i R w k hr _ cut
  dsimp only
  split <;> try rfl
  split <;> try rfl
  change CoeffFn.mk 0 0 _ = CoeffFn.mk 0 0 0
  congr 1
  funext z
  split <;> try rfl
  apply pdfReal_zero_row
  exact row R hr k cut

/-- **[G.38]** A one-contact tadpole cannot contribute through the linear
gluon evaluator. The cut-row argument is independent of the initial
linear-operator test, which already excludes contacts. -/
theorem linearGluonPDF_cubicLoop (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (G : CutGraph th.nf) (μ : ℝ) (ε : ℂ)
    (ok : G.IsGluonPDF) (legs : partonicTreeLegs G .gluon)
    (order : G.g.gluonPower = 2) (count : G.g.gluonContacts.card = 1)
    (u v : Fin G.g.nV) (hu : G.g.kind u = .ggg) (hv : G.g.IsGluonContact v)
    (loop : ∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u) :
    linearGluonPDF th D ct a G μ ε = 0 := by
  apply linearGluonPDF_zero_row
  intro R _ k cut
  exact cubicLoop_singleton_row ok legs order count u v hu hv loop k cut R

end DISFact.GluonPDF
