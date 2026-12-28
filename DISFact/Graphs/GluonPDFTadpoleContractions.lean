import DISFact.Graphs.GluonPDFTadpoleComponents
import DISFact.Graphs.BridgeColor

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** At a cubic self-loop the production vertex colour vanishes
or a representative of a gluon line has zero colour delta. The statement
does not constrain the colours of the PDF operators. -/
theorem cubicLoop_color_alternative (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (t : Term Γ) (σ : Assign Γ) :
    vertexColor t σ u = 0 ∨ ∃ h, h < Γ.g.pair h ∧ Γ.g.field h = .gluon ∧ lineColor σ h = 0 := by
  by_cases bad : ∃ h, h < Γ.g.pair h ∧ Γ.g.field h = .gluon ∧ lineColor σ h = 0
  · exact .inr bad
  left
  obtain ⟨h, vh, vp⟩ := loop
  obtain ⟨a, b, c, ha, hb, hc, cover⟩ := cubic_lookup ok u hu h
  have fields := (cubic_spare ok u hu h (Γ.g.pair h)).2.1
  let color := fun j => adjOf (Γ.g.field j) (σ j).2
  have delta (j) (vj : Γ.g.vtx j = u) (lt : j < Γ.g.pair j) :
      color j = color (Γ.g.pair j) := by
    by_contra ne
    refine bad ⟨j, lt, fields j vj, ?_⟩
    unfold color at ne
    simp [lineColor, fields j vj, ne]
  have equal (j k) (vj : Γ.g.vtx j = u) (vk : Γ.g.vtx k = u) (pair : Γ.g.pair j = k) :
      color j = color k := by
    subst k
    rcases lt_or_gt_of_ne (ok.wf.no_external j) with lt | gt
    · have e := delta (Γ.g.pair j) vk (by rw [Γ.g.pair_invol]; exact lt)
      rw [Γ.g.pair_invol] at e
      exact e.symm
    · exact delta j vj gt
  have cyclic : Γ.g.pair a = b ∨ Γ.g.pair b = c ∨ Γ.g.pair c = a := by
    apply cubic_loop_slots ok u ![a, b, c] _ ⟨h, vh, vp⟩
    intro j vj
    rcases (cover j).mp vj with e | e | e
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩
  have va := (cover a).mpr (.inl rfl)
  have vb := (cover b).mpr (.inr (.inl rfl))
  have vc := (cover c).mpr (.inr (.inr rfl))
  have zero : SU3.su3.structConst (color a) (color b) (color c) = 0 := by
    rcases cyclic with e | e | e
    · rw [← SU3.su3.structConst_cyclic (color c) (color a) (color b), equal a b va vb e]
      exact (tadpole_colors _ _).2
    · rw [equal b c vb vc e]
      exact (tadpole_colors _ _).2
    · rw [SU3.su3.structConst_cyclic, equal c a vc va e]
      exact (tadpole_colors _ _).2
  simp only [vertexColor, isPdfOp, hu, slotKinds, lineRule, bosonColor,
    reduceCtorEq, ite_false, Bool.false_eq_true, ha, hb, hc]
  exact zero

/-- **[G.38]** The full GE.E25 colour factor is zero pointwise in the
evaluator's spin and colour assignment, before CDR contractions. -/
theorem cubicLoop_colorFactorD (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (t : Term Γ) (σ : Assign Γ) : colorFactorD t σ = 0 := by
  rw [colorFactorD_eq_vertexLine]
  rcases cubicLoop_color_alternative ok u hu loop t σ with vertex | ⟨h, lt, _, line⟩
  · exact mul_eq_zero.mpr (.inl (Finset.prod_eq_zero (Finset.mem_univ u) vertex))
  · exact mul_eq_zero.mpr (.inr (Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ h, lt⟩) line))

/-- **[G.38]** For gluon PDF contacts only the cubic vertex and the
gluon line deltas are needed. This avoids imposing a fundamental Wilson
colour flow on the other vertices. -/
theorem cubicLoop_gluonColors (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (t : Term Γ) (σ : Assign Γ) :
    vertexColor t σ u * (∏ h ∈ Finset.univ.filter
      (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ Γ.g.field h = .gluon), lineColor σ h) = 0 := by
  rcases cubicLoop_color_alternative ok u hu loop t σ with vertex | ⟨h, lt, field, line⟩
  · exact mul_eq_zero.mpr (.inl vertex)
  · exact mul_eq_zero.mpr (.inr (Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨Finset.mem_univ h, lt, field⟩) line))

/-- **[G.38]** Remaining tensor and operator contraction for a fixed
choice of internal gluon terms and two target polarization ends. -/
abbrev CubicContraction (Γ : CutGraph nf) :=
  Term Γ → HardSplit Γ → ℝ → ℂ → Assign Γ →
    List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) → GEnd → GEnd → ℂ

/-- **[G.38]** Sum the spin and colour assignments with the cubic
colour, gluon deltas, internal propagators and external gluon density
exposed. The contact and remaining Lorentz contractions are inputs.
No restriction is placed on the gauge or the ends of the propagators. -/
noncomputable def cubicAssignmentNumerator (u : Fin Γ.g.nV) (hL hR : Fin Γ.g.nH)
    (contract : CubicContraction Γ) (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  let choices := ((innerGluonReps (Γ := Γ)).map fun h =>
    (gluonTermsD t H η h).map fun x => (h, x)).sections
  graphWeight Γ * eikLinesD t H η *
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ ∧
        spin4 (Γ.g.field hL) (σ hL).1 = 0 ∧ spin4 (Γ.g.field hR) (σ hR).1 = 0),
      (vertexColor t σ u * (∏ h ∈ Finset.univ.filter
        (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ Γ.g.field h = .gluon), lineColor σ h)) *
      ((gluonDensity d (adjOf (Γ.g.field hL) (σ hL).2)
        (adjOf (Γ.g.field hR) (σ hR).2)).map fun (w, left, right) =>
        w * (choices.map fun ch => (ch.map fun e => e.2.1).prod *
          contract t H η d σ ch left right).sum).sum

/-- **[G.38]** Cancellation holds before any regulator limit, including
for assignment-dependent contractions on every choice of gluon ends. -/
theorem cubicAssignmentNumerator_zero (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (hL hR : Fin Γ.g.nH) (contract : CubicContraction Γ)
    (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    cubicAssignmentNumerator u hL hR contract t H η d = 0 := by
  simp only [cubicAssignmentNumerator, cubicLoop_gluonColors ok u hu loop,
    zero_mul, Finset.sum_const_zero, mul_zero]

/-- **[G.38]** The production virtual and real measures both annihilate
the assignment sum, for any routing and either cut orientation. -/
theorem cubicAssignment_integrals (ok : Γ.IsGluonPDF) (u : Fin Γ.g.nV)
    (hu : Γ.g.kind u = .ggg)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (hL hR : Fin Γ.g.nH) (contract : CubicContraction Γ)
    (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w j : Fin Γ.g.nH)
    (z : ℝ) (ε : ℂ) :
    let num := cubicAssignmentNumerator u hL hR contract t
    virtualLoop radialDimReg t L c num ε = 0 ∧ pdfReal radialDimReg t L c w j num z ε = 0 := by
  intro num
  have zero := cubicAssignmentNumerator_zero ok u hu loop hL hR contract t
  exact ⟨virtual_zero t L c num ε zero, real_zero t L c w j num z ε zero⟩

/-- **[G.38]** For every labelled one-contact cubic tadpole, the routing
selects the external gluon labels used by the density. The assignment
sum gives zero in the selected component, without a routing hypothesis. -/
theorem cubicAssignment_routed (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (kin : Kin nf) (contract : CubicContraction Γ) (z μ : ℝ) (ε : ℂ) :
    ∃ R w hL hR L i, routing Γ = some R ∧ pdfCutLine Γ = some w ∧
      externalPoint R kin.q = some (hL, hR, L) ∧ hardShape R = .one i (Pi.single i 1) ∧
      let num := cubicAssignmentNumerator u hL hR contract
      ((cutReps (Γ := Γ) = [] ∧ virtualEndpoint kin num μ ε = some 0) ∨
        ∃ k, cutReps (Γ := Γ) = [k] ∧
          pdfReal radialDimReg (Term.base kin R) L (Pi.single i 1) w k
            (num (Term.base kin R)) z ε = 0) := by
  obtain ⟨s⟩ := contactSlots_exist hv
  obtain ⟨h, vh, vp⟩ := loop
  obtain ⟨R, l, r, L, i, hr, pin, shape⟩ :=
    cubicLoop_pinned_shape ok u hu h vh vp legs order count v hv s kin.q
  have measure := cubic_measure ok order count u v hu hv s
  refine ⟨R, _, l, r, L, i, hr, measure, pin, shape, ?_⟩
  have both := cubicAssignment_integrals ok u hu ⟨h, vh, vp⟩ l r contract (Term.base kin R)
    L (Pi.single i 1) (if Γ.side v then s.a else Γ.g.pair s.a)
  obtain ⟨_, _, j, vj, jh, jp⟩ := cubic_spare ok u hu h (Γ.g.pair h)
  rcases cubicLoop_cuts ok u hu h vh vp legs order count v hv s j vj jh jp with
    ⟨_, cuts⟩ | ⟨_, cuts⟩
  · refine .inl ⟨cuts, ?_⟩
    have zero := (both j z ε).1
    simp [virtualEndpoint, virtualBaseIntegral, hr, measure, pin, cuts, shape, zero]
  · exact .inr ⟨_, cuts, (both _ z ε).2⟩

end DISFact.GluonPDF
