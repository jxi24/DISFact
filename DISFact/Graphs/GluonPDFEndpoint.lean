import DISFact.Graphs.GluonPDFVirtualProfile

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The external search pins the leg on the amplitude side
to the full incoming momentum, including when its coefficient is negative. -/
theorem incoming_pin (R : MomentumRouting Γ) (q : LC) (l k : Fin Γ.g.nH) (L : FullLoop Γ)
    (pin : externalPoint R q = some (l, k, L)) :
    Γ.g.kind (Γ.g.vtx l) = .target ∧ Γ.side (Γ.g.vtx (Γ.g.pair l)) = true ∧
      lineMomentum R q l L = momentum 1 := by
  simp only [externalPoint, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
    Prod.mk.injEq] at pin
  obtain ⟨a, ha, b, _, i, hi, rfl, rfl, rfl⟩ := pin
  have side := List.find?_some ha
  refine ⟨by simpa using List.mem_of_find?_eq_some ha, side, ?_⟩
  apply lineMomentum_pinExternal
  have unit : R.loopCoeff a i = 1 ∨ R.loopCoeff a i = -1 := by
    simpa using List.find?_some hi
  omega

/-- **[G.38]** On a virtual attachment the left-oriented Wilson row
equals the incoming target row, whichever operator is nonlinear. -/
theorem VirtualThree.wilson_row (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (R : MomentumRouting Γ) (l : Fin Γ.g.nH)
    (tl : Γ.g.kind (Γ.g.vtx l) = .target) (sl : Γ.side (Γ.g.vtx (Γ.g.pair l)) = true) :
    R.loopCoeff (if Γ.side r.v then r.s.a else Γ.g.pair r.s.a) = R.loopCoeff l := by
  obtain ⟨_, a, ta, va, row⟩ := r.linear_target ok legs order count
  have diff := (cubic_wire ok order count _ r.cubic r.s.a r.s.ha).1.2.2
  have mem : r.s.a ∈ (Γ.g.halfEdgesAt r.v).val := by rw [r.s.cover]; simp
  change r.s.a ∈ Γ.g.halfEdgesAt r.v at mem
  rw [(Finset.mem_filter.mp mem).2, ← va] at diff
  split
  · rename_i left
    have ne : a ≠ l := by
      intro e
      rw [e, sl, left] at diff
      exact diff rfl
    rw [distinct_target_rows ok legs R a l ta tl ne, row, neg_neg]
  · rename_i right
    have sa : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true := by
      cases v : Γ.side r.v <;> cases h : Γ.side (Γ.g.vtx (Γ.g.pair a)) <;>
        simp [v, h] at diff right ⊢
    have eq : a = l := by
      obtain ⟨x, y, _, _, _, sy, targets⟩ := gluon_legs legs
      have ax := ((targets a).mp ta).resolve_right (fun e => by rw [e, sy] at sa; contradiction)
      have lx := ((targets l).mp tl).resolve_right (fun e => by rw [e, sy] at sl; contradiction)
      exact ax.trans lx.symm
    rw [R.pair_loop, ← eq, row]

/-- **[G.38]** The measured Wilson propagator at the virtual base point
carries the incoming parton momentum. In particular the endpoint test succeeds. -/
theorem VirtualThree.wilson_momentum (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (kin : Kin nf) (R : MomentumRouting Γ)
    (hr : routing Γ = some R) (l k : Fin Γ.g.nH) (L : FullLoop Γ)
    (pin : externalPoint R kin.q = some (l, k, L)) :
    (Term.base kin R).propMom (if Γ.side r.v then r.s.a else Γ.g.pair r.s.a) L =
      momentum 1 := by
  obtain ⟨tl, sl, eq⟩ := incoming_pin R kin.q l k L pin
  have cut := (cubic_wire ok order count _ r.cubic r.s.a r.s.ha).1
  obtain ⟨S, hs, _, hz⟩ := wilson_coordinate ok r.s.a ⟨cut, r.s.ha⟩
  rw [hr, Option.some.injEq] at hs
  subst S
  simp only [Term.propMom, Term.base, MomSub.id_apply]
  rw [← eq]
  unfold lineMomentum
  rw [r.wilson_row ok legs order count R l tl sl, hz, hz]

/-- **[G.38]** Diagonal virtual endpoint of the gluon PDF. Keep failed
routing separate from an integral rejected by the measurement. -/
noncomputable def virtualEndpoint (kin : Kin nf)
    (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (μ : ℝ) (ε : ℂ) : Option ℂ :=
  match routing Γ, pdfCutLine Γ with
  | some R, some w =>
    match externalPoint R kin.q with
    | some (_, _, L) =>
      if ((Term.base kin R).propMom w L).plus = 1 then virtualBaseIntegral kin num μ ε
      else some 0
    | none => none
  | _, _ => none

/-- **[G.38]** The virtual delta coefficient vanishes through the
accepted endpoint branch for every labelling. -/
theorem VirtualThree.endpoint_zero (r : VirtualThree Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (kin : Kin nf) (hx : kin.x = 0)
    (gauge : kin.gaugeParam = 1) (g : ℝ) (p e : LC) (hp : p.plus = 0)
    (he : e.plus = 0) (μ : ℝ) (ε : ℂ) :
    virtualEndpoint kin (r.numerator g p e) μ ε = some 0 := by
  obtain ⟨R, l, k, L, _, hr, pin, _⟩ := r.pinned_shape ok legs order count kin.q
  have wire := (r.select ok legs order count).1
  have mom := r.wilson_momentum ok legs order count kin R hr l k L pin
  simp only [virtualEndpoint, hr, wire, pin, mom, momentum, ↓reduceIte]
  exact r.profile_zero ok legs order count kin hx gauge g p e hp he μ ε

end DISFact.GluonPDF
