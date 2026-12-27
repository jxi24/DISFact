import DISFact.Graphs.GluonPDFAxes

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Either orientation of a coordinate line supplies a signed unit row. -/
private theorem signed_coord (R : MomentumRouting Γ) (i : Fin Γ.g.loops) (h : Fin Γ.g.nH)
    (line : R.coord i = h ∨ R.coord i = Γ.g.pair h) :
    ∃ s : Bool, R.loopCoeff h = if s then Pi.single i 1 else -Pi.single i 1 := by
  have row := R.coord_loop i
  rcases line with e | e
  · rw [e] at row
    exact ⟨true, row⟩
  · rw [e, R.pair_loop] at row
    exact ⟨false, by simp [← row]⟩

/-- **[G.38]** For every order and orientation of the two cuts the
sum of their signed rows admits exactly one candidate, moving the Wilson line. -/
private theorem mixed_candidates (n : ℕ) (two : n = 2) (i j : Fin n) (s t : Bool)
    (ne : i ≠ j) :
    let row : Fin n → ℤ := (if s then Pi.single i 1 else -Pi.single i 1) +
      (if t then Pi.single j 1 else -Pi.single j 1)
    let L := List.finRange n
    let candidates : List (Fin n → ℤ) := L.map (fun a => Pi.single a 1) ++
      L.flatMap fun a => (L.filter fun b => decide (a < b)).flatMap fun b =>
        [Pi.single a 1 - Pi.single b 1, Pi.single a 1 + Pi.single b 1]
    ((candidates.filter fun c => (∑ k, row k * c k) == 0).map fun c => c j != 0) = [true] := by
  subst n
  revert i j s t
  decide

/-- **[G.38]** The contact receives the sum of the cut momenta from
the target. This identity uses the outgoing conventions at the contact. -/
theorem RealThreePorts.target_sum (r : RealThreePorts Γ) (R : MomentumRouting Γ) :
    R.loopCoeff (Γ.g.pair r.s.b) = R.loopCoeff r.s.c + R.loopCoeff r.s.a := by
  have cons := R.cons_loop r.v
  change ((Γ.g.halfEdgesAt r.v).val.map R.loopCoeff).sum = 0 at cons
  rw [r.s.cover] at cons
  have rows : R.loopCoeff r.s.b + (R.loopCoeff r.s.c + R.loopCoeff r.s.a) = 0 := by
    simpa using cons
  rw [R.pair_loop]
  funext b
  have e := congrFun rows b
  simp only [Pi.add_apply, Pi.zero_apply] at e
  simp only [Pi.neg_apply, Pi.add_apply]
  omega

/-- **[G.38]** With both cuts as coordinates the hard direction is
mixed. Its Wilson component is nonzero independently of the labels. -/
theorem RealThreePorts.mixed_direction (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (R : MomentumRouting Γ) (two : Γ.g.loops = 2)
    (i j : Fin Γ.g.loops) (ne : i ≠ j)
    (physical : R.coord i = r.s.c ∨ R.coord i = Γ.g.pair r.s.c)
    (wire : R.coord j = r.s.a ∨ R.coord j = Γ.g.pair r.s.a) :
    ∃ c, hardDirs R = [c] ∧ c j ≠ 0 := by
  let a := Γ.g.pair r.s.b
  have test (c : Fin Γ.g.loops → ℤ) :
      annihTarget R c = ((∑ k, R.loopCoeff a k * c k) == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [annihTarget, List.all_eq_true, beq_iff_eq]
    constructor
    · intro all
      simpa [a, r.target] using all a (List.mem_finRange _)
    · intro zero h _
      by_cases th : Γ.g.kind (Γ.g.vtx h) = .target
      · rcases target_rows ok legs R a h r.target th with e | e <;>
          simp [th, e, Finset.sum_neg_distrib, zero]
      · simp [th]
  have checked : ((hardDirs R).map fun c => c j != 0) = [true] := by
    obtain ⟨s, hs⟩ := signed_coord R i _ physical
    obtain ⟨t, ht⟩ := signed_coord R j _ wire
    unfold hardDirs
    rw [show annihTarget R = (fun c => (∑ k, R.loopCoeff a k * c k) == 0) from funext test]
    unfold a
    rw [r.target_sum, hs, ht]
    exact mixed_candidates _ two i j s t ne
  cases hd : hardDirs R with
  | nil => simp [hd] at checked
  | cons c cs =>
    cases cs with
    | nil => exact ⟨c, rfl, by simpa [hd] using checked⟩
    | cons => simp [hd] at checked

/-- **[G.38]** Both cut lines can serve as coordinates in either
orientation and order. The resulting real cubic profile succeeds and vanishes. -/
theorem RealThreePorts.profile_both_cuts (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (R : MomentumRouting Γ)
    (hr : routing Γ = some R) (two : Γ.g.loops = 2)
    (i j : Fin Γ.g.loops) (ne : i ≠ j)
    (physical : R.coord i = r.s.c ∨ R.coord i = Γ.g.pair r.s.c)
    (wire : R.coord j = r.s.a ∨ R.coord j = Γ.g.pair r.s.a)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin (r.numerator g p e) z ε = some 0 := by
  apply (r.profile_of_rows ok legs order count kin hx gauge g p e hp he z ε).mpr
  obtain ⟨c, dirs, nz⟩ := r.mixed_direction ok legs R two i j ne physical wire
  refine ⟨R, c, hr, dirs, ?_, ?_⟩
  · have slope : cutSlope R c (R.coord j) = c j := by
      simp [cutSlope, R.coord_loop, Pi.single_apply]
    have moves : cutSlope R c r.s.a ≠ 0 := by
      rcases wire with w | w
      · rw [w] at slope; omega
      · rw [w, cutSlope_pair] at slope; omega
    split
    · exact moves
    · rw [cutSlope_pair]; exact neg_ne_zero.mpr moves
  · intro l tl _
    obtain ⟨s, hs⟩ := signed_coord R i _ physical
    obtain ⟨t, ht⟩ := signed_coord R j _ wire
    refine ⟨i, ?_⟩
    rcases target_rows ok legs R _ l r.target tl with row | row <;>
      rw [row, r.target_sum, hs, ht] <;>
      cases s <;> cases t <;> simp [ne]

end DISFact.GluonPDF
