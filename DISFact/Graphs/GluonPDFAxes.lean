import DISFact.Graphs.GluonPDFCoverage

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Distinct target legs carry opposite outgoing loop rows. -/
theorem distinct_target_rows (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (R : MomentumRouting Γ) (a h : Fin Γ.g.nH)
    (ta : Γ.g.kind (Γ.g.vtx a) = .target) (th : Γ.g.kind (Γ.g.vtx h) = .target)
    (diff : a ≠ h) : R.loopCoeff h = -R.loopCoeff a := by
  obtain ⟨l, k, _, _, sl, sk, targets⟩ := gluon_legs legs
  have ne : l ≠ k := by rintro rfl; rw [sl] at sk; contradiction
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp ok.one_target
  have atV (b) : Γ.g.vtx b = v ↔ Γ.g.kind (Γ.g.vtx b) = .target := by
    have mem : Γ.g.vtx b ∈ Γ.verticesOfKind .target ↔ Γ.g.vtx b = v := by rw [hv]; simp
    simpa [CutGraph.verticesOfKind] using mem.symm
  have slots : Γ.g.halfEdgesAt v = {l, k} := by
    ext b
    simp [FGraph.halfEdgesAt, atV, targets]
  have cons := R.cons_loop v
  rw [slots, Finset.sum_pair ne] at cons
  have opp : R.loopCoeff l = -R.loopCoeff k := by
    funext b
    have e := congrFun cons b
    simp only [Pi.add_apply, Pi.zero_apply] at e
    simp only [Pi.neg_apply]
    omega
  rcases (targets a).mp ta with ea | ea <;> rcases (targets h).mp th with eh | eh
  · exact (diff (ea.trans eh.symm)).elim
  · simp [ea, eh, opp]
  · simp [ea, eh, opp]
  · exact (diff (ea.trans eh.symm)).elim

/-- **[G.38]** On a partonic gluon target either leg determines the
other loop row up to sign, including when neither line is a chord. -/
theorem target_rows (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (R : MomentumRouting Γ) (a h : Fin Γ.g.nH)
    (ta : Γ.g.kind (Γ.g.vtx a) = .target) (th : Γ.g.kind (Γ.g.vtx h) = .target) :
    R.loopCoeff h = R.loopCoeff a ∨ R.loopCoeff h = -R.loopCoeff a := by
  by_cases eq : a = h
  · exact .inl (by rw [eq])
  · exact .inr (distinct_target_rows ok legs R a h ta th eq)

/-- **[G.38]** Conservation at the unique two-leg target fixes both
rows up to sign once either incident line is a coordinate. -/
theorem target_axis (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (R : MomentumRouting Γ) (i : Fin Γ.g.loops)
    (touch : Γ.g.kind (Γ.g.vtx (R.coord i)) = .target ∨
      Γ.g.kind (Γ.g.vtx (Γ.g.pair (R.coord i))) = .target)
    (h : Fin Γ.g.nH) (th : Γ.g.kind (Γ.g.vtx h) = .target) :
    R.loopCoeff h = Pi.single i 1 ∨ R.loopCoeff h = -Pi.single i 1 := by
  rcases touch with t | t
  · simpa only [R.coord_loop] using target_rows ok legs R _ h t th
  · have rows := target_rows ok legs R _ h t th
    rw [R.pair_loop, R.coord_loop, neg_neg] at rows
    exact rows.elim Or.inr Or.inl

/-- **[G.38]** With two loop coordinates, the hard candidate list
restricted to zero on one axis consists of the other unit vector. -/
private theorem axis_candidates (n : ℕ) (two : n = 2) (i j : Fin n) (ne : i ≠ j) :
    let L := List.finRange n
    let candidates : List (Fin n → ℤ) := L.map (fun a => Pi.single a 1) ++
      L.flatMap fun a => (L.filter fun b => decide (a < b)).flatMap fun b =>
        [Pi.single a 1 - Pi.single b 1, Pi.single a 1 + Pi.single b 1]
    candidates.filter (fun c => c i == 0) = [Pi.single j 1] := by
  subst n
  revert i j
  decide

/-- **[G.38]** Signed unit target rows select the other coordinate,
even when the coordinate line itself does not meet the target. -/
theorem hardDirs_of_rows (legs : partonicTreeLegs Γ .gluon)
    (R : MomentumRouting Γ) (two : Γ.g.loops = 2) (i j : Fin Γ.g.loops) (ne : i ≠ j)
    (rows : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target →
      R.loopCoeff h = Pi.single i 1 ∨ R.loopCoeff h = -Pi.single i 1) :
    hardDirs R = [Pi.single j 1] := by
  have test (c : Fin Γ.g.loops → ℤ) : annihTarget R c = (c i == 0) := by
    have row (h) (t : Γ.g.kind (Γ.g.vtx h) = .target) :
        (∑ k, R.loopCoeff h k * c k) = 0 ↔ c i = 0 := by
      rcases rows h t with e | e <;>
        simp [e, Pi.single_apply]
    apply Bool.eq_iff_iff.mpr
    simp only [annihTarget, List.all_eq_true, beq_iff_eq]
    constructor
    · intro all
      obtain ⟨l, _, _, _, _, _, targets⟩ := gluon_legs legs
      have tl := (targets l).mpr (.inl rfl)
      apply (row l tl).mp
      simpa [tl] using all l (List.mem_finRange _)
    · intro zero h _
      by_cases t : Γ.g.kind (Γ.g.vtx h) = .target
      · simp [t, (row h t).mpr zero]
      · simp [t]
  unfold hardDirs
  rw [show annihTarget R = (fun c => c i == 0) from funext test]
  exact axis_candidates _ two i j ne

/-- **[G.38]** A target coordinate removes all mixed directions,
independently of the order and orientation of the two chords. -/
theorem hardDirs_axis (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (R : MomentumRouting Γ) (two : Γ.g.loops = 2) (i j : Fin Γ.g.loops) (ne : i ≠ j)
    (touch : Γ.g.kind (Γ.g.vtx (R.coord i)) = .target ∨
      Γ.g.kind (Γ.g.vtx (Γ.g.pair (R.coord i))) = .target) :
    hardDirs R = [Pi.single j 1] := by
  exact hardDirs_of_rows legs R two i j ne (target_axis ok legs R i touch)

/-- **[G.38]** The real cubic profile vanishes for any labelling with
a target chord and a Wilson chord. Either chord can be reversed. -/
theorem RealThreePorts.profile_axes (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (legs : partonicTreeLegs Γ .gluon) (order : Γ.g.gluonPower = 2)
    (count : Γ.g.gluonContacts.card = 1) (R : MomentumRouting Γ)
    (hr : routing Γ = some R) (two : Γ.g.loops = 2)
    (i j : Fin Γ.g.loops) (ne : i ≠ j)
    (touch : Γ.g.kind (Γ.g.vtx (R.coord i)) = .target ∨
      Γ.g.kind (Γ.g.vtx (Γ.g.pair (R.coord i))) = .target)
    (wire : R.coord j = r.s.a ∨ R.coord j = Γ.g.pair r.s.a)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin (r.numerator g p e) z ε = some 0 := by
  apply (r.profile_of_rows ok legs order count kin hx gauge g p e hp he z ε).mpr
  refine ⟨R, Pi.single j 1, hr, hardDirs_axis ok legs R two i j ne touch, ?_, ?_⟩
  · have slope : cutSlope R (Pi.single j 1) (R.coord j) = 1 := by
      simp [cutSlope, R.coord_loop, Pi.single_apply]
    have nz : cutSlope R (Pi.single j 1) r.s.a ≠ 0 := by
      rcases wire with w | w
      · rw [w] at slope; omega
      · rw [w, cutSlope_pair] at slope; omega
    split
    · exact nz
    · rw [cutSlope_pair]; exact neg_ne_zero.mpr nz
  · intro l tl _
    refine ⟨i, ?_⟩
    rcases target_axis ok legs R i touch l tl with row | row <;> simp [row]

end DISFact.GluonPDF
