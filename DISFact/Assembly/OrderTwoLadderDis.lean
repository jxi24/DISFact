import DISFact.Assembly.OrderTwoLadderPre
import DISFact.Assembly.OrderTwoLadderFlip

/-!
# [P4.h11.c3.f] The integrand of the DIS ladder at a point

The momenta of the region term `{T, x, y}` at the point of its two cuts, in the variables of the PDF ladder.
-/

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ} {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c3.f.d11]** The loop momenta of the DIS ladder at the point of its two cuts. -/
noncomputable def disMom (R : MomentumRouting (ladderRep f anti)) (k j : Fin (ladderRep f anti).g.loops) (X ρ : ℝ)
    (p : LF.Momentum) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : FullLoop (ladderRep f anti) :=
  twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (-X) ρ
    (pairMom k p lp v)

/-- **[P4.h11.c3.f.d12]** The leg momentum of the DIS ladder in the variables of the PDF ladder. -/
noncomputable def disLeg (R : MomentumRouting (ladderRep f anti)) (k j : Fin (ladderRep f anti).g.loops) (X : ℝ)
    (p : LF.Momentum) (lp : ℝ) : LF.Momentum :=
  (R.loopCoeff (8 : Fin 12) j * lp + X, (R.loopCoeff (0 : Fin 12) k : ℝ) • p.2)

/-- **[P4.h11.c3.f.d13]** The transverse momentum of the struck line of the DIS ladder. -/
noncomputable def disPerp (R : MomentumRouting (ladderRep f anti)) (k j : Fin (ladderRep f anti).g.loops)
    (p : LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (R.loopCoeff (0 : Fin 12) k : ℝ) • p.2 - (R.loopCoeff (8 : Fin 12) j : ℝ) • v

/-- **[P4.h11.c3.f.d14]** The minus momentum of the struck line of the DIS ladder. -/
noncomputable def disMinus (R : MomentumRouting (ladderRep f anti)) (k j : Fin (ladderRep f anti).g.loops)
    (X ρ : ℝ) (p : LF.Momentum) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  R.loopCoeff (0 : Fin 12) k * p.1 - pdfGluonMinus X (disLeg R k j X p lp) (disPerp R k j p v) ρ

/-- **[P4.h11.c3.f.h26]** The line momenta of the DIS ladder are those of the PDF ladder. -/
theorem dis_lineMom {R : MomentumRouting (ladderRep f anti)} {k j : Fin (ladderRep f anti).g.loops}
    (h : LadderRoute R k j) (q : LC) (X ρ : ℝ) (p : LF.Momentum) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    {e : Fin 12} (he : R.qCoeff e = 0) :
    lineMomentum R q e (disMom R k j X ρ p lp v) =
      ⟨(ladderFrame f anti).α e * (disLeg R k j X p lp).1 +
          (ladderFrame f anti).β e * ((disLeg R k j X p lp).1 - X),
        (ladderFrame f anti).α e *
            (disMinus R k j X ρ p lp v + pdfGluonMinus X (disLeg R k j X p lp) (disPerp R k j p v) ρ) +
          (ladderFrame f anti).β e * pdfGluonMinus X (disLeg R k j X p lp) (disPerp R k j p v) ρ,
        ((ladderFrame f anti).α e : ℝ) • (disLeg R k j X p lp).2 +
          ((ladderFrame f anti).β e : ℝ) • ((disLeg R k j X p lp).2 - disPerp R k j p v)⟩ := by
  have haa : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by
    rcases h.pk with z | z <;> rw [z] <;> norm_num
  have ck := ladder_loopCoeff R e k
  have cj := ladder_loopCoeff R e j
  rw [h.gk, mul_zero, add_zero] at ck
  rw [h.pj, mul_zero, zero_add] at cj
  have hk : disMom R k j X ρ p lp v k = ⟨-(((-R.loopCoeff (8 : Fin 12) j : ℤ) : ℝ) * lp + -X) /
      R.loopCoeff (0 : Fin 12) k, p.1, p.2⟩ := by
    simp [disMom, twoCutMom, pairMom, h.ne.symm]
  have hj : disMom R k j X ρ p lp v j = ⟨lp, R.loopCoeff (8 : Fin 12) j *
      (LF.onShellMinus (R.loopCoeff (8 : Fin 12) j * lp) ((R.loopCoeff (8 : Fin 12) j : ℝ) • v) +
        ρ ^ 2 / (2 * (R.loopCoeff (8 : Fin 12) j * lp))), v⟩ := by
    simp [disMom, twoCutMom, pairMom, h.ne.symm]
  have hg : pdfGluonMinus X (disLeg R k j X p lp) (disPerp R k j p v) ρ =
      LF.onShellMinus (R.loopCoeff (8 : Fin 12) j * lp) ((R.loopCoeff (8 : Fin 12) j : ℝ) • v) +
        ρ ^ 2 / (2 * (R.loopCoeff (8 : Fin 12) j * lp)) := by
    simp only [pdfGluonMinus, disLeg, disPerp, add_sub_cancel_right, sub_sub_cancel]
  rw [lineMomentum_pinned R q h.ne h.all he, hk, hj, ck, cj, disMinus, hg]
  refine lc_ext' ?_ ?_ ?_
  · simp only [disLeg]; push_cast; field_simp; ring
  · have hss : (R.loopCoeff (8 : Fin 12) j : ℝ) ^ 2 = 1 := by
      rcases h.gj with z | z <;> rw [z] <;> norm_num
    push_cast
    linear_combination ((ladderFrame f anti).β e : ℝ) *
      (LF.onShellMinus (R.loopCoeff (8 : Fin 12) j * lp) ((R.loopCoeff (8 : Fin 12) j : ℝ) • v) +
        ρ ^ 2 / (2 * (R.loopCoeff (8 : Fin 12) j * lp))) * hss
  · simp only [disLeg, disPerp]; push_cast; module

/-- **[P4.h11.c3.f.h27]** The struck line of the region term has the Born momentum `(0, q⁻, 0)`. -/
theorem dis_hardMom {R : MomentumRouting (ladderRep f anti)} {k j : Fin (ladderRep f anti).g.loops}
    (h : LadderRoute R k j) (K : Kin nf) {q : LC} {X qm : ℝ} (hq : q = ⟨-X, qm, 0⟩) (ρ : ℝ) (p : LF.Momentum)
    (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    lineMomentum R q (2 : Fin 12) (((topTerm K R).lsub (2 : Fin 12)).apply (disMom R k j X ρ p lp v)) =
      ⟨0, qm, 0⟩ := by
  refine (h.hardMom K q _).trans ?_
  have haa : (R.loopCoeff (0 : Fin 12) k : ℝ) ≠ 0 := by
    rcases h.pk with z | z <;> rw [z] <;> norm_num
  subst hq
  refine lc_ext' ?_ rfl rfl
  simp only [disMom, twoCutMom, pairMom, ite_true, h.ne.symm, ite_false]
  push_cast; field_simp; ring

/-- **[P4.h11.c3.f.h28a]** The quark lines of the rung have an end in the target region. -/
theorem ladder_end_mem {e : Fin 12} (he : e = (pdfEnds anti).1.2 ∨ e = (pdfEnds anti).2.1) :
    ¬ ((ladderRep f anti).g.vtx e ∉ ladderTop ∧ (ladderRep f anti).g.vtx ((ladderRep f anti).g.pair e) ∉ ladderTop) := by
  intro hh
  cases anti <;> rcases he with rfl | rfl
  · exact hh.1 (by decide : (3 : Fin 5) ∈ ladderTop)
  · exact hh.2 (by decide : (4 : Fin 5) ∈ ladderTop)
  · exact hh.1 (by decide : (4 : Fin 5) ∈ ladderTop)
  · exact hh.2 (by decide : (3 : Fin 5) ∈ ladderTop)

/-- **[P4.h11.c3.f.h28b]** The quark lines of the rung keep their momentum substitution. -/
theorem dis_lsub (K : Kin nf) (R : MomentumRouting (ladderRep f anti)) {e : Fin 12}
    (he : e = (pdfEnds anti).1.2 ∨ e = (pdfEnds anti).2.1) :
    (topTerm K R).factorTerm.lsub e = MomSub.id _ :=
  quarkRegionTerm_lsub_of_not (Γ := ladderRep f anti) (A := ladderTop) (6 : Fin 12) (10 : Fin 12)
    (Term.base K R) (e := e) (ladder_end_mem he)

/-- **[P4.h11.c3.f.h28]** The quark lines of the rung keep their momenta in the region term. -/
theorem dis_propMom (K : Kin nf) (R : MomentumRouting (ladderRep f anti)) (L : FullLoop (ladderRep f anti))
    {e : Fin 12} (he : e = (pdfEnds anti).1.2 ∨ e = (pdfEnds anti).2.1) :
    (topTerm K R).factorTerm.propMom e L = lineMomentum R (factorKin K).q e L :=
  (congrArg (fun M : MomSub (ladderRep f anti) => lineMomentum R (factorKin K).q e (M.apply L))
    (dis_lsub K R he)).trans (congrArg (lineMomentum R _ e) (MomSub.id_apply L))

/-- **[P4.h11.c3.f.h29]** The target sees the unprojected momenta. -/
theorem dis_vertexMom (K : Kin nf) (R : MomentumRouting (ladderRep f anti)) (L : FullLoop (ladderRep f anti))
    {e : Fin 12} (he : e = 0 ∨ e = 1) :
    (topTerm K R).vertexMom e L = lineMomentum R K.q e L := by
  have h1 : (topTerm K R).vsub (repVtx e) = MomSub.id _ :=
    momProj_vsub_of_mem (Γ := ladderRep f anti) ladderTop (Term.base K R) (v := repVtx e)
      (by rcases he with rfl | rfl <;> exact (by decide : (0 : Fin 5) ∈ ladderTop))
  exact (congrArg (fun M : MomSub (ladderRep f anti) => lineMomentum R K.q e (M.apply L)) h1).trans
    (congrArg (lineMomentum R _ e) (MomSub.id_apply L))

/-- **[P4.h11.c3.f.h30]** The lines of the rung and the legs carry no photon momentum. -/
theorem ladder_q_zero {R : MomentumRouting (ladderRep f anti)} {k j : Fin (ladderRep f anti).g.loops}
    (h : LadderRoute R k j) :
    R.qCoeff (0 : Fin 12) = 0 ∧ R.qCoeff (1 : Fin 12) = 0 ∧ R.qCoeff (3 : Fin 12) = 0 ∧
      R.qCoeff (4 : Fin 12) = 0 ∧ R.qCoeff (6 : Fin 12) = 0 ∧ R.qCoeff (10 : Fin 12) = 0 := by
  have q0 := h.q0
  have q8 := h.q8
  have q7 : R.qCoeff (7 : Fin 12) = -R.qCoeff (0 : Fin 12) := R.pair_q (0 : Fin 12)
  have q9 : R.qCoeff (9 : Fin 12) = -R.qCoeff (1 : Fin 12) := R.pair_q (1 : Fin 12)
  have q3 : R.qCoeff (3 : Fin 12) = -R.qCoeff (6 : Fin 12) := R.pair_q (6 : Fin 12)
  have q4 : R.qCoeff (4 : Fin 12) = -R.qCoeff (10 : Fin 12) := R.pair_q (10 : Fin 12)
  have q11 : R.qCoeff (11 : Fin 12) = -R.qCoeff (8 : Fin 12) := R.pair_q (8 : Fin 12)
  have s0 : (Finset.univ.filter fun e : Fin 12 => repVtx e = 0) = {0, 1} := by decide
  have s3 : (Finset.univ.filter fun e : Fin 12 => repVtx e = 3) = {6, 7, 8} := by decide
  have s4 : (Finset.univ.filter fun e : Fin 12 => repVtx e = 4) = {9, 10, 11} := by decide
  have key : ∀ y : Fin 12 → ℤ, ∑ e ∈ Finset.univ.filter (fun e : Fin 12 => repVtx e = 0), y e = 0 →
      ∑ e ∈ Finset.univ.filter (fun e : Fin 12 => repVtx e = 3), y e = 0 →
      ∑ e ∈ Finset.univ.filter (fun e : Fin 12 => repVtx e = 4), y e = 0 →
      y 0 + y 1 = 0 ∧ y 6 + (y 7 + y 8) = 0 ∧ y 9 + (y 10 + y 11) = 0 := by
    intro y h0 h3 h4
    rw [s0, Finset.sum_pair (by decide)] at h0
    rw [s3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h3
    rw [s4, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h4
    exact ⟨h0, h3, h4⟩
  obtain ⟨e0, e3, e4⟩ := key R.qCoeff (R.cons_q (0 : Fin 5)) (R.cons_q (3 : Fin 5)) (R.cons_q (4 : Fin 5))
  omega

/-- **[P4.h11.c3.f.h30a]** The gluon slot at the two ends of the rung. -/
theorem ladder_gluonField {e : Fin 12} (he : e = (pdfEnds anti).1.2 ∨ e = (pdfEnds anti).2.2) :
    ∃ hg, findField (ladderLit f anti) ((ladderLit f anti).g.vtx e) .gluon 0 = some hg ∧
      ((8 : Fin 12) == hg || (ladderLit f anti).g.pair (8 : Fin 12) == hg) = true ∧
      (ladderLit f anti).g.kind ((ladderLit f anti).g.vtx ((ladderLit f anti).g.pair hg)) ≠ .eikonalG := by
  cases anti <;> rcases he with rfl | rfl
  · exact ⟨(8 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
      pdfEnds, FieldKind.dual, repField], rfl, by simp (config := {decide := true})⟩
  · exact ⟨(11 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
      pdfEnds, FieldKind.dual, repField], rfl, by simp (config := {decide := true})⟩
  · exact ⟨(11 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
      pdfEnds, FieldKind.dual, repField], rfl, by simp (config := {decide := true})⟩
  · exact ⟨(8 : Fin 12), by simp (config := {decide := true}) [findField, hList, List.finRange_succ, List.filter,
      pdfEnds, FieldKind.dual, repField], rfl, by simp (config := {decide := true})⟩

/-- **[P4.h11.c3.f.h31]** The rung data of the DIS ladder. -/
theorem dis_rungData (K : Kin nf) {R : MomentumRouting (ladderRep f anti)} {k j : Fin (ladderRep f anti).g.loops}
    (h : LadderRoute R k j) (X ρ : ℝ) (p : LF.Momentum) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (l : ℝ) :
    RungData (topTerm K R).factorTerm ⟨Pi.single j 1, disMom R k j X ρ p lp v, l, true⟩ (8 : Fin 12)
      (pdfEnds anti).1.1 (pdfEnds anti).1.2 (pdfEnds anti).2.1 (pdfEnds anti).2.2 anti X
      (disMinus R k j X ρ p lp v) (disPerp R k j p v) (if anti then (-1 : ℂ) else 1)
      (((if anti then R.loopCoeff (8 : Fin 12) j else -R.loopCoeff (8 : Fin 12) j : ℤ)) : ℂ) := by
  obtain ⟨-, -, q3, q4, q6, q10⟩ := ladder_q_zero h
  have hm : ∀ e : Fin 12, e = (pdfEnds anti).1.2 ∨ e = (pdfEnds anti).2.1 →
      (topTerm K R).factorTerm.propMom e (disMom R k j X ρ p lp v) =
        if anti then lcNeg ⟨X, disMinus R k j X ρ p lp v, disPerp R k j p v⟩
        else ⟨X, disMinus R k j X ρ p lp v, disPerp R k j p v⟩ := by
    intro e he
    have hqe : R.qCoeff e = 0 := by
      cases anti <;> rcases he with rfl | rfl
      · exact q6
      · exact q4
      · exact q10
      · exact q3
    refine (dis_propMom K R _ he).trans ((dis_lineMom h _ X ρ p lp v hqe).trans ?_)
    cases anti <;> rcases he with rfl | rfl <;> refine lc_ext' ?_ ?_ ?_ <;>
      simp [pdfEnds, ladderFrame, lcNeg] <;> first | ring | module
  have hl : ∀ e : Fin 12, e = (pdfEnds anti).1.2 ∨ e = (pdfEnds anti).2.1 →
      ltCoeff (topTerm K R).factorTerm (Pi.single j 1) e =
        ((if anti then R.loopCoeff (8 : Fin 12) j else -R.loopCoeff (8 : Fin 12) j : ℤ) : ℂ) := by
    intro e he
    rw [ltCoeff_eq_sum _ _ _ (dis_lsub K R he)]
    refine congrArg (Int.cast : ℤ → ℂ) ?_
    refine (Fintype.sum_eq_single j fun i hi => by simp [hi]).trans ?_
    rw [Pi.single_eq_same, mul_one]
    refine (ladder_loopCoeff R e j).trans ?_
    rw [h.pj]
    cases anti <;> rcases he with rfl | rfl <;> simp [pdfEnds, ladderFrame]
  exact
    { ins := fun _ => rfl
      res := fun _ => rfl
      t0 := by cases anti <;> rfl
      t1 := by cases anti <;> rfl
      t2 := by cases anti <;> rfl
      t3 := by cases anti <;> rfl
      c1 := by cases anti <;> rfl
      c2 := by cases anti <;> rfl
      s1 := by cases anti <;> rfl
      s2 := by cases anti <;> rfl
      s3 := by cases anti <;> rfl
      v1 := ⟨f, by cases anti <;> rfl⟩
      v3 := ⟨f, by cases anti <;> rfl⟩
      g1 := ladder_gluonField (.inl rfl)
      g3 := ladder_gluonField (.inr rfl)
      m1 := cvec_signed anti (hm _ (.inl rfl))
      m2 := cvec_signed anti (hm _ (.inr rfl))
      l1 := hl _ (.inl rfl)
      l2 := hl _ (.inr rfl)
      hσ := by cases anti <;> simp
      hc := by cases anti <;> rcases h.gj with z | z <;> simp [z] }

end OrderTwo

end DISFact
