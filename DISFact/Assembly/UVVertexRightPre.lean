import DISFact.Assembly.UVVertexRightAlg
import DISFact.Assembly.UVCancelVertexRightHard
import DISFact.Assembly.UVCancelVertexRightScalar

/-!
# [R.15a.3.p2] The pre-integrands of the Right vertex graphs are conjugates of those of the mirror (B62 V9.5, step r3)

Second lemma of V9.5 at the level of [GE.E26]: for the projections `[]`, `[.quark 0 1]`, `[.quark 0 3]` and both flows the
pre-integrand of a term on `vertexRightQ a f` in `d` dimensions is the conjugate of that of its mirror [R.15a.3.p2.v210c] in `d̄`
dimensions, at the opposite loop momenta. No restriction to `d = 4` or `l_reg² = 0` beyond the one of [R.15a.3.p2.v95i].
-/

namespace DISFact

open Chain
open scoped ComplexConjugate

variable {th : QCDTheory}

/-! ### Gluon line and data of the mirror -/

/-- **[R.15a.3.p2.v220]** The Feynman-gauge part of [R.15a.3.p2.v220]. -/
theorem gluonTermsD_side_feynman {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (H : GE.HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH)
    (hc : GE.Canon.isCut Γ h = false) (h4 : t.gnum h = .feynman)
    (h9 : t.gnum (Γ.g.pair h) = .feynman) (hξ : t.kin.gaugeParam = 1) : ∃ e : GE.GEnd, GE.gluonTermsD t H η h =
      [(Chain.sideConj (Γ.side (Γ.g.vtx h)) (-Complex.I) / Model.SM.feynmanDenom (Γ.side (Γ.g.vtx h)) (GE.sqD t H h) η, .label, .label),
        (0, e, e)] := by
  refine ⟨.lin (GE.momLine t H h (t.propMom h H.loops)), ?_⟩
  simp only [GE.gluonTermsD, hc, h4, h9, hξ]
  simp

/-- **[R.15a.3.p2.v220a]** The mirror commutes with the factor kinematics [GE.12.h1]. -/
theorem rightMirror_factorTerm (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f)) :
    (rightMirror a f t).factorTerm = rightMirror a f t.factorTerm := by
  rcases t with ⟨k, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-- **[R.15a.3.p2.v220b]** The kinematic data read by the pre-integrand do not see the target amplitude. -/
theorem kin_bar_data {nf : ℕ} (k : GE.Kin nf) (d : ℂ) :
    let k' : GE.Kin nf := { k with T := CtGraphs.barTarget k.T }
    k'.charge = k.charge ∧ k'.projectorP = k.projectorP ∧
      GE.photonSplit d k'.projectorP k'.q k'.Q k'.i = GE.photonSplit d k.projectorP k.q k.Q k.i := ⟨rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v220b]** The kinematic data of the mirror. -/
theorem rightMirror_kin (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f)) :
    (rightMirror a f t).kin = { t.kin with T := CtGraphs.barTarget t.kin.T } := rfl

/-- **[R.15a.3.p2.v220c]** No insertion on the mirror if there is none on the term. -/
theorem rightMirror_ins (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f)) (hins : ∀ h, t.ins h = 1) (h : Fin 12) :
    (rightMirror a f t).ins h = 1 := by
  have e : (rightMirror a f t).ins h = CtGraphs.barM (t.ins (rightPsi h)) := rfl
  rw [e, hins (rightPsi h), CtGraphs.barM, Matrix.conjTranspose_one, mul_one, DiracModel4Bar.γ0_mul_self]

/-- **[R.15a.3.p2.v220d]** The prefactor of [GE.E26] on the Right graphs is that of `vertexLeft`, and it is real. -/
theorem vertexRightQ_pref (a : Bool) (f : Fin th.nf) :
    1 / ((Nat.factorial (CtGraphs.vertexRightQ a f).g.nV : ℂ) * (Nat.factorial (CtGraphs.vertexRightQ a f).g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexRightQ a f) = vertexLeftPref f ∧
      conj (vertexLeftPref f) = vertexLeftPref f := by
  have h1 : GE.closedFermionLoops (Γ := CtGraphs.vertexRightQ a f) = 0 := by
    refine _root_.DISFact.GE.closedFermionLoops_eq_zero_of_oneWay (a := a) (fun h => ?_) (by cases a <;> rfl)
    cases a <;> fin_cases h <;> simp (config := {decide := true})
      [GE.walkQuark, GE.nextQuark, GE.findField, GE.hList, List.finRange_succ, List.filter, FieldKind.dual]
  have h2 : GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) = 0 :=
    _root_.DISFact.GE.closedFermionLoops_eq_zero_of_oneWay (a := false) (fun h => by
      fin_cases h <;> simp (config := {decide := true})
        [GE.walkQuark, GE.nextQuark, GE.findField, GE.hList, List.finRange_succ, List.filter, FieldKind.dual]) rfl
  have h4 : conj (4 : ℂ) = 4 := map_ofNat _ 4
  unfold vertexLeftPref
  rw [h1, h2]
  exact ⟨rfl, by simp [h4]⟩

/-- **[R.15a.3.p2.v220e]** The regulated coefficients [GE.E21a] are real. -/
theorem ltCoeff_real {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) :
    ∃ r : ℝ, GE.ltCoeff t dir h = (r : ℂ) := ⟨_, rfl⟩

/-! ### The crossed line right of the cut -/

/-- **[R.15a.3.p2.v221]** The coupling and propagator factor of the crossed line on the Right graphs; `y`, `z` are the lines
of the two propagators. -/
noncomputable def vertexRightK (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (y z : Fin 12) (s : ℂ) : ℂ :=
  s * (Complex.I * (t.kin.charge f : ℂ)) * (-Complex.I * (t.kin.charge f : ℂ)) *
    ((Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 *
    (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H y) η) *
    (Complex.I / Model.SM.feynmanDenom false (GE.sqD t H z) η))

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v221a]** The crossed line of `vertexRightQ false f`, metric photon mode: the reversed word. -/
theorem vertexRight_cross_metric (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) 
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [0, 5, 7, 10, 2] [(4, (s, .label, .label))]) =
        vertexRightK false f t H η 7 10 s • cjM (crossMat d (H.lsq * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10)) 
          (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 10 H.loops))) ∧
      GE.pairHardLineD t H η .metric [0, 5, 7, 10, 2] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .metric [0, 5, 7, 10, 2] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [0, 5, 7, 10, 2] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat] at hY
    rw [← hY, GE.flatMatD_eight_alt_zero, GE.flatMatD_cross_metric_rev H hx d _ _ _ _ _ _ _]
    rw [← LinearMap.map_smul cjM]
    refine congrArg cjM ?_
    simp only [vertexRightK, crossMat]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat]

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v221b]** The crossed line of `vertexRightQ false f`, momenta photon mode: the reversed word. -/
theorem vertexRight_cross_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [0, 5, 7, 10, 2] [(4, (s, .label, .label))]) =
        vertexRightK false f t H η 7 10 s • cjM (crossMatP d (H.lsq * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10)) (GE.cvec t.kin.projectorP)
          (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 10 H.loops))) ∧
      GE.pairHardLineD t H η .momenta [0, 5, 7, 10, 2] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [0, 5, 7, 10, 2] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [0, 5, 7, 10, 2] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat] at hY
    rw [← hY, GE.flatMatD_eight_alt_zero, GE.flatMatD_cross_momenta_rev H hx d _ _ _ _ hd]
    rw [← LinearMap.map_smul cjM]
    refine congrArg cjM ?_
    simp only [vertexRightK, crossMatP]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat]

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v221c]** The crossed line of `vertexRightQ true f`, metric photon mode: the word of `vertexLeft`. -/
theorem antiVertexRight_cross_metric (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) 
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [1, 3, 11, 8, 6] [(4, (s, .label, .label))]) =
        vertexRightK true f t H η 11 3 s • crossMat d (H.lsq * (GE.ltCoeff t H.dir 11 * GE.ltCoeff t H.dir 3)) 
          (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 11 H.loops)) (GE.cvec (t.propMom 3 H.loops)) ∧
      GE.pairHardLineD t H η .metric [1, 3, 11, 8, 6] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .metric [1, 3, 11, 8, 6] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [1, 3, 11, 8, 6] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat] at hY
    rw [← hY, GE.flatMatD_eight_tail_zero, GE.flatMatD_cross_metric H hx]
    simp only [vertexRightK, crossMat]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat]

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v221d]** The crossed line of `vertexRightQ true f`, momenta photon mode: the word of `vertexLeft`. -/
theorem antiVertexRight_cross_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [1, 3, 11, 8, 6] [(4, (s, .label, .label))]) =
        vertexRightK true f t H η 11 3 s • crossMatP d (H.lsq * (GE.ltCoeff t H.dir 11 * GE.ltCoeff t H.dir 3)) (GE.cvec t.kin.projectorP)
          (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 11 H.loops)) (GE.cvec (t.propMom 3 H.loops)) ∧
      GE.pairHardLineD t H η .momenta [1, 3, 11, 8, 6] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [1, 3, 11, 8, 6] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [1, 3, 11, 8, 6] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat] at hY
    rw [← hY, GE.flatMatD_eight_tail_zero, GE.flatMatD_cross_momenta H hx d _ _ _ _ hd]
    simp only [vertexRightK, crossMatP]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h5, FieldKind.dual, map_ofNat]

/-! ### The mirror: gluon coefficient and numerator -/

/-- **[R.15a.3.p2.v222]** The gluon marks of the mirror. -/
theorem rightMirror_gnum (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f)) :
    (rightMirror a f t).gnum 4 = t.gnum 4 ∧ (rightMirror a f t).gnum 9 = t.gnum 9 := ⟨rfl, rfl⟩

/-- **[R.15a.3.p2.v222]** The vertex momentum of the end `9` on `vertexLeftQ a f` through `momFun`. -/
theorem vertexMomL_nine {a : Bool} {f : Fin th.nf} (t : GE.Term (CtGraphs.vertexLeftQ a f)) (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    t.vertexMom (9 : Fin 12) ℓ = momFun (coefL t 9) (vsubL t 4) (t.route.qCoeff (9 : Fin 12)) t.kin.q ℓ := rfl

/-- **[R.15a.3.p2.v222]** The vertex momentum of the end `9` on `vertexRightQ a f` through `momFun`. -/
theorem vertexMomR_nine {a : Bool} {f : Fin th.nf} (t : GE.Term (CtGraphs.vertexRightQ a f)) (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    t.vertexMom (9 : Fin 12) ℓ = momFun (coefR t 9) (vsubR t 4) (t.route.qCoeff (9 : Fin 12)) t.kin.q ℓ := rfl

/-- **[R.15a.3.p2.v222]** The vertex substitutions of the mirror. -/
theorem vsubL_rightMirror (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f)) (v : Fin 5) :
    vsubL (rightMirror a f t) v = vsubR t (CtGraphs.rightNu v) := rfl

/-- **[R.15a.3.p2.v222]** The K-marked end `9` of the mirror sees the opposite momentum of the end `9` of the Right
term (B133 (A)). -/
theorem rightMirror_vertexMom_nine (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (ℓ : Fin (12 / 2 + 1 - 5) → LC) :
    (rightMirror a f t).vertexMom (9 : Fin 12) (negL ℓ) = GE.lcNeg (t.vertexMom (9 : Fin 12) ℓ) := by
  have pL : ∀ h, coefR t (DISFact.CtGraphs.chiPairR h) = -coefR t h := t.route.pair_loop
  have pQ : ∀ h : Fin 12, t.route.qCoeff (DISFact.CtGraphs.chiPairR h) = -t.route.qCoeff h := t.route.pair_q
  obtain ⟨c1, -, -, c4, c5⟩ := rightMirror_coeffs a f t 9
  have c3 : vsubL (rightMirror a f t) 4 = vsubR t 4 :=
    (vsubL_rightMirror a f t 4).trans (congrArg (vsubR t) (by decide))
  have e9 : CtGraphs.rightChi 9 = CtGraphs.chiPairR 9 := by decide
  rw [e9, pL 9, neg_neg] at c1
  rw [e9, pQ 9] at c4
  have eL : (rightMirror a f t).vertexMom (9 : Fin 12) (negL ℓ) = momFun (coefL (rightMirror a f t) 9)
    (vsubL (rightMirror a f t) 4) ((rightMirror a f t).route.qCoeff (9 : Fin 12)) (rightMirror a f t).kin.q (negL ℓ) :=
    vertexMomL_nine (rightMirror a f t) (negL ℓ)
  refine eL.trans (Eq.trans ?_ (congrArg GE.lcNeg (vertexMomR_nine t ℓ).symm))
  rw [c1, c3, c4, c5]
  have h1 := (momFun_neg (-coefR t 9) (vsubR t 4) (-t.route.qCoeff (9 : Fin 12)) t.kin.q ℓ).1
  rw [neg_neg] at h1
  exact h1.trans (momFun_neg _ _ _ _ _).2.1

/-- **[R.15a.3.p2.v222]** The gluon numerators of a Right term and of its mirror: conjugate coefficients.
Version after B133 (A): the K-marked end has the momentum and the regulated coefficient of its vertex. -/
theorem rightMirror_gluon_vtx (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (l9 : t.lsub 9 = t.lsub 4) (h4 : t.gnum 4 = .feynman) :
    (t.gnum 9 = .feynman → t.kin.gaugeParam = 1 → ∃ (s : ℂ) (e e' : GE.GEnd),
      GE.gluonTermsD t H η 4 = [(s, .label, .label), (0, e, e)] ∧
      GE.gluonTermsD (rightMirror a f t) (rightSplit H) η 4 = [(conj s, .label, .label), (0, e', e')]) ∧
    (t.gnum 9 = .kGluon → ∃ (c : ℂ) (k : LC) (x y : ℂ),
      GE.gluonTermsD t H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
        .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])]))] ∧
      GE.gluonTermsD (rightMirror a f t) (rightSplit H) η 4 = [(-conj c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
        .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec (GE.lcNeg k))]), (y, [Chain.Atom.lT])]))]) := by
  obtain ⟨g4, g9⟩ := rightMirror_gnum a f t
  have R := gluonTermsD_side_feynman t H η (4 : Fin 12) (by cases a <;> rfl) h4
  have L := gluonTermsD_side_feynman (rightMirror a f t) (rightSplit H) η (4 : Fin 12) (by cases a <;> rfl) (g4.trans h4)
  have sR : (CtGraphs.vertexRightQ a f).side ((CtGraphs.vertexRightQ a f).g.vtx (4 : Fin 12)) = false := rfl
  have sL : (CtGraphs.vertexLeftQ a f).side ((CtGraphs.vertexLeftQ a f).g.vtx (4 : Fin 12)) = true := rfl
  have pR : (CtGraphs.vertexRightQ a f).g.pair (4 : Fin 12) = (9 : Fin 12) := rfl
  have pL : (CtGraphs.vertexLeftQ a f).g.pair (4 : Fin 12) = (9 : Fin 12) := rfl
  rw [sR, pR] at R
  rw [sL, pL] at L
  have p9 : t.propMom 9 H.loops = GE.lcNeg (t.propMom 4 H.loops) := GE.propMom_pair_term t (4 : Fin 12) l9 H.loops
  have q9 : GE.sqD t H 9 = GE.sqD t H 4 := GE.sqD_pair_term t H (4 : Fin 12) l9
  have m4 : (rightMirror a f t).propMom 4 (rightSplit H).loops = GE.lcNeg (t.propMom 4 H.loops) :=
    (rightMirror_split_mom a f t H 4).trans p9
  have s4 : GE.sqD (rightMirror a f t) (rightSplit H) 4 = GE.sqD t H 4 := (rightMirror_split_sq a f t H 4).trans q9
  have hs : conj (Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t H 4) η) =
      Chain.sideConj true (-Complex.I) / Model.SM.feynmanDenom true (GE.sqD t H 4) η := by
    rw [← feynmanDenom_conj _ (sqD_conj t H 4), map_div₀, Complex.conj_conj]
    simp [Chain.sideConj]
  constructor
  · intro h9 hξ
    obtain ⟨e, he⟩ := R h9 hξ
    obtain ⟨e', he'⟩ := L (g9.trans h9) (by rw [rightMirror_kin]; exact hξ)
    refine ⟨_, e, e', he, he'.trans ?_⟩
    rw [s4]
    exact congrArg (fun x : ℂ => [(x, GE.GEnd.label, GE.GEnd.label), (0, e', e')]) hs.symm
  · intro h9
    have nn : ∀ k : LC, GE.lcNeg (GE.lcNeg k) = k := fun k => by simp [GE.lcNeg]
    have hR := GE.gluonTermsD_kGluon_pair_vtx t H η (4 : Fin 12) (by cases a <;> rfl) (by rw [h4]; simp) h9
      (GE.lcNeg (t.vertexMom 9 H.loops)) (nn _).symm
    have hL := GE.gluonTermsD_kGluon_pair_vtx (rightMirror a f t) (rightSplit H) η (4 : Fin 12) (by cases a <;> rfl)
      (by rw [g4, h4]; simp) (g9.trans h9) (GE.lcNeg (GE.lcNeg (t.vertexMom 9 H.loops)))
      ((rightMirror_vertexMom_nine a f t (loopsR H)).trans (nn _).symm)
    rw [sR] at hR
    rw [sL, s4, ← hs, GE.dot_lcNeg_right _ (GE.lcNeg _)] at hL
    refine ⟨Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t H 4) η *
      (1 / (LC.dot wilsonDir (GE.lcNeg (GE.lcNeg (t.vertexMom 9 H.loops))) : ℂ)),
      GE.lcNeg (t.vertexMom 9 H.loops), -GE.vtxLtCoeff t H.dir (9 : Fin 12),
      -GE.vtxLtCoeff (rightMirror a f t) (rightSplit H).dir (9 : Fin 12), hR, hL.trans ?_⟩
    have hc : conj (Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t H 4) η) *
        (1 / ((-LC.dot wilsonDir (GE.lcNeg (GE.lcNeg (t.vertexMom 9 H.loops))) : ℝ) : ℂ)) =
        -conj (Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t H 4) η *
          (1 / (LC.dot wilsonDir (GE.lcNeg (GE.lcNeg (t.vertexMom 9 H.loops))) : ℂ))) := by
      rw [map_mul, map_div₀ _ 1, map_one, Complex.conj_ofReal, Complex.ofReal_neg, one_div_neg_eq_neg_one_div, mul_neg]
    rw [hc]
    rfl

/-- **[R.15a.3.p2.v223]** `K` times the numerator matrix of `vertexLeft` from its data. -/
theorem vertexLeft_num_of_data (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ)
    (d s e α β D D' : ℂ) (r : ℝ) (P x y z : LC) (h7 : t.propMom 7 H.loops = x) (h5 : t.propMom 5 H.loops = y)
    (h2 : t.propMom 2 H.loops = z) (hP : t.kin.projectorP = P) (hc : (t.kin.charge f : ℂ) = e) (s5 : GE.sqD t H 5 = D)
    (s2 : GE.sqD t H 2 = D') (hab : GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i = (α, β))
    (hr : (H.lsq : ℂ) * (GE.ltCoeff t H.dir 5 * GE.ltCoeff t H.dir 2) = r) :
    vertexLeftK f t H η s • vertexLeftNumMat f t H d =
      (s * (Complex.I * e) * (-Complex.I * e) * ((Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 *
        (Complex.I / Model.SM.feynmanDenom true D η) * (Complex.I / Model.SM.feynmanDenom true D' η))) •
      ((-α) • crossMat d r (GE.cvec x) (GE.cvec y) (GE.cvec z) + β • crossMatP d r (GE.cvec P) (GE.cvec x) (GE.cvec y) (GE.cvec z)) := by
  unfold vertexLeftK vertexLeftNumMat
  dsimp only
  rw [hab, hr, h7, h5, h2, hP, hc, s5, s2]

/-- **[R.15a.3.p2.v223a]** The conjugate of the factor `K` of a Right graph. -/
theorem vertexRightK_conj (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (η : ℝ) (y z : Fin 12) (s : ℂ) :
    conj (vertexRightK a f t H η y z s) = conj s * (Complex.I * (t.kin.charge f : ℂ)) * (-Complex.I * (t.kin.charge f : ℂ)) *
      ((Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 * (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H y) η) *
        (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H z) η)) := by
  unfold vertexRightK
  rw [← feynmanDenom_conj _ (sqD_conj t H y), ← feynmanDenom_conj _ (sqD_conj t H z)]
  have hc : conj ((t.kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by simp
  simp only [map_mul, map_neg, map_div₀, map_pow, Complex.conj_I, Complex.conj_conj, Complex.conj_ofReal, hc]
  ring

/-- **[R.15a.3.p2.v223b]** The data of the mirror read by the numerators, both flows, with the lines `7`, `10` of the Right graph. -/
theorem rightMirror_data_num (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (d : ℂ) :
    (rightMirror a f t).propMom 7 (rightSplit H).loops = t.propMom 5 H.loops ∧
      (rightMirror a f t).propMom 5 (rightSplit H).loops = t.propMom 7 H.loops ∧
      (rightMirror a f t).propMom 2 (rightSplit H).loops = t.propMom 10 H.loops ∧
      GE.sqD (rightMirror a f t) (rightSplit H) 5 = GE.sqD t H 7 ∧ GE.sqD (rightMirror a f t) (rightSplit H) 2 = GE.sqD t H 10 ∧
      (rightMirror a f t).kin.projectorP = t.kin.projectorP ∧ (rightMirror a f t).kin.charge = t.kin.charge ∧
      GE.photonSplit (conj d) (rightMirror a f t).kin.projectorP (rightMirror a f t).kin.q (rightMirror a f t).kin.Q
        (rightMirror a f t).kin.i = (conj (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1,
          conj (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2) ∧
      ((rightSplit H).lsq : ℂ) * (GE.ltCoeff (rightMirror a f t) (rightSplit H).dir 5 * GE.ltCoeff (rightMirror a f t) (rightSplit H).dir 2) =
        H.lsq * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10) := by
  obtain ⟨k1, k2, k3⟩ := kin_bar_data t.kin (conj d)
  refine ⟨rightMirror_split_mom a f t H 7, rightMirror_split_mom a f t H 5, rightMirror_split_mom a f t H 2,
    rightMirror_split_sq a f t H 5, rightMirror_split_sq a f t H 2, ?_, ?_, ?_, ?_⟩
  · rw [rightMirror_kin]; exact k2
  · rw [rightMirror_kin]
  · rw [rightMirror_kin]; exact k3.trans (CtGraphs.photonSplit_conj d _ _ _ _)
  · have l5 : GE.ltCoeff (rightMirror a f t) (rightSplit H).dir 5 = -GE.ltCoeff t H.dir 7 := rightMirror_split_lt a f t H 5
    have l2 : GE.ltCoeff (rightMirror a f t) (rightSplit H).dir 2 = -GE.ltCoeff t H.dir 10 := rightMirror_split_lt a f t H 2
    have q : (rightSplit H).lsq = H.lsq := rightSplit_lsq H
    rw [l5, l2, q, neg_mul_neg]

/-- **[R.15a.3.p2.v224] The matrix of `b` and `T_{0} b`, quark flow:** the Right matrix is the image of the mirror's. -/
theorem vertexRight_mirror_num (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ false f)) (η : ℝ) (d s : ℂ) :
    let ab := GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
    (-ab.1) • (vertexRightK false f t H η 7 10 s • cjM (crossMat d (H.lsq * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10))
        (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 10 H.loops)))) +
      ab.2 • (vertexRightK false f t H η 7 10 s • cjM (crossMatP d (H.lsq * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10))
        (GE.cvec t.kin.projectorP) (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 10 H.loops)))) =
    CtGraphs.barM (vertexLeftK f (rightMirror false f t) (rightSplit H) η (conj s) •
      vertexLeftNumMat f (rightMirror false f t) (rightSplit H) (conj d)) := by
  intro ab
  obtain ⟨m7, m5, m2, s5, s2, hP, hc, hab, hr⟩ := rightMirror_data_num false f t H d
  have hcf : (((rightMirror false f t).kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by rw [hc]
  obtain ⟨r1, e1⟩ := ltCoeff_real t H.dir (7 : Fin 12)
  obtain ⟨r2, e2⟩ := ltCoeff_real t H.dir (10 : Fin 12)
  have hr' : (H.lsq : ℂ) * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10) = ((H.lsq * (r1 * r2) : ℝ) : ℂ) := by
    rw [e1, e2]; push_cast; rfl
  rw [hr', vertexLeft_num_of_data f (rightMirror false f t) (rightSplit H) η (conj d) (conj s) _ _ _ _ _ (H.lsq * (r1 * r2)) _ _ _ _ m7 m5 m2 hP
    hcf s5 s2 hab (hr.trans hr')]
  have hK := vertexRightK_conj false f t H η 7 10 s
  rw [← hK]
  exact (barM_num d _ _ (vertexRightK false f t H η 7 10 s) (H.lsq * (r1 * r2)) t.kin.projectorP (t.propMom 5 H.loops) (t.propMom 7 H.loops)
    (t.propMom 10 H.loops)).symm

/-- **[R.15a.3.p2.v223c]** The scheme of the split is kept. -/
theorem rightSplit_extra {nf : ℕ} {a : Bool} {f : Fin nf} (H : GE.HardSplit (CtGraphs.vertexRightQ a f)) (hx : H.extra = true) :
    (rightSplit H).extra = true :=
  (show (rightSplit H).extra = extraR H from rfl).trans hx

/-- **[R.15a.3.p2.v223d]** The data of the mirror [R.15a.3.p2.v142c] read by the numerators. -/
theorem antiMirror_data_num (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f)) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (d : ℂ) (h : Fin 12) :
    (antiMirror f t).propMom h (mirrorSplit H).loops = t.propMom h H.loops ∧
      GE.sqD (antiMirror f t) (mirrorSplit H) h = GE.sqD t H h ∧
      GE.ltCoeff (antiMirror f t) (mirrorSplit H).dir h = GE.ltCoeff t H.dir h ∧ (mirrorSplit H).lsq = H.lsq ∧
      (antiMirror f t).kin.projectorP = t.kin.projectorP ∧ (antiMirror f t).kin.charge = t.kin.charge ∧
      GE.photonSplit d (antiMirror f t).kin.projectorP (antiMirror f t).kin.q (antiMirror f t).kin.Q (antiMirror f t).kin.i =
        GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v224a]** [R.15a.3.p2.v224], antiquark flow, through the mirror [R.15a.3.p2.v142c] on `vertexLeft f`. -/
theorem antiVertexRight_mirror_num (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (H : GE.HardSplit (CtGraphs.vertexRightQ true f)) (η : ℝ) (d s : ℂ) (l11 : t.lsub 11 = t.lsub 7) (l3 : t.lsub 3 = t.lsub 10) :
    let ab := GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
    (-ab.1) • (vertexRightK true f t H η 11 3 s • crossMat d (H.lsq * (GE.ltCoeff t H.dir 11 * GE.ltCoeff t H.dir 3))
        (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 11 H.loops)) (GE.cvec (t.propMom 3 H.loops))) +
      ab.2 • (vertexRightK true f t H η 11 3 s • crossMatP d (H.lsq * (GE.ltCoeff t H.dir 11 * GE.ltCoeff t H.dir 3))
        (GE.cvec t.kin.projectorP) (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 11 H.loops)) (GE.cvec (t.propMom 3 H.loops))) =
    CtGraphs.barM (cjM (vertexLeftK f (antiMirror f (rightMirror true f t)) (mirrorSplit (rightSplit H)) η (conj s) •
      vertexLeftNumMat f (antiMirror f (rightMirror true f t)) (mirrorSplit (rightSplit H)) (conj d))) := by
  intro ab
  obtain ⟨m7, m5, m2, s5, s2, hP, hc, hab, hr⟩ := rightMirror_data_num true f t H d
  have hcf : (((rightMirror true f t).kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by rw [hc]
  obtain ⟨n7, -, -, nq, nP, nc, nab⟩ := antiMirror_data_num f (rightMirror true f t) (rightSplit H) (conj d) 7
  obtain ⟨n5, u5, w5, -⟩ := antiMirror_data_num f (rightMirror true f t) (rightSplit H) (conj d) 5
  obtain ⟨n2, u2, w2, -⟩ := antiMirror_data_num f (rightMirror true f t) (rightSplit H) (conj d) 2
  have ncf : (((antiMirror f (rightMirror true f t)).kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by rw [nc]; exact hcf
  have nr : ((mirrorSplit (rightSplit H)).lsq : ℂ) * (GE.ltCoeff (antiMirror f (rightMirror true f t)) (mirrorSplit (rightSplit H)).dir 5 *
      GE.ltCoeff (antiMirror f (rightMirror true f t)) (mirrorSplit (rightSplit H)).dir 2) =
      H.lsq * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10) := by rw [nq, w5, w2]; exact hr
  obtain ⟨r1, e1⟩ := ltCoeff_real t H.dir (7 : Fin 12)
  obtain ⟨r2, e2⟩ := ltCoeff_real t H.dir (10 : Fin 12)
  have hr' : (H.lsq : ℂ) * (GE.ltCoeff t H.dir 7 * GE.ltCoeff t H.dir 10) = ((H.lsq * (r1 * r2) : ℝ) : ℂ) := by
    rw [e1, e2]; push_cast; rfl
  have p11 : t.propMom 11 H.loops = GE.lcNeg (t.propMom 7 H.loops) := GE.propMom_pair_term t (7 : Fin 12) l11 H.loops
  have p3 : t.propMom 3 H.loops = GE.lcNeg (t.propMom 10 H.loops) := GE.propMom_pair_term t (10 : Fin 12) l3 H.loops
  have c11 : GE.ltCoeff t H.dir 11 = -GE.ltCoeff t H.dir 7 := GE.ltCoeff_pair_term t H.dir (7 : Fin 12) l11
  have c3 : GE.ltCoeff t H.dir 3 = -GE.ltCoeff t H.dir 10 := GE.ltCoeff_pair_term t H.dir (10 : Fin 12) l3
  have q11 : GE.sqD t H 11 = GE.sqD t H 7 := GE.sqD_pair_term t H (7 : Fin 12) l11
  have q3 : GE.sqD t H 3 = GE.sqD t H 10 := GE.sqD_pair_term t H (10 : Fin 12) l3
  have hK : conj (vertexRightK true f t H η 11 3 s) = _ := vertexRightK_conj true f t H η 11 3 s
  rw [q11, q3] at hK
  rw [p11, p3, c11, c3, neg_mul_neg, GE.cvec_lcNeg_eq, GE.cvec_lcNeg_eq, (crossMat_neg_neg d _ 0 _ _ _).1, (crossMat_neg_neg d _ _ _ _ _).2, hr',
    vertexLeft_num_of_data f (antiMirror f (rightMirror true f t)) (mirrorSplit (rightSplit H)) η (conj d) (conj s) _ _ _ _ _ (H.lsq * (r1 * r2))
      _ _ _ _ (n7.trans m7) (n5.trans m5) (n2.trans m2) (nP.trans hP) ncf (u5.trans s5) (u2.trans s2) (nab.trans hab) (nr.trans hr'), ← hK]
  exact (barM_cjM_num d _ _ (vertexRightK true f t H η 11 3 s) (H.lsq * (r1 * r2)) t.kin.projectorP (t.propMom 5 H.loops) (t.propMom 7 H.loops)
    (t.propMom 10 H.loops)).symm

/-- **[R.15a.3.p2.v223e]** The two half-edges of the uncut lines `5`, `2` of the mirror carry equal substitutions. -/
theorem rightMirror_lsub (a : Bool) (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ a f)) (l11 : t.lsub 11 = t.lsub 7)
    (l3 : t.lsub 3 = t.lsub 10) :
    (rightMirror a f t).lsub 8 = (rightMirror a f t).lsub 5 ∧ (rightMirror a f t).lsub 6 = (rightMirror a f t).lsub 2 := by
  have e11 : lsubR t 11 = lsubR t 7 := l11
  have e3 : lsubR t 3 = lsubR t 10 := l3
  have m : ∀ h, lsubL (rightMirror a f t) h = lsubR t (CtGraphs.rightChi h) := fun h => (rightMirror_coeffs a f t h).2.1
  have k8 : lsubL (rightMirror a f t) 8 = lsubL (rightMirror a f t) 5 := (m 8).trans (e11.trans (m 5).symm)
  have k6 : lsubL (rightMirror a f t) 6 = lsubL (rightMirror a f t) 2 := (m 6).trans (e3.trans (m 2).symm)
  exact ⟨k8, k6⟩

/-! ### No projection -/

/-- **[R.15a.3.p2.v237]** The value of [R.15a.3.p2.v149] as a sum over the assignments of `vertexLeftQ true f`. -/
theorem antiVertexLeft_leftForm_none (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0) (e e' : GE.GEnd)
    (hins : ∀ h, t.ins h = 1) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          cjM (vertexLeftK f (antiMirror f t.factorTerm) (mirrorSplit H) η s • vertexLeftNumMat f (antiMirror f t.factorTerm) (mirrorSplit H) d)
            (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1) (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1) := by
  refine (vertexLeft_preIntegrandD_none f (antiMirror f t) (by change List.map _ _ = _; rw [hp]; rfl) hpdf (mirrorSplit H) hx η d s hd e e'
    hins (fun _ => rfl) h7 hg).trans (congrArg (vertexLeftPref f * ·) ?_)
  exact (antiVertexLeft_sum_assign f t t.factorTerm (antiMirror f t).factorTerm H.loops
    (vertexLeftK f (antiMirror f t).factorTerm (mirrorSplit H) η s • vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d)).symm

/-- **[R.15a.3.p2.v225] Second lemma of V9.5, no projection, quark flow** (`b`). -/
theorem vertexRight_preIntegrandD_none (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexRightQ false f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (l9 : t.lsub 9 = t.lsub 4)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    GE.preIntegrandD t H η d = conj (GE.preIntegrandD (rightMirror false f t) (rightSplit H) η (conj d)) := by
  have hF := rightMirror_factorTerm false f t
  obtain ⟨s, e, e', hg, hg'⟩ := (rightMirror_gluon_vtx false f t.factorTerm H η l9 h4).1 h9 hξ
  rw [← hF] at hg'
  have hd' : conj d ≠ 4 ∨ (rightSplit H).lsq = 0 := hd.imp (fun h h' => h (by
    have := congrArg conj h'; rwa [Complex.conj_conj, map_ofNat] at this)) fun h => (rightSplit_lsq H).trans h
  have hp' : (rightMirror false f t).pairProj = [] := (congrArg (List.map (mirrorPair false f)) hp).trans rfl
  have hpdf' : (rightMirror false f t).kin.pdf = none := by rw [rightMirror_kin]; exact hpdf
  have h7' : GE.ltCoeff (rightMirror false f t).factorTerm (rightSplit H).dir 7 = 0 := by
    rw [hF]; exact (rightMirror_split_lt false f t.factorTerm H 7).trans (neg_eq_zero.mpr h5)
  obtain ⟨r1, r2⟩ := vertexRightQ_gluonReps false f
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η d pm [0, 5, 7, 10, 2] μT =
      GE.flatMatD H d (GE.chainLineD t.factorTerm H η pm [0, 5, 7, 10, 2] [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.chainMatTD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, GE.chainLineD t.factorTerm H η pm [0, 5, 7, 10, 2] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((GE.chainElemsD t.factorTerm H η pm [0, 5, 7, 10, 2] [(4, ((0 : ℂ), x))]).foldr
        GE.fmul GE.fone) from fun x => by simp [GE.chainLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hpt : ([0, 5, 7, 10, 2] : List (Fin 12)).getLast? = some 2 := rfl
  have ho : GE.openChain t = some [0, 5, 7, 10, 2] := vertexRightQ_openChain false f t hp hpdf
  have hf : (List.finRange (CtGraphs.vertexRightQ false f).g.nV).find?
      (fun v => (CtGraphs.vertexRightQ false f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have num := vertexRight_mirror_num f t.factorTerm H η d s
  rw [← hF] at num
  refine Eq.trans ?_ (congrArg conj (vertexLeft_preIntegrandD_none f (rightMirror false f t) hp' hpdf' (rightSplit H) (rightSplit_extra H hx) η (conj d) (conj s) hd' e' e'
    (rightMirror_ins false f t hins) (fun _ => rfl) h7' hg')).symm
  rw [map_mul, (vertexRightQ_pref false f).2]
  unfold GE.preIntegrandD
  rw [ho, hf, ite_eq_right (by simp [hpdf])]
  simp only [List.head?_cons, hpt, hM, (vertexRight_cross_metric f t.factorTerm H hx η d s hins hres h5).1,
    (vertexRight_cross_momenta f t.factorTerm H hx η d s hd hins hres h5).1]
  rw [(vertexRightQ_pref false f).1]
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (rightMirror_sum_assign false f t t.factorTerm (rightMirror false f t).factorTerm (loopsR H) _).1)
  exact congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·)
    (congrFun (congrFun num (GE.spin4 ((CtGraphs.vertexRightQ false f).g.field 1) (σ 1).1))
      (GE.spin4 ((CtGraphs.vertexRightQ false f).g.field 0) (σ 0).1))

/-- **[R.15a.3.p2.v225a] Second lemma of V9.5, no projection, antiquark flow** (`b`). -/
theorem antiVertexRight_preIntegrandD_none (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexRightQ true f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (l9 : t.lsub 9 = t.lsub 4) (l11 : t.lsub 11 = t.lsub 7) (l3 : t.lsub 3 = t.lsub 10)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    GE.preIntegrandD t H η d = conj (GE.preIntegrandD (rightMirror true f t) (rightSplit H) η (conj d)) := by
  have hF := rightMirror_factorTerm true f t
  obtain ⟨s, e, e', hg, hg'⟩ := (rightMirror_gluon_vtx true f t.factorTerm H η l9 h4).1 h9 hξ
  rw [← hF] at hg'
  have hd' : conj d ≠ 4 ∨ (rightSplit H).lsq = 0 := hd.imp (fun h h' => h (by
    have := congrArg conj h'; rwa [Complex.conj_conj, map_ofNat] at this)) fun h => (rightSplit_lsq H).trans h
  have hp' : (rightMirror true f t).pairProj = [] := (congrArg (List.map (mirrorPair true f)) hp).trans rfl
  have hpdf' : (rightMirror true f t).kin.pdf = none := by rw [rightMirror_kin]; exact hpdf
  have h7' : GE.ltCoeff (rightMirror true f t).factorTerm (rightSplit H).dir 7 = 0 := by
    rw [hF]; exact (rightMirror_split_lt true f t.factorTerm H 7).trans (neg_eq_zero.mpr h5)
  obtain ⟨r1, r2⟩ := vertexRightQ_gluonReps true f
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η d pm [1, 3, 11, 8, 6] μT =
      GE.flatMatD H d (GE.chainLineD t.factorTerm H η pm [1, 3, 11, 8, 6] [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.chainMatTD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, GE.chainLineD t.factorTerm H η pm [1, 3, 11, 8, 6] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((GE.chainElemsD t.factorTerm H η pm [1, 3, 11, 8, 6] [(4, ((0 : ℂ), x))]).foldr
        GE.fmul GE.fone) from fun x => by simp [GE.chainLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hpt : ([1, 3, 11, 8, 6] : List (Fin 12)).getLast? = some 6 := rfl
  have ho : GE.openChain t = some [1, 3, 11, 8, 6] := vertexRightQ_openChain true f t hp hpdf
  have hf : (List.finRange (CtGraphs.vertexRightQ true f).g.nV).find?
      (fun v => (CtGraphs.vertexRightQ true f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have num := antiVertexRight_mirror_num f t.factorTerm H η d s l11 l3
  rw [← hF] at num
  refine Eq.trans ?_ (congrArg conj ((antiVertexLeft_preIntegrandD_none f (rightMirror true f t) hp' hpdf' (rightSplit H) (rightSplit_extra H hx) η (conj d) (conj s) hd' e' e'
    (rightMirror_ins true f t hins) (fun _ => rfl) (rightMirror_lsub true f t l11 l3).1 (rightMirror_lsub true f t l11 l3).2 h7' hg').trans ((antiVertexLeft_leftForm_none f (rightMirror true f t) hp' hpdf' (rightSplit H) (rightSplit_extra H hx) η
      (conj d) (conj s) hd' e' e' (rightMirror_ins true f t hins) h7' hg')))).symm
  rw [map_mul, (vertexRightQ_pref true f).2]
  unfold GE.preIntegrandD
  rw [ho, hf, ite_eq_right (by simp [hpdf])]
  simp only [List.head?_cons, hpt, hM, (antiVertexRight_cross_metric f t.factorTerm H hx η d s hins hres h5).1,
    (antiVertexRight_cross_momenta f t.factorTerm H hx η d s hd hins hres h5).1]
  rw [(vertexRightQ_pref true f).1]
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_)
    (rightMirror_sum_assign true f t t.factorTerm (rightMirror true f t).factorTerm (loopsR H) _).2)
  exact congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·)
    (congrFun (congrFun num (GE.spin4 ((CtGraphs.vertexRightQ true f).g.field 0) (σ 0).1))
      (GE.spin4 ((CtGraphs.vertexRightQ true f).g.field 1) (σ 1).1))

/-! ### Target projection -/

/-- **[R.15a.3.p2.v226a]** [R.15a.3.p2.v140] keeps traces against half a slashed vector. -/
theorem trace_cjM_half (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    Matrix.trace (cjM M * ((1 / 2 : ℂ) • DiracModel4.γ v)) = Matrix.trace (M * ((1 / 2 : ℂ) • DiracModel4.γ v)) := by
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, trace_cjM_mul_slash]


/-- **[R.15a.3.p2.v226]** The value of [R.15a.3.p2.v149d] as a sum over the assignments of `vertexLeftQ true f`. -/
theorem antiVertexLeft_leftForm_target (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0) (e e' : GE.GEnd)
    (hins : ∀ h, t.ins h = 1) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          ((vertexLeftK f (antiMirror f t.factorTerm) (mirrorSplit H) η s *
            Matrix.trace (vertexLeftNumMat f (antiMirror f t.factorTerm) (mirrorSplit H) d * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))
            (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1) (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1) := by
  refine (vertexLeft_preIntegrandD_target f (antiMirror f t) (by change List.map _ _ = _; rw [hp]; rfl) hpdf (mirrorSplit H) hx η d s hd e e'
    hins (fun _ => rfl) h7 hg).trans (congrArg (vertexLeftPref f * ·) ?_)
  have X := antiVertexLeft_sum_assign f t t.factorTerm (antiMirror f t).factorTerm H.loops
    ((vertexLeftK f (antiMirror f t).factorTerm (mirrorSplit H) η s *
      Matrix.trace (vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))
  have tB : ∀ z : ℂ, cjM (z • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))) = z • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) := fun z => by
    rw [LinearMap.map_smul, LinearMap.map_smul]
    exact congrArg (fun X => z • ((1 / 2 : ℂ) • X)) (cjM_slash _)
  rw [tB] at X
  exact X.symm

/-- **[R.15a.3.p2.v226]** `γ⁺/2` with a coefficient under [R.15a.3.p2.v160]. -/
theorem barM_smul_gPlus (z : ℂ) : CtGraphs.barM (z • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))) = conj z • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) ∧
    CtGraphs.barM (z • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)) = conj z • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) := by
  have hc : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  constructor
  · rw [CtGraphs.barM_smul, CtGraphs.barM_smul, hc]
    exact congrArg (fun X => conj z • ((1 / 2 : ℂ) • X)) (CtGraphs.barM_slash _)
  · rw [CtGraphs.barM_smul, CtGraphs.barM_slash]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v226b] Second lemma of V9.5, target projection, quark flow** (`T_{0} b`). -/
theorem vertexRight_preIntegrandD_target (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexRightQ false f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (l9 : t.lsub 9 = t.lsub 4)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    GE.preIntegrandD t H η d = conj (GE.preIntegrandD (rightMirror false f t) (rightSplit H) η (conj d)) := by
  have hF := rightMirror_factorTerm false f t
  obtain ⟨s, e, e', hg, hg'⟩ := (rightMirror_gluon_vtx false f t.factorTerm H η l9 h4).1 h9 hξ
  rw [← hF] at hg'
  have hd' : conj d ≠ 4 ∨ (rightSplit H).lsq = 0 := hd.imp (fun h h' => h (by
    have := congrArg conj h'; rwa [Complex.conj_conj, map_ofNat] at this)) fun h => (rightSplit_lsq H).trans h
  have hp' : (rightMirror false f t).pairProj = [.quark 0 1] := (congrArg (List.map (mirrorPair false f)) hp).trans rfl
  have hpdf' : (rightMirror false f t).kin.pdf = none := by rw [rightMirror_kin]; exact hpdf
  have h7' : GE.ltCoeff (rightMirror false f t).factorTerm (rightSplit H).dir 7 = 0 := by
    rw [hF]; exact (rightMirror_split_lt false f t.factorTerm H 7).trans (neg_eq_zero.mpr h5)
  obtain ⟨r1, r2⟩ := vertexRightQ_gluonReps false f
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η d pm [0, 5, 7, 10, 2] μT =
      GE.flatMatD H d (GE.pairHardLineD t.factorTerm H η pm [0, 5, 7, 10, 2] [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.pairHardMatD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, GE.pairHardLineD t.factorTerm H η pm [0, 5, 7, 10, 2] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((((GE.chainElemsD t.factorTerm H η pm [0, 5, 7, 10, 2]
        [(4, ((0 : ℂ), x))]).drop 1).dropLast).foldr GE.fmul GE.fone) from fun x => by simp [GE.pairHardLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hc : GE.openChain { t with pairProj := [] } = some [0, 5, 7, 10, 2] := vertexRightQ_openChain false f _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := CtGraphs.vertexRightQ false f) [0, 5, 7, 10, 2] [.quark 0 1] = true := rfl
  have hpc : GE.pairChain t = some [0, 5, 7, 10, 2] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon, Bool.true_or]
  have hS : ∀ (μT : Fin (CtGraphs.vertexRightQ false f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 2 u) 6 v) (.quark 0 1) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 1) (μT 0) := fun μT M => by
    have h0 : (CtGraphs.vertexRightQ false f).g.pair 0 = 6 := rfl
    have h1 : (CtGraphs.vertexRightQ false f).g.pair 1 = 2 := rfl
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 0 1
      (by rw [h0, h1]; simp) (by rw [h1]; simp) (by rw [h0]; simp) (by rw [h1]; simp) (by rw [h0]; simp)
    have ho := vertexRightQ_outer_T0T1V false f t H.loops η hins hres
    simp only [Bool.cond_false] at ho
    rw [h0, h1, ho] at hs
    exact hs
  have hpt : ([0, 5, 7, 10, 2] : List (Fin 12)).getLast? = some 2 := rfl
  have hf : (List.finRange (CtGraphs.vertexRightQ false f).g.nV).find?
      (fun v => (CtGraphs.vertexRightQ false f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have num := vertexRight_mirror_num f t.factorTerm H η d s
  rw [← hF] at num
  have R := vertexLeft_preIntegrandD_target f (rightMirror false f t) hp' hpdf' (rightSplit H) (rightSplit_extra H hx) η (conj d) (conj s) hd'
    e' e' (rightMirror_ins false f t hins) (fun _ => rfl) h7' hg'
  refine Eq.trans ?_ (congrArg conj R).symm
  rw [map_mul, (vertexRightQ_pref false f).2]
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc hf (hp ▸ hon) H η d, 
    GE.preIntegrandPPT_of_not_antiquark _ _ _ _ _ _ 0 1 hp (fun g h => by
      have h' : (FieldKind.quark f) = .antiquark g := h
      cases h')]
  simp only [List.head?_cons, hpt]
  rw [show (![6, 2, 1, 10, 9, 8, 0, 11, 5, 4, 3, 7] : Fin 12 → Fin 12) 0 = 6 from rfl]
  simp only [hS, hM, (vertexRight_cross_metric f t.factorTerm H hx η d s hins hres h5).2,
    (vertexRight_cross_momenta f t.factorTerm H hx η d s hd hins hres h5).2,
    (vertexRight_cross_metric f t.factorTerm H hx η d s hins hres h5).1,
    (vertexRight_cross_momenta f t.factorTerm H hx η d s hd hins hres h5).1]
  rw [(vertexRightQ_pref false f).1]
  have X := (rightMirror_sum_assign false f t t.factorTerm (rightMirror false f t).factorTerm (loopsR H) ((vertexLeftK f (rightMirror false f t).factorTerm (rightSplit H) η (conj s) *
    Matrix.trace (vertexLeftNumMat f (rightMirror false f t).factorTerm (rightSplit H) (conj d) * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))).1
  rw [(barM_smul_gPlus _).1] at X
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) X)
  refine congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·) ?_
  refine congrArg (· * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (GE.spin4 ((CtGraphs.vertexRightQ false f).g.field 1) (σ 1).1)
    (GE.spin4 ((CtGraphs.vertexRightQ false f).g.field 0) (σ 0).1)) ?_
  refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) num).trans ((trace_barM _ _).trans (congrArg conj ?_))
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rfl

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v226ba] Second lemma of V9.5, target projection, antiquark flow** (`T_{0} b`). -/
theorem antiVertexRight_preIntegrandD_target (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexRightQ true f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (l9 : t.lsub 9 = t.lsub 4) (l11 : t.lsub 11 = t.lsub 7) (l3 : t.lsub 3 = t.lsub 10)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    GE.preIntegrandD t H η d = conj (GE.preIntegrandD (rightMirror true f t) (rightSplit H) η (conj d)) := by
  have hF := rightMirror_factorTerm true f t
  obtain ⟨s, e, e', hg, hg'⟩ := (rightMirror_gluon_vtx true f t.factorTerm H η l9 h4).1 h9 hξ
  rw [← hF] at hg'
  have hd' : conj d ≠ 4 ∨ (rightSplit H).lsq = 0 := hd.imp (fun h h' => h (by
    have := congrArg conj h'; rwa [Complex.conj_conj, map_ofNat] at this)) fun h => (rightSplit_lsq H).trans h
  have hp' : (rightMirror true f t).pairProj = [.quark 0 1] := (congrArg (List.map (mirrorPair true f)) hp).trans rfl
  have hpdf' : (rightMirror true f t).kin.pdf = none := by rw [rightMirror_kin]; exact hpdf
  have h7' : GE.ltCoeff (rightMirror true f t).factorTerm (rightSplit H).dir 7 = 0 := by
    rw [hF]; exact (rightMirror_split_lt true f t.factorTerm H 7).trans (neg_eq_zero.mpr h5)
  obtain ⟨r1, r2⟩ := vertexRightQ_gluonReps true f
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η d pm [1, 3, 11, 8, 6] μT =
      GE.flatMatD H d (GE.pairHardLineD t.factorTerm H η pm [1, 3, 11, 8, 6] [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.pairHardMatD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, GE.pairHardLineD t.factorTerm H η pm [1, 3, 11, 8, 6] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((((GE.chainElemsD t.factorTerm H η pm [1, 3, 11, 8, 6]
        [(4, ((0 : ℂ), x))]).drop 1).dropLast).foldr GE.fmul GE.fone) from fun x => by simp [GE.pairHardLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hc : GE.openChain { t with pairProj := [] } = some [1, 3, 11, 8, 6] := vertexRightQ_openChain true f _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := CtGraphs.vertexRightQ true f) [1, 3, 11, 8, 6] [.quark 0 1] = true := rfl
  have hpc : GE.pairChain t = some [1, 3, 11, 8, 6] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon, Bool.true_or]
  have hS : ∀ (μT : Fin (CtGraphs.vertexRightQ true f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 6 u) 2 v) (.quark 1 0) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 0) (μT 1) := fun μT M => by
    have h0 : (CtGraphs.vertexRightQ true f).g.pair 0 = 6 := rfl
    have h1 : (CtGraphs.vertexRightQ true f).g.pair 1 = 2 := rfl
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 1 0
      (by rw [h0, h1]; simp) (by rw [h0]; simp) (by rw [h1]; simp) (by rw [h0]; simp) (by rw [h1]; simp)
    have ho := vertexRightQ_outer_T0T1V true f t H.loops η hins hres
    simp only [Bool.cond_true] at ho
    rw [h0, h1, ho] at hs
    exact hs
  have hpt : ([1, 3, 11, 8, 6] : List (Fin 12)).getLast? = some 6 := rfl
  have hf : (List.finRange (CtGraphs.vertexRightQ true f).g.nV).find?
      (fun v => (CtGraphs.vertexRightQ true f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have num := antiVertexRight_mirror_num f t.factorTerm H η d s l11 l3
  rw [← hF] at num
  have R := (antiVertexLeft_preIntegrandD_target f (rightMirror true f t) hp' hpdf' (rightSplit H) (rightSplit_extra H hx) η (conj d) (conj s) hd'
    e' e' (rightMirror_ins true f t hins) (fun _ => rfl) (rightMirror_lsub true f t l11 l3).1 (rightMirror_lsub true f t l11 l3).2 h7' hg').trans
    (antiVertexLeft_leftForm_target f (rightMirror true f t) hp' hpdf' (rightSplit H) (rightSplit_extra H hx) η (conj d) (conj s) hd' e' e'
      (rightMirror_ins true f t hins) h7' hg')
  refine Eq.trans ?_ (congrArg conj R).symm
  rw [map_mul, (vertexRightQ_pref true f).2]
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc hf (hp ▸ hon) H η d, 
    GE.preIntegrandPPT_of_antiquark _ _ _ _ _ _ 0 1 f hp rfl]
  simp only [List.head?_cons, hpt]
  rw [show (![6, 2, 1, 10, 9, 8, 0, 11, 5, 4, 3, 7] : Fin 12 → Fin 12) 1 = 2 from rfl]
  simp only [hS, hM, (antiVertexRight_cross_metric f t.factorTerm H hx η d s hins hres h5).2,
    (antiVertexRight_cross_momenta f t.factorTerm H hx η d s hd hins hres h5).2,
    (antiVertexRight_cross_metric f t.factorTerm H hx η d s hins hres h5).1,
    (antiVertexRight_cross_momenta f t.factorTerm H hx η d s hd hins hres h5).1]
  rw [(vertexRightQ_pref true f).1]
  have X := (rightMirror_sum_assign true f t t.factorTerm (rightMirror true f t).factorTerm (loopsR H) ((vertexLeftK f (antiMirror f (rightMirror true f t).factorTerm) (mirrorSplit (rightSplit H)) η (conj s) *
    Matrix.trace (vertexLeftNumMat f (antiMirror f (rightMirror true f t).factorTerm) (mirrorSplit (rightSplit H)) (conj d) * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))).2
  rw [(barM_smul_gPlus _).1] at X
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) X)
  refine congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·) ?_
  refine congrArg (· * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (GE.spin4 ((CtGraphs.vertexRightQ true f).g.field 0) (σ 0).1)
    (GE.spin4 ((CtGraphs.vertexRightQ true f).g.field 1) (σ 1).1)) ?_
  refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) num).trans ((trace_barM _ _).trans (congrArg conj ?_))
  refine (trace_cjM_half _ _).trans ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rfl

/-! ### Inner projection -/

/-- **[R.15a.3.p2.v227]** `Q` and the structure function are those of the exact kinematics. -/
theorem factorTerm_Qi {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) :
    t.factorTerm.kin.Q = t.kin.Q ∧ t.factorTerm.kin.i = t.kin.i := ⟨rfl, rfl⟩


/-- **[R.15a.3.p2.v227]** The scalar [R.15a.3.p3.h5zz17] from its data. -/
theorem vertexLeftS1_of_data (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ)
    (d c e α β D D' : ℂ) (ab : ℂ × ℂ) (P x y z k : LC) (h7 : t.propMom 7 H.loops = x) (h5 : t.propMom 5 H.loops = y)
    (h2 : t.propMom 2 H.loops = z) (hP : t.kin.projectorP = P) (hc : (t.kin.charge f : ℂ) = e) (s5 : GE.sqD t H 5 = D)
    (s2 : GE.sqD t H 2 = D') (hab : ab = (α, β)) :
    vertexLeftS1 f t H η d c k ab = s1Fun d c e α β (Model.SM.feynmanDenom true D η) (Model.SM.feynmanDenom true D' η)
      (LC.dot wilsonDir z : ℂ) (GE.cvec P) (GE.cvec y) (GE.cvec x) (GE.cvec k) := by
  subst h7 h5 h2 hP hc s5 s2 hab
  rfl

/-- **[R.15a.3.p2.v227]** The value of [R.15a.3.p2.v149e] as a sum over the assignments of `vertexLeftQ true f`. Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexLeft_leftForm_pair_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])]))]) :
    GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (vertexLeftS1 f (antiMirror f t.factorTerm) (mirrorSplit H) η d c k (GE.photonSplit d (antiMirror f t.factorTerm).kin.projectorP
            (antiMirror f t.factorTerm).kin.q (antiMirror f t.factorTerm).kin.Q (antiMirror f t.factorTerm).kin.i) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))
            (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1) (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1) := by
  refine (vertexLeft_preIntegrandD_pair_lin f (antiMirror f t) (by change List.map _ _ = _; rw [hp]; rfl) hpdf (mirrorSplit H) η d c k x
    hins (fun _ => rfl) h5 h7 hg).trans (congrArg (vertexLeftPref f * ·) ?_)
  have X := antiVertexLeft_sum_assign f t t.factorTerm (antiMirror f t).factorTerm H.loops
    (vertexLeftS1 f (antiMirror f t).factorTerm (mirrorSplit H) η d c k (GE.photonSplit d (antiMirror f t).factorTerm.kin.projectorP
      (antiMirror f t).factorTerm.kin.q (antiMirror f t).kin.Q (antiMirror f t).kin.i) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))
  rw [LinearMap.map_smul, cjM_slash] at X
  exact X.symm

/-- **[R.15a.3.p2.v227]** The value of [R.15a.3.p2.v149e] as a sum over the assignments of `vertexLeftQ true f`. -/
theorem antiVertexLeft_leftForm_pair (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t.factorTerm H 4 k)))]) :
    GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeftQ true f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (vertexLeftS1 f (antiMirror f t.factorTerm) (mirrorSplit H) η d c k (GE.photonSplit d (antiMirror f t.factorTerm).kin.projectorP
            (antiMirror f t.factorTerm).kin.q (antiMirror f t.factorTerm).kin.Q (antiMirror f t.factorTerm).kin.i) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))
            (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1) (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1) :=
  antiVertexLeft_leftForm_pair_lin f t hp hpdf H η d c k (GE.ltCoeff t.factorTerm H.dir 4) hins h5 h7 hg

/-- **[R.15a.3.p2.v227a]** The scalar of the Right graph, quark flow, is the conjugate of the one of the mirror. -/
theorem vertexRight_mirror_S1 (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f)) (H : GE.HardSplit (CtGraphs.vertexRightQ false f))
    (η : ℝ) (d c : ℂ) (k : LC) :
    conj (vertexLeftS1 f (rightMirror false f t) (rightSplit H) η (conj d) (-conj c) (GE.lcNeg k)
      (GE.photonSplit (conj d) (rightMirror false f t).kin.projectorP (rightMirror false f t).kin.q (rightMirror false f t).kin.Q (rightMirror false f t).kin.i)) =
    s1Fun d c (t.kin.charge f : ℂ) (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1
      (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 (Model.SM.feynmanDenom false (GE.sqD t H 7) η)
      (Model.SM.feynmanDenom false (GE.sqD t H 10) η) (LC.dot wilsonDir (t.propMom 10 H.loops) : ℂ) (GE.cvec t.kin.projectorP)
      (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec k) := by
  obtain ⟨m7, m5, m2, s5, s2, hP, hc, hab, -⟩ := rightMirror_data_num false f t H d
  have hcf : (((rightMirror false f t).kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by rw [hc]
  have he : conj ((t.kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by simp
  have key := s1Fun_conj d c (t.kin.charge f : ℂ) (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1
    (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 (Model.SM.feynmanDenom false (GE.sqD t H 7) η)
    (Model.SM.feynmanDenom false (GE.sqD t H 10) η) (LC.dot wilsonDir (t.propMom 10 H.loops) : ℂ) t.kin.projectorP (t.propMom 7 H.loops)
    (t.propMom 5 H.loops) k he (Complex.conj_ofReal _)
  rw [← feynmanDenom_conj _ (sqD_conj t H 7), ← feynmanDenom_conj _ (sqD_conj t H 10), Complex.conj_conj, Complex.conj_conj] at key
  rw [vertexLeftS1_of_data f (rightMirror false f t) (rightSplit H) η (conj d) (-conj c) _ _ _ _ _ _ _ _ _ _ (GE.lcNeg k) m7 m5 m2 hP hcf s5 s2 hab]
  refine key.trans ((s1Fun_swap _ _ _ _ _ _ _ _ _ _ _ _).symm.trans ?_)
  rw [feynmanDenom_conj _ (sqD_conj t H 7), feynmanDenom_conj _ (sqD_conj t H 10)]

/-- **[R.15a.3.p2.v227b] Second lemma of V9.5, inner projection, quark flow** (`T_{0,3} b`, `T_{0} T_{0,3} b`). -/
theorem vertexRight_preIntegrandD_pair (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ false f))
    (hp : t.pairProj = [.quark 0 3]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexRightQ false f))
    (η : ℝ) (d : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (l9 : t.lsub 9 = t.lsub 4)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .kGluon) :
    GE.preIntegrandD t H η d = conj (GE.preIntegrandD (rightMirror false f t) (rightSplit H) η (conj d)) := by
  have hF := rightMirror_factorTerm false f t
  obtain ⟨c, k, x, y, hg, hg'⟩ := (rightMirror_gluon_vtx false f t.factorTerm H η l9 h4).2 h9
  rw [← hF] at hg'
  have hp' : (rightMirror false f t).pairProj = [.quark 2 1] := (congrArg (List.map (mirrorPair false f)) hp).trans rfl
  have hpdf' : (rightMirror false f t).kin.pdf = none := by rw [rightMirror_kin]; exact hpdf
  have h7' : GE.ltCoeff (rightMirror false f t).factorTerm (rightSplit H).dir 7 = 0 := by
    rw [hF]; exact (rightMirror_split_lt false f t.factorTerm H 7).trans (neg_eq_zero.mpr h5)
  have h5' : GE.ltCoeff (rightMirror false f t).factorTerm (rightSplit H).dir 5 = 0 := by
    rw [hF]; exact (rightMirror_split_lt false f t.factorTerm H 5).trans (neg_eq_zero.mpr h7)
  have R := vertexLeft_preIntegrandD_pair_lin f (rightMirror false f t) hp' hpdf' (rightSplit H) η (conj d) (-conj c) (GE.lcNeg k) y
    (rightMirror_ins false f t hins) (fun _ => rfl) h5' h7' hg'
  refine Eq.trans ?_ (congrArg conj R).symm
  rw [map_mul, (vertexRightQ_pref false f).2]
  have hc : GE.openChain { t with pairProj := [] } = some [0, 5, 7, 10, 2] := vertexRightQ_openChain false f _ rfl hpdf
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexRightQ false f) [0, 5, 7, 10, 2] t.pairProj = some [(0, 3)] := by
    rw [hp, GE.pairCuts_singleton]
    rfl
  have hoff : GE.pairOnTargets (Γ := CtGraphs.vertexRightQ false f) [0, 5, 7, 10, 2] t.pairProj = false := by
    rw [hp]; rfl
  have hl : ([0, 5, 7, 10, 2] : List (Fin (CtGraphs.vertexRightQ false f).g.nH)).getLast? = some 2 := rfl
  have hf : (List.finRange (CtGraphs.vertexRightQ false f).g.nV).find?
      (fun v => (CtGraphs.vertexRightQ false f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_not_pairOnTargets _ _ _ (GE.pairChain_of_pairCuts _ _ _ hc hcut) hf hoff H η d]
  simp only [GE.preIntegrandPPN, hcut, hl, List.head?_cons]
  rw [(vertexRightQ_pref false f).1]
  have hS1 := vertexRight_mirror_S1 f t.factorTerm H η d c k
  rw [← hF, (factorTerm_Qi (rightMirror false f t)).1, (factorTerm_Qi (rightMirror false f t)).2] at hS1
  have X := (rightMirror_sum_assign false f t t.factorTerm (rightMirror false f t).factorTerm (loopsR H)
    (vertexLeftS1 f (rightMirror false f t).factorTerm (rightSplit H) η (conj d) (-conj c) (GE.lcNeg k)
      (GE.photonSplit (conj d) (rightMirror false f t).factorTerm.kin.projectorP (rightMirror false f t).factorTerm.kin.q (rightMirror false f t).kin.Q (rightMirror false f t).kin.i) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))).1
  rw [(barM_smul_gPlus _).2] at X
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) X)
  refine congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·) ?_
  rw [show (![6, 2, 1, 10, 9, 8, 0, 11, 5, 4, 3, 7] : Fin 12 → Fin 12) 2 = 1 from rfl]
  rw [vertexRightQ_chs false f t.factorTerm H η _ hg]
  have hz := h7
  simp only [List.all_cons, List.all_nil, vertexRight_labelsPaired_T1V_lin f t.factorTerm H η _ c k x hins hres hz h5,
    Bool.and_true, ite_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  have hA := fun pm => vertexRightQ_pairNestAmpD false f t.factorTerm H η d pm
  simp only [Bool.cond_false] at hA
  rw [hA, hA, vertexRight_hard_T1V_lin f t.factorTerm H η d c k x hins hres hz h5,
    vertexRight_hard_T1V_momenta_lin f t.factorTerm H η d c k x hins hres hz h5,
    vertexRight_outer f t.factorTerm H η d .metric c _ hins hres, vertexRight_outer f t.factorTerm H η d .momenta c _ hins hres]
  refine Eq.trans ?_ (congrArg (· * DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) (GE.spin4 ((CtGraphs.vertexRightQ false f).g.field 1) (σ 1).1)
    (GE.spin4 ((CtGraphs.vertexRightQ false f).g.field 0) (σ 0).1)) hS1.symm)
  have hγ : GE.D4.γ (GE.cvec ⟨1, 0, 0⟩) = DiracModel4.γ (GE.cvec ⟨1, 0, 0⟩) := rfl
  simp only [s1Fun, Matrix.smul_apply, smul_eq_mul, (factorTerm_Qi t).1, (factorTerm_Qi t).2, hγ]
  ring

/-- **[R.15a.3.p2.v227aa]** The scalar of the Right graph, antiquark flow, is the conjugate of the one of the mirror. -/
theorem antiVertexRight_mirror_S1 (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f)) (H : GE.HardSplit (CtGraphs.vertexRightQ true f))
    (η : ℝ) (d c : ℂ) (k : LC) (l11 : t.lsub 11 = t.lsub 7) (l3 : t.lsub 3 = t.lsub 10) :
    conj (vertexLeftS1 f (antiMirror f (rightMirror true f t)) (mirrorSplit (rightSplit H)) η (conj d) (-conj c) (GE.lcNeg k)
      (GE.photonSplit (conj d) (antiMirror f (rightMirror true f t)).kin.projectorP (antiMirror f (rightMirror true f t)).kin.q (antiMirror f (rightMirror true f t)).kin.Q (antiMirror f (rightMirror true f t)).kin.i)) =
    s1Fun d c (t.kin.charge f : ℂ) (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1
      (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 (Model.SM.feynmanDenom false (GE.sqD t H 11) η)
      (Model.SM.feynmanDenom false (GE.sqD t H 3) η) (LC.dot wilsonDir (t.propMom 3 H.loops) : ℂ) (GE.cvec t.kin.projectorP)
      (GE.cvec (t.propMom 11 H.loops)) (GE.cvec (t.propMom 5 H.loops)) (GE.cvec k) := by
  obtain ⟨m7, m5, m2, s5, s2, hP, hc, hab, -⟩ := rightMirror_data_num true f t H d
  have hcf : (((rightMirror true f t).kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by rw [hc]
  obtain ⟨n7, -, -, -, nP, nc, nab⟩ := antiMirror_data_num f (rightMirror true f t) (rightSplit H) (conj d) 7
  obtain ⟨n5, u5, -, -⟩ := antiMirror_data_num f (rightMirror true f t) (rightSplit H) (conj d) 5
  obtain ⟨n2, u2, -, -⟩ := antiMirror_data_num f (rightMirror true f t) (rightSplit H) (conj d) 2
  have ncf : (((antiMirror f (rightMirror true f t)).kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by rw [nc]; exact hcf
  have p11 : t.propMom 11 H.loops = GE.lcNeg (t.propMom 7 H.loops) := GE.propMom_pair_term t (7 : Fin 12) l11 H.loops
  have p3 : t.propMom 3 H.loops = GE.lcNeg (t.propMom 10 H.loops) := GE.propMom_pair_term t (10 : Fin 12) l3 H.loops
  have q11 : GE.sqD t H 11 = GE.sqD t H 7 := GE.sqD_pair_term t H (7 : Fin 12) l11
  have q3 : GE.sqD t H 3 = GE.sqD t H 10 := GE.sqD_pair_term t H (10 : Fin 12) l3
  have he : conj ((t.kin.charge f : ℂ)) = (t.kin.charge f : ℂ) := by simp
  have key := s1Fun_conj d c (t.kin.charge f : ℂ) (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1
    (GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 (Model.SM.feynmanDenom false (GE.sqD t H 7) η)
    (Model.SM.feynmanDenom false (GE.sqD t H 10) η) (LC.dot wilsonDir (t.propMom 10 H.loops) : ℂ) t.kin.projectorP (t.propMom 7 H.loops)
    (t.propMom 5 H.loops) k he (Complex.conj_ofReal _)
  rw [← feynmanDenom_conj _ (sqD_conj t H 7), ← feynmanDenom_conj _ (sqD_conj t H 10), Complex.conj_conj, Complex.conj_conj] at key
  rw [vertexLeftS1_of_data f (antiMirror f (rightMirror true f t)) (mirrorSplit (rightSplit H)) η (conj d) (-conj c) _ _ _ _ _ _ _ _ _ _ (GE.lcNeg k) (n7.trans m7) (n5.trans m5) (n2.trans m2)
    (nP.trans hP) ncf (u5.trans s5) (u2.trans s2) (nab.trans hab)]
  refine key.trans ?_
  rw [feynmanDenom_conj _ (sqD_conj t H 7), feynmanDenom_conj _ (sqD_conj t H 10), p11, p3, q11, q3, GE.cvec_lcNeg_eq, GE.dot_lcNeg_right,
    Complex.ofReal_neg, s1Fun_neg]

/-- **[R.15a.3.p2.v227ba] Second lemma of V9.5, inner projection, antiquark flow** (`T_{0,3} b`, `T_{0} T_{0,3} b`). -/
theorem antiVertexRight_preIntegrandD_pair (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexRightQ true f))
    (hp : t.pairProj = [.quark 0 3]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexRightQ true f))
    (η : ℝ) (d : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (l9 : t.lsub 9 = t.lsub 4) (l11 : t.lsub 11 = t.lsub 7) (l3 : t.lsub 3 = t.lsub 10)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (h4 : t.gnum 4 = .feynman) (h9 : t.gnum 9 = .kGluon) :
    GE.preIntegrandD t H η d = conj (GE.preIntegrandD (rightMirror true f t) (rightSplit H) η (conj d)) := by
  have hF := rightMirror_factorTerm true f t
  obtain ⟨c, k, x, y, hg, hg'⟩ := (rightMirror_gluon_vtx true f t.factorTerm H η l9 h4).2 h9
  rw [← hF] at hg'
  have hp' : (rightMirror true f t).pairProj = [.quark 2 1] := (congrArg (List.map (mirrorPair true f)) hp).trans rfl
  have hpdf' : (rightMirror true f t).kin.pdf = none := by rw [rightMirror_kin]; exact hpdf
  have h7' : GE.ltCoeff (rightMirror true f t).factorTerm (rightSplit H).dir 7 = 0 := by
    rw [hF]; exact (rightMirror_split_lt true f t.factorTerm H 7).trans (neg_eq_zero.mpr h5)
  have h5' : GE.ltCoeff (rightMirror true f t).factorTerm (rightSplit H).dir 5 = 0 := by
    rw [hF]; exact (rightMirror_split_lt true f t.factorTerm H 5).trans (neg_eq_zero.mpr h7)
  have R := (antiVertexLeft_preIntegrandD_pair_lin f (rightMirror true f t) hp' hpdf' (rightSplit H) η (conj d) (-conj c) (GE.lcNeg k) y
    (rightMirror_ins true f t hins) (fun _ => rfl) (rightMirror_lsub true f t l11 l3).1 (rightMirror_lsub true f t l11 l3).2 h5' h7' hg').trans
    (antiVertexLeft_leftForm_pair_lin f (rightMirror true f t) hp' hpdf' (rightSplit H) η (conj d) (-conj c) (GE.lcNeg k) y
      (rightMirror_ins true f t hins) h5' h7' hg')
  refine Eq.trans ?_ (congrArg conj R).symm
  rw [map_mul, (vertexRightQ_pref true f).2]
  have hc : GE.openChain { t with pairProj := [] } = some [1, 3, 11, 8, 6] := vertexRightQ_openChain true f _ rfl hpdf
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexRightQ true f) [1, 3, 11, 8, 6] t.pairProj = some [(1, 4)] := by
    rw [hp, GE.pairCuts_singleton]
    rfl
  have hoff : GE.pairOnTargets (Γ := CtGraphs.vertexRightQ true f) [1, 3, 11, 8, 6] t.pairProj = false := by
    rw [hp]; rfl
  have hl : ([1, 3, 11, 8, 6] : List (Fin (CtGraphs.vertexRightQ true f).g.nH)).getLast? = some 6 := rfl
  have hf : (List.finRange (CtGraphs.vertexRightQ true f).g.nV).find?
      (fun v => (CtGraphs.vertexRightQ true f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_not_pairOnTargets _ _ _ (GE.pairChain_of_pairCuts _ _ _ hc hcut) hf hoff H η d]
  simp only [GE.preIntegrandPPN, hcut, hl, List.head?_cons]
  rw [(vertexRightQ_pref true f).1]
  have hS1 := antiVertexRight_mirror_S1 f t.factorTerm H η d c k l11 l3
  rw [← hF] at hS1
  have X := (rightMirror_sum_assign true f t t.factorTerm (rightMirror true f t).factorTerm (loopsR H)
    (vertexLeftS1 f (antiMirror f (rightMirror true f t).factorTerm) (mirrorSplit (rightSplit H)) η (conj d) (-conj c) (GE.lcNeg k)
      (GE.photonSplit (conj d) (antiMirror f (rightMirror true f t).factorTerm).kin.projectorP (antiMirror f (rightMirror true f t).factorTerm).kin.q (antiMirror f (rightMirror true f t).factorTerm).kin.Q (antiMirror f (rightMirror true f t).factorTerm).kin.i) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))).2
  rw [(barM_smul_gPlus _).2] at X
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) X)
  refine congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·) ?_
  rw [show (![6, 2, 1, 10, 9, 8, 0, 11, 5, 4, 3, 7] : Fin 12 → Fin 12) 6 = 0 from rfl]
  rw [vertexRightQ_chs true f t.factorTerm H η _ hg]
  have hz : GE.ltCoeff t.factorTerm H.dir 11 = 0 := (GE.ltCoeff_pair_term t.factorTerm H.dir (7 : Fin 12) l11).trans (by rw [h7, neg_zero])
  simp only [List.all_cons, List.all_nil, antiVertexRight_labelsPaired_T1V_lin f t.factorTerm H η _ c k x hins hres hz h5,
    Bool.and_true, ite_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  have hA := fun pm => vertexRightQ_pairNestAmpD true f t.factorTerm H η d pm
  simp only [Bool.cond_true] at hA
  rw [hA, hA, antiVertexRight_hard_T1V_lin f t.factorTerm H η d c k x hins hres hz h5,
    antiVertexRight_hard_T1V_momenta_lin f t.factorTerm H η d c k x hins hres hz h5,
    antiVertexRight_outer f t.factorTerm H η d .metric c _ hins hres, antiVertexRight_outer f t.factorTerm H η d .momenta c _ hins hres]
  refine Eq.trans ?_ (congrArg (· * DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) (GE.spin4 ((CtGraphs.vertexRightQ true f).g.field 0) (σ 0).1)
    (GE.spin4 ((CtGraphs.vertexRightQ true f).g.field 1) (σ 1).1)) hS1.symm)
  have hγ : GE.D4.γ (GE.cvec ⟨1, 0, 0⟩) = DiracModel4.γ (GE.cvec ⟨1, 0, 0⟩) := rfl
  simp only [s1Fun, Matrix.smul_apply, smul_eq_mul, (factorTerm_Qi t).1, (factorTerm_Qi t).2, hγ]
  ring

end DISFact
