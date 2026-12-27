import DISFact.Assembly.UVCancelAntiLeftTarget
import DISFact.Assembly.RelabelGluon
import DISFact.Assembly.UVCatEarsN1Tree

/-!
# [R.15a.3.p2] The pre-integrands of `antiVertexLeft` are those of the mirror (B62 V9.5, step a3)

First lemma of V9.5: for the projections `[]`, `[.quark 0 1]`, `[.quark 2 1]` the pre-integrand [GE.E26] of a term on
`vertexLeftQ true f` is that of its mirror [R.15a.3.p2.v142c] on `vertexLeft f`, in any `d`.
-/

namespace DISFact

open Chain

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v148]** The mirror of a hard split. -/
def mirrorSplit {f : Fin th.nf} (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) : GE.HardSplit (CtGraphs.vertexLeft f) :=
  ⟨H.dir, H.loops, H.lsq, H.extra⟩

/-- **[R.15a.3.p2.v148]** [GE.E24g] of an eight-term line whose terms `2, 4, 6, 8` vanish. -/
theorem GE.flatMatD_eight_alt_zero {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d : ℂ)
    (x₁ x₂ x₃ x₄ : Chain.FTerm (Fin 4 → ℂ)) (w₅ w₆ w₇ w₈ : List (Chain.Atom (Fin 4 → ℂ))) :
    GE.flatMatD H d [x₁, (0, w₅), x₂, (0, w₆), x₃, (0, w₇), x₄, (0, w₈)] = GE.flatMatD H d [x₁, x₂, x₃, x₄] :=
  GE.flatMatD_filter_congr H d (by simp [List.filter_cons])

/-- **[R.15a.3.p2.v148a]** The coupling and propagator factor of the crossed line, as [R.15a.3.p2.v95c]. -/
noncomputable def antiVertexLeftK (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (s : ℂ) : ℂ :=
  s * (Complex.I * (t.kin.charge f : ℂ)) * (-Complex.I * (t.kin.charge f : ℂ)) *
    ((Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 8) η) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η))

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v148b]** The crossed line of `antiVertexLeft`, metric photon mode: the image of the matrix of `vertexLeft`. -/
theorem antiVertexLeft_cross_metric (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [1, 11, 8, 6, 3] [(4, (s, .label, .label))]) =
        antiVertexLeftK f t H η s • cjM (crossMat d (H.lsq * (GE.ltCoeff t H.dir 8 * GE.ltCoeff t H.dir 6))
          (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 8 H.loops)) (GE.cvec (t.propMom 6 H.loops))) ∧
      GE.pairHardLineD t H η .metric [1, 11, 8, 6, 3] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .metric [1, 11, 8, 6, 3] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [1, 11, 8, 6, 3] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7, FieldKind.dual] at hY
    rw [← hY, GE.flatMatD_eight_alt_zero, GE.flatMatD_cross_metric_rev H hx d _ _ _ _ _ _ _]
    rw [← LinearMap.map_smul cjM]
    refine congrArg cjM ?_
    simp only [antiVertexLeftK, crossMat]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7, FieldKind.dual]

set_option maxHeartbeats 3200000 in
/-- **[R.15a.3.p2.v148c]** The crossed line of `antiVertexLeft`, momenta photon mode: the image of the matrix of `vertexLeft`. -/
theorem antiVertexLeft_cross_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [1, 11, 8, 6, 3] [(4, (s, .label, .label))]) =
        antiVertexLeftK f t H η s • cjM (crossMatP d (H.lsq * (GE.ltCoeff t H.dir 8 * GE.ltCoeff t H.dir 6)) (GE.cvec t.kin.projectorP)
          (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 8 H.loops)) (GE.cvec (t.propMom 6 H.loops))) ∧
      GE.pairHardLineD t H η .momenta [1, 11, 8, 6, 3] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [1, 11, 8, 6, 3] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [1, 11, 8, 6, 3] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7, FieldKind.dual] at hY
    rw [← hY, GE.flatMatD_eight_alt_zero, GE.flatMatD_cross_momenta_rev H hx d _ _ _ _ hd]
    rw [← LinearMap.map_smul cjM]
    refine congrArg cjM ?_
    simp only [antiVertexLeftK, crossMatP]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7, FieldKind.dual]

/-- **[R.15a.3.p2.v148d]** The prefactor of `antiVertexLeft` is that of `vertexLeft`. -/
theorem antiVertexLeft_pref (f : Fin th.nf) :
    1 / ((Nat.factorial (CtGraphs.vertexLeftQ true f).g.nV : ℂ) * (Nat.factorial (CtGraphs.vertexLeftQ true f).g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) = vertexLeftPref f := by
  have h1 : GE.closedFermionLoops (Γ := CtGraphs.vertexLeftQ true f) = 0 :=
    _root_.DISFact.GE.closedFermionLoops_eq_zero_of_oneWay (a := true) (fun h => by
      fin_cases h <;> simp (config := {decide := true})
        [GE.walkQuark, GE.nextQuark, GE.findField, GE.hList, List.finRange_succ, List.filter, FieldKind.dual]) rfl
  have h2 : GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) = 0 :=
    _root_.DISFact.GE.closedFermionLoops_eq_zero_of_oneWay (a := false) (fun h => by
      fin_cases h <;> simp (config := {decide := true})
        [GE.walkQuark, GE.nextQuark, GE.findField, GE.hList, List.finRange_succ, List.filter, FieldKind.dual]) rfl
  unfold vertexLeftPref
  rw [h1, h2]

/-- **[R.15a.3.p2.v148e]** The matrices do not see the direction of the two uncut lines. -/
theorem crossMat_neg_neg (d s : ℂ) (P c b a : Fin 4 → ℂ) :
    crossMat d s c (-b) (-a) = crossMat d s c b a ∧ crossMatP d s P c (-b) (-a) = crossMatP d s P c b a := by
  constructor
  · simp only [crossMat, map_neg, mul_neg, neg_mul, neg_neg]
  · simp only [crossMatP, map_neg, mul_neg, neg_mul, neg_neg]

/-- **[R.15a.3.p2.v148f]** The numerator matrix and `K` in the momenta of the mirror. -/
theorem antiVertexLeft_mirror_num (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d s : ℂ)
    (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2) :
    (∀ ab : ℂ × ℂ, (-ab.1) • (antiVertexLeftK f t H η s • cjM (crossMat d (H.lsq * (GE.ltCoeff t H.dir 8 * GE.ltCoeff t H.dir 6))
          (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 8 H.loops)) (GE.cvec (t.propMom 6 H.loops)))) +
        ab.2 • (antiVertexLeftK f t H η s • cjM (crossMatP d (H.lsq * (GE.ltCoeff t H.dir 8 * GE.ltCoeff t H.dir 6))
          (GE.cvec t.kin.projectorP) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 8 H.loops)) (GE.cvec (t.propMom 6 H.loops)))) =
      cjM (antiVertexLeftK f t H η s • ((-ab.1) • crossMat d (H.lsq * (GE.ltCoeff t H.dir 5 * GE.ltCoeff t H.dir 2))
          (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 2 H.loops)) +
        ab.2 • crossMatP d (H.lsq * (GE.ltCoeff t H.dir 5 * GE.ltCoeff t H.dir 2))
          (GE.cvec t.kin.projectorP) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 2 H.loops))))) ∧
      antiVertexLeftK f t H η s = vertexLeftK f (antiMirror f t) (mirrorSplit H) η s := by
  have m8 : t.propMom 8 H.loops = GE.lcNeg (t.propMom 5 H.loops) := GE.propMom_pair_term t (5 : Fin 12) h8 H.loops
  have m6 : t.propMom 6 H.loops = GE.lcNeg (t.propMom 2 H.loops) := GE.propMom_pair_term t (2 : Fin 12) h6 H.loops
  have l8 : GE.ltCoeff t H.dir 8 = -GE.ltCoeff t H.dir 5 := GE.ltCoeff_pair_term t H.dir (5 : Fin 12) h8
  have l6 : GE.ltCoeff t H.dir 6 = -GE.ltCoeff t H.dir 2 := GE.ltCoeff_pair_term t H.dir (2 : Fin 12) h6
  have s8 : GE.sqD t H 8 = GE.sqD t H 5 := GE.sqD_pair_term t H (5 : Fin 12) h8
  have s6 : GE.sqD t H 6 = GE.sqD t H 2 := GE.sqD_pair_term t H (2 : Fin 12) h6
  constructor
  · intro ab
    rw [m8, m6, l8, l6, GE.cvec_lcNeg_eq, GE.cvec_lcNeg_eq, neg_mul_neg, (crossMat_neg_neg d _ 0 _ _ _).1,
      (crossMat_neg_neg d _ _ _ _ _).2, map_smul, map_add, map_smul, map_smul, smul_add, smul_comm (-ab.1),
      smul_comm ab.2]
  · unfold antiVertexLeftK vertexLeftK
    rw [s8, s6]
    rfl

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v149] First lemma of V9.5, no projection** (`b`). -/
theorem antiVertexLeft_preIntegrandD_none (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0) (e e' : GE.GEnd)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD t H η d = GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d := by
  refine Eq.trans ?_ (vertexLeft_preIntegrandD_none f (antiMirror f t) (by change List.map _ _ = _; rw [hp]; rfl) hpdf (mirrorSplit H) hx η d s hd e e'
    hins (fun _ => rfl) h7 hg).symm
  obtain ⟨r1, r2⟩ := vertexLeftQ_gluonReps true f
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η d pm [1, 11, 8, 6, 3] μT =
      GE.flatMatD H d (GE.chainLineD t.factorTerm H η pm [1, 11, 8, 6, 3] [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.chainMatTD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, GE.chainLineD t.factorTerm H η pm [1, 11, 8, 6, 3] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((GE.chainElemsD t.factorTerm H η pm [1, 11, 8, 6, 3] [(4, ((0 : ℂ), x))]).foldr
        GE.fmul GE.fone) from fun x => by simp [GE.chainLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hpt : ([1, 11, 8, 6, 3] : List (Fin 12)).getLast? = some 3 := rfl
  have ho : GE.openChain t = some [1, 11, 8, 6, 3] := vertexLeftQ_openChain true f t hp hpdf
  have hf : (List.finRange (CtGraphs.vertexLeftQ true f).g.nV).find?
      (fun v => (CtGraphs.vertexLeftQ true f).g.kind v == .target) = some 0 := vertexLeft_find_target f
  obtain ⟨n1, n2⟩ := antiVertexLeft_mirror_num f t.factorTerm H η d s h8 h6
  unfold GE.preIntegrandD
  rw [ho, hf, ite_eq_right (by simp [hpdf])]
  have n3 : cjM (vertexLeftK f (antiMirror f t).factorTerm (mirrorSplit H) η s •
      vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d) = _ := congrArg cjM
    (congrArg (· • vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d) n2.symm)
  have n4 := (n1 (GE.photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i)).trans n3.symm
  clear n1 n2 n3
  simp only [List.head?_cons, hpt, hM, (antiVertexLeft_cross_metric f t.factorTerm H hx η d s hins hres h7).1,
    (antiVertexLeft_cross_momenta f t.factorTerm H hx η d s hd hins hres h7).1]
  rw [antiVertexLeft_pref]
  have X := antiVertexLeft_sum_assign f t t.factorTerm (antiMirror f t).factorTerm H.loops
    (vertexLeftK f (antiMirror f t).factorTerm (mirrorSplit H) η s • vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d)
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) X)
  exact congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·)
    (congrFun (congrFun n4 (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1))
      (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1))

/-- **[R.15a.3.p2.v149a]** Traces of the reversed three-word against one slashed vector. -/
theorem trace_rev_three (d C z : ℂ) (a b k v : Fin 4 → ℂ) :
    Matrix.trace ((C • ((2 : ℂ) • (DiracModel4.γ b * DiracModel4.γ (-a) * DiracModel4.γ k) -
        (2 : ℂ) • (DiracModel4.γ k * DiracModel4.γ (-a) * DiracModel4.γ b) +
        (2 - d) • (DiracModel4.γ (-a) * DiracModel4.γ k * DiracModel4.γ b))) * (z • DiracModel4.γ v)) =
      -Matrix.trace ((C • ((2 : ℂ) • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ k) -
        (2 : ℂ) • (DiracModel4.γ k * DiracModel4.γ b * DiracModel4.γ a) +
        (2 - d) • (DiracModel4.γ b * DiracModel4.γ k * DiracModel4.γ a))) * (z • DiracModel4.γ v)) := by
  have h1 : DiracModel4.γ b * DiracModel4.γ a * DiracModel4.γ k =
      (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (2 * DiracModel4.g a b)) * DiracModel4.γ k -
        DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ k := by
    rw [← DiracModel4.anticomm]; noncomm_ring
  have h2 : DiracModel4.γ k * DiracModel4.γ b * DiracModel4.γ a =
      (algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) (2 * DiracModel4.g a b)) * DiracModel4.γ k -
        DiracModel4.γ k * DiracModel4.γ a * DiracModel4.γ b := by
    rw [Algebra.commutes, ← DiracModel4.anticomm]; noncomm_ring
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  refine Eq.trans ?_ (congrArg (fun x : ℂ => -(z • x)) (trace_cjM_mul_slash _ v))
  rw [← smul_neg, ← Matrix.trace_neg, ← Matrix.neg_mul]
  refine congrArg (fun X => z • Matrix.trace (X * DiracModel4.γ v)) ?_
  simp only [map_neg, mul_neg, neg_mul, map_smul, map_add, map_sub, cjM_three]
  rw [h1, h2]
  module

/-- **[R.15a.3.p2.v149b]** Traces of the reversed five-word against one slashed vector. -/
theorem trace_rev_five (C z : ℂ) (P a b k v : Fin 4 → ℂ) :
    Matrix.trace ((C • (DiracModel4.γ P * DiracModel4.γ (-a) * DiracModel4.γ k * DiracModel4.γ b * DiracModel4.γ P)) *
        (z • DiracModel4.γ v)) =
      -Matrix.trace ((C • (DiracModel4.γ P * DiracModel4.γ b * DiracModel4.γ k * DiracModel4.γ a * DiracModel4.γ P)) *
        (z • DiracModel4.γ v)) := by
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  refine Eq.trans ?_ (congrArg (fun x : ℂ => -(z • x)) (trace_cjM_mul_slash _ v))
  rw [← smul_neg, ← Matrix.trace_neg, ← Matrix.neg_mul]
  refine congrArg (fun X => z • Matrix.trace (X * DiracModel4.γ v)) ?_
  simp only [map_neg, mul_neg, neg_mul, map_smul, cjM_five, smul_neg]

/-- **[R.15a.3.p2.v149c]** The scalar [R.15a.3.p3.h5zz17] of `antiVertexLeft` is that of the mirror. -/
theorem antiVertexLeftS1_eq_mirror (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (H : GE.HardSplit (CtGraphs.vertexLeftQ true f)) (η : ℝ) (d c : ℂ) (k : LC) (ab : ℂ × ℂ)
    (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2) :
    antiVertexLeftS1 f t H η d c k ab = vertexLeftS1 f (antiMirror f t) (mirrorSplit H) η d c k ab := by
  have m8 : t.propMom 8 H.loops = GE.lcNeg (t.propMom 5 H.loops) := GE.propMom_pair_term t (5 : Fin 12) h8 H.loops
  have m6 : t.propMom 6 H.loops = GE.lcNeg (t.propMom 2 H.loops) := GE.propMom_pair_term t (2 : Fin 12) h6 H.loops
  have s8 : GE.sqD t H 8 = GE.sqD t H 5 := GE.sqD_pair_term t H (5 : Fin 12) h8
  have s6 : GE.sqD t H 6 = GE.sqD t H 2 := GE.sqD_pair_term t H (2 : Fin 12) h6
  unfold antiVertexLeftS1
  rw [m8, m6, s8, s6, GE.cvec_lcNeg_eq, GE.dot_lcNeg_right]
  refine Eq.trans ?_ (show _ = vertexLeftS1 f (antiMirror f t) (mirrorSplit H) η d c k ab from rfl)
  have e3 := fun C : ℂ => trace_rev_three d C (1 / 2) (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 7 H.loops))
    (GE.cvec k) (GE.cvec ⟨1, 0, 0⟩)
  have e5 := fun C : ℂ => trace_rev_five C (1 / 2) (GE.cvec t.kin.projectorP) (GE.cvec (t.propMom 5 H.loops))
    (GE.cvec (t.propMom 7 H.loops)) (GE.cvec k) (GE.cvec ⟨1, 0, 0⟩)
  dsimp only
  refine (congrArg₂ (fun x y : ℂ => c * ((-ab.1) * x + ab.2 * y) * (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η *
      (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * ((-LC.dot wilsonDir (t.propMom 2 H.loops) : ℝ) : ℂ))) (e3 _) (e5 _)).trans ?_
  have ar : ∀ (c a b X Y K : ℂ) (n : ℝ), c * ((-a) * (-X) + b * (-Y)) * (K * ((-n : ℝ) : ℂ)) =
      c * ((-a) * X + b * Y) * (K * (n : ℂ)) := by
    intros; push_cast; ring
  exact (ar _ _ _ _ _ _ _).trans rfl

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v149d] First lemma of V9.5, target projection** (`T_{0} b`). -/
theorem antiVertexLeft_preIntegrandD_target (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0) (e e' : GE.GEnd)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD t H η d = GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d := by
  refine Eq.trans ?_ (vertexLeft_preIntegrandD_target f (antiMirror f t) (by change List.map _ _ = _; rw [hp]; rfl) hpdf (mirrorSplit H) hx η d s hd e e'
    hins (fun _ => rfl) h7 hg).symm
  obtain ⟨r1, r2⟩ := vertexLeftQ_gluonReps true f
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η d pm [1, 11, 8, 6, 3] μT =
      GE.flatMatD H d (GE.pairHardLineD t.factorTerm H η pm [1, 11, 8, 6, 3] [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.pairHardMatD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show ∀ x, GE.pairHardLineD t.factorTerm H η pm [1, 11, 8, 6, 3] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((((GE.chainElemsD t.factorTerm H η pm [1, 11, 8, 6, 3]
        [(4, ((0 : ℂ), x))]).drop 1).dropLast).foldr GE.fmul GE.fone) from fun x => by simp [GE.pairHardLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hc : GE.openChain { t with pairProj := [] } = some [1, 11, 8, 6, 3] := vertexLeftQ_openChain true f _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := CtGraphs.vertexLeftQ true f) [1, 11, 8, 6, 3] [.quark 0 1] = true := rfl
  have hpc : GE.pairChain t = some [1, 11, 8, 6, 3] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon, Bool.true_or]
  have hS : ∀ (μT : Fin (CtGraphs.vertexLeftQ true f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 3 u) 10 v) (.quark 1 0) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 0) (μT 1) := fun μT M => by
    have h0 : (CtGraphs.vertexLeftQ true f).g.pair 0 = 3 := rfl
    have h1 : (CtGraphs.vertexLeftQ true f).g.pair 1 = 10 := rfl
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 1 0
      (by rw [h0, h1]; simp) (by rw [h0]; simp) (by rw [h1]; simp) (by rw [h0]; simp) (by rw [h1]; simp)
    have ho := vertexLeftQ_outer_T0T1V true f t H.loops η hins hres
    simp only [Bool.cond_true] at ho
    rw [h0, h1, ho] at hs
    exact hs
  have hpt : ([1, 11, 8, 6, 3] : List (Fin 12)).getLast? = some 3 := rfl
  have hf : (List.finRange (CtGraphs.vertexLeftQ true f).g.nV).find?
      (fun v => (CtGraphs.vertexLeftQ true f).g.kind v == .target) = some 0 := vertexLeft_find_target f
  obtain ⟨n1, n2⟩ := antiVertexLeft_mirror_num f t.factorTerm H η d s h8 h6
  have n3 : cjM (vertexLeftK f (antiMirror f t).factorTerm (mirrorSplit H) η s •
      vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d) = _ := congrArg cjM
    (congrArg (· • vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d) n2.symm)
  have n4 := (n1 (GE.photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i)).trans n3.symm
  clear n1 n2 n3
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc hf (hp ▸ hon) H η d,
    GE.preIntegrandPPT_of_antiquark _ _ _ _ _ _ 0 1 f hp rfl]
  simp only [List.head?_cons, hpt]
  rw [show (![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7] : Fin 12 → Fin 12) 1 = 10 from rfl]
  simp only [hS, hM, (antiVertexLeft_cross_metric f t.factorTerm H hx η d s hins hres h7).2,
    (antiVertexLeft_cross_momenta f t.factorTerm H hx η d s hd hins hres h7).2,
    (antiVertexLeft_cross_metric f t.factorTerm H hx η d s hins hres h7).1,
    (antiVertexLeft_cross_momenta f t.factorTerm H hx η d s hd hins hres h7).1]
  rw [antiVertexLeft_pref]
  have tA : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, Matrix.trace (cjM M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) := fun M => by
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    exact congrArg _ (trace_cjM_mul_slash M _)
  have tB : ∀ z : ℂ, cjM (z • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))) = z • ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) :=
    fun z => by
      rw [LinearMap.map_smul, LinearMap.map_smul]
      exact congrArg (fun X => z • ((1 / 2 : ℂ) • X)) (cjM_slash _)
  have X := antiVertexLeft_sum_assign f t t.factorTerm (antiMirror f t).factorTerm H.loops
    ((vertexLeftK f (antiMirror f t).factorTerm (mirrorSplit H) η s *
      Matrix.trace (vertexLeftNumMat f (antiMirror f t).factorTerm (mirrorSplit H) d * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) •
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)))
  rw [tB] at X
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) X)
  refine congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·) ?_
  refine congrArg (· * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
    (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) ?_
  refine (congrArg (fun M => Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩)))) n4).trans ((tA _).trans ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v149e] First lemma of V9.5, inner projection** (`T_{0,3} b`, `T_{0} T_{0,3} b`). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem antiVertexLeft_preIntegrandD_pair_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])]))]) :
    GE.preIntegrandD t H η d = GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d := by
  refine Eq.trans ?_ (vertexLeft_preIntegrandD_pair_lin f (antiMirror f t) (by change List.map _ _ = _; rw [hp]; rfl) hpdf (mirrorSplit H) η d c k x
    hins (fun _ => rfl) h5 h7 hg).symm
  have l8 : GE.ltCoeff t.factorTerm H.dir 8 = 0 :=
    (GE.ltCoeff_pair_term t.factorTerm H.dir (5 : Fin 12) h8).trans (by rw [h5, neg_zero])
  have hc : GE.openChain { t with pairProj := [] } = some [1, 11, 8, 6, 3] := vertexLeftQ_openChain true f _ rfl hpdf
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexLeftQ true f) [1, 11, 8, 6, 3] t.pairProj = some [(0, 3)] := by
    rw [hp, GE.pairCuts_singleton]
    rfl
  have hoff : GE.pairOnTargets (Γ := CtGraphs.vertexLeftQ true f) [1, 11, 8, 6, 3] t.pairProj = false := by
    rw [hp]; rfl
  have hl : ([1, 11, 8, 6, 3] : List (Fin (CtGraphs.vertexLeftQ true f).g.nH)).getLast? = some 3 := rfl
  have hf : (List.finRange (CtGraphs.vertexLeftQ true f).g.nV).find?
      (fun v => (CtGraphs.vertexLeftQ true f).g.kind v == .target) = some 0 := vertexLeft_find_target f
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_not_pairOnTargets _ _ _ (GE.pairChain_of_pairCuts _ _ _ hc hcut) hf hoff H η d]
  simp only [GE.preIntegrandPPN, hcut, hl, List.head?_cons]
  rw [antiVertexLeft_pref]
  have X := antiVertexLeft_sum_assign f t t.factorTerm (antiMirror f t).factorTerm H.loops
    (vertexLeftS1 f (antiMirror f t).factorTerm (mirrorSplit H) η d c k (GE.photonSplit d t.factorTerm.kin.projectorP
      t.factorTerm.kin.q t.kin.Q t.kin.i) • DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩))
  rw [LinearMap.map_smul, cjM_slash] at X
  refine congrArg (vertexLeftPref f * ·) (Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) X)
  refine congrArg (GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 * ·) ?_
  rw [show (![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7] : Fin 12 → Fin 12) 3 = 0 from rfl]
  rw [vertexLeftQ_chs true f t.factorTerm H η _ hg]
  simp only [List.all_cons, List.all_nil, antiVertexLeft_labelsPaired_T1V_lin f t.factorTerm H η _ c k x hins hres l8 h7,
    Bool.and_true, if_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  have hA := fun pm => vertexLeftQ_pairNestAmpD true f t.factorTerm H η d pm
  simp only [Bool.cond_true] at hA
  rw [hA, hA, antiVertexLeft_hard_T1V_lin f t.factorTerm H η d c k x hins hres l8 h7,
    antiVertexLeft_hard_T1V_momenta_lin f t.factorTerm H η d c k x hins hres l8 h7,
    antiVertexLeft_outer f t.factorTerm H η d .metric c _ hins hres,
    antiVertexLeft_outer f t.factorTerm H η d .momenta c _ hins hres]
  have hS1 := antiVertexLeftS1_eq_mirror f t.factorTerm H η d c k (GE.photonSplit d t.factorTerm.kin.projectorP
      t.factorTerm.kin.q t.kin.Q t.kin.i) h8 h6
  refine Eq.trans ?_ (congrArg (· * DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩) (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 0) (σ 0).1)
    (GE.spin4 ((CtGraphs.vertexLeftQ true f).g.field 1) (σ 1).1)) hS1)
  simp only [antiVertexLeftS1, Matrix.smul_apply, smul_eq_mul,
    show t.factorTerm.kin.Q = t.kin.Q from rfl, show t.factorTerm.kin.i = t.kin.i from rfl]
  ring

/-- **[R.15a.3.p2.v149e] First lemma of V9.5, inner projection** (`T_{0,3} b`, `T_{0} T_{0,3} b`). -/
theorem antiVertexLeft_preIntegrandD_pair (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeftQ true f))
    (η : ℝ) (d c : ℂ) (k : LC) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h8 : t.lsub 8 = t.lsub 5) (h6 : t.lsub 6 = t.lsub 2)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t.factorTerm H 4 k)))]) :
    GE.preIntegrandD t H η d = GE.preIntegrandD (antiMirror f t) (mirrorSplit H) η d :=
  antiVertexLeft_preIntegrandD_pair_lin f t hp hpdf H η d c k (GE.ltCoeff t.factorTerm H.dir 4) hins hres h8 h6 h5 h7 hg

/-- **[R.15a.3.p2.v149f]** The input [GE.E30a] at `ε = 0` reads the pointwise input [GE.E30b] only at `ε = 0`,
`l_reg² = 0`. -/
theorem antiVertexLeft_uvBarInput_zero (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeftQ true f))
    (t' : GE.Term (CtGraphs.vertexLeft f)) (u : Fin (CtGraphs.vertexLeftQ true f).g.loops)
    (ℓ : LoopMomenta (CtGraphs.vertexLeftQ true f))
    (h : ∀ v η, GE.uvBarPoint t u ℓ 0 0 v η = GE.uvBarPoint t' u ℓ 0 0 v η) :
    GE.uvBarInput t u ℓ 0 = GE.uvBarInput t' u ℓ 0 := by
  have hs : ∀ tt η, GE.uvBarShell t u ℓ 0 tt η 0 = GE.uvBarShell t' u ℓ 0 tt η 0 := fun tt η => by
    unfold GE.uvBarShell
    simp only [mul_zero, neg_zero, h]
  funext tt
  unfold GE.uvBarInput
  simp only [zero_mul, sub_zero, hs]

end DISFact
