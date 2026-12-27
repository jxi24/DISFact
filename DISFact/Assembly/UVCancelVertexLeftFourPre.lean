import DISFact.Assembly.UVCrossedFlat

/-!
# [R.15a.3.p2] Pre-integrands of the four terms of [R.15a.3.p2.v89] on `vertexLeft` (B62 V9.1)

[GE.E26] in the scheme `H.extra = true` for one term `t`, by its pair projection:
none (`b`), the target lines (`T_{0} b`), the ends of `{0, 3}` (`T_{0,3} b` and `T_{0} T_{0,3} b`,
which keeps the
projection of `T_{0,3} b`, [RG.11.d7]). Feynman gauge: the gauge term has coefficient `0`.
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.p2.v95a]** [GE.E24g] ignores a line with coefficient `0`. -/
theorem GE.flatMatD_append_fsmul_zero {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d : ℂ)
    (ts ts' : List (Chain.FTerm (Fin 4 → ℂ))) :
    GE.flatMatD H d (ts ++ GE.fsmul 0 ts') = GE.flatMatD H d ts :=
  GE.flatMatD_filter_congr H d (by simp [GE.fsmul, List.filter_append, List.filter_map,
    Function.comp_def])

/-- **[R.15a.3.p2.v95a]** [GE.E24g] of an eight-term line whose last four terms vanish. -/
theorem GE.flatMatD_eight_tail_zero {Γ : CutGraph nf} (H : GE.HardSplit Γ) (d : ℂ)
    (x₁ x₂ x₃ x₄ : Chain.FTerm (Fin 4 → ℂ)) (w₅ w₆ w₇ w₈ : List (Chain.Atom (Fin 4 → ℂ))) :
    GE.flatMatD H d [x₁, x₂, x₃, x₄, (0, w₅), (0, w₆), (0, w₇), (0, w₈)] =
      GE.flatMatD H d [x₁, x₂, x₃, x₄] :=
  GE.flatMatD_filter_congr H d (by simp [List.filter_cons])

/-- **[R.15a.3.p2.v95b] The gluon `3`–`4` in Feynman gauge:** without a mark at either end, the
metric term and a
gauge term with coefficient `0`. -/
theorem vertexLeft_gluonTermsD_feynman (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (h4 : t.gnum 4 = .feynman)
    (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    ∃ e : GE.GEnd, GE.gluonTermsD t H η 4 =
      [(-Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 4) η, .label, .label), (0, e, e)] := by
  have h9' : t.gnum ((CtGraphs.vertexLeft f).g.pair 4) = .feynman := h9
  have hc : GE.Canon.isCut (CtGraphs.vertexLeft f) 4 = false := rfl
  refine ⟨.lin (GE.momLine t H 4 (t.propMom 4 H.loops)), ?_⟩
  simp only [GE.gluonTermsD, hc, h4, h9', hξ, Chain.sideConj]
  simp

/-- **[R.15a.3.p2.v95c]** The coupling and propagator factor of the crossed line, gluon
coefficient `s`; the
photon vertex right of the cut is conjugated. -/
noncomputable def vertexLeftK (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (s : ℂ) : ℂ :=
  s * (Complex.I * (t.kin.charge f : ℂ)) * (-Complex.I * (t.kin.charge f : ℂ)) *
    ((Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 5) η) *
    (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 2) η))

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v95d]** The full line and the hard line `E[1..7]` of a term on `vertexLeft` with
the metric gluon
term, metric photon mode: `K` times [R.15a.3.p2.v94c] at `c = p₇`, `b = p₅`, `a = p₂`. -/
theorem vertexLeft_cross_metric (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [0, 2, 5, 7, 10] [(4, (s, .label, .label))]) =
        vertexLeftK f t H η s • crossMat d (H.lsq * (GE.ltCoeff t H.dir 5 * GE.ltCoeff t H.dir 2))
          (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 2
            H.loops)) ∧
      GE.pairHardLineD t H η .metric [0, 2, 5, 7, 10] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .metric [0, 2, 5, 7, 10] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [0, 2, 5, 7, 10] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7] at hY
    rw [← hY]
    rw [GE.flatMatD_eight_tail_zero, GE.flatMatD_cross_metric H hx]
    simp only [vertexLeftK, crossMat]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD,
    GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v95e]** As [R.15a.3.p2.v95d], momenta photon mode, `d ≠ 4` or `l_reg² = 0`. -/
theorem vertexLeft_cross_momenta (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h7 : GE.ltCoeff t H.dir 7 = 0) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [0, 2, 5, 7, 10] [(4, (s, .label, .label))]) =
        vertexLeftK f t H η s • crossMatP d (H.lsq * (GE.ltCoeff t H.dir 5 * GE.ltCoeff t H.dir 2))
          (GE.cvec t.kin.projectorP) (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 5 H.loops))
          (GE.cvec (t.propMom 2 H.loops)) ∧
      GE.pairHardLineD t H η .momenta [0, 2, 5, 7, 10] [(4, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [0, 2, 5, 7, 10] [(4, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [0, 2, 5, 7, 10] [(4, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7] at hY
    rw [← hY]
    rw [GE.flatMatD_eight_tail_zero, GE.flatMatD_cross_momenta H hx d _ _ _ _ hd]
    simp only [vertexLeftK, crossMatP]
    push_cast
    module
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD,
    GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, h7]

/-- **[R.15a.3.p2.v95f]** The label, colour-trace and coupling prefactor of [GE.E26] on
`vertexLeft`. -/
noncomputable def vertexLeftPref (f : Fin th.nf) : ℂ :=
  1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
      (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
    (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f)

/-- **[R.15a.3.p2.v95g]** The numerator matrix of `b` and `T_{0} b`: the photon split [GE.E23b] of
[R.15a.3.p2.v94c], [R.15a.3.p2.v94d] at `c = p₇`, `b = p₅`, `a = p₂`. No denominators. -/
noncomputable def vertexLeftNumMat (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let ab := GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
  let s : ℂ := H.lsq * (GE.ltCoeff t H.dir 5 * GE.ltCoeff t H.dir 2)
  (-ab.1) • crossMat d s (GE.cvec (t.propMom 7 H.loops)) (GE.cvec (t.propMom 5 H.loops))
      (GE.cvec (t.propMom 2 H.loops)) +
    ab.2 • crossMatP d s (GE.cvec t.kin.projectorP) (GE.cvec (t.propMom 7 H.loops))
      (GE.cvec (t.propMom 5 H.loops)) (GE.cvec (t.propMom 2 H.loops))

/-- **[R.15a.3.p2.v95h]** The target vertex of `vertexLeft` is `0`. -/
theorem vertexLeft_find_target (f : Fin th.nf) :
    (List.finRange (CtGraphs.vertexLeft f).g.nV).find?
      (fun v => (CtGraphs.vertexLeft f).g.kind v == .target) = some 0 := by
  simp (config := {decide := true}) [List.finRange_succ]

/-- **[R.15a.3.p2.v95i] The pre-integrand of `b`** (no pair projection) on `vertexLeft`, Feynman
gauge. -/
theorem vertexLeft_preIntegrandD_none (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (CtGraphs.vertexLeft f))
    (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0) (e e' : GE.GEnd)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD t H η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (vertexLeftK f t.factorTerm H η s • vertexLeftNumMat f t.factorTerm H d)
            (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
            (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1) := by
  obtain ⟨r1, r2⟩ := vertexLeft_gluonReps f
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η d pm [0, 2, 5, 7, 10] μT =
      GE.flatMatD H d (GE.chainLineD t.factorTerm H η pm [0, 2, 5, 7, 10]
        [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.chainMatTD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.chainLineD t.factorTerm H η pm [0, 2, 5, 7, 10] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((GE.chainElemsD t.factorTerm H η pm [0, 2, 5, 7, 10] [(4, ((0 : ℂ), x))]).foldr
        GE.fmul GE.fone) from fun x => by simp [GE.chainLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hpt : ([0, 2, 5, 7, 10] : List (Fin 12)).getLast? = some 10 := rfl
  unfold GE.preIntegrandD
  rw [vertexLeft_openChain f t hp hpdf, vertexLeft_find_target f, ite_eq_right (by simp [hpdf])]
  simp only [List.head?_cons, hpt, hM,
    (vertexLeft_cross_metric f t.factorTerm H hx η d s hins hres h7).1,
    (vertexLeft_cross_momenta f t.factorTerm H hx η d s hd hins hres h7).1, vertexLeftPref]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  simp only [vertexLeftNumMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7] : Fin 12 → Fin 12) 10 = 1 from rfl]
  ring

/-- **[R.15a.3.p2.v95j] The pre-integrand of `T_{0} b`** (projection on the target lines) on
`vertexLeft`,
Feynman gauge: the matrix of [R.15a.3.p2.v95i] in the trace with `γ⁻/2`, times `(γ⁺/2)` at the
target. -/
theorem vertexLeft_preIntegrandD_target (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ) (hd : d ≠ 4 ∨ H.lsq = 0)
    (e e' : GE.GEnd) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD t H η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (vertexLeftK f t.factorTerm H η s *
            Matrix.trace (vertexLeftNumMat f t.factorTerm H d * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec
              ⟨1, 0, 0⟩))) *
            ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) := by
  obtain ⟨r1, r2⟩ := vertexLeft_gluonReps f
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η d pm [0, 2, 5, 7, 10] μT =
      GE.flatMatD H d (GE.pairHardLineD t.factorTerm H η pm [0, 2, 5, 7, 10]
        [(4, (s, .label, .label))]) := by
    intro pm μT
    unfold GE.pairHardMatD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.pairHardLineD t.factorTerm H η pm [0, 2, 5, 7, 10] [(4, ((0 : ℂ), x))] =
      GE.fsmul 0 ((((GE.chainElemsD t.factorTerm H η pm [0, 2, 5, 7, 10]
        [(4, ((0 : ℂ), x))]).drop 1).dropLast).foldr GE.fmul GE.fone) from
          fun x => by simp [GE.pairHardLineD]]
    exact GE.flatMatD_append_fsmul_zero H d _ _
  have hc : GE.openChain { t with pairProj := [] } = some [0, 2, 5, 7, 10] :=
    vertexLeft_openChain f _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := CtGraphs.vertexLeft f) [0, 2, 5, 7, 10] [.quark 0 1] = true :=
    rfl
  have hpc : GE.pairChain t = some [0, 2, 5, 7, 10] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon,
      Bool.true_or]
  have h10 : (CtGraphs.vertexLeft f).g.pair 1 = 10 := rfl
  have h03 : (CtGraphs.vertexLeft f).g.pair 0 = 3 := rfl
  have hf : (CtGraphs.vertexLeft f).g.field 0 = .quark f := rfl
  have hS : ∀ (μT : Fin (CtGraphs.vertexLeft f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 10 u) 3 v) (.quark 0 1) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 1) (μT 0) := fun μT M => by
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 0 1
      (by rw [h10, h03]; simp) (by rw [h10]; simp) (by rw [h03]; simp) (by rw [h10]; simp)
      (by rw [h03]; simp)
    rw [h10, h03, vertexLeft_outer_T0T1V f t H.loops η hins hres] at hs
    exact hs
  have hpt : ([0, 2, 5, 7, 10] : List (Fin 12)).getLast? = some 10 := rfl
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc (vertexLeft_find_target f) (hp ▸ hon) H η d,
    GE.preIntegrandPPT_of_not_antiquark _ _ _ _ _ _ 0 1 hp (fun _ h => by rw [hf] at h; cases h)]
  simp only [List.head?_cons, hpt]
  rw [show (![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7] : Fin 12 → Fin 12) 0 = 3 from rfl]
  simp only [hS, hM,
    (vertexLeft_cross_metric f t.factorTerm H hx η d s hins hres h7).2,
    (vertexLeft_cross_momenta f t.factorTerm H hx η d s hd hins hres h7).2,
    (vertexLeft_cross_metric f t.factorTerm H hx η d s hins hres h7).1,
    (vertexLeft_cross_momenta f t.factorTerm H hx η d s hd hins hres h7).1, vertexLeftPref]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  simp only [vertexLeftNumMat, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p2.v95k] The pre-integrand of `T_{0,3} b` and of `T_{0} T_{0,3} b`** on
`vertexLeft`: any term with the
projection `.quark 2 1` and the single K-gluon term `(c, n̸, −k̸)` at `4`, in terms of the scalar
[R.15a.3.p3.h5zz17]. [R.15a.3.p3.h5zz14] without the membership hypotheses; the second term is
included, since a nested
term keeps the first projection ([RG.11.d7]). Here with any coefficient `x`
of `l̸_T` at the K-marked end (B133 (A)). -/
theorem vertexLeft_preIntegrandD_pair_lin (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC) (x : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) [(1, [Chain.Atom.vec (GE.cvec k)]), (x, [Chain.Atom.lT])]))]) :
    GE.preIntegrandD t H η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (vertexLeftS1 f t.factorTerm H η d c k
              (GE.photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i) *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) := by
  have hc : GE.openChain { t with pairProj := [] } = some [0, 2, 5, 7, 10] :=
    vertexLeft_openChain f _ rfl hpdf
  have hcut : GE.pairCuts (Γ := CtGraphs.vertexLeft f) [0, 2, 5, 7, 10] t.pairProj =
      some [(1, 4)] := by
    rw [hp, GE.pairCuts_singleton]
    rfl
  have hoff : GE.pairOnTargets (Γ := CtGraphs.vertexLeft f) [0, 2, 5, 7, 10] t.pairProj = false :=
    by
    rw [hp]; rfl
  have hl : ([0, 2, 5, 7, 10] : List (Fin 12)).getLast? = some 10 := rfl
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_not_pairOnTargets _ _ _ (GE.pairChain_of_pairCuts _ _ _ hc hcut)
      (vertexLeft_find_target f) hoff H η d]
  simp only [GE.preIntegrandPPN, hcut, hl, List.head?_cons, vertexLeftPref]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [show (![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7] : Fin 12 → Fin 12) 10 = 1 from rfl]
  rw [vertexLeft_chs f t.factorTerm H η _ hg]
  simp only [List.all_cons, List.all_nil, vertexLeft_labelsPaired_T1V_lin f t.factorTerm H η _ c k x
    hins hres h5 h7,
    Bool.and_true, if_true, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.sum_cons, List.sum_nil, add_zero]
  rw [vertexLeft_pairNestAmpD, vertexLeft_pairNestAmpD,
    vertexLeft_hard_T1V_lin f t.factorTerm H η d c k x hins hres h5 h7,
    vertexLeft_hard_T1V_momenta_lin f t.factorTerm H η d c k x hins hres h5 h7,
    vertexLeft_outer f t.factorTerm H η d .metric c _ hins hres,
    vertexLeft_outer f t.factorTerm H η d .momenta c _ hins hres]
  simp only [vertexLeftS1, Matrix.smul_apply, smul_eq_mul,
    show t.factorTerm.kin.Q = t.kin.Q from rfl, show t.factorTerm.kin.i = t.kin.i from rfl]
  ring

/-- **[R.15a.3.p2.v95k] The pre-integrand of `T_{0,3} b` and of `T_{0} T_{0,3} b`** on
`vertexLeft`: any term with the
projection `.quark 2 1` and the single K-gluon term `(c, n̸, −k̸)` at `4`, in terms of the scalar
[R.15a.3.p3.h5zz17]. [R.15a.3.p3.h5zz14] without the membership hypotheses; the second term is
included, since a nested
term keeps the first projection ([RG.11.d7]). -/
theorem vertexLeft_preIntegrandD_pair (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (hp : t.pairProj = [.quark 2 1]) (hpdf : t.kin.pdf = none)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t.factorTerm H 4 k)))]) :
    GE.preIntegrandD t H η d = vertexLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (vertexLeftS1 f t.factorTerm H η d c k
              (GE.photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i) *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) :=
  vertexLeft_preIntegrandD_pair_lin f t hp hpdf H η d c k (GE.ltCoeff t.factorTerm H.dir 4) hins hres h5 h7 hg

end DISFact
