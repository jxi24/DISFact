import DISFact.Assembly.UVStruckLoop
import DISFact.Assembly.UVStruckPre
import DISFact.Graphs.PairFlowAnti

/-!
# [R.15a.3.p3.s43]–[R.15a.3.p3.s46] The pre-integrands of the residue terms on the other three virtual cuts (B95)

`selfEnergyCutRight` (loop right of the cut) and the antiquark flow, loop left and right. As [R.15a.3.p3.s10]–[R.15a.3.p3.s17]
for `selfEnergyCutLeft`; the result is written with the common factor [R.15a.3.p3.s40] and the momenta of the half-edges
`6` (gluon) and `4` (loop quark), which run along the cut line from left to right on all four graphs.
-/

namespace DISFact

open CtGraphs

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s43]** The coupling and propagator factor of the loop: gluon coefficient `s`, quark denominator `D`. -/
noncomputable def struckFac (left : Bool) (q s D : ℂ) : ℂ :=
  s * (Complex.I * q) * (-Complex.I * q) *
    ((Chain.sideConj left Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 * (Chain.sideConj left Complex.I / D) *
      Chain.sideConj left Complex.I)

/-- **[R.15a.3.p3.s43]** With the Feynman-gauge gluon line this is [R.15a.3.p3.s40]. -/
theorem struckFac_eq (left : Bool) (q : ℂ) {Γ : CutGraph th.nf} (t : GE.Term Γ) (H : GE.HardSplit Γ) (hl : H.lsq = 0)
    (η : ℝ) (g b : Fin Γ.g.nH) :
    -2 * struckFac left q (Chain.sideConj left (-Complex.I) / Model.SM.feynmanDenom left (GE.sqD t H g) η)
        (Model.SM.feynmanDenom left (GE.sqD t H b) η) =
      struckDen left (q ^ 2) (t.propMom g H.loops) (t.propMom b H.loops) η := by
  have hd : ∀ p : LC, (LC.dot p p : ℝ) = 2 * p.plus * p.minus - ‖p.perp‖ ^ 2 := fun p => by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  have hD : ∀ h, Model.SM.feynmanDenom left (GE.sqD t H h) η =
      ((2 * (t.propMom h H.loops).plus * (t.propMom h H.loops).minus - ‖(t.propMom h H.loops).perp‖ ^ 2 : ℝ) : ℂ) +
        LF.sideSg left * (η * Complex.I) := fun h => by
    rw [← hd]
    cases left <;> simp [Model.SM.feynmanDenom, GE.sqD, hl, Chain.i0Sign, LF.sideSg]
  rw [struckFac, hD, hD, struckDen]
  generalize (((2 * (t.propMom g H.loops).plus * (t.propMom g H.loops).minus - ‖(t.propMom g H.loops).perp‖ ^ 2 : ℝ) : ℂ) +
    LF.sideSg left * (η * Complex.I)) = X
  generalize (((2 * (t.propMom b H.loops).plus * (t.propMom b H.loops).minus - ‖(t.propMom b H.loops).perp‖ ^ 2 : ℝ) : ℂ) +
    LF.sideSg left * (η * Complex.I)) = Y
  cases left
  · simp only [Chain.sideConj_right, LF.sideSg, Bool.false_eq_true, ite_false, Complex.star_def, map_neg, Complex.conj_I,
      neg_neg, div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination (32 * Real.pi ^ 2 * q ^ 2 * X⁻¹ * Y⁻¹ * Complex.I *
      (Complex.I ^ 4 - Complex.I ^ 2 + 1)) * Complex.I_sq
  · simp only [Chain.sideConj_left, LF.sideSg, ite_true, div_eq_mul_inv, mul_inv]
    push_cast
    linear_combination (-32 * Real.pi ^ 2 * q ^ 2 * X⁻¹ * Y⁻¹ * Complex.I *
      (Complex.I ^ 4 - Complex.I ^ 2 + 1)) * Complex.I_sq

/-- **[R.15a.3.p3.s43]** The label and coupling prefactor of [GE.E26] on the four graphs. -/
noncomputable def struckPref : ℂ := 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ))

/-- **[R.15a.3.p3.s43]** The two ends of a line with the same substitution: opposite slashed momenta and equal
denominators. -/
theorem slash_pair {Γ : CutGraph th.nf} (t : GE.Term Γ) (H : GE.HardSplit Γ) (hl : H.lsq = 0) {h h' : Fin Γ.g.nH}
    (hh : Γ.g.pair h = h') (hs : t.lsub h' = t.lsub h) :
    DiracModel4.γ (GE.cvec (t.propMom h' H.loops)) = -DiracModel4.γ (GE.cvec (t.propMom h H.loops)) ∧
      GE.sqD t H h' = GE.sqD t H h := by
  have e : t.propMom h' H.loops = GE.lcNeg (t.propMom h H.loops) := by
    rw [GE.Term.propMom, GE.Term.propMom, hs, ← hh, GE.lineMomentum_pair_neg]
  constructor
  · rw [e]
    generalize t.propMom h H.loops = p
    have h1 := slash_components (GE.lcNeg p)
    have h2 := slash_components p
    rw [h1, h2]
    simp only [GE.lcNeg, PiLp.neg_apply, Complex.ofReal_neg]
    module
  · simp only [GE.sqD, hl, e]
    simp [LC.dot, GE.lcNeg]

/-- **[R.15a.3.p3.s44]** `selfEnergyCutRight` is a struck-line graph. -/
theorem CtGraphs.selfEnergyCutRight_struckGraph {nf : ℕ} (f : Fin nf) :
    GE.StruckGraph (selfEnergyCutRight f) f 0 3 4 1 2 (2 : Fin 12) (4 : Fin 12) (7 : Fin 12) (6 : Fin 12) (0 : Fin 12) (10 : Fin 12) := by
  have hD : (selfEnergyCutRight f).IsDIS := by
    have h := selfEnergyCutRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  refine
  { legs :=
      { wf := hD.wf
        hpq := by change (3 : Fin 5) ≠ 4; decide
        Vp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        Vq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        fa := rfl
        ap := by change (1 : Fin 5) ≠ 3; decide
        aq := by change (1 : Fin 5) ≠ 4; decide
        cp := by change (2 : Fin 5) ≠ 3; decide
        cq := by change (2 : Fin 5) ≠ 4; decide
        ka := by simp
        kc := by simp }
    nodup := by change ([0, 3, 4, 1, 2] : List (Fin 5)).Nodup; decide
    cover := by change ∀ w : Fin 5, w = 0 ∨ w = 3 ∨ w = 4 ∨ w = 1 ∨ w = 2; decide
    uniq := ?_
    lines := by intro h; fin_cases h <;> simp
    kT := rfl, kx := rfl, ky := rfl, ax := rfl, cy := rfl, fl := rfl, lT := rfl, lx := rfl, fr := rfl, ry := rfl
    rT := rfl }
  all_goals
    intro h h'
    fin_cases h <;> fin_cases h' <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.s44]** The gluon line, the quark chain, the target vertex and the cut line of `selfEnergyCutRight`. -/
theorem struckRight_shape (f : Fin th.nf) :
    (GE.innerGluonReps (Γ := selfEnergyCutRight f) = [6] ∧ GE.tgtGluonReps (Γ := selfEnergyCutRight f) = []) ∧
    (∀ t : GE.Term (selfEnergyCutRight f), t.pairProj = [] → t.kin.pdf = none → GE.openChain t = some [0, 2, 4, 7, 10]) ∧
    ((List.finRange (selfEnergyCutRight f).g.nV).find? (fun v => (selfEnergyCutRight f).g.kind v == .target) = some 0) ∧
    GE.cutReps (Γ := selfEnergyCutRight f) = [2] := by
  refine ⟨⟨?_, ?_⟩, fun t hp hpdf => ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps, List.finRange_succ, FieldKind.dual]
  · simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps, List.finRange_succ, FieldKind.dual]
  · simp (config := {decide := true}) [GE.openChain, GE.hList, GE.walkQuark, GE.nextQuark,
      GE.findField, List.finRange_succ, List.find?, List.filter, hp, hpdf, FieldKind.dual]
  · simp (config := {decide := true}) [List.finRange_succ]
  · simp (config := {decide := true}) [GE.cutReps, GE.Canon.isCut, List.finRange_succ, FieldKind.dual]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s44]** The chain with the metric gluon term, metric photon mode. -/
theorem struckRight_chain_metric (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f))
    (H : GE.HardSplit (selfEnergyCutRight f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))]) =
        (struckFac false (t.kin.charge f : ℂ) s (Model.SM.feynmanDenom false (GE.sqD t H 4) η) * (2 - d) ^ 2) •
          DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) ∧
      GE.pairHardLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
    rw [← hY, GE.flatMatD_nest_metric H hx]
    refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec (t.propMom 6 H.loops))) ?_
    simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s44]** As above, momenta photon mode. -/
theorem struckRight_chain_momenta (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f))
    (H : GE.HardSplit (selfEnergyCutRight f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))]) =
        (struckFac false (t.kin.charge f : ℂ) s (Model.SM.feynmanDenom false (GE.sqD t H 4) η) * (2 - d)) •
          (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) *
            DiracModel4.γ (GE.cvec t.kin.projectorP)) ∧
      GE.pairHardLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
    rw [← hY, GE.flatMatD_nest_momenta H hx]
    refine congrArg (fun z : ℂ => z • (DiracModel4.γ (GE.cvec t.kin.projectorP) *
      DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP))) ?_
    simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

/-- **[R.15a.3.p3.s44]** The gluon line in Feynman gauge. -/
theorem struckRight_gluonTermsD (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f)) (H : GE.HardSplit (selfEnergyCutRight f)) (η : ℝ)
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    ∃ e : GE.GEnd, GE.gluonTermsD t H η 6 =
      [(Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t H 6) η, .label, .label), (0, e, e)] := by
  have h9' : t.gnum ((selfEnergyCutRight f).g.pair 6) = .feynman := h9
  have hc : GE.Canon.isCut (selfEnergyCutRight f) 6 = false := rfl
  refine ⟨.lin (GE.momLine t H 6 (t.propMom 6 H.loops)), ?_⟩
  simp only [GE.gluonTermsD, hc, h6, h9', hξ, Chain.sideConj]
  simp

/-- **[R.15a.3.p3.s44]** The prefactor of [GE.E26] on `selfEnergyCutRight`. -/
theorem struckRight_pref (f : Fin th.nf) :
    1 / ((Nat.factorial (selfEnergyCutRight f).g.nV : ℂ) * (Nat.factorial (selfEnergyCutRight f).g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ GE.closedFermionLoops (Γ := selfEnergyCutRight f) = struckPref := by
  rw [(selfEnergyCutRight_struckGraph f).closedFermionLoops_eq_zero, pow_zero, mul_one, struckPref]

/-- **[R.15a.3.p3.s44] The pre-integrand of `t'`** (no pair projection) at `d = 4` on `selfEnergyCutRight`. -/
theorem struckRight_pre_none (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (selfEnergyCutRight f))
    (hx : H.extra = true) (hl : H.lsq = 0) (η : ℝ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.factorTerm.kin.gaugeParam = 1) :
    GE.preIntegrandD t H η 4 = struckPref *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (selfEnergyCutRight f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η •
            struckBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i)
              (DiracModel4.γ (GE.cvec t.factorTerm.kin.projectorP)) (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
            (GE.spin4 ((selfEnergyCutRight f).g.field 1) (σ 1).1) (GE.spin4 ((selfEnergyCutRight f).g.field 0) (σ 0).1) := by
  obtain ⟨⟨r1, r2⟩, hch, hft, -⟩ := struckRight_shape f
  obtain ⟨e, hg⟩ := struckRight_gluonTermsD f t.factorTerm H η h6 h9 hξ
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η 4 pm [0, 2, 4, 7, 10] μT =
      GE.flatMatD H 4 (GE.chainLineD t.factorTerm H η pm [0, 2, 4, 7, 10]
        [(6, (Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t.factorTerm H 6) η,
          .label, .label))]) := by
    intro pm μT
    unfold GE.chainMatTD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.chainLineD t.factorTerm H η pm [0, 2, 4, 7, 10] [(6, ((0 : ℂ), x))] =
      GE.fsmul 0 ((GE.chainElemsD t.factorTerm H η pm [0, 2, 4, 7, 10] [(6, ((0 : ℂ), x))]).foldr
        GE.fmul GE.fone) from fun x => by simp [GE.chainLineD]]
    exact GE.flatMatD_append_fsmul_zero H 4 _ _
  have hpt : ([0, 2, 4, 7, 10] : List (Fin 12)).getLast? = some 10 := rfl
  have hF := struckFac_eq false (t.kin.charge f : ℂ) t.factorTerm H hl η 6 4
  unfold GE.preIntegrandD
  rw [hch t hp hpdf, hft, ite_eq_right (by simp [hpdf]), ← struckRight_pref f]
  simp only [List.head?_cons, hpt, hM,
    (struckRight_chain_metric f t.factorTerm H hx η 4 _ hins hres).1,
    (struckRight_chain_momenta f t.factorTerm H hx η 4 _ hins hres).1]
  rw [← hF]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 10 = 1 from rfl]
  simp only [struckBorn_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.mul_neg,
    Matrix.neg_mul]
  change _ = _ * (_ * _ + _ * _)
  dsimp only [GE.Term.factorTerm]
  ring

/-- **[R.15a.3.p3.s44] The pre-integrand of `T_{0} t'`** at `d = 4` on `selfEnergyCutRight`. -/
theorem struckRight_pre_target (f : Fin th.nf) (t : GE.Term (selfEnergyCutRight f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (selfEnergyCutRight f))
    (hx : H.extra = true) (hl : H.lsq = 0) (η : ℝ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (2 : Fin 12) (7 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.factorTerm.kin.gaugeParam = 1) :
    GE.preIntegrandD t H η 4 = struckPref *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (selfEnergyCutRight f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
            Matrix.trace (struckBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
                t.factorTerm.kin.i) (DiracModel4.γ (GE.cvec t.factorTerm.kin.projectorP))
                (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
              ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
            ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))
              (GE.spin4 ((selfEnergyCutRight f).g.field 1) (σ 1).1) (GE.spin4 ((selfEnergyCutRight f).g.field 0) (σ 0).1)) := by
  obtain ⟨⟨r1, r2⟩, hch, hft, -⟩ := struckRight_shape f
  obtain ⟨e, hg⟩ := struckRight_gluonTermsD f t.factorTerm H η h6 h9 hξ
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η 4 pm [0, 2, 4, 7, 10] μT =
      GE.flatMatD H 4 (GE.pairHardLineD t.factorTerm H η pm [0, 2, 4, 7, 10]
        [(6, (Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t.factorTerm H 6) η,
          .label, .label))]) := by
    intro pm μT
    unfold GE.pairHardMatD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.pairHardLineD t.factorTerm H η pm [0, 2, 4, 7, 10] [(6, ((0 : ℂ), x))] =
      GE.fsmul 0 ((((GE.chainElemsD t.factorTerm H η pm [0, 2, 4, 7, 10]
        [(6, ((0 : ℂ), x))]).drop 1).dropLast).foldr GE.fmul GE.fone) from
          fun x => by simp [GE.pairHardLineD]]
    exact GE.flatMatD_append_fsmul_zero H 4 _ _
  have hc : GE.openChain { t with pairProj := [] } = some [0, 2, 4, 7, 10] := hch _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := selfEnergyCutRight f) [0, 2, 4, 7, 10] [.quark 0 1] = true := rfl
  have hpc : GE.pairChain t = some [0, 2, 4, 7, 10] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon,
      Bool.true_or]
  have h1 : (selfEnergyCutRight f).g.pair 1 = 10 := rfl
  have h0 : (selfEnergyCutRight f).g.pair 0 = 3 := rfl
  have hout : GE.quarkLineMat t H.loops η 10 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t H.loops η 0 = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
    simp (config := {decide := true}) [GE.quarkLineMat, hins, hres, GE.struckRules]
  have hS : ∀ (μT : Fin (selfEnergyCutRight f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 10 u) 3 v) (.quark 0 1) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 1) (μT 0) := fun μT M => by
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 0 1
      (by rw [h1, h0]; simp) (by rw [h1]; simp) (by rw [h0]; simp) (by rw [h1]; simp)
      (by rw [h0]; simp)
    rw [h1, h0, hout] at hs
    exact hs
  have hpt : ([0, 2, 4, 7, 10] : List (Fin 12)).getLast? = some 10 := rfl
  have hF := struckFac_eq false (t.kin.charge f : ℂ) t.factorTerm H hl η 6 4
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc hft (hp ▸ hon) H η 4,
    GE.preIntegrandPPT_of_not_antiquark _ _ _ _ _ _ 0 1 hp (fun _ h => by cases h), ← struckRight_pref f]
  simp only [List.head?_cons, hpt]
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 0 = 3 from rfl]
  simp only [hS, hM,
    (struckRight_chain_metric f t.factorTerm H hx η 4 _ hins hres).2,
    (struckRight_chain_momenta f t.factorTerm H hx η 4 _ hins hres).2,
    (struckRight_chain_metric f t.factorTerm H hx η 4 _ hins hres).1,
    (struckRight_chain_momenta f t.factorTerm H hx η 4 _ hins hres).1]
  rw [← hF]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  simp only [struckBorn_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  dsimp only [GE.Term.factorTerm]
  ring

/-- **[R.15a.3.p3.s45]** `antiSelfEnergyCutLeft` is a struck-line graph. -/
theorem CtGraphs.antiSelfEnergyCutLeft_struckGraph {nf : ℕ} (f : Fin nf) :
    GE.StruckGraph (antiSelfEnergyCutLeft f) f 0 4 3 2 1 (11 : Fin 12) (8 : Fin 12) (5 : Fin 12) (9 : Fin 12) (1 : Fin 12) (3 : Fin 12) := by
  have hD : (antiSelfEnergyCutLeft f).IsDIS := by
    have h := antiSelfEnergyCutLeft_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  refine
  { legs :=
      { wf := hD.wf
        hpq := by change (4 : Fin 5) ≠ 3; decide
        Vp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        Vq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        fa := rfl
        ap := by change (2 : Fin 5) ≠ 4; decide
        aq := by change (2 : Fin 5) ≠ 3; decide
        cp := by change (1 : Fin 5) ≠ 4; decide
        cq := by change (1 : Fin 5) ≠ 3; decide
        ka := by simp
        kc := by simp }
    nodup := by change ([0, 4, 3, 2, 1] : List (Fin 5)).Nodup; decide
    cover := by change ∀ w : Fin 5, w = 0 ∨ w = 4 ∨ w = 3 ∨ w = 2 ∨ w = 1; decide
    uniq := ?_
    lines := by intro h; fin_cases h <;> simp
    kT := rfl, kx := rfl, ky := rfl, ax := rfl, cy := rfl, fl := rfl, lT := rfl, lx := rfl, fr := rfl, ry := rfl
    rT := rfl }
  all_goals
    intro h h'
    fin_cases h <;> fin_cases h' <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.s45]** The gluon line, the quark chain, the target vertex and the cut line of `antiSelfEnergyCutLeft`. -/
theorem struckAntiLeft_shape (f : Fin th.nf) :
    (GE.innerGluonReps (Γ := antiSelfEnergyCutLeft f) = [6] ∧ GE.tgtGluonReps (Γ := antiSelfEnergyCutLeft f) = []) ∧
    (∀ t : GE.Term (antiSelfEnergyCutLeft f), t.pairProj = [] → t.kin.pdf = none → GE.openChain t = some [1, 11, 8, 5, 3]) ∧
    ((List.finRange (antiSelfEnergyCutLeft f).g.nV).find? (fun v => (antiSelfEnergyCutLeft f).g.kind v == .target) = some 0) ∧
    GE.cutReps (Γ := antiSelfEnergyCutLeft f) = [7] := by
  refine ⟨⟨?_, ?_⟩, fun t hp hpdf => ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps, List.finRange_succ, FieldKind.dual]
  · simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps, List.finRange_succ, FieldKind.dual]
  · simp (config := {decide := true}) [GE.openChain, GE.hList, GE.walkQuark, GE.nextQuark,
      GE.findField, List.finRange_succ, List.find?, List.filter, hp, hpdf, FieldKind.dual]
  · simp (config := {decide := true}) [List.finRange_succ]
  · simp (config := {decide := true}) [GE.cutReps, GE.Canon.isCut, List.finRange_succ, FieldKind.dual]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s45]** The chain with the metric gluon term, metric photon mode. -/
theorem struckAntiLeft_chain_metric (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f))
    (H : GE.HardSplit (antiSelfEnergyCutLeft f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))]) =
        (-struckFac true (t.kin.charge f : ℂ) s (Model.SM.feynmanDenom true (GE.sqD t H 8) η) * (2 - d) ^ 2) •
          DiracModel4.γ (GE.cvec (t.propMom 9 H.loops)) ∧
      GE.pairHardLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
    rw [← hY, GE.flatMatD_nest_metric H hx]
    refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec (t.propMom 9 H.loops))) ?_
    simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s45]** As above, momenta photon mode. -/
theorem struckAntiLeft_chain_momenta (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f))
    (H : GE.HardSplit (antiSelfEnergyCutLeft f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))]) =
        (-struckFac true (t.kin.charge f : ℂ) s (Model.SM.feynmanDenom true (GE.sqD t H 8) η) * (2 - d)) •
          (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 9 H.loops)) *
            DiracModel4.γ (GE.cvec t.kin.projectorP)) ∧
      GE.pairHardLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
    rw [← hY, GE.flatMatD_nest_momenta H hx]
    refine congrArg (fun z : ℂ => z • (DiracModel4.γ (GE.cvec t.kin.projectorP) *
      DiracModel4.γ (GE.cvec (t.propMom 9 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP))) ?_
    simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

/-- **[R.15a.3.p3.s45]** The gluon line in Feynman gauge. -/
theorem struckAntiLeft_gluonTermsD (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f)) (H : GE.HardSplit (antiSelfEnergyCutLeft f)) (η : ℝ)
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    ∃ e : GE.GEnd, GE.gluonTermsD t H η 6 =
      [(Chain.sideConj true (-Complex.I) / Model.SM.feynmanDenom true (GE.sqD t H 6) η, .label, .label), (0, e, e)] := by
  have h9' : t.gnum ((antiSelfEnergyCutLeft f).g.pair 6) = .feynman := h9
  have hc : GE.Canon.isCut (antiSelfEnergyCutLeft f) 6 = false := rfl
  refine ⟨.lin (GE.momLine t H 6 (t.propMom 6 H.loops)), ?_⟩
  simp only [GE.gluonTermsD, hc, h6, h9', hξ, Chain.sideConj]
  simp

/-- **[R.15a.3.p3.s45]** The prefactor of [GE.E26] on `antiSelfEnergyCutLeft`. -/
theorem struckAntiLeft_pref (f : Fin th.nf) :
    1 / ((Nat.factorial (antiSelfEnergyCutLeft f).g.nV : ℂ) * (Nat.factorial (antiSelfEnergyCutLeft f).g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ GE.closedFermionLoops (Γ := antiSelfEnergyCutLeft f) = struckPref := by
  rw [(antiSelfEnergyCutLeft_struckGraph f).closedFermionLoops_eq_zero, pow_zero, mul_one, struckPref]

/-- **[R.15a.3.p3.s45] The pre-integrand of `t'`** (no pair projection) at `d = 4` on `antiSelfEnergyCutLeft`. -/
theorem struckAntiLeft_pre_none (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (antiSelfEnergyCutLeft f))
    (hx : H.extra = true) (hl : H.lsq = 0) (η : ℝ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12))
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.factorTerm.kin.gaugeParam = 1)
    (h8 : t.lsub 8 = t.lsub 4) (h9' : t.lsub 9 = t.lsub 6) :
    GE.preIntegrandD t H η 4 = struckPref *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (antiSelfEnergyCutLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η •
            struckBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i)
              (DiracModel4.γ (GE.cvec t.factorTerm.kin.projectorP)) (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
            (GE.spin4 ((antiSelfEnergyCutLeft f).g.field 0) (σ 0).1) (GE.spin4 ((antiSelfEnergyCutLeft f).g.field 1) (σ 1).1) := by
  obtain ⟨⟨r1, r2⟩, hch, hft, -⟩ := struckAntiLeft_shape f
  obtain ⟨e, hg⟩ := struckAntiLeft_gluonTermsD f t.factorTerm H η h6 h9 hξ
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η 4 pm [1, 11, 8, 5, 3] μT =
      GE.flatMatD H 4 (GE.chainLineD t.factorTerm H η pm [1, 11, 8, 5, 3]
        [(6, (Chain.sideConj true (-Complex.I) / Model.SM.feynmanDenom true (GE.sqD t.factorTerm H 6) η,
          .label, .label))]) := by
    intro pm μT
    unfold GE.chainMatTD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.chainLineD t.factorTerm H η pm [1, 11, 8, 5, 3] [(6, ((0 : ℂ), x))] =
      GE.fsmul 0 ((GE.chainElemsD t.factorTerm H η pm [1, 11, 8, 5, 3] [(6, ((0 : ℂ), x))]).foldr
        GE.fmul GE.fone) from fun x => by simp [GE.chainLineD]]
    exact GE.flatMatD_append_fsmul_zero H 4 _ _
  have hpt : ([1, 11, 8, 5, 3] : List (Fin 12)).getLast? = some 3 := rfl
  have hF := struckFac_eq true (t.kin.charge f : ℂ) t.factorTerm H hl η 6 4
  unfold GE.preIntegrandD
  rw [hch t hp hpdf, hft, ite_eq_right (by simp [hpdf]), ← struckAntiLeft_pref f]
  simp only [List.head?_cons, hpt, hM,
    (struckAntiLeft_chain_metric f t.factorTerm H hx η 4 _ hins hres).1,
    (struckAntiLeft_chain_momenta f t.factorTerm H hx η 4 _ hins hres).1]
  rw [← hF]
  rw [(slash_pair t.factorTerm H hl (h := (6 : Fin 12)) (h' := (9 : Fin 12)) rfl h9').1,
    (slash_pair t.factorTerm H hl (h := (4 : Fin 12)) (h' := (8 : Fin 12)) rfl h8).2]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 3 = 0 from rfl]
  simp only [struckBorn_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.mul_neg,
    Matrix.neg_mul]
  change _ = _ * (_ * _ + _ * _)
  dsimp only [GE.Term.factorTerm]
  ring

/-- **[R.15a.3.p3.s45] The pre-integrand of `T_{0} t'`** at `d = 4` on `antiSelfEnergyCutLeft`. -/
theorem struckAntiLeft_pre_target (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutLeft f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (antiSelfEnergyCutLeft f))
    (hx : H.extra = true) (hl : H.lsq = 0) (η : ℝ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (11 : Fin 12) (5 : Fin 12) (8 : Fin 12) (9 : Fin 12))
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.factorTerm.kin.gaugeParam = 1)
    (h8 : t.lsub 8 = t.lsub 4) (h9' : t.lsub 9 = t.lsub 6) :
    GE.preIntegrandD t H η 4 = struckPref *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (antiSelfEnergyCutLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (struckDen true ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
            Matrix.trace (struckBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
                t.factorTerm.kin.i) (DiracModel4.γ (GE.cvec t.factorTerm.kin.projectorP))
                (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
              ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
            ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))
              (GE.spin4 ((antiSelfEnergyCutLeft f).g.field 0) (σ 0).1) (GE.spin4 ((antiSelfEnergyCutLeft f).g.field 1) (σ 1).1)) := by
  obtain ⟨⟨r1, r2⟩, hch, hft, -⟩ := struckAntiLeft_shape f
  obtain ⟨e, hg⟩ := struckAntiLeft_gluonTermsD f t.factorTerm H η h6 h9 hξ
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η 4 pm [1, 11, 8, 5, 3] μT =
      GE.flatMatD H 4 (GE.pairHardLineD t.factorTerm H η pm [1, 11, 8, 5, 3]
        [(6, (Chain.sideConj true (-Complex.I) / Model.SM.feynmanDenom true (GE.sqD t.factorTerm H 6) η,
          .label, .label))]) := by
    intro pm μT
    unfold GE.pairHardMatD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.pairHardLineD t.factorTerm H η pm [1, 11, 8, 5, 3] [(6, ((0 : ℂ), x))] =
      GE.fsmul 0 ((((GE.chainElemsD t.factorTerm H η pm [1, 11, 8, 5, 3]
        [(6, ((0 : ℂ), x))]).drop 1).dropLast).foldr GE.fmul GE.fone) from
          fun x => by simp [GE.pairHardLineD]]
    exact GE.flatMatD_append_fsmul_zero H 4 _ _
  have hc : GE.openChain { t with pairProj := [] } = some [1, 11, 8, 5, 3] := hch _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := antiSelfEnergyCutLeft f) [1, 11, 8, 5, 3] [.quark 0 1] = true := rfl
  have hpc : GE.pairChain t = some [1, 11, 8, 5, 3] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon,
      Bool.true_or]
  have h1 : (antiSelfEnergyCutLeft f).g.pair 1 = 10 := rfl
  have h0 : (antiSelfEnergyCutLeft f).g.pair 0 = 3 := rfl
  have hout : GE.quarkLineMat t H.loops η 3 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t H.loops η 1 = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
    simp (config := {decide := true}) [GE.quarkLineMat, hins, hres, GE.struckRules]
  have hS : ∀ (μT : Fin (antiSelfEnergyCutLeft f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 3 u) 10 v) (.quark 1 0) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 0) (μT 1) := fun μT M => by
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 1 0
      (by rw [h1, h0]; simp) (by rw [h0]; simp) (by rw [h1]; simp) (by rw [h0]; simp)
      (by rw [h1]; simp)
    rw [h1, h0, hout] at hs
    exact hs
  have hpt : ([1, 11, 8, 5, 3] : List (Fin 12)).getLast? = some 3 := rfl
  have hF := struckFac_eq true (t.kin.charge f : ℂ) t.factorTerm H hl η 6 4
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc hft (hp ▸ hon) H η 4,
    GE.preIntegrandPPT_of_antiquark _ _ _ _ _ _ 0 1 f hp rfl, ← struckAntiLeft_pref f]
  simp only [List.head?_cons, hpt]
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 1 = 10 from rfl]
  simp only [hS, hM,
    (struckAntiLeft_chain_metric f t.factorTerm H hx η 4 _ hins hres).2,
    (struckAntiLeft_chain_momenta f t.factorTerm H hx η 4 _ hins hres).2,
    (struckAntiLeft_chain_metric f t.factorTerm H hx η 4 _ hins hres).1,
    (struckAntiLeft_chain_momenta f t.factorTerm H hx η 4 _ hins hres).1]
  rw [← hF]
  rw [(slash_pair t.factorTerm H hl (h := (6 : Fin 12)) (h' := (9 : Fin 12)) rfl h9').1,
    (slash_pair t.factorTerm H hl (h := (4 : Fin 12)) (h' := (8 : Fin 12)) rfl h8).2]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  simp only [struckBorn_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  dsimp only [GE.Term.factorTerm]
  ring

/-- **[R.15a.3.p3.s46]** `antiSelfEnergyCutRight` is a struck-line graph. -/
theorem CtGraphs.antiSelfEnergyCutRight_struckGraph {nf : ℕ} (f : Fin nf) :
    GE.StruckGraph (antiSelfEnergyCutRight f) f 0 4 3 2 1 (11 : Fin 12) (8 : Fin 12) (5 : Fin 12) (9 : Fin 12) (1 : Fin 12) (3 : Fin 12) := by
  have hD : (antiSelfEnergyCutRight f).IsDIS := by
    have h := antiSelfEnergyCutRight_mem_disGraphs f
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    exact h.1
  refine
  { legs :=
      { wf := hD.wf
        hpq := by change (4 : Fin 5) ≠ 3; decide
        Vp := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        Vq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        fa := rfl
        ap := by change (2 : Fin 5) ≠ 4; decide
        aq := by change (2 : Fin 5) ≠ 3; decide
        cp := by change (1 : Fin 5) ≠ 4; decide
        cq := by change (1 : Fin 5) ≠ 3; decide
        ka := by simp
        kc := by simp }
    nodup := by change ([0, 4, 3, 2, 1] : List (Fin 5)).Nodup; decide
    cover := by change ∀ w : Fin 5, w = 0 ∨ w = 4 ∨ w = 3 ∨ w = 2 ∨ w = 1; decide
    uniq := ?_
    lines := by intro h; fin_cases h <;> simp
    kT := rfl, kx := rfl, ky := rfl, ax := rfl, cy := rfl, fl := rfl, lT := rfl, lx := rfl, fr := rfl, ry := rfl
    rT := rfl }
  all_goals
    intro h h'
    fin_cases h <;> fin_cases h' <;> simp [FieldKind.dual]

/-- **[R.15a.3.p3.s46]** The gluon line, the quark chain, the target vertex and the cut line of `antiSelfEnergyCutRight`. -/
theorem struckAntiRight_shape (f : Fin th.nf) :
    (GE.innerGluonReps (Γ := antiSelfEnergyCutRight f) = [6] ∧ GE.tgtGluonReps (Γ := antiSelfEnergyCutRight f) = []) ∧
    (∀ t : GE.Term (antiSelfEnergyCutRight f), t.pairProj = [] → t.kin.pdf = none → GE.openChain t = some [1, 11, 8, 5, 3]) ∧
    ((List.finRange (antiSelfEnergyCutRight f).g.nV).find? (fun v => (antiSelfEnergyCutRight f).g.kind v == .target) = some 0) ∧
    GE.cutReps (Γ := antiSelfEnergyCutRight f) = [2] := by
  refine ⟨⟨?_, ?_⟩, fun t hp hpdf => ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps, List.finRange_succ, FieldKind.dual]
  · simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps, List.finRange_succ, FieldKind.dual]
  · simp (config := {decide := true}) [GE.openChain, GE.hList, GE.walkQuark, GE.nextQuark,
      GE.findField, List.finRange_succ, List.find?, List.filter, hp, hpdf, FieldKind.dual]
  · simp (config := {decide := true}) [List.finRange_succ]
  · simp (config := {decide := true}) [GE.cutReps, GE.Canon.isCut, List.finRange_succ, FieldKind.dual]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s46]** The chain with the metric gluon term, metric photon mode. -/
theorem struckAntiRight_chain_metric (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f))
    (H : GE.HardSplit (antiSelfEnergyCutRight f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))]) =
        (-struckFac false (t.kin.charge f : ℂ) s (Model.SM.feynmanDenom false (GE.sqD t H 8) η) * (2 - d) ^ 2) •
          DiracModel4.γ (GE.cvec (t.propMom 9 H.loops)) ∧
      GE.pairHardLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [1, 11, 8, 5, 3] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
    rw [← hY, GE.flatMatD_nest_metric H hx]
    refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec (t.propMom 9 H.loops))) ?_
    simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s46]** As above, momenta photon mode. -/
theorem struckAntiRight_chain_momenta (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f))
    (H : GE.HardSplit (antiSelfEnergyCutRight f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))]) =
        (-struckFac false (t.kin.charge f : ℂ) s (Model.SM.feynmanDenom false (GE.sqD t H 8) η) * (2 - d)) •
          (DiracModel4.γ (GE.cvec t.kin.projectorP) * DiracModel4.γ (GE.cvec (t.propMom 9 H.loops)) *
            DiracModel4.γ (GE.cvec t.kin.projectorP)) ∧
      GE.pairHardLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [1, 11, 8, 5, 3] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat] at hY
    rw [← hY, GE.flatMatD_nest_momenta H hx]
    refine congrArg (fun z : ℂ => z • (DiracModel4.γ (GE.cvec t.kin.projectorP) *
      DiracModel4.γ (GE.cvec (t.propMom 9 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP))) ?_
    simp only [struckFac, Chain.sideConj_left, Chain.sideConj_right, Complex.star_def, Complex.conj_I]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?, FieldKind.dual,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj, map_ofNat]

/-- **[R.15a.3.p3.s46]** The gluon line in Feynman gauge. -/
theorem struckAntiRight_gluonTermsD (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f)) (H : GE.HardSplit (antiSelfEnergyCutRight f)) (η : ℝ)
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    ∃ e : GE.GEnd, GE.gluonTermsD t H η 6 =
      [(Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t H 6) η, .label, .label), (0, e, e)] := by
  have h9' : t.gnum ((antiSelfEnergyCutRight f).g.pair 6) = .feynman := h9
  have hc : GE.Canon.isCut (antiSelfEnergyCutRight f) 6 = false := rfl
  refine ⟨.lin (GE.momLine t H 6 (t.propMom 6 H.loops)), ?_⟩
  simp only [GE.gluonTermsD, hc, h6, h9', hξ, Chain.sideConj]
  simp

/-- **[R.15a.3.p3.s46]** The prefactor of [GE.E26] on `antiSelfEnergyCutRight`. -/
theorem struckAntiRight_pref (f : Fin th.nf) :
    1 / ((Nat.factorial (antiSelfEnergyCutRight f).g.nV : ℂ) * (Nat.factorial (antiSelfEnergyCutRight f).g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ GE.closedFermionLoops (Γ := antiSelfEnergyCutRight f) = struckPref := by
  rw [(antiSelfEnergyCutRight_struckGraph f).closedFermionLoops_eq_zero, pow_zero, mul_one, struckPref]

/-- **[R.15a.3.p3.s46] The pre-integrand of `t'`** (no pair projection) at `d = 4` on `antiSelfEnergyCutRight`. -/
theorem struckAntiRight_pre_none (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (antiSelfEnergyCutRight f))
    (hx : H.extra = true) (hl : H.lsq = 0) (η : ℝ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12))
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.factorTerm.kin.gaugeParam = 1)
    (h8 : t.lsub 8 = t.lsub 4) (h9' : t.lsub 9 = t.lsub 6) :
    GE.preIntegrandD t H η 4 = struckPref *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (antiSelfEnergyCutRight f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η •
            struckBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i)
              (DiracModel4.γ (GE.cvec t.factorTerm.kin.projectorP)) (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
            (GE.spin4 ((antiSelfEnergyCutRight f).g.field 0) (σ 0).1) (GE.spin4 ((antiSelfEnergyCutRight f).g.field 1) (σ 1).1) := by
  obtain ⟨⟨r1, r2⟩, hch, hft, -⟩ := struckAntiRight_shape f
  obtain ⟨e, hg⟩ := struckAntiRight_gluonTermsD f t.factorTerm H η h6 h9 hξ
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η 4 pm [1, 11, 8, 5, 3] μT =
      GE.flatMatD H 4 (GE.chainLineD t.factorTerm H η pm [1, 11, 8, 5, 3]
        [(6, (Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t.factorTerm H 6) η,
          .label, .label))]) := by
    intro pm μT
    unfold GE.chainMatTD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.chainLineD t.factorTerm H η pm [1, 11, 8, 5, 3] [(6, ((0 : ℂ), x))] =
      GE.fsmul 0 ((GE.chainElemsD t.factorTerm H η pm [1, 11, 8, 5, 3] [(6, ((0 : ℂ), x))]).foldr
        GE.fmul GE.fone) from fun x => by simp [GE.chainLineD]]
    exact GE.flatMatD_append_fsmul_zero H 4 _ _
  have hpt : ([1, 11, 8, 5, 3] : List (Fin 12)).getLast? = some 3 := rfl
  have hF := struckFac_eq false (t.kin.charge f : ℂ) t.factorTerm H hl η 6 4
  unfold GE.preIntegrandD
  rw [hch t hp hpdf, hft, ite_eq_right (by simp [hpdf]), ← struckAntiRight_pref f]
  simp only [List.head?_cons, hpt, hM,
    (struckAntiRight_chain_metric f t.factorTerm H hx η 4 _ hins hres).1,
    (struckAntiRight_chain_momenta f t.factorTerm H hx η 4 _ hins hres).1]
  rw [← hF]
  rw [(slash_pair t.factorTerm H hl (h := (6 : Fin 12)) (h' := (9 : Fin 12)) rfl h9').1,
    (slash_pair t.factorTerm H hl (h := (4 : Fin 12)) (h' := (8 : Fin 12)) rfl h8).2]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 3 = 0 from rfl]
  simp only [struckBorn_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply, Matrix.mul_neg,
    Matrix.neg_mul]
  change _ = _ * (_ * _ + _ * _)
  dsimp only [GE.Term.factorTerm]
  ring

/-- **[R.15a.3.p3.s46] The pre-integrand of `T_{0} t'`** at `d = 4` on `antiSelfEnergyCutRight`. -/
theorem struckAntiRight_pre_target (f : Fin th.nf) (t : GE.Term (antiSelfEnergyCutRight f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (antiSelfEnergyCutRight f))
    (hx : H.extra = true) (hl : H.lsq = 0) (η : ℝ) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (5 : Fin 12) (11 : Fin 12) (8 : Fin 12) (9 : Fin 12))
    (h6 : t.gnum 6 = .feynman) (h9 : t.gnum 9 = .feynman) (hξ : t.factorTerm.kin.gaugeParam = 1)
    (h8 : t.lsub 8 = t.lsub 4) (h9' : t.lsub 9 = t.lsub 6) :
    GE.preIntegrandD t H η 4 = struckPref *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (antiSelfEnergyCutRight f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          (struckDen false ((t.kin.charge f : ℂ) ^ 2) (t.factorTerm.propMom 6 H.loops) (t.factorTerm.propMom 4 H.loops) η *
            Matrix.trace (struckBorn (GE.photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
                t.factorTerm.kin.i) (DiracModel4.γ (GE.cvec t.factorTerm.kin.projectorP))
                (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
              ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
            ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))
              (GE.spin4 ((antiSelfEnergyCutRight f).g.field 0) (σ 0).1) (GE.spin4 ((antiSelfEnergyCutRight f).g.field 1) (σ 1).1)) := by
  obtain ⟨⟨r1, r2⟩, hch, hft, -⟩ := struckAntiRight_shape f
  obtain ⟨e, hg⟩ := struckAntiRight_gluonTermsD f t.factorTerm H η h6 h9 hξ
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η 4 pm [1, 11, 8, 5, 3] μT =
      GE.flatMatD H 4 (GE.pairHardLineD t.factorTerm H η pm [1, 11, 8, 5, 3]
        [(6, (Chain.sideConj false (-Complex.I) / Model.SM.feynmanDenom false (GE.sqD t.factorTerm H 6) η,
          .label, .label))]) := by
    intro pm μT
    unfold GE.pairHardMatD
    rw [r1, r2]
    simp only [List.map_cons, List.map_nil, hg, List.sections, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [show ∀ x, GE.pairHardLineD t.factorTerm H η pm [1, 11, 8, 5, 3] [(6, ((0 : ℂ), x))] =
      GE.fsmul 0 ((((GE.chainElemsD t.factorTerm H η pm [1, 11, 8, 5, 3]
        [(6, ((0 : ℂ), x))]).drop 1).dropLast).foldr GE.fmul GE.fone) from
          fun x => by simp [GE.pairHardLineD]]
    exact GE.flatMatD_append_fsmul_zero H 4 _ _
  have hc : GE.openChain { t with pairProj := [] } = some [1, 11, 8, 5, 3] := hch _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := antiSelfEnergyCutRight f) [1, 11, 8, 5, 3] [.quark 0 1] = true := rfl
  have hpc : GE.pairChain t = some [1, 11, 8, 5, 3] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon,
      Bool.true_or]
  have h1 : (antiSelfEnergyCutRight f).g.pair 1 = 10 := rfl
  have h0 : (antiSelfEnergyCutRight f).g.pair 0 = 3 := rfl
  have hout : GE.quarkLineMat t H.loops η 3 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t H.loops η 1 = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
    simp (config := {decide := true}) [GE.quarkLineMat, hins, hres, GE.struckRules]
  have hS : ∀ (μT : Fin (antiSelfEnergyCutRight f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 3 u) 10 v) (.quark 1 0) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 0) (μT 1) := fun μT M => by
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 1 0
      (by rw [h1, h0]; simp) (by rw [h0]; simp) (by rw [h1]; simp) (by rw [h0]; simp)
      (by rw [h1]; simp)
    rw [h1, h0, hout] at hs
    exact hs
  have hpt : ([1, 11, 8, 5, 3] : List (Fin 12)).getLast? = some 3 := rfl
  have hF := struckFac_eq false (t.kin.charge f : ℂ) t.factorTerm H hl η 6 4
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc hft (hp ▸ hon) H η 4,
    GE.preIntegrandPPT_of_antiquark _ _ _ _ _ _ 0 1 f hp rfl, ← struckAntiRight_pref f]
  simp only [List.head?_cons, hpt]
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 1 = 10 from rfl]
  simp only [hS, hM,
    (struckAntiRight_chain_metric f t.factorTerm H hx η 4 _ hins hres).2,
    (struckAntiRight_chain_momenta f t.factorTerm H hx η 4 _ hins hres).2,
    (struckAntiRight_chain_metric f t.factorTerm H hx η 4 _ hins hres).1,
    (struckAntiRight_chain_momenta f t.factorTerm H hx η 4 _ hins hres).1]
  rw [← hF]
  rw [(slash_pair t.factorTerm H hl (h := (6 : Fin 12)) (h' := (9 : Fin 12)) rfl h9').1,
    (slash_pair t.factorTerm H hl (h := (4 : Fin 12)) (h' := (8 : Fin 12)) rfl h8).2]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  simp only [struckBorn_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  dsimp only [GE.Term.factorTerm]
  ring

end DISFact
