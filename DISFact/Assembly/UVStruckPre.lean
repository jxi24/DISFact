import DISFact.Assembly.UVCancelVertexLeftFourVal
import DISFact.Assembly.UVClassify
import DISFact.Assembly.WitnessStruckTarget

/-!
# [R.15a.3.p3.s10]–[R.15a.3.p3.s17] Pre-integrands of the residue terms on `selfEnergyCutLeft` (B95)

[GE.E26] in the scheme `H.extra = true` for a term with the residue rules [GE.E27s], without pair projection (`t'`)
and with the projection on the target lines (`T_{0} t'`). Feynman gauge.
-/

namespace DISFact

open Chain

variable {nf : ℕ} {th : QCDTheory}

namespace CtGraphs

/-- **[R.15a.3.p3.s10]** `selfEnergyCutLeft` is a struck-line graph [P5.V.d2]: lines `2`, `4`, `7`, gluon `6`. -/
theorem selfEnergyCutLeft_struckGraph (f : Fin nf) :
    GE.StruckGraph (selfEnergyCutLeft f) f 0 3 4 1 2 (2 : Fin 12) (4 : Fin 12) (7 : Fin 12) (6 : Fin 12)
      (0 : Fin 12) (10 : Fin 12) := by
  have hD : (selfEnergyCutLeft f).IsDIS := by
    have h := selfEnergyCutLeft_mem_disGraphs f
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
    fin_cases h <;> fin_cases h' <;> simp

/-- **[R.15a.3.p3.s10]** The gluon line of `selfEnergyCutLeft`. -/
theorem selfEnergyCutLeft_gluonReps (f : Fin nf) :
    GE.innerGluonReps (Γ := selfEnergyCutLeft f) = [6] ∧ GE.tgtGluonReps (Γ := selfEnergyCutLeft f) = [] := by
  constructor <;>
    simp (config := {decide := true}) [GE.innerGluonReps, GE.tgtGluonReps, GE.gluonReps, List.finRange_succ]

/-- **[R.15a.3.p3.s10]** The quark chain of `selfEnergyCutLeft`. -/
theorem selfEnergyCutLeft_openChain (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) : GE.openChain t = some [0, 2, 4, 7, 10] := by
  simp (config := {decide := true}) [GE.openChain, GE.hList, GE.walkQuark, GE.nextQuark,
    GE.findField, List.finRange_succ, List.find?, List.filter, hp, hpdf]

/-- **[R.15a.3.p3.s10]** The target vertex of `selfEnergyCutLeft` is `0`. -/
theorem selfEnergyCutLeft_find_target (f : Fin th.nf) :
    (List.finRange (selfEnergyCutLeft f).g.nV).find?
      (fun v => (selfEnergyCutLeft f).g.kind v == .target) = some 0 := by
  simp (config := {decide := true}) [List.finRange_succ]

end CtGraphs

open CtGraphs

/-- **[R.15a.3.p3.s11]** [GE.E24g] of the nested line `γ^ρ γ^μ (k̸ + c l̸_T) γ_μ γ_ρ`: the term with `l̸_T` drops out. -/
theorem GE.flatMatD_nest_metric {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ : ℂ) (k : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.idx 12, .idx 6, .vec k, .idx 6, .idx 12]),
        (c₁, [.idx 12, .idx 6, .lT, .idx 6, .idx 12])] = (c₀ * (2 - d) ^ 2) • DiracModel4.γ k := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, hx, Chain.uncrossSplitEps,
      Chain.cdrTermEps, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    first
    | module
    | (rw [← sub_smul]; congr 1; ring)
    | (congr 1; ring)

/-- **[R.15a.3.p3.s11]** As above in the momenta photon mode: `P̸ γ^μ (k̸ + c l̸_T) γ_μ P̸`. -/
theorem GE.flatMatD_nest_momenta {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true)
    (d c₀ c₁ : ℂ) (P k : Fin 4 → ℂ) :
    GE.flatMatD H d [(c₀, [.vec P, .idx 6, .vec k, .idx 6, .vec P]),
        (c₁, [.vec P, .idx 6, .lT, .idx 6, .vec P])] =
      (c₀ * (2 - d)) • (DiracModel4.γ P * DiracModel4.γ k * DiracModel4.γ P) := by
  by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;>
    simp [-Complex.coe_smul, GE.flatMatD, h0, h1, hx, Chain.uncrossSplitEps,
      Chain.cdrTermEps, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?,
      Chain.elimTerm, Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair,
      Chain.cpairRev, Chain.splitLT2, Chain.splitLT, Chain.freshLabel, List.findSome?_cons,
      mul_assoc] <;>
    first
    | module
    | (rw [← sub_smul]; congr 1; ring)
    | (congr 1; ring)

/-- **[R.15a.3.p3.s12]** The coupling and propagator factor of the loop, gluon coefficient `s`. -/
noncomputable def struckLeftFactor (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (H : GE.HardSplit (selfEnergyCutLeft f)) (η : ℝ) (s : ℂ) : ℂ :=
  s * (Complex.I * (t.kin.charge f : ℂ)) * (-Complex.I * (t.kin.charge f : ℂ)) *
    ((Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 * (Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 4) η) * Complex.I)

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s13]** The chain of `t'` with the metric gluon term, metric photon mode; the hard line `E[1..7]` is the
full line. -/
theorem struckLeft_chain_metric (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (H : GE.HardSplit (selfEnergyCutLeft f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))]) =
        (struckLeftFactor f t H η s * (2 - d) ^ 2) • DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) ∧
      GE.pairHardLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .metric [0, 2, 4, 7, 10] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj] at hY
    rw [← hY, GE.flatMatD_nest_metric H hx]
    refine congrArg (fun z : ℂ => z • DiracModel4.γ (GE.cvec (t.propMom 6 H.loops))) ?_
    rw [struckLeftFactor]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD,
    GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj]

set_option maxHeartbeats 1600000 in
/-- **[R.15a.3.p3.s13]** As above, momenta photon mode. -/
theorem struckLeft_chain_momenta (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (H : GE.HardSplit (selfEnergyCutLeft f)) (hx : H.extra = true) (η : ℝ) (d s : ℂ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12)) :
    GE.flatMatD H d (GE.chainLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))]) =
        (struckLeftFactor f t H η s * (2 - d)) • (DiracModel4.γ (GE.cvec t.kin.projectorP) *
          DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP)) ∧
      GE.pairHardLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))] =
        GE.chainLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))] := by
  constructor
  · generalize hY : GE.chainLineD t H η .momenta [0, 2, 4, 7, 10] [(6, (s, .label, .label))] = Y
    simp (config := {decide := true}) [GE.chainLineD, GE.chainElemsD, GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj] at hY
    rw [← hY, GE.flatMatD_nest_momenta H hx]
    refine congrArg (fun z : ℂ => z • (DiracModel4.γ (GE.cvec t.kin.projectorP) *
      DiracModel4.γ (GE.cvec (t.propMom 6 H.loops)) * DiracModel4.γ (GE.cvec t.kin.projectorP))) ?_
    rw [struckLeftFactor]
    push_cast
    ring
  · simp (config := {decide := true}) [GE.pairHardLineD, GE.chainLineD, GE.chainElemsD,
    GE.quarkLineD,
      GE.vertexLineD, GE.ctVertexLineD, hins, hres, GE.struckRules, GE.matLine, GE.findField, List.finRange_succ,
      GE.momLine, GE.fmul, GE.fone, GE.fsmul, GE.Canon.isCut, GE.hList, List.find?,
      Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, Chain.sideConj]

/-- **[R.15a.3.p3.s14] The Born chain** at `d = 4` for the matrix `X = p̸` of the cut line: the photon split [GE.E23b] of
`γ^ρ X γ_ρ = −2 X` and `P̸ X P̸`, as a linear map. -/
noncomputable def struckBorn (ab : ℂ × ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (2 * ab.1) • LinearMap.id + ab.2 • (LinearMap.mulRight ℂ P ∘ₗ LinearMap.mulLeft ℂ P)

/-- **[R.15a.3.p3.s14]** -/
theorem struckBorn_apply (ab : ℂ × ℂ) (P X : Matrix (Fin 4) (Fin 4) ℂ) :
    struckBorn ab P X = (2 * ab.1) • X + ab.2 • (P * X * P) := by
  simp [struckBorn]

/-- **[R.15a.3.p3.s14]** The Born chain with the photon split and the hadron momentum of the factors of `t`. -/
noncomputable def struckLeftBorn (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f)) :
    Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  struckBorn (GE.photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i) (DiracModel4.γ (GE.cvec t.kin.projectorP))

/-- **[R.15a.3.p3.s15]** The label, colour-trace and coupling prefactor of [GE.E26] on `selfEnergyCutLeft`. -/
noncomputable def struckLeftPref (f : Fin th.nf) : ℂ :=
  1 / ((Nat.factorial (selfEnergyCutLeft f).g.nV : ℂ) * (Nat.factorial (selfEnergyCutLeft f).g.nH : ℂ)) *
    (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ GE.closedFermionLoops (Γ := selfEnergyCutLeft f)

/-- **[R.15a.3.p3.s15]** The gluon `6`–`9` in Feynman gauge: one metric term and a gauge term with coefficient `0`. -/
theorem struckLeft_gluonTermsD (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (H : GE.HardSplit (selfEnergyCutLeft f)) (η : ℝ) (h6 : t.gnum 6 = .feynman)
    (h9 : t.gnum 9 = .feynman) (hξ : t.kin.gaugeParam = 1) :
    ∃ e : GE.GEnd, GE.gluonTermsD t H η 6 =
      [(-Complex.I / Model.SM.feynmanDenom true (GE.sqD t H 6) η, .label, .label), (0, e, e)] := by
  have h9' : t.gnum ((selfEnergyCutLeft f).g.pair 6) = .feynman := h9
  have hc : GE.Canon.isCut (selfEnergyCutLeft f) 6 = false := rfl
  refine ⟨.lin (GE.momLine t H 6 (t.propMom 6 H.loops)), ?_⟩
  simp only [GE.gluonTermsD, hc, h6, h9', hξ, Chain.sideConj]
  simp

/-- **[R.15a.3.p3.s16] The pre-integrand of `t'`** (no pair projection) at `d = 4`: the Born chain of the gluon momentum. -/
theorem struckLeft_preIntegrandD_none (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (hp : t.pairProj = []) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (selfEnergyCutLeft f))
    (hx : H.extra = true) (η : ℝ) (s : ℂ) (e e' : GE.GEnd) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (hg : GE.gluonTermsD t.factorTerm H η 6 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD t H η 4 = struckLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (selfEnergyCutLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          ((-2 * struckLeftFactor f t.factorTerm H η s) •
            struckLeftBorn f t.factorTerm (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))))
            (GE.spin4 ((selfEnergyCutLeft f).g.field 1) (σ 1).1)
            (GE.spin4 ((selfEnergyCutLeft f).g.field 0) (σ 0).1) := by
  obtain ⟨r1, r2⟩ := selfEnergyCutLeft_gluonReps f
  have hM : ∀ pm μT, GE.chainMatTD t.factorTerm H η 4 pm [0, 2, 4, 7, 10] μT =
      GE.flatMatD H 4 (GE.chainLineD t.factorTerm H η pm [0, 2, 4, 7, 10] [(6, (s, .label, .label))]) := by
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
  unfold GE.preIntegrandD
  rw [selfEnergyCutLeft_openChain f t hp hpdf, selfEnergyCutLeft_find_target f, ite_eq_right (by simp [hpdf])]
  simp only [List.head?_cons, hpt, hM,
    (struckLeft_chain_metric f t.factorTerm H hx η 4 s hins hres).1,
    (struckLeft_chain_momenta f t.factorTerm H hx η 4 s hins hres).1, struckLeftPref]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  simp only [struckLeftBorn, struckBorn_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 10 = 1 from rfl]
  ring

/-- **[R.15a.3.p3.s17] The pre-integrand of `T_{0} t'`** (projection on the target lines) at `d = 4`: the matrix of
[R.15a.3.p3.s16] in the trace with `γ⁻/2`, times `γ⁺/2` at the target. -/
theorem struckLeft_preIntegrandD_target (f : Fin th.nf) (t : GE.Term (selfEnergyCutLeft f))
    (hp : t.pairProj = [.quark 0 1]) (hpdf : t.kin.pdf = none) (H : GE.HardSplit (selfEnergyCutLeft f))
    (hx : H.extra = true) (η : ℝ) (s : ℂ) (e e' : GE.GEnd) (hins : ∀ h, t.ins h = 1)
    (hres : t.res = GE.struckRules (7 : Fin 12) (2 : Fin 12) (4 : Fin 12) (6 : Fin 12))
    (hg : GE.gluonTermsD t.factorTerm H η 6 = [(s, .label, .label), (0, e, e')]) :
    GE.preIntegrandD t H η 4 = struckLeftPref f *
      ∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (selfEnergyCutLeft f) => GE.tgtSpinOnly σ),
        GE.colorFactorD t.factorTerm σ * GE.targetFactor t σ H.loops 0 *
          ((-2 * struckLeftFactor f t.factorTerm H η s) *
            Matrix.trace (struckLeftBorn f t.factorTerm (DiracModel4.γ (GE.cvec (t.factorTerm.propMom 6 H.loops))) *
              ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
            ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩))
              (GE.spin4 ((selfEnergyCutLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((selfEnergyCutLeft f).g.field 0) (σ 0).1)) := by
  obtain ⟨r1, r2⟩ := selfEnergyCutLeft_gluonReps f
  have hM : ∀ pm μT, GE.pairHardMatD t.factorTerm H η 4 pm [0, 2, 4, 7, 10] μT =
      GE.flatMatD H 4 (GE.pairHardLineD t.factorTerm H η pm [0, 2, 4, 7, 10] [(6, (s, .label, .label))]) := by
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
  have hc : GE.openChain { t with pairProj := [] } = some [0, 2, 4, 7, 10] :=
    selfEnergyCutLeft_openChain f _ rfl hpdf
  have hon : GE.pairOnTargets (Γ := selfEnergyCutLeft f) [0, 2, 4, 7, 10] [.quark 0 1] = true := rfl
  have hpc : GE.pairChain t = some [0, 2, 4, 7, 10] := by
    simp only [GE.pairChain, hp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon,
      Bool.true_or]
  have h10 : (selfEnergyCutLeft f).g.pair 1 = 10 := rfl
  have h03 : (selfEnergyCutLeft f).g.pair 0 = 3 := rfl
  have hf : (selfEnergyCutLeft f).g.field 0 = .quark f := rfl
  have hout : GE.quarkLineMat t H.loops η 10 * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) *
        GE.quarkLineMat t H.loops η 0 = (1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩) := by
    simp (config := {decide := true}) [GE.quarkLineMat, hins, hres, GE.struckRules]
  have hS : ∀ (μT : Fin (selfEnergyCutLeft f).g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * GE.pairSpinFactor t H.loops η
        (Function.update (Function.update μT 10 u) 3 v) (.quark 0 1) =
      Matrix.trace (M * ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨1, 0, 0⟩))) *
        ((1 / 2 : ℂ) • GE.D4.γ (GE.cvec ⟨0, 1, 0⟩)) (μT 1) (μT 0) := fun μT M => by
    have hs := GE.sum_pairSpinFactor_update t H.loops η μT M 0 1
      (by rw [h10, h03]; simp) (by rw [h10]; simp) (by rw [h03]; simp) (by rw [h10]; simp)
      (by rw [h03]; simp)
    rw [h10, h03, hout] at hs
    exact hs
  have hpt : ([0, 2, 4, 7, 10] : List (Fin 12)).getLast? = some 10 := rfl
  rw [GE.preIntegrandD_eq_PPD t hpdf (by simp [hp]),
    GE.preIntegrandPPD_of_pairOnTargets _ _ _ hpc (selfEnergyCutLeft_find_target f) (hp ▸ hon) H η 4,
    GE.preIntegrandPPT_of_not_antiquark _ _ _ _ _ _ 0 1 hp (fun _ h => by rw [hf] at h; cases h)]
  simp only [List.head?_cons, hpt]
  rw [show (![3, 10, 5, 0, 8, 2, 9, 11, 4, 6, 1, 7] : Fin 12 → Fin 12) 0 = 3 from rfl]
  simp only [hS, hM,
    (struckLeft_chain_metric f t.factorTerm H hx η 4 s hins hres).2,
    (struckLeft_chain_momenta f t.factorTerm H hx η 4 s hins hres).2,
    (struckLeft_chain_metric f t.factorTerm H hx η 4 s hins hres).1,
    (struckLeft_chain_momenta f t.factorTerm H hx η 4 s hins hres).1, struckLeftPref]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  simp only [struckLeftBorn, struckBorn_apply, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  ring

end DISFact
