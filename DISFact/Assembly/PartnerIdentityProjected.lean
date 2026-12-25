import DISFact.Assembly.PartnerIdentityValues

/-!
# Projected Born values of the counterterm handbags ([R.15a.3.p2j], B61 step 4)

The region terms left in [R.15a.3.p2j]: `T_{0}Γ_cur` ([GE.E26d]) and `T_{03}Γ_q` ([GE.E26e]).
* Hard matrix of `T_{0}Γ_cur`: `Q_f²` times the photon matrix of the projected cut momentum.
* Pieces of `T_{03}Γ_q`: the same hard matrix, and the outer piece `L γ⁺/2 L V(ctQ) L`, which is
  `−k²/(k² ± iη) · γ⁺/2` (`k` the exact momentum of the `ctQuark` lines, `k̸ k̸ = k²`).
* The pre-integrand of the left `T_{0}Γ_cur` in closed form (target amplitude times
  `tr(M γ⁻/2) γ⁺/2`).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open GE

/-- **[R.15a.3.p2j.h165] Hard matrix of the left `ctCurrent` handbag** [GE.E24x] at regulated
direction `0`: `Q_f²` times the photon matrix of the cut momentum (as [R.15a.3.p2j.h25], for any
term with unit insertions, e.g. the projected `T_{0}Γ`). -/
theorem pairHardMatD_ctCurrentLeft (f : Fin nf) (t : Term (ctCurrentLeft f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (ctCurrentLeft f)) (hH : H.dir = 0) (η : ℝ)
    (d : ℂ) (pm : PhotonMode) (μT : Fin 6 → Fin 4) :
    pairHardMatD t H η d pm [0, 2, 4] μT =
      ((t.kin.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hi : innerGluonReps (Γ := ctCurrentLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctCurrentLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2j.h166]** [GE.E24g] of a line of three slashed vectors plus zero `l̸_T` terms in
the last two places. -/
theorem flatMatD_vec3_lT {Γ : CutGraph nf} (H : HardSplit Γ) (d c : ℂ) (a b e : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec a, .vec b, .vec e]), (0, [.vec a, .vec b, .lT]),
        (0, [.vec a, .lT, .vec e]), (0, [.vec a, .lT, .lT])] =
      c • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]

/-- **[R.15a.3.p2j.h167]** `γ⁺ k̸ k̸ = k² γ⁺`. -/
theorem gPlus_mul_slash_self (k : LC) :
    DiracModel4.γ (cvec ⟨0, 1, 0⟩) * DiracModel4.γ (cvec k) * DiracModel4.γ (cvec k) =
      (LC.dot k k : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
  rw [mul_assoc, DiracModel4.slash_mul_self, g_cvec, mul_smul_comm, mul_one]

/-- **[R.15a.3.p2j.h168] Pieces of `T_{03}Γ` of the left `ctQuark` handbag** [GE.E24z4] at
regulated direction `0`: chain `[0, 6, 2, 4]`, cut positions `[(1, 3)]`; the hard piece is the
`ctCurrent` hard matrix [R.15a.3.p2j.h165], the outer piece `L(4) γ⁺/2 L(6) V(ctQ) L(0)` is
`−k²/(k² + iη) γ⁺/2`, `k` the momentum of line `6` (vertex momentum equal to it). -/
theorem pairNestAmpD_ctQuarkLeft (f : Fin nf) (t : Term (ctQuarkLeft f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (ctQuarkLeft f)) (hH : H.dir = 0)
    (hv : t.vertexMom 6 H.loops = t.propMom 6 H.loops) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (a b : Fin 4) :
    pairNestAmpD H d (pairPieceLines t H η pm [0, 6, 2, 4] [(1, 3)] []) a b =
      (∑ u : Fin 4, ∑ v : Fin 4,
          (((t.kin.charge f : ℂ) ^ 2) •
            photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm) u v *
          (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) v u)) *
        (-selfRatio true (t.propMom 6 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) := by
  have hD : D4.γ = DiracModel4.γ := rfl
  have hQ : -(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) =
      (t.kin.charge f : ℂ) ^ 2 := by
    linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
  have hM1 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) * (2 - d)) •
        DiracModel4.γ v = ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .metric := by
    intro v; rw [hQ, photonChainMat, smul_smul]
  have hM2 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ)))) •
        (DiracModel4.γ (cvec t.kin.projectorP) * DiracModel4.γ v * DiracModel4.γ (cvec t.kin.projectorP)) =
        ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .momenta := by
    intro v; rw [hQ, photonChainMat]
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 6 = (LC.dot (t.propMom 6 H.loops) (t.propMom 6 H.loops) : ℂ) := by
    simp [sqD, hl]
  have hI : ∀ z : ℂ, Complex.I / z * Complex.I = -(1 / z) := by
    intro z; rw [div_mul_eq_mul_div, Complex.I_mul_I]; ring
  cases pm <;>
  conv_lhs => simp (config := {decide := true}) [pairNestAmpD, pairPieceLines, elemSlice,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine, hv, hsq]
  all_goals first
    | rw [flatMatD_metric_lT, flatMatD_vec3_lT, hM1]
    | rw [flatMatD_momenta_lT, flatMatD_vec3_lT, hM2]
  all_goals
    rw [gPlus_mul_slash_self, smul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [selfRatio, hI, hD]
    ring

/-- **[R.15a.3.p2j.h169]** [GE.E24g] of a line of three slashed vectors plus zero `l̸_T` terms in
the first two places. -/
theorem flatMatD_vec3_lT' {Γ : CutGraph nf} (H : HardSplit Γ) (d c : ℂ) (a b e : Fin 4 → ℂ) :
    flatMatD H d [(c, [.vec a, .vec b, .vec e]), (0, [.vec a, .lT, .vec e]),
        (0, [.lT, .vec b, .vec e]), (0, [.lT, .lT, .vec e])] =
      c • (DiracModel4.γ a * DiracModel4.γ b * DiracModel4.γ e) := by
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps,
      Chain.cdrTerm, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree,
      Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, List.countP_cons,
      Chain.splitLT2, Chain.freshLabel, Chain.elimN, Chain.pickLabel, List.filterMap,
      Chain.innermost, Chain.Atom.label?, Chain.elimTerm, Chain.splitPair, Chain.splitAux,
      Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev, Chain.splitLT, mul_assoc, List.findSome?_cons]

/-- **[R.15a.3.p2j.h170] Pieces of `T_{03}Γ` of the right `ctQuark` handbag** [GE.E24z4]:
chain `[0, 2, 4, 6]`, cut positions `[(0, 2)]`; outer piece `L(6) V(ctQ) L(4) γ⁺/2 L(0)` is
`−k²/(k² − iη) γ⁺/2`, `k` the momentum of line `4` (the `ctQuark` vertex sees it, [h160]). -/
theorem pairNestAmpD_ctQuarkRight (f : Fin nf) (t : Term (ctQuarkRight f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (ctQuarkRight f)) (hH : H.dir = 0)
    (hv : t.vertexMom 6 H.loops = t.propMom 4 H.loops) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (a b : Fin 4) :
    pairNestAmpD H d (pairPieceLines t H η pm [0, 2, 4, 6] [(0, 2)] []) a b =
      (∑ u : Fin 4, ∑ v : Fin 4,
          (((t.kin.charge f : ℂ) ^ 2) •
            photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm) u v *
          (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) v u)) *
        (-selfRatio false (t.propMom 4 H.loops) η) *
          (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) a b) := by
  have hD : D4.γ = DiracModel4.γ := rfl
  have hQ : -(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) =
      (t.kin.charge f : ℂ) ^ 2 := by
    linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
  have hM1 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ))) * (2 - d)) •
        DiracModel4.γ v = ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .metric := by
    intro v; rw [hQ, photonChainMat, smul_smul]
  have hM2 : ∀ v : Fin 4 → ℂ,
      (-(Complex.I * (t.kin.charge f : ℂ) * (Complex.I * (t.kin.charge f : ℂ)))) •
        (DiracModel4.γ (cvec t.kin.projectorP) * DiracModel4.γ v * DiracModel4.γ (cvec t.kin.projectorP)) =
        ((t.kin.charge f : ℂ) ^ 2) • photonChainMat d (cvec t.kin.projectorP) v .momenta := by
    intro v; rw [hQ, photonChainMat]
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 4 = (LC.dot (t.propMom 4 H.loops) (t.propMom 4 H.loops) : ℂ) := by
    simp [sqD, hl]
  have hI : ∀ z : ℂ, -(Complex.I * (-Complex.I / z) * 2⁻¹) = -(1 / z) * 2⁻¹ := by
    intro z; rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; ring
  have hk : DiracModel4.γ (cvec (t.propMom 4 H.loops)) * DiracModel4.γ (cvec (t.propMom 4 H.loops))
      * DiracModel4.γ (cvec ⟨0, 1, 0⟩) =
      (LC.dot (t.propMom 4 H.loops) (t.propMom 4 H.loops) : ℂ) • DiracModel4.γ (cvec ⟨0, 1, 0⟩) := by
    rw [DiracModel4.slash_mul_self, g_cvec, smul_mul_assoc, one_mul]
  cases pm <;>
  conv_lhs => simp (config := {decide := true}) [pairNestAmpD, pairPieceLines, elemSlice,
    chainElemsD, quarkLineD, vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine,
    hl, Canon.isCut, findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj,
    gPlusLine, hv, hsq]
  all_goals first
    | rw [flatMatD_metric_lT, flatMatD_vec3_lT', hM1]
    | rw [flatMatD_momenta_lT, flatMatD_vec3_lT', hM2]
  all_goals
    rw [hk, smul_smul, Matrix.smul_apply, smul_eq_mul]
    simp only [selfRatio, hI, hD]
    ring

/-- **[R.15a.3.p2j.h171]** Trace of a hard matrix with `γ⁻/2` ([GE.E26d], [GE.E24z4]). -/
noncomputable def projTr (M : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ u : Fin 4, ∑ v : Fin 4, M u v * (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) v u)

/-- **[R.15a.3.p2j.h172]** The target factor [GE.E11] reads only the kinematics, `blobMap` and the
vertex momenta of the target's half-edges. -/
theorem targetFactor_congr {Γ : CutGraph nf} (t t' : Term Γ) (σ : Assign Γ) (L : FullLoop Γ)
    (vT : Fin Γ.g.nV) (hk : t.kin = t'.kin) (hb : t.blobMap = t'.blobMap)
    (hv : ∀ h, Γ.g.vtx h = vT → t.vertexMom h L = t'.vertexMom h L) :
    targetFactor t σ L vT = targetFactor t' σ L vT := by
  have hmem : ∀ e ∈ targetFactorEdges t' vT, Γ.g.vtx e = vT := by
    intro e he
    have h' := (mem_targetFactorEdges t' vT e).mp he
    simpa [hList] using h'
  have he : targetFactorEdges t vT = targetFactorEdges t' vT := by
    simp only [targetFactorEdges, hk]
  unfold targetFactor targetFactorOn
  rw [fermionOrderSign_congr he, he, hk, hb]
  dsimp only
  refine congrArg (_ * ·) ?_
  congr 1
  funext j
  rw [hv _ (hmem _ (List.get_mem _ _))]

/-- **[GE.E14m.h3]** The colour factor reads only the charges and the gauge parameter, which the
factor term [GE.E14m] keeps. -/
theorem colorFactorD_factorTerm {Γ : CutGraph nf} (t : Term Γ) (σ : Assign Γ) :
    colorFactorD t.factorTerm σ = colorFactorD t σ := rfl

/-- **[R.15a.3.p2j.h173]** The colour factor [GE.E25] reads only the kinematics. -/
theorem colorFactorD_congr {Γ : CutGraph nf} (t t' : Term Γ) (σ : Assign Γ) (hk : t.kin = t'.kin) :
    colorFactorD t σ = colorFactorD t' σ := by
  unfold colorFactorD
  rw [hk]

/-- **[R.15a.3.p2j.h174]** Colour factor of `T_{0}Γ` of the left `ctCurrent` handbag: that of the
base term. -/
theorem colorFactorD_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f)) (σ : Assign (ctCurrentLeft f)) :
    colorFactorD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) σ = colorFactorD (Term.base k R) σ :=
  colorFactorD_congr _ _ σ rfl

/-- **[R.15a.3.p2j.h175]** Target factor of `T_{0}Γ` of the left `ctCurrent` handbag: that of the
base term (the target vertex is in `A`, its substitution is unchanged by [RG.11.d5]). -/
theorem targetFactor_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f)) (σ : Assign (ctCurrentLeft f))
    (L : FullLoop (ctCurrentLeft f)) :
    targetFactor (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) σ L 0 =
      targetFactor (Term.base k R) σ L 0 := by
  refine targetFactor_congr _ _ σ L 0 rfl rfl fun h hh => ?_
  simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard, Finset.mem_singleton]
  split_ifs with hc
  · rfl
  · exact absurd hh hc

/-- **[R.15a.3.p2j.h176]** The hard contraction [GE.E26d] of the left `ctCurrent` handbag with its
pair-projection factor [GE.E24v]: `tr(M γ⁻/2) (γ⁺/2)[μ 1, μ 0]`. -/
theorem pairSpin_sum_ctCurrentLeft (f : Fin nf) (t : Term (ctCurrentLeft f))
    (hins : t.ins = fun _ => 1) (L : FullLoop (ctCurrentLeft f)) (η : ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (μT : Fin 6 → Fin 4) :
    ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t L η
        (Function.update (Function.update μT 4 u) ((ctCurrentLeft f).g.pair 0) v)
        (pairFlow (.quark 0 1)) =
      (projTr M • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) (μT 1) (μT 0) := by
  have hp0 : (ctCurrentLeft f).g.pair 0 = 3 := rfl
  have hps : ∀ sp : Fin 6 → Fin 4, pairSpinFactor t L η sp (pairFlow (.quark 0 1)) =
      (2⁻¹ * D4.γ (cvec ⟨1, 0, 0⟩) (sp 3) (sp 4)) * (2⁻¹ * D4.γ (cvec ⟨0, 1, 0⟩) (sp 1) (sp 0)) := by
    intro sp
    simp (config := {decide := true}) [pairSpinFactor, pairFlow, quarkLineMat, hins]
  rw [hp0]
  simp only [hps, projTr, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp (config := {decide := true})
  ring

-- the projected term and the `pairChain` match need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h177] Pre-integrand of `T_{0}Γ` of the left `ctCurrent` handbag** [GE.E26d] at
regulated direction `0`: the target amplitude at the target-leg momenta contracted with
`tr(Q_f² M̂ γ⁻/2) γ⁺/2`, `M̂` the projected Born matrix [R.15a.3.p2j.h47] of the projected cut
momentum. -/
theorem preIntegrandD_ctCurrentLeft_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) (H : HardSplit (ctCurrentLeft f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ((addPair (.quark 0 1)
                (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2
                  H.loops)) • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.2 x.2.1 := by
  have hc0 := openChain_ctCurrentLeft f k hk R
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [0, 2, 4] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := ctCurrentLeft f) [0, 2, 4] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [0, 2, 4] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (ctCurrentLeft f).g.nV).find?
      (fun v => (ctCurrentLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := ctCurrentLeft f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hM := pairHardMatD_ctCurrentLeft f (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm rfl (fun _ => rfl) H hH η d
  have hMM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).1) • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .metric
          [0, 2, 4] μ +
        (photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).2 • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .momenta
          [0, 2, 4] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2 H.loops) := by
    intro μ μ'
    rw [hM, hM, handbagMat, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm ((k.charge f : ℂ) ^ 2), mul_comm ((k.charge f : ℂ) ^ 2)]
    rfl
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hp, hT, ite_true]
  unfold preIntegrandPPT
  rw [← sum_ctCurrentLeft f k hk R H.loops]
  simp only [hp, hcl, pow_zero, mul_one, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [targetFactor_target_ctCurrentLeft, colorFactorD_congr _ (Term.base k R) σ rfl]
  refine congrArg (HMul.hMul (colorFactorD (Term.base k R) σ *
    targetFactor (Term.base k R) σ H.loops 0)) ?_
  rw [hMM]
  exact pairSpin_sum_ctCurrentLeft f _ rfl _ _ _ _

end CtGraphs

end DISFact
