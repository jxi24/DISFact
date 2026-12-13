import DISFact.Assembly.PartnerIdentityProjectedQ

/-!
# Projected Born values of the right counterterm handbags ([R.15a.3.p2j], B61 step 4)

The right-side analogues of [R.15a.3.p2j.h165]–[R.15a.3.p2j.h177] for `T_{0}Γ_cur` of
[R.15a.3.c2] (chain `[0, 2, 4]`), and the fixed-`η` ratio of the right `T_{03}Γ_q` to it
(as [R.15a.3.p2j.h183]).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open GE

/-- **[R.15a.3.p2j.h189] Hard matrix of the right `ctCurrent` handbag** [GE.E24x] at regulated
direction `0`: `Q_f²` times the photon matrix of the cut momentum (as [R.15a.3.p2j.h31], for any
term with unit insertions, e.g. the projected `T_{0}Γ`). -/
theorem pairHardMatD_ctCurrentRight (f : Fin nf) (t : Term (ctCurrentRight f))
    (hins : t.ins = fun _ => 1) (H : HardSplit (ctCurrentRight f)) (hH : H.dir = 0) (η : ℝ)
    (d : ℂ) (pm : PhotonMode) (μT : Fin 6 → Fin 4) :
    pairHardMatD t H η d pm [0, 2, 4] μT =
      ((t.kin.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec t.kin.T.P) (cvec (t.propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hi : innerGluonReps (Γ := ctCurrentRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctCurrentRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2j.h190]** Colour factor of `T_{0}Γ` of the right `ctCurrent` handbag: that of the
base term. -/
theorem colorFactorD_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f)) (σ : Assign (ctCurrentRight f)) :
    colorFactorD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) σ = colorFactorD (Term.base k R) σ :=
  colorFactorD_congr _ _ σ rfl

/-- **[R.15a.3.p2j.h191]** Target factor of `T_{0}Γ` of the right `ctCurrent` handbag: that of the
base term (the target vertex is in `A`, its substitution is unchanged by [RG.11.d5]). -/
theorem targetFactor_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f)) (σ : Assign (ctCurrentRight f))
    (L : FullLoop (ctCurrentRight f)) :
    targetFactor (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) σ L 0 =
      targetFactor (Term.base k R) σ L 0 := by
  refine targetFactor_congr _ _ σ L 0 rfl rfl fun h hh => ?_
  simp only [Term.vertexMom, momProj, addPair, kGluonsExcept, onShellHard, Finset.mem_singleton]
  split_ifs with hc
  · rfl
  · exact absurd hh hc

/-- **[R.15a.3.p2j.h192]** The hard contraction [GE.E26d] of the right `ctCurrent` handbag with its
pair-projection factor [GE.E24v]: `tr(M γ⁻/2) (γ⁺/2)[μ 1, μ 0]`. -/
theorem pairSpin_sum_ctCurrentRight (f : Fin nf) (t : Term (ctCurrentRight f))
    (hins : t.ins = fun _ => 1) (L : FullLoop (ctCurrentRight f)) (η : ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (μT : Fin 6 → Fin 4) :
    ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t L η
        (Function.update (Function.update μT 4 u) ((ctCurrentRight f).g.pair 0) v)
        (pairFlow (.quark 0 1)) =
      (projTr M • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) (μT 1) (μT 0) := by
  have hp0 : (ctCurrentRight f).g.pair 0 = 3 := rfl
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
/-- **[R.15a.3.p2j.h193] Pre-integrand of `T_{0}Γ` of the right `ctCurrent` handbag** [GE.E26d] at
regulated direction `0`: the target amplitude at the target-leg momenta contracted with
`tr(Q_f² M̂ γ⁻/2) γ⁺/2`, `M̂` the projected Born matrix [R.15a.3.p2j.h47] of the projected cut
momentum. -/
theorem preIntegrandD_ctCurrentRight_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (H : HardSplit (ctCurrentRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (projTr (((k.charge f : ℂ) ^ 2) • handbagMat k d ((addPair (.quark 0 1)
                (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).propMom 2
                  H.loops)) • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.2 x.2.1 := by
  have hc0 := openChain_ctCurrentRight f k hk R
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [0, 2, 4] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := ctCurrentRight f) [0, 2, 4] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [0, 2, 4] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (ctCurrentRight f).g.nV).find?
      (fun v => (ctCurrentRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := ctCurrentRight f) = 0 := by
    simp (config := {decide := true}) [closedFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hM := pairHardMatD_ctCurrentRight f (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) rfl H hH η d
  have hMM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.T.P (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.i).1) • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) H η d .metric
          [0, 2, 4] μ +
        (photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.T.P (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.Q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin.i).2 • pairHardMatD (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) H η d .momenta
          [0, 2, 4] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat k d ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).propMom 2 H.loops) := by
    intro μ μ'
    rw [hM, hM, handbagMat, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm ((k.charge f : ℂ) ^ 2), mul_comm ((k.charge f : ℂ) ^ 2)]
    rfl
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hp, hT, ite_true]
  unfold preIntegrandPPT
  rw [← sum_ctCurrentRight f k hk R H.loops]
  simp only [hp, hcl, pow_zero, mul_one, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
  rw [targetFactor_target_ctCurrentRight, colorFactorD_target_ctCurrentRight]
  refine congrArg (HMul.hMul (colorFactorD (Term.base k R) σ *
    targetFactor (Term.base k R) σ H.loops 0)) ?_
  rw [hMM]
  exact pairSpin_sum_ctCurrentRight f _ rfl _ _ _ _


/-- **[R.15a.3.p2j.h194] Fixed-`η` pre-integrand identity for the projected right terms** (as
[R.15a.3.p2j.h183]): if the target legs and the projected cut lines carry the same momenta, the
pre-integrand of `T_{03}Γ` of the right `ctQuark` handbag is `−k²/(k² − iη)` times that of
`T_{0}Γ` of its `ctCurrent` partner, up to the ratio of the labelling factors. -/
theorem preIntegrandD_pairTermRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (R' : MomentumRouting (ctCurrentRight f))
    (H : HardSplit (ctQuarkRight f)) (H' : HardSplit (ctCurrentRight f)) (hH : H.dir = 0)
    (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (pairTermRight f k R).propMom 2 H.loops = (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))).propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (pairTermRight f k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false ((pairTermRight f k R).propMom 4 H.loops) η) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R'))))) H' η d := by
  rw [preIntegrandD_ctQuarkRight_pair f k hk R H hH,
    preIntegrandD_ctCurrentRight_target f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

end CtGraphs

end DISFact
