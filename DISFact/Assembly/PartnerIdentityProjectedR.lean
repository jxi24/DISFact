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
        photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm := by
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
regulated direction `0`: the target amplitude at the exact target-leg momenta (B72 (B)) contracted
with `tr(Q_f² M̂ γ⁻/2) γ⁺/2`, `M̂` the projected Born matrix [R.15a.3.p2j.h47] of the factor term's
cut momentum at the factor kinematics (B70 (A): `factorKin k`, `t.factorTerm.propMom`). -/
theorem preIntegrandD_ctCurrentRight_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (H : HardSplit (ctCurrentRight f)) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) H η d =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ x : Fin 3 × Fin 4 × Fin 4,
          handbagAmp k f ((Term.base k R).vertexMom 0 H.loops)
              (lcNeg ((Term.base k R).vertexMom 1 H.loops)) x *
            (projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d
                ((addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2 H.loops)) •
              ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.2 x.2.1 := by
  have hc0 := openChain_ctCurrentRight f k hk R
  have hc : openChain { (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) with pairProj := [] } = some [0, 2, 4] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := ctCurrentRight f) [0, 2, 4] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) = some [0, 2, 4] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (ctCurrentRight f).g.nV).find?
      (fun v => (ctCurrentRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hcl : closedFermionLoops (Γ := ctCurrentRight f) = 0 := by
    simp (config := {decide := true}) [closedFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hM := pairHardMatD_ctCurrentRight f (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm rfl H hH η d
  have hcol : ∀ σ, colorFactorD (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm σ = colorFactorD (Term.base k R) σ :=
    fun σ => (colorFactorD_factorTerm _ σ).trans (colorFactorD_congr _ _ σ rfl)
  have hMM : ∀ μ μ' : Fin 6 → Fin 4,
      (-(photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).1) • pairHardMatD (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .metric [0, 2, 4] μ +
        (photonSplit d (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.projectorP (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.q (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.Q
          (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.kin.i).2 • pairHardMatD (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d .momenta [0, 2, 4] μ' =
      ((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ((addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom 2 H.loops) := by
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
  rw [targetFactor_target_ctCurrentRight, hcol]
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
    (hcut : (pairTermRight f k R).factorTerm.propMom 2 H.loops = (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))).factorTerm.propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (pairTermRight f k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false ((pairTermRight f k R).factorTerm.propMom 4 H.loops) η) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R'))))) H' η d := by
  rw [preIntegrandD_ctQuarkRight_pair f k hk R H hH,
    preIntegrandD_ctCurrentRight_target f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

/-- **[R.15a.3.p2j.h195] Value at fixed light-front variables of a one-cut `hardPlus` term**
[GE.E29] (projected analogue of [R.15a.3.p2j.h63]): with one loop `j0`, one cut line `c` of loop
coefficient `±1` whose substituted momentum depends on `ℓ_{j0}⁺`, and `hardPlus = some j0`, the
free-loop integral is over a point and the cut Jacobian [GE.E14a] is `1` (the hard cut line is
left out of the product, `|det A| = 1`); the value is `(2π)^{−4·loops}` times the factor of
[GE.E14m] and the pre-integrand at its momenta. -/
theorem termEvalDAt_of_oneCut_hardPlus {Γ : CutGraph nf} (t : Term Γ) (c : Fin Γ.g.nH)
    (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) (hc : cutReps (Γ := Γ) = [c])
    (ha : t.route.loopCoeff c j0 = 1 ∨ t.route.loopCoeff c j0 = -1)
    (heik : eikCoord t.route j0 = false) (hp : t.hardPlus = some j0)
    (hα : plusCoeff t j0 c ≠ 0) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt t false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (((hardMap t 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD t ⟨0, (hardMap t 0 0 ℓ 0).1, 0, true⟩ η (4 - 2 * ε)) := by
  have hne : t.route.loopCoeff c j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hs := solveLoops_eq_of_oneCut t c j0 hj hc hne heik
  have hcl : cutLoop t j0 = true := by simp [cutLoop, hs]
  haveI : IsEmpty (FreeLoop t) :=
    ⟨fun x => by have := x.2; rw [hj x.1, hcl] at this; exact absurd this (by simp)⟩
  letI : Unique (Fin (cutReps (Γ := Γ)).length) :=
    { default := ⟨0, by simp [hc]⟩
      uniq := fun i => Fin.ext (cutIdx_val_eq_zero c hc i) }
  have hmat : ∀ i i', cutMat t i i' = (t.route.loopCoeff c j0 : ℝ) := by
    intro i i'
    have h0 := cutIdx_val_eq_zero c hc i'
    simp only [cutMat, hs, h0, cutReps_get_of_oneCut c hc i]
    rfl
  have hl : List.finRange (cutReps (Γ := Γ)).length = [default] := by
    apply List.ext_get
    · simp [hc]
    · intro n h1 h2
      exact Subsingleton.elim _ _
  have hhc : hardCut t j0 = some default := by
    unfold hardCut
    simp only [hl, List.filter_cons, List.filter_nil, cutReps_get_of_oneCut c hc, ne_eq, hα,
      not_false_eq_true, decide_true, ite_true, List.all_cons, List.all_nil, beq_self_eq_true,
      Bool.true_or, Bool.and_true]
  have hJ : cutJac t ℓ = 1 := by
    rw [cutJac, Matrix.det_unique, hmat, Fintype.prod_subsingleton _ default]
    have hh : hardCutOf t = some default := by
      simp only [hardCutOf, hp, Option.bind_some, hhc]
    simp only [hh, if_true, one_mul]
    rcases ha with h | h <;> simp [h]
  rw [termEvalDAt_of_isEmpty, hJ, Complex.ofReal_one, mul_one]

/-- **[R.15a.3.p2j.h196]** `T_{0}Γ` of the right `ctCurrent` handbag has `hardPlus` the loop
([RG.11.d13]: the target half-edge `0` depends on it). -/
theorem hardPlus_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f)) (j : Fin (ctCurrentRight f).g.loops) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).hardPlus = some j := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentRight f R j)
  have hl : List.finRange (ctCurrentRight f).g.loops = [j] :=
    List.ext_get (by rw [List.length_finRange, List.length_singleton]; simp [FGraph.loops])
      fun n _ _ => hj _ _
  have ha : ((List.finRange (ctCurrentRight f).g.nH).any fun h =>
      (ctCurrentRight f).g.kind ((ctCurrentRight f).g.vtx h) == .target &&
        R.loopCoeff h j != 0) = true :=
    List.any_eq_true.mpr ⟨0, List.mem_finRange _, by simp (config := {decide := true}) [h0]⟩
  simp only [addPair, kGluonsExcept, onShellHard, targetLoop, momProj, Term.base, hl,
    List.find?_cons, ha]

/-- **[R.15a.3.p2j.h197]** In `T_{0}Γ` of the right `ctCurrent` handbag the cut line `2` (both ends
outside `A`) sees the collinear projection of the loop: its plus coefficient [GE.E14l] is the
loop coefficient. -/
theorem plusCoeff_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f)) (j : Fin (ctCurrentRight f).g.loops) :
    plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) j 2 = R.loopCoeff 2 j := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp [hardAttach], ?_⟩
    have e := congrFun (R.pair_loop 0) j
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentRight f R j)
    change R.loopCoeff 3 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).lsub 2 =
        (hardSub R {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, (MomSub.id (ctCurrentRight f) a b).plus = 1 := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  simp [plusCoeff, Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hj _ j, hid]
  simp [FGraph.loops, addPair, kGluonsExcept, onShellHard, momProj, Term.base]

/-- **[R.15a.3.p2j.h198] Value at fixed light-front variables of `T_{0}Γ` of the right `ctCurrent`
handbag** ([R.15a.3.p2j.h195]): `(2π)^{−4}` times the factor of [GE.E14m] and the pre-integrand at
its momenta. -/
theorem termEvalDAt_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f)) (ℓ : LoopMomenta (ctCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentRight f).g.loops))⁻¹ *
        (((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) ⟨0, (hardMap (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1, 0,
              true⟩ η (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentRight f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentRight f R j0)
    rwa [C3] at this
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_ctCurrentRight]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cutReps_ctHandbags f).2.1 ha
    ((eikCoord_ctHandbags f).2.1 R j0) (hardPlus_target_ctCurrentRight f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2j.h199]** `T_{0}Γ` of the left `ctCurrent` handbag has `hardPlus` the loop
([RG.11.d13]: the target half-edge `0` depends on it). -/
theorem hardPlus_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f)) (j : Fin (ctCurrentLeft f).g.loops) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).hardPlus = some j := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentLeft f R j)
  have hl : List.finRange (ctCurrentLeft f).g.loops = [j] :=
    List.ext_get (by rw [List.length_finRange, List.length_singleton]; simp [FGraph.loops])
      fun n _ _ => hj _ _
  have ha : ((List.finRange (ctCurrentLeft f).g.nH).any fun h =>
      (ctCurrentLeft f).g.kind ((ctCurrentLeft f).g.vtx h) == .target &&
        R.loopCoeff h j != 0) = true :=
    List.any_eq_true.mpr ⟨0, List.mem_finRange _, by simp (config := {decide := true}) [h0]⟩
  simp only [addPair, kGluonsExcept, onShellHard, targetLoop, momProj, Term.base, hl,
    List.find?_cons, ha]

/-- **[R.15a.3.p2j.h200]** In `T_{0}Γ` of the left `ctCurrent` handbag the cut line `2` (both ends
outside `A`) sees the collinear projection of the loop: its plus coefficient [GE.E14l] is the
loop coefficient. -/
theorem plusCoeff_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f)) (j : Fin (ctCurrentLeft f).g.loops) :
    plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) j 2 = R.loopCoeff 2 j := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp [hardAttach], ?_⟩
    have e := congrFun (R.pair_loop 0) j
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentLeft f R j)
    change R.loopCoeff 3 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).lsub 2 =
        (hardSub R {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, (MomSub.id (ctCurrentLeft f) a b).plus = 1 := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  simp [plusCoeff, Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hj _ j, hid]
  simp [FGraph.loops, addPair, kGluonsExcept, onShellHard, momProj, Term.base]

/-- **[R.15a.3.p2j.h201] Value at fixed light-front variables of `T_{0}Γ` of the left `ctCurrent`
handbag** ([R.15a.3.p2j.h195]): `(2π)^{−4}` times the factor of [GE.E14m] and the pre-integrand at
its momenta. -/
theorem termEvalDAt_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f)) (ℓ : LoopMomenta (ctCurrentLeft f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentLeft f).g.loops))⁻¹ *
        (((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) ⟨0, (hardMap (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1, 0,
              true⟩ η (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentLeft f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentLeft f R j0)
    rwa [C3] at this
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_ctCurrentLeft]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cutReps_ctHandbags f).1 ha
    ((eikCoord_ctHandbags f).1 R j0) (hardPlus_target_ctCurrentLeft f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2j.h202]** `T_{03}Γ` of the left `ctQuark` handbag has `hardPlus` the loop
([RG.11.d13]: the target half-edge `0` depends on it). -/
theorem hardPlus_pairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkLeft f)) (j : Fin (ctQuarkLeft f).g.loops) :
    (pairTermLeft f k R).hardPlus = some j := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkLeft f R j)
  have hl : List.finRange (ctQuarkLeft f).g.loops = [j] :=
    List.ext_get (by rw [List.length_finRange, List.length_singleton]; simp [FGraph.loops])
      fun n _ _ => hj _ _
  have ha : ((List.finRange (ctQuarkLeft f).g.nH).any fun h =>
      (ctQuarkLeft f).g.kind ((ctQuarkLeft f).g.vtx h) == .target &&
        R.loopCoeff h j != 0) = true :=
    List.any_eq_true.mpr ⟨0, List.mem_finRange _, by simp (config := {decide := true}) [h0]⟩
  simp only [pairTermLeft, addPair, kGluonsExcept, onShellHard, targetLoop, momProj, Term.base, hl,
    List.find?_cons, ha]

/-- **[R.15a.3.p2j.h203]** In `T_{03}Γ` of the left `ctQuark` handbag the cut line `2` (both ends
outside `A = {0, 3}`) sees the collinear projection of the loop, which flows into `H` through the
half-edge `3`: its plus coefficient [GE.E14l] is the loop coefficient. -/
theorem plusCoeff_pairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkLeft f)) (j : Fin (ctQuarkLeft f).g.loops) :
    plusCoeff (pairTermLeft f k R) j 2 = R.loopCoeff 2 j := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0, 3} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkLeft f R j)
    rcases loopCoeff_pm_ctQuarkLeft f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (pairTermLeft f k R).lsub 2 = (hardSub R {0, 3}).comp (MomSub.id _) := by
    simp [pairTermLeft, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, (MomSub.id (ctQuarkLeft f) a b).plus = 1 := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  simp [plusCoeff, Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hj _ j, hid]
  simp [FGraph.loops, pairTermLeft, addPair, kGluonsExcept, onShellHard, momProj, Term.base]

/-- **[R.15a.3.p2j.h204] Value at fixed light-front variables of `T_{03}Γ` of the left `ctQuark`
handbag** ([R.15a.3.p2j.h195]): `(2π)^{−4}` times the factor of [GE.E14m] and the pre-integrand at
its momenta. -/
theorem termEvalDAt_pairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkLeft f)) (ℓ : LoopMomenta (ctQuarkLeft f)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (pairTermLeft f k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (ctQuarkLeft f).g.loops))⁻¹ *
        (((hardMap (pairTermLeft f k R) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (pairTermLeft f k R)
            ⟨0, (hardMap (pairTermLeft f k R) 0 0 ℓ 0).1, 0, true⟩ η
            (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkLeft f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    rwa [C3] at this
  have hα : plusCoeff (pairTermLeft f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_pairTermLeft]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cutReps_ctHandbags f).2.2.1 ha
    ((eikCoord_ctHandbags f).2.2.1 R j0) (hardPlus_pairTermLeft f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2j.h205]** `T_{03}Γ` of the right `ctQuark` handbag has `hardPlus` the loop
([RG.11.d13]: the target half-edge `0` depends on it). -/
theorem hardPlus_pairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkRight f)) (j : Fin (ctQuarkRight f).g.loops) :
    (pairTermRight f k R).hardPlus = some j := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkRight f R j)
  have hl : List.finRange (ctQuarkRight f).g.loops = [j] :=
    List.ext_get (by rw [List.length_finRange, List.length_singleton]; simp [FGraph.loops])
      fun n _ _ => hj _ _
  have ha : ((List.finRange (ctQuarkRight f).g.nH).any fun h =>
      (ctQuarkRight f).g.kind ((ctQuarkRight f).g.vtx h) == .target &&
        R.loopCoeff h j != 0) = true :=
    List.any_eq_true.mpr ⟨0, List.mem_finRange _, by simp (config := {decide := true}) [h0]⟩
  simp only [pairTermRight, addPair, kGluonsExcept, onShellHard, targetLoop, momProj, Term.base, hl,
    List.find?_cons, ha]

/-- **[R.15a.3.p2j.h206]** In `T_{03}Γ` of the right `ctQuark` handbag the cut line `2` (both ends
outside `A = {0, 3}`) sees the collinear projection of the loop, which flows into `H` through the
half-edge `3`: its plus coefficient [GE.E14l] is the loop coefficient. -/
theorem plusCoeff_pairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkRight f)) (j : Fin (ctQuarkRight f).g.loops) :
    plusCoeff (pairTermRight f k R) j 2 = R.loopCoeff 2 j := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0, 3} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkRight f R j)
    rcases loopCoeff_pm_ctQuarkRight f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (pairTermRight f k R).lsub 2 = (hardSub R {0, 3}).comp (MomSub.id _) := by
    simp [pairTermRight, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, (MomSub.id (ctQuarkRight f) a b).plus = 1 := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  simp [plusCoeff, Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hj _ j, hid]
  simp [FGraph.loops, pairTermRight, addPair, kGluonsExcept, onShellHard, momProj, Term.base]

/-- **[R.15a.3.p2j.h207] Value at fixed light-front variables of `T_{03}Γ` of the right `ctQuark`
handbag** ([R.15a.3.p2j.h195]): `(2π)^{−4}` times the factor of [GE.E14m] and the pre-integrand at
its momenta. -/
theorem termEvalDAt_pairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkRight f)) (ℓ : LoopMomenta (ctQuarkRight f)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (pairTermRight f k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (ctQuarkRight f).g.loops))⁻¹ *
        (((hardMap (pairTermRight f k R) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (pairTermRight f k R)
            ⟨0, (hardMap (pairTermRight f k R) 0 0 ℓ 0).1, 0, true⟩ η
            (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkRight f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    rwa [C3] at this
  have hα : plusCoeff (pairTermRight f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_pairTermRight]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cutReps_ctHandbags f).2.2.2 ha
    ((eikCoord_ctHandbags f).2.2.2 R j0) (hardPlus_pairTermRight f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2j.h208]** With one loop `j0`, one cut line `c` and `plusCoeff t j0 c ≠ 0`, the
hard cut line [GE.E14n] exists (as in [R.15a.3.p2j.h195]). -/
theorem hardCut_isSome_of_oneCut {Γ : CutGraph nf} (t : Term Γ) (c : Fin Γ.g.nH)
    (hc : cutReps (Γ := Γ) = [c]) (j0 : Fin Γ.g.loops) (hα : plusCoeff t j0 c ≠ 0) :
    ∃ i, hardCut t j0 = some i := by
  letI : Unique (Fin (cutReps (Γ := Γ)).length) :=
    { default := ⟨0, by simp [hc]⟩
      uniq := fun i => Fin.ext (cutIdx_val_eq_zero c hc i) }
  have hl : List.finRange (cutReps (Γ := Γ)).length = [default] := by
    apply List.ext_get
    · simp [hc]
    · intro n h1 h2
      exact Subsingleton.elim _ _
  refine ⟨default, ?_⟩
  unfold hardCut
  simp only [hl, List.filter_cons, List.filter_nil, cutReps_get_of_oneCut c hc, ne_eq, hα,
    not_false_eq_true, decide_true, ite_true, List.all_cons, List.all_nil, beq_self_eq_true,
    Bool.true_or, Bool.and_true]

/-- **[R.15a.3.p2j.h209]** With one loop and one cut line `c` of coefficient `±1`, the solved
momentum [GE.E14c] of the loop is fixed by the light-front loop variable, the coefficients of `c`
and `q`: two such terms (possibly on different graphs) with equal data have equal solved loop
momenta. -/
theorem assembleD_loop_congr_of_oneCut {Γ Γ' : CutGraph nf} (t : Term Γ) (t' : Term Γ')
    (c : Fin Γ.g.nH) (c' : Fin Γ'.g.nH) (j0 : Fin Γ.g.loops) (j0' : Fin Γ'.g.loops)
    (hj : ∀ j, j = j0) (hj' : ∀ j, j = j0') (hc : cutReps (Γ := Γ) = [c])
    (hc' : cutReps (Γ := Γ') = [c'])
    (ha : t.route.loopCoeff c j0 = 1 ∨ t.route.loopCoeff c j0 = -1)
    (heik : eikCoord t.route j0 = false) (heik' : eikCoord t'.route j0' = false)
    (hca : t.route.loopCoeff c j0 = t'.route.loopCoeff c' j0')
    (hcq : t.route.qCoeff c = t'.route.qCoeff c') (hq : t.kin.q = t'.kin.q)
    (ℓ : LoopMomenta Γ) (ℓ' : LoopMomenta Γ') (hℓ : ℓ j0 = ℓ' j0') :
    lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ 0) =
        lineMomentum t'.route t'.kin.q c' (assembleD t' 0 0 ℓ' 0) ∧
      assembleD t 0 0 ℓ 0 j0 = assembleD t' 0 0 ℓ' 0 j0' := by
  have hne : t.route.loopCoeff c j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hne' : t'.route.loopCoeff c' j0' ≠ 0 := hca ▸ hne
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun j h => (h (hj j)).elim)
  have hs' : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ'.g.loops → M), ∑ j, g j = g j0' :=
    fun _ _ g => Fintype.sum_eq_single j0' (fun j h => (h (hj' j)).elim)
  have hlm : lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ 0) =
      lineMomentum t'.route t'.kin.q c' (assembleD t' 0 0 ℓ' 0) := by
    rw [lineMomentum_assembleD_of_oneCut t c j0 hj hc hne heik,
      lineMomentum_assembleD_of_oneCut t' c' j0' hj' hc' hne' heik']
    simp [lineMomentum, lcAdd, zlin, lcZsmul, fullOf, hs, hs', hca, hcq, hq, hℓ]
  refine ⟨hlm, ?_⟩
  have e := hlm
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, hs', hca, hcq, hq, LC.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have ha' : (t'.route.loopCoeff c' j0' : ℝ) ≠ 0 := by exact_mod_cast hne'
  rcases hA : assembleD t 0 0 ℓ 0 j0 with ⟨x1, x2, x3⟩
  rcases hB : assembleD t' 0 0 ℓ' 0 j0' with ⟨y1, y2, y3⟩
  rw [hA, hB] at e1 e2 e3
  simp only at e1 e2 e3
  rw [LC.mk.injEq]
  refine ⟨mul_left_cancel₀ ha' (by linarith), mul_left_cancel₀ ha' (by linarith),
    smul_right_injective _ ha' (add_right_cancel e3)⟩

/-- **[R.15a.3.p2j.h210]** With one loop and one cut line `c`, the slope [GE.E14l] is
`−cutTarget/p⁺` of `c`. -/
theorem cutSlope_of_oneCut {Γ : CutGraph nf} (t : Term Γ) (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops)
    (hj : ∀ j, j = j0) (hc : cutReps (Γ := Γ) = [c]) (hne : t.route.loopCoeff c j0 ≠ 0)
    (heik : eikCoord t.route j0 = false) (L : FullLoop Γ) (k : Fin (cutReps (Γ := Γ)).length) :
    cutSlope t 0 0 L j0 k =
      -(cutTarget t 0 0 L c / (lineMomentum t.route t.kin.q c L).plus) := by
  have hs := solveLoops_eq_of_oneCut t c j0 hj hc hne heik
  haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) :=
    ⟨fun a b => Fin.ext ((cutIdx_val_eq_zero c hc a).trans (cutIdx_val_eq_zero c hc b).symm)⟩
  have hmat : cutMat t k k = (t.route.loopCoeff c j0 : ℝ) := by
    have h0 := cutIdx_val_eq_zero c hc k
    simp only [cutMat, hs, h0, cutReps_get_of_oneCut c hc k]
    rfl
  have hne' : (t.route.loopCoeff c j0 : ℝ) ≠ 0 := by exact_mod_cast hne
  unfold cutSlope
  rw [inv_mulVec_of_subsingleton _ k (by rw [hmat]; exact hne'), hmat]
  simp only [cutReps_get_of_oneCut c hc k]
  field_simp

/-- **[GE.E14m.h1]** Equal substituted cut momenta remain equal after the same change
to the photon contribution on both sides. -/
theorem factorPropMom_eq {Γ Γ' : CutGraph nf} (t : Term Γ) (t' : Term Γ')
    (c : Fin Γ.g.nH) (c' : Fin Γ'.g.nH) (L : FullLoop Γ) (L' : FullLoop Γ')
    (hcq : t.route.qCoeff c = t'.route.qCoeff c') (hq : t.kin.q = t'.kin.q)
    (hqFactor : t.factorTerm.kin.q = t'.factorTerm.kin.q)
    (h : t.propMom c L = t'.propMom c' L') :
    t.factorTerm.propMom c L = t'.factorTerm.propMom c' L' := by
  let a := zlin (t.route.loopCoeff c) ((t.lsub c).apply L)
  let b := zlin (t'.route.loopCoeff c') ((t'.lsub c').apply L')
  let p := lcZsmul (t'.route.qCoeff c') t'.kin.q
  have he : lcAdd a p = lcAdd b p := by
    simpa only [a, b, p, Term.propMom, lineMomentum, hcq, hq] using h
  have hab : a = b := by
    obtain ⟨e1, e2, e3⟩ : a.plus = b.plus ∧ a.minus = b.minus ∧ a.perp = b.perp := by
      simpa [lcAdd, lcNeg, add_assoc] using congrArg (fun v => lcAdd v (lcNeg p)) he
    show (⟨a.plus, a.minus, a.perp⟩ : LC) = ⟨b.plus, b.minus, b.perp⟩
    rw [e1, e2, e3]
  change lcAdd a (lcZsmul (t.route.qCoeff c) t.factorTerm.kin.q) =
    lcAdd b (lcZsmul (t'.route.qCoeff c') t'.factorTerm.kin.q)
  rw [hab, hcq, hqFactor]

/-- **[R.15a.3.p2j.h211] Congruence of the on-shell hard kinematics** [GE.E14m] of two one-loop,
one-cut `hardPlus` terms (possibly on different graphs): equal cut-line coefficients, equal `q`,
equal plus coefficients and equal substituted cut momenta at `ℓ⁺ = 0` give equal Jacobian factors
and equal hard loop momenta at equal light-front variables. -/
theorem hardMap_congr_of_oneCut {Γ Γ' : CutGraph nf} (t : Term Γ) (t' : Term Γ')
    (c : Fin Γ.g.nH) (c' : Fin Γ'.g.nH) (j0 : Fin Γ.g.loops) (j0' : Fin Γ'.g.loops)
    (hj : ∀ j, j = j0) (hj' : ∀ j, j = j0') (hc : cutReps (Γ := Γ) = [c])
    (hc' : cutReps (Γ := Γ') = [c'])
    (ha : t.route.loopCoeff c j0 = 1 ∨ t.route.loopCoeff c j0 = -1)
    (heik : eikCoord t.route j0 = false) (heik' : eikCoord t'.route j0' = false)
    (hp : t.hardPlus = some j0) (hp' : t'.hardPlus = some j0')
    (hα : plusCoeff t j0 c ≠ 0) (hαe : plusCoeff t j0 c = plusCoeff t' j0' c')
    (hca : t.route.loopCoeff c j0 = t'.route.loopCoeff c' j0')
    (hcq : t.route.qCoeff c = t'.route.qCoeff c') (hq : t.kin.q = t'.kin.q)
    (hqFactor : t.factorTerm.kin.q = t'.factorTerm.kin.q)
    (hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 → t.propMom c L = t'.propMom c' L')
    (ℓ : LoopMomenta Γ) (ℓ' : LoopMomenta Γ') (hℓ : ℓ j0 = ℓ' j0') :
    (hardMap t 0 0 ℓ 0).2 = (hardMap t' 0 0 ℓ' 0).2 ∧
      (hardMap t 0 0 ℓ 0).1 j0 = (hardMap t' 0 0 ℓ' 0).1 j0' := by
  have hne : t.route.loopCoeff c j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hne' : t'.route.loopCoeff c' j0' ≠ 0 := hca ▸ hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut t c hc j0 hα
  obtain ⟨i', hi'⟩ := hardCut_isSome_of_oneCut t' c' hc' j0' (hαe ▸ hα)
  obtain ⟨hlm, hL⟩ := assembleD_loop_congr_of_oneCut t t' c c' j0 j0' hj hj' hc hc' ha heik
    heik' hca hcq hq ℓ ℓ' hℓ
  have hs := solveLoops_eq_of_oneCut t c j0 hj hc hne heik
  have hs' := solveLoops_eq_of_oneCut t' c' j0' hj' hc' hne' heik'
  have hcl : cutLoop t j0 = true := by simp [cutLoop, hs]
  have hcl' : cutLoop t' j0' = true := by simp [cutLoop, hs']
  have hidx : (solveLoops t).idxOf j0 < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have hidx' : (solveLoops t').idxOf j0' < (cutReps (Γ := Γ')).length := by simp [hs', hc']
  have hct : cutTarget t 0 0 (assembleD t 0 0 ℓ 0) c =
      cutTarget t' 0 0 (assembleD t' 0 0 ℓ' 0) c' := by
    simp only [cutTarget, hlm, mul_zero, zero_div]
  have hp0' : t.factorTerm.propMom c (Function.update (assembleD t 0 0 ℓ 0) j0
        ⟨0, (assembleD t 0 0 ℓ 0 j0).minus, (assembleD t 0 0 ℓ 0 j0).perp⟩) =
      t'.factorTerm.propMom c' (Function.update (assembleD t' 0 0 ℓ' 0) j0'
        ⟨0, (assembleD t' 0 0 ℓ' 0 j0').minus, (assembleD t' 0 0 ℓ' 0 j0').perp⟩) :=
    factorPropMom_eq t t' c c' _ _ hcq hq hqFactor (hp0 _ _ (by simp) (by simp))
  unfold hardMap
  simp only [hp, hp', hi, hi', hcl, hcl', dif_pos hidx, dif_pos hidx', if_true,
    cutReps_get_of_oneCut c hc, cutReps_get_of_oneCut c' hc',
    cutSlope_of_oneCut t c j0 hj hc hne heik, cutSlope_of_oneCut t' c' j0' hj' hc' hne' heik']
  rw [hp0', hαe, hct, hlm, hca, hL]
  simp

/-- **[R.15a.3.p2j.h212]** On one-loop graphs, half-edges with equal coefficients carry equal
momenta at equal loop momenta (cross-graph form of [R.15a.3.p2j.h65]). -/
theorem lineMomentum_congr_oneLoop {Γ Γ' : CutGraph nf} (R : MomentumRouting Γ)
    (R' : MomentumRouting Γ') (q : LC) (h : Fin Γ.g.nH) (h' : Fin Γ'.g.nH) (j0 : Fin Γ.g.loops)
    (j0' : Fin Γ'.g.loops) (hj : ∀ j, j = j0) (hj' : ∀ j, j = j0')
    (hl : R.loopCoeff h j0 = R'.loopCoeff h' j0') (hq : R.qCoeff h = R'.qCoeff h')
    (L : FullLoop Γ) (L' : FullLoop Γ') (hL : L j0 = L' j0') :
    lineMomentum R q h L = lineMomentum R' q h' L' := by
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun j h => (h (hj j)).elim)
  have hs' : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ'.g.loops → M), ∑ j, g j = g j0' :=
    fun _ _ g => Fintype.sum_eq_single j0' (fun j h => (h (hj' j)).elim)
  simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hs', hl, hq, hL]

/-- **[R.15a.3.p2j.h213]** In `T_{0}Γ` of the right `ctCurrent` handbag the cut line `2` carries the
collinear projection `(ℓ⁺, 0, 0_T)` of the loop momentum. -/
theorem propMom_two_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f))
    (L : FullLoop (ctCurrentRight f)) :
    (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).propMom 2 L =
            lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentRight f R j)
    rcases loopCoeff_pm_ctCurrentRight f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).lsub 2 = (hardSub R
          {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, MomSub.id (ctCurrentRight f) a b = if a = b then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩ := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  have hr : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  rw [Term.propMom, hls, hr, hkq]
  congr 1
  funext j
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctCurrentRight f).g.loops → M), ∑ x, g x = g
      j :=
    fun _ _ g => Fintype.sum_eq_single j (fun x h => (h (hj x j)).elim)
  simp [MomSub.apply, CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hid, hs]

/-- **[R.15a.3.p2j.h214]** In `T_{03}Γ` of the right `ctQuark` handbag the cut line `2` carries the
collinear projection `(ℓ⁺, 0, 0_T)` of the loop momentum. -/
theorem propMom_two_pairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkRight f))
    (L : FullLoop (ctQuarkRight f)) :
    (pairTermRight f k R).propMom 2 L = lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0, 3} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkRight f R j)
    rcases loopCoeff_pm_ctQuarkRight f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (pairTermRight f k R).lsub 2 = (hardSub R {0, 3}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, MomSub.id (ctQuarkRight f) a b = if a = b then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩ := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  have hr : (pairTermRight f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (pairTermRight f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  rw [Term.propMom, hls, hr, hkq]
  congr 1
  funext j
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctQuarkRight f).g.loops → M), ∑ x, g x = g j :=
    fun _ _ g => Fintype.sum_eq_single j (fun x h => (h (hj x j)).elim)
  simp [MomSub.apply, CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hid, hs]

/-- **[R.15a.3.p2j.h215] Pointwise partner identity of the projected right terms** ([GE.E29],
[R.15a.3.p2j.h194], [R.15a.3.p2j.h211]): if the routings give the cut line `2` the same
coefficients of the loop and of `q`, then at equal light-front loop variables the value of
`T_{03}Γ` of the right `ctQuark` handbag is `−k²/(k² − iη)` times that of `T_{0}Γ` of its
`ctCurrent` partner, up to the ratio of the labelling factors. -/
theorem termEvalDAt_pairTermRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (R' : MomentumRouting (ctCurrentRight f))
    (j0 : Fin (ctQuarkRight f).g.loops) (j0' : Fin (ctCurrentRight f).g.loops)
    (hca : R.loopCoeff 2 j0 = R'.loopCoeff 2 j0') (hcq : R.qCoeff 2 = R'.qCoeff 2)
    (ℓ : LoopMomenta (ctQuarkRight f)) (ℓ' : LoopMomenta (ctCurrentRight f)) (hℓ : ℓ j0 = ℓ' j0')
    (η : ℝ) (ε : ℂ) :
    termEvalDAt (pairTermRight f k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false ((pairTermRight f k R).factorTerm.propMom 4
          (hardMap (pairTermRight f k R) 0 0 ℓ 0).1) η) *
          termEvalDAt (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η
                  ε := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  obtain ⟨C1, Q1, C3, Q3, -, -⟩ := coeff_ctQuarkRight f R
  obtain ⟨C1', Q1', C3', Q3'⟩ := coeff_ctCurrentRight f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    rwa [C3] at this
  have hr : (pairTermRight f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hr' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).route = R' := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (pairTermRight f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (pairTermRight f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_pairTermRight]
    rcases ha with h | h <;> simp [h]
  have hαe : plusCoeff (pairTermRight f k R) j0 2 = plusCoeff (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) j0' 2 := by
    rw [plusCoeff_pairTermRight, plusCoeff_target_ctCurrentRight, hca]
  have hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 →
      (pairTermRight f k R).propMom 2 L = (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).propMom 2 L' := by
    intro L L' h1 h2
    rw [propMom_two_pairTermRight, propMom_two_target_ctCurrentRight]
    exact lineMomentum_congr_oneLoop R R' k.q 2 2 j0 j0' (hj · j0) (hj' · j0') hca hcq _ _
      (by simp [h1, h2])
  obtain ⟨h2eq, hLeq⟩ := hardMap_congr_of_oneCut (pairTermRight f k R) (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 2 2 j0 j0'
    (hj · j0) (hj' · j0') (cutReps_ctHandbags f).2.2.2 (cutReps_ctHandbags f).2.1
    (by rw [hr]; exact ha) (by rw [hr]; exact (eikCoord_ctHandbags f).2.2.2 R j0)
    (by rw [hr']; exact (eikCoord_ctHandbags f).2.1 R' j0')
    (hardPlus_pairTermRight f k R j0) (hardPlus_target_ctCurrentRight f k R' j0') hα hαe
    (by rw [hr, hr']; exact hca) (by rw [hr, hr']; exact hcq) (by rw [hkq, hkq']) rfl hp0 ℓ ℓ' hℓ
  have hvb : ∀ (Γ : CutGraph nf) (ρ : MomentumRouting Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ),
      (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro Γ ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hm0 := lineMomentum_congr_oneLoop R R' k.q 0 0 j0 j0' (hj · j0) (hj' · j0')
    (by rw [C3, C3', hca]) (by rw [Q3, Q3', hcq]) _ _ hLeq
  have hm1 := lineMomentum_congr_oneLoop R R' k.q 1 1 j0 j0' (hj · j0) (hj' · j0')
    (by rw [C1, C1', C3, C3', hca]) (by rw [Q1, Q1', Q3, Q3', hcq]) _ _ hLeq
  have hcut := lineMomentum_congr_oneLoop R R' (factorKin k).q 2 2 j0 j0' (hj · j0) (hj' · j0') hca hcq
    (fun j => (⟨((hardMap (pairTermRight f k R) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus,
            0, 0⟩ : LC)) (by simp [hLeq])
  rw [termEvalDAt_pairTermRight, termEvalDAt_target_ctCurrentRight,
    preIntegrandD_pairTermRight_eq f k hk R R' ⟨0, (hardMap (pairTermRight f k R) 0 0 ℓ 0).1, 0,
      true⟩ ⟨0, (hardMap (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1, 0,
              true⟩ rfl rfl
      (by rw [hvb, hvb]; exact hm0) (by rw [hvb, hvb]; exact hm1)
      (by exact (propMom_two_pairTermRight f (factorKin k) R _).trans (hcut.trans (propMom_two_target_ctCurrentRight f (factorKin k) R' _).symm)),
    h2eq]
  have hpow : ((2 * Real.pi : ℂ) ^ (4 * (ctQuarkRight f).g.loops))⁻¹ =
      ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentRight f).g.loops))⁻¹ := by
    simp [FGraph.loops]
  rw [hpow]
  ring

/-- **[R.15a.3.p2j.h216]** In `T_{0}Γ` of the left `ctCurrent` handbag the cut line `2` carries the
collinear projection `(ℓ⁺, 0, 0_T)` of the loop momentum. -/
theorem propMom_two_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f))
    (L : FullLoop (ctCurrentLeft f)) :
    (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).propMom 2 L =
            lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentLeft f R j)
    rcases loopCoeff_pm_ctCurrentLeft f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).lsub 2 = (hardSub R
          {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, MomSub.id (ctCurrentLeft f) a b = if a = b then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩ := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  have hr : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  rw [Term.propMom, hls, hr, hkq]
  congr 1
  funext j
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctCurrentLeft f).g.loops → M), ∑ x, g x = g
      j :=
    fun _ _ g => Fintype.sum_eq_single j (fun x h => (h (hj x j)).elim)
  simp [MomSub.apply, CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hid, hs]

/-- **[R.15a.3.p2j.h217]** In `T_{03}Γ` of the left `ctQuark` handbag the cut line `2` carries the
collinear projection `(ℓ⁺, 0, 0_T)` of the loop momentum. -/
theorem propMom_two_pairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkLeft f))
    (L : FullLoop (ctQuarkLeft f)) :
    (pairTermLeft f k R).propMom 2 L = lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0, 3} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkLeft f R j)
    rcases loopCoeff_pm_ctQuarkLeft f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (pairTermLeft f k R).lsub 2 = (hardSub R {0, 3}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, MomSub.id (ctQuarkLeft f) a b = if a = b then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩ := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  have hr : (pairTermLeft f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (pairTermLeft f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  rw [Term.propMom, hls, hr, hkq]
  congr 1
  funext j
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctQuarkLeft f).g.loops → M), ∑ x, g x = g j :=
    fun _ _ g => Fintype.sum_eq_single j (fun x h => (h (hj x j)).elim)
  simp [MomSub.apply, CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hid, hs]

/-- **[R.15a.3.p2j.h218] Pointwise partner identity of the projected left terms** ([GE.E29],
[R.15a.3.p2j.h194], [R.15a.3.p2j.h211]): if the routings give the cut line `2` the same
coefficients of the loop and of `q`, then at equal light-front loop variables the value of
`T_{03}Γ` of the left `ctQuark` handbag is `−k²/(k² + iη)` times that of `T_{0}Γ` of its
`ctCurrent` partner, up to the ratio of the labelling factors. -/
theorem termEvalDAt_pairTermLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (R' : MomentumRouting (ctCurrentLeft f))
    (j0 : Fin (ctQuarkLeft f).g.loops) (j0' : Fin (ctCurrentLeft f).g.loops)
    (hca : R.loopCoeff 2 j0 = R'.loopCoeff 2 j0') (hcq : R.qCoeff 2 = R'.qCoeff 2)
    (ℓ : LoopMomenta (ctQuarkLeft f)) (ℓ' : LoopMomenta (ctCurrentLeft f)) (hℓ : ℓ j0 = ℓ' j0')
    (η : ℝ) (ε : ℂ) :
    termEvalDAt (pairTermLeft f k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true ((pairTermLeft f k R).factorTerm.propMom 6
          (hardMap (pairTermLeft f k R) 0 0 ℓ 0).1) η) *
          termEvalDAt (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η
                  ε := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  obtain ⟨C1, Q1, C3, Q3, -, -⟩ := coeff_ctQuarkLeft f R
  obtain ⟨C1', Q1', C3', Q3'⟩ := coeff_ctCurrentLeft f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    rwa [C3] at this
  have hr : (pairTermLeft f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hr' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).route = R' := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (pairTermLeft f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (pairTermLeft f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_pairTermLeft]
    rcases ha with h | h <;> simp [h]
  have hαe : plusCoeff (pairTermLeft f k R) j0 2 = plusCoeff (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) j0' 2 := by
    rw [plusCoeff_pairTermLeft, plusCoeff_target_ctCurrentLeft, hca]
  have hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 →
      (pairTermLeft f k R).propMom 2 L = (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).propMom 2 L' := by
    intro L L' h1 h2
    rw [propMom_two_pairTermLeft, propMom_two_target_ctCurrentLeft]
    exact lineMomentum_congr_oneLoop R R' k.q 2 2 j0 j0' (hj · j0) (hj' · j0') hca hcq _ _
      (by simp [h1, h2])
  obtain ⟨h2eq, hLeq⟩ := hardMap_congr_of_oneCut (pairTermLeft f k R) (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 2 2 j0 j0'
    (hj · j0) (hj' · j0') (cutReps_ctHandbags f).2.2.1 (cutReps_ctHandbags f).1
    (by rw [hr]; exact ha) (by rw [hr]; exact (eikCoord_ctHandbags f).2.2.1 R j0)
    (by rw [hr']; exact (eikCoord_ctHandbags f).1 R' j0')
    (hardPlus_pairTermLeft f k R j0) (hardPlus_target_ctCurrentLeft f k R' j0') hα hαe
    (by rw [hr, hr']; exact hca) (by rw [hr, hr']; exact hcq) (by rw [hkq, hkq']) rfl hp0 ℓ ℓ' hℓ
  have hvb : ∀ (Γ : CutGraph nf) (ρ : MomentumRouting Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ),
      (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro Γ ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hm0 := lineMomentum_congr_oneLoop R R' k.q 0 0 j0 j0' (hj · j0) (hj' · j0')
    (by rw [C3, C3', hca]) (by rw [Q3, Q3', hcq]) _ _ hLeq
  have hm1 := lineMomentum_congr_oneLoop R R' k.q 1 1 j0 j0' (hj · j0) (hj' · j0')
    (by rw [C1, C1', C3, C3', hca]) (by rw [Q1, Q1', Q3, Q3', hcq]) _ _ hLeq
  have hcut := lineMomentum_congr_oneLoop R R' (factorKin k).q 2 2 j0 j0' (hj · j0) (hj' · j0') hca hcq
    (fun j => (⟨((hardMap (pairTermLeft f k R) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus,
            0, 0⟩ : LC)) (by simp [hLeq])
  rw [termEvalDAt_pairTermLeft, termEvalDAt_target_ctCurrentLeft,
    preIntegrandD_pairTermLeft_eq f k hk R R' ⟨0, (hardMap (pairTermLeft f k R) 0 0 ℓ 0).1, 0,
      true⟩ ⟨0, (hardMap (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1, 0,
              true⟩ rfl rfl
      (by rw [hvb, hvb]; exact hm0) (by rw [hvb, hvb]; exact hm1)
      (by exact (propMom_two_pairTermLeft f (factorKin k) R _).trans (hcut.trans (propMom_two_target_ctCurrentLeft f (factorKin k) R' _).symm)),
    h2eq]
  have hpow : ((2 * Real.pi : ℂ) ^ (4 * (ctQuarkLeft f).g.loops))⁻¹ =
      ((2 * Real.pi : ℂ) ^ (4 * (ctCurrentLeft f).g.loops))⁻¹ := by
    simp [FGraph.loops]
  rw [hpow]
  ring

end CtGraphs

end DISFact
