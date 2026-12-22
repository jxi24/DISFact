import DISFact.Assembly.PartnerIdentityAnti
import DISFact.Assembly.PartnerIdentityProjected

/-!
# Antiquark handbag matrices at regulated direction zero (B63)
-/

namespace DISFact

open GE

namespace CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h28]** The bare left antiquark current-counterterm handbag uses
the physical slash at half-edge `2` in the reversed chain. -/
theorem chainMatTD_antiCtCurrentLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtCurrentLeft f))
    (H : HardSplit (antiCtCurrentLeft f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [1, 5, 3] μT =
      ((k.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec k.projectorP) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hi : innerGluonReps (Γ := antiCtCurrentLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtCurrentLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (k.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(k.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2m.h29]** The bare right antiquark current-counterterm handbag uses
the physical slash at half-edge `2` in the reversed chain. -/
theorem chainMatTD_antiCtCurrentRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtCurrentRight f))
    (H : HardSplit (antiCtCurrentRight f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 6 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [1, 5, 3] μT =
      ((k.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec k.projectorP) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hi : innerGluonReps (Γ := antiCtCurrentRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtCurrentRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (k.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(k.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2m.h30]** The projected left antiquark current-counterterm handbag
has the Born hard matrix along the reversed flow. -/
theorem pairHardMatD_antiCtCurrentLeft (f : Fin nf) (t : Term (antiCtCurrentLeft f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtCurrentLeft f)) (hH : H.dir = 0) (η : ℝ)
    (d : ℂ) (pm : PhotonMode) (μT : Fin 6 → Fin 4) :
    pairHardMatD t H η d pm [1, 5, 3] μT =
      ((t.kin.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hi : innerGluonReps (Γ := antiCtCurrentLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtCurrentLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2m.h31]** The projected right antiquark current-counterterm handbag
has the Born hard matrix along the reversed flow. -/
theorem pairHardMatD_antiCtCurrentRight (f : Fin nf) (t : Term (antiCtCurrentRight f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtCurrentRight f)) (hH : H.dir = 0) (η : ℝ)
    (d : ℂ) (pm : PhotonMode) (μT : Fin 6 → Fin 4) :
    pairHardMatD t H η d pm [1, 5, 3] μT =
      ((t.kin.charge f : ℂ) ^ 2) •
        photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hi : innerGluonReps (Γ := antiCtCurrentRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtCurrentRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj] <;>
  first
  | rw [flatMatD_metric_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_lT, photonChainMat]
  all_goals
    congr 1
    first
    | linear_combination (-(2 - d) * (t.kin.charge f : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-(t.kin.charge f : ℂ) ^ 2) * Complex.I_sq

/-- **[R.15a.3.p2m.h32]** The left antiquark quark-counterterm hard matrix vanishes
when the vertex and propagator see the same lightlike momentum along the fermion flow. -/
theorem pairHardMatD_antiCtQuarkLeft_eq_zero (f : Fin nf) (t : Term (antiCtQuarkLeft f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtQuarkLeft f)) (hH : H.dir = 0)
    (hw : LC.dot (t.propMom 3 H.loops) (t.propMom 3 H.loops) = 0)
    (hv : t.vertexMom 7 H.loops = t.propMom 3 H.loops) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (μT : Fin 8 → Fin 4) :
    pairHardMatD t H η d pm [1, 5, 3, 7] μT = 0 := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 3 = 0 := by
    simp [sqD, hl, hw]
  have hi : innerGluonReps (Γ := antiCtQuarkLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtQuarkLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have hww : DiracModel4.γ (cvec (t.propMom 3 H.loops)) * DiracModel4.γ (cvec (t.propMom 3 H.loops))
      = 0 := by
    rw [DiracModel4.slash_mul_self, g_cvec, hw]; simp
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, hsq, hv] <;>
  first
  | rw [flatMatD_metric_ctR_lT]
  | rw [flatMatD_momenta_ctR_lT]
  all_goals first
    | simp [hww]
    | simp [mul_assoc, hww]
    | simp [← mul_assoc, hww]

/-- **[R.15a.3.p2m.h33]** The right antiquark quark-counterterm hard matrix vanishes
when the vertex and propagator see the same lightlike momentum along the fermion flow. -/
theorem pairHardMatD_antiCtQuarkRight_eq_zero (f : Fin nf) (t : Term (antiCtQuarkRight f))
    (hins : t.ins = fun _ => 1)
    (hres : ∀ e, t.res e = none) (H : HardSplit (antiCtQuarkRight f)) (hH : H.dir = 0)
    (hw : LC.dot (t.propMom 7 H.loops) (t.propMom 7 H.loops) = 0)
    (hv : t.vertexMom 7 H.loops = t.propMom 7 H.loops) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (μT : Fin 8 → Fin 4) :
    pairHardMatD t H η d pm [1, 7, 5, 3] μT = 0 := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 7 = 0 := by
    simp [sqD, hl, hw]
  have hi : innerGluonReps (Γ := antiCtQuarkRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtQuarkRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have hww : DiracModel4.γ (cvec (t.propMom 7 H.loops)) * DiracModel4.γ (cvec (t.propMom 7 H.loops))
      = 0 := by
    rw [DiracModel4.slash_mul_self, g_cvec, hw]; simp
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, hsq, hv] <;>
  first
  | rw [flatMatD_metric_ct_lT]
  | rw [flatMatD_momenta_ct_lT]
  all_goals simp [mul_assoc, hww]

/-- **[R.15a.3.p2m.h34]** When all loops are projected, a line internal to the hard part
with no `q` coefficient has lightlike momentum. -/
theorem dot_propMom_momProj_eq_zero {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (A : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) (L : FullLoop Γ)
    (hout : Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A)
    (hin : ∀ j, j ∈ inflowLoops R A) (hq : R.qCoeff h = 0) :
    LC.dot ((momProj A (Term.base k R)).propMom h L)
      ((momProj A (Term.base k R)).propMom h L) = 0 := by
  have hc : ∀ j j', ((hardSub R A).comp (MomSub.id _) j j').minus = 0 ∧
      ((hardSub R A).comp (MomSub.id _) j j').perp = 0 := by
    intro j j'
    simp [MomSub.comp, hardSub, hin, apply_ite, CompScale.collinear]
  have hm : ((momProj A (Term.base k R)).propMom h L).minus = 0 := by
    simp [Term.propMom, momProj, hout, Term.base, lineMomentum, lcAdd, zlin, lcZsmul,
      MomSub.apply, CompScale.apply, hc, hq]
  have hp : ((momProj A (Term.base k R)).propMom h L).perp = 0 := by
    simp [Term.propMom, momProj, hout, Term.base, lineMomentum, lcAdd, zlin, lcZsmul,
      MomSub.apply, CompScale.apply, hc, hq]
  simp [LC.dot, hm, hp]

/-- **[R.15a.3.p2m.h35]** On the left antiquark handbag, conservation at vertex `3` equates
the coefficients of the quark line `3` entering that vertex and its outgoing line `7`. -/
theorem coeff_seven_three_antiCtQuarkLeft (f : Fin nf)
    (R : MomentumRouting (antiCtQuarkLeft f)) :
    R.loopCoeff 7 = R.loopCoeff 3 ∧ R.qCoeff 7 = R.qCoeff 3 := by
  refine ⟨?_, ?_⟩
  · funext j
    have e3 := congrFun (R.cons_loop 3) j
    have p6 := congrFun (R.pair_loop 6) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 p6
    omega
  · have e3 := R.cons_q 3
    have p6 := R.pair_q 6
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e3 p6
    omega

/-- **[R.15a.3.p2m.h36]** The target-only projection of the left antiquark
quark-counterterm handbag has zero pre-integrand at regulated direction zero. -/
theorem preIntegrandD_antiCtQuarkLeft_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (hq : R.qCoeff 3 = 0)
    (H : HardSplit (antiCtQuarkLeft f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d = 0 := by
  have hc0 : openChain (Term.base k R) = some [1, 5, 3, 7] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [1, 5, 3, 7] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := antiCtQuarkLeft f) [1, 5, 3, 7] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [1, 5, 3, 7] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (antiCtQuarkLeft f).g.nV).find?
      (fun v => (antiCtQuarkLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨7, by simp [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0
      (loopCoeff_pm_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R) j)
    have e := congrFun (R.pair_loop 0) j
    change R.loopCoeff 7 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  let t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R))))
  have hw : LC.dot (t.factorTerm.propMom 3 H.loops) (t.factorTerm.propMom 3 H.loops) = 0 :=
    dot_propMom_momProj_eq_zero (factorKin k) R {0} 3 H.loops (by simp) hin hq
  have hv : t.factorTerm.vertexMom 7 H.loops = t.factorTerm.propMom 3 H.loops := by
    obtain ⟨hl, hq'⟩ := coeff_seven_three_antiCtQuarkLeft f R
    simp only [t, Term.factorTerm, Term.vertexMom, Term.propMom, addPair, kGluonsExcept, onShellHard, momProj,
      Term.base]
    change lineMomentum R (factorKin k).q 7 _ = lineMomentum R (factorKin k).q 3 _
    rw [lineMomentum_congr R (factorKin k).q 7 3 (congrFun hl) hq']
    simp (config := {decide := true})
  have hM : ∀ pm μT, pairHardMatD t.factorTerm H η d pm [1, 5, 3, 7] μT = 0 :=
    fun pm μT => pairHardMatD_antiCtQuarkLeft_eq_zero f t.factorTerm rfl (fun _ => rfl) H hH hw hv η d pm μT
  change preIntegrandD t H η d = 0
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [show pairChain t = some [1, 5, 3, 7] from hch, hfind]
  simp only [show t.pairProj = [.quark 0 1] from hp, hT, ite_true]
  unfold preIntegrandPPT
  simp [show t.pairProj = [.quark 0 1] from hp, hM]

/-- **[R.15a.3.p2m.h37]** The target-only projection of the right antiquark
quark-counterterm handbag has zero pre-integrand at regulated direction zero. -/
theorem preIntegrandD_antiCtQuarkRight_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (hq : R.qCoeff 7 = 0)
    (H : HardSplit (antiCtQuarkRight f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d = 0 := by
  have hc0 : openChain (Term.base k R) = some [1, 7, 5, 3] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [1, 7, 5, 3] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := antiCtQuarkRight f) [1, 7, 5, 3] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [1, 7, 5, 3] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (antiCtQuarkRight f).g.nV).find?
      (fun v => (antiCtQuarkRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0
      (loopCoeff_pm_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R) j)
    have e := congrFun (R.pair_loop 0) j
    change R.loopCoeff 3 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  let t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R))))
  have hw : LC.dot (t.factorTerm.propMom 7 H.loops) (t.factorTerm.propMom 7 H.loops) = 0 :=
    dot_propMom_momProj_eq_zero (factorKin k) R {0} 7 H.loops (by simp) hin hq
  have hv : t.factorTerm.vertexMom 7 H.loops = t.factorTerm.propMom 7 H.loops := Term.vertexMom_eq_propMom _ 7 (by
    simp [t, addPair, kGluonsExcept, onShellHard, momProj, Term.base, Term.factorTerm]) H.loops
  have hM : ∀ pm μT, pairHardMatD t.factorTerm H η d pm [1, 7, 5, 3] μT = 0 :=
    fun pm μT => pairHardMatD_antiCtQuarkRight_eq_zero f t.factorTerm rfl (fun _ => rfl) H hH hw hv η d pm μT
  change preIntegrandD t H η d = 0
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [show pairChain t = some [1, 7, 5, 3] from hch, hfind]
  simp only [show t.pairProj = [.quark 0 1] from hp, hT, ite_true]
  unfold preIntegrandPPT
  simp [show t.pairProj = [.quark 0 1] from hp, hM]

set_option maxHeartbeats 1000000 in
-- Reducing the routed expression and its approximation requires extra unfolding.
/-- **[R.15a.3.p2m.h38]** The target-only approximation of the left antiquark
quark-counterterm handbag has zero dim-reg value. -/
theorem evalD_target_antiCtQuarkLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (antiCtQuarkLeft f) i x Q μr)) ε = 0 := by
  obtain ⟨R, hR, hS⟩ := routing_antiCtQuarkLeft f
  have hD := antiCtQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h7 : R.qCoeff 7 = 0 := by
    refine hA 7 ((CutGraph.mem_regionUnion _).mpr
      ⟨⟨{0, 3}, (CutGraph.isRegion_dual_fields (ctQuarkLeft f) _).mpr
        (isRegion_ctQuarkLeft_pair f)⟩, ?_⟩)
    change (3 : Fin 4) ∈ {0, 3}
    simp
  have hq : R.qCoeff 3 = 0 :=
    (coeff_seven_three_antiCtQuarkLeft f R).2 ▸ h7
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, antiCtQuarkLeft_approxTerm_target,
    evalD_single, one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD_dir D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro L η d
  exact preIntegrandD_antiCtQuarkLeft_target f _ rfl R hq _ rfl η d

set_option maxHeartbeats 2500000 in
-- Reducing the routed expression and its approximation requires extra unfolding.
/-- **[R.15a.3.p2m.h39]** The target-only approximation of the right antiquark
quark-counterterm handbag has zero dim-reg value. -/
theorem evalD_target_antiCtQuarkRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (antiCtQuarkRight f) i x Q μr)) ε = 0 := by
  obtain ⟨R, hR, hS⟩ := routing_antiCtQuarkRight f
  have hD := antiCtQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h7 : R.qCoeff 7 = 0 := by
    refine hA 7 ((CutGraph.mem_regionUnion _).mpr
      ⟨⟨{0, 3}, (CutGraph.isRegion_dual_fields (ctQuarkRight f) _).mpr
        (isRegion_ctQuarkRight_pair f)⟩, ?_⟩)
    change (3 : Fin 4) ∈ {0, 3}
    simp
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, antiCtQuarkRight_approxTerm_target,
    evalD_single, one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD_dir D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro L η d
  exact preIntegrandD_antiCtQuarkRight_target f _ rfl R h7 _ rfl η d

/-- **[R.15a.3.p2m.h40]** The bare left antiquark quark-counterterm chain reduces to the
charge-weighted physical cut matrix times the regulated counterterm ratio. -/
theorem chainMatTD_antiCtQuarkLeft (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtQuarkLeft f))
    (H : HardSplit (antiCtQuarkLeft f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 8 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [1, 5, 3, 7] μT =
      (-((k.charge f : ℂ) ^ 2) *
          ((LC.dot ((Term.base k R).propMom 3 H.loops) ((Term.base k R).propMom 3 H.loops) : ℝ) /
            Model.SM.feynmanDenom true
              (LC.dot ((Term.base k R).propMom 3 H.loops) ((Term.base k R).propMom 3 H.loops) : ℝ)
              η)) •
        photonChainMat d (cvec k.projectorP) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  obtain ⟨hl73, hq73⟩ := coeff_seven_three_antiCtQuarkLeft f R
  have h73 : (Term.base k R).propMom 7 H.loops = (Term.base k R).propMom 3 H.loops :=
    lineMomentum_congr R k.q 7 3 (congrFun hl73) hq73 _
  have hsq : sqD (Term.base k R) H 3 =
      (LC.dot ((Term.base k R).propMom 3 H.loops) ((Term.base k R).propMom 3 H.loops) : ℝ) := by
    simp [sqD, hl]
  have hi : innerGluonReps (Γ := antiCtQuarkLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtQuarkLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, hsq, h73] <;>
  first
  | rw [flatMatD_metric_ctR_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_ctR_lT, photonChainMat]
  all_goals
    rw [DiracModel4.slash_mul_self, g_cvec]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_assoc, ← neg_smul]
    generalize (LC.dot ((Term.base k R).propMom 3 H.loops)
      ((Term.base k R).propMom 3 H.loops) : ℝ) = s
    refine congrArg (fun z : ℂ => z • _) ?_
    simp only [div_eq_mul_inv]
  · linear_combination ((1 - Complex.I ^ 2) * (k.charge f : ℂ) ^ 2 * (2 - d) * (s : ℂ) *
      (Model.SM.feynmanDenom true s η)⁻¹) * Complex.I_sq
  · linear_combination ((1 - Complex.I ^ 2) * (k.charge f : ℂ) ^ 2 * (s : ℂ) *
      (Model.SM.feynmanDenom true s η)⁻¹) * Complex.I_sq

/-- **[R.15a.3.p2m.h41]** The bare right antiquark quark-counterterm chain reduces to the
charge-weighted physical cut matrix times the regulated counterterm ratio. -/
theorem chainMatTD_antiCtQuarkRight (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiCtQuarkRight f))
    (H : HardSplit (antiCtQuarkRight f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 8 → Fin 4) :
    chainMatTD (Term.base k R) H η d pm [1, 7, 5, 3] μT =
      (-((k.charge f : ℂ) ^ 2) *
          ((LC.dot ((Term.base k R).propMom 7 H.loops) ((Term.base k R).propMom 7 H.loops) : ℝ) /
            Model.SM.feynmanDenom false
              (LC.dot ((Term.base k R).propMom 7 H.loops) ((Term.base k R).propMom 7 H.loops) : ℝ)
              η)) •
        photonChainMat d (cvec k.projectorP) (cvec ((Term.base k R).propMom 2 H.loops)) pm := by
  have hl : ∀ h, ltCoeff (Term.base k R) H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hins : (Term.base k R).ins = fun _ => 1 := rfl
  have hkin : (Term.base k R).kin = k := rfl
  have hsq : sqD (Term.base k R) H 7 =
      (LC.dot ((Term.base k R).propMom 7 H.loops) ((Term.base k R).propMom 7 H.loops) : ℝ) := by
    simp [sqD, hl]
  have hi : innerGluonReps (Γ := antiCtQuarkRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  have ht : tgtGluonReps (Γ := antiCtQuarkRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, FieldKind.dual]
  cases pm <;>
  simp (config := {decide := true}) [chainMatTD, hi, ht, chainLineD, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hkin, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut, FieldKind.dual,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, hsq] <;>
  first
  | rw [flatMatD_metric_ct_lT, photonChainMat, smul_smul]
  | rw [flatMatD_momenta_ct_lT, photonChainMat]
  all_goals
    simp only [mul_assoc, DiracModel4.slash_mul_self, g_cvec]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, mul_assoc, ← neg_smul]
    generalize (LC.dot ((Term.base k R).propMom 7 H.loops)
      ((Term.base k R).propMom 7 H.loops) : ℝ) = s
    refine congrArg (fun z : ℂ => z • _) ?_
    simp only [div_eq_mul_inv]
  · linear_combination ((1 - Complex.I ^ 2) * (k.charge f : ℂ) ^ 2 * (2 - d) * (s : ℂ) *
      (Model.SM.feynmanDenom false s η)⁻¹) * Complex.I_sq
  · linear_combination ((1 - Complex.I ^ 2) * (k.charge f : ℂ) ^ 2 * (s : ℂ) *
      (Model.SM.feynmanDenom false s η)⁻¹) * Complex.I_sq

/-- **[R.15a.3.p2m.h42]** The extended left antiquark approximation evaluates through
the pair nest with flow positions `(0, 2)`. -/
theorem preIntegrandD_antiCtQuarkLeft_extended (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (H : HardSplit (antiCtQuarkLeft f))
    (η : ℝ) (d : ℂ) :
    let t := addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R))))
    pairCuts [1, 5, 3, 7] t.pairProj = some [(0, 2)] ∧
      preIntegrandD t H η d = preIntegrandPPN t H η d [1, 5, 3, 7] 0 := by
  dsimp only
  let t := addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅
    (onShellHard (momProj {0, 3} (Term.base k R))))
  have hc0 : openChain (Term.base k R) = some [1, 5, 3, 7] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]
  have hc : openChain { t with pairProj := [] } = some [1, 5, 3, 7] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hp : t.pairProj = [.quark 6 1] := rfl
  have hcut : pairCuts [1, 5, 3, 7] t.pairProj = some [(0, 2)] := by
    rw [hp, pairCuts_singleton]
    rfl
  have hch := pairChain_of_pairCuts t _ _ hc hcut
  have hon : pairOnTargets [1, 5, 3, 7] t.pairProj = false := rfl
  refine ⟨hcut, ?_⟩
  rw [preIntegrandD_eq_PPD t (show t.kin.pdf = none from hk) (by simp [hp])]
  exact preIntegrandPPD_of_not_pairOnTargets t _ 0 hch rfl hon H η d

/-- **[R.15a.3.p2m.h43]** The extended right antiquark approximation evaluates through
the pair nest with flow positions `(1, 3)`. -/
theorem preIntegrandD_antiCtQuarkRight_extended (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (H : HardSplit (antiCtQuarkRight f))
    (η : ℝ) (d : ℂ) :
    let t := addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅
      (onShellHard (momProj {0, 3} (Term.base k R))))
    pairCuts [1, 7, 5, 3] t.pairProj = some [(1, 3)] ∧
      preIntegrandD t H η d = preIntegrandPPN t H η d [1, 7, 5, 3] 0 := by
  dsimp only
  let t := addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅
    (onShellHard (momProj {0, 3} (Term.base k R))))
  have hc0 : openChain (Term.base k R) = some [1, 7, 5, 3] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]
  have hc : openChain { t with pairProj := [] } = some [1, 7, 5, 3] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hp : t.pairProj = [.quark 0 7] := rfl
  have hcut : pairCuts [1, 7, 5, 3] t.pairProj = some [(1, 3)] := by
    rw [hp, pairCuts_singleton]
    rfl
  have hch := pairChain_of_pairCuts t _ _ hc hcut
  have hon : pairOnTargets [1, 7, 5, 3] t.pairProj = false := rfl
  refine ⟨hcut, ?_⟩
  rw [preIntegrandD_eq_PPD t (show t.kin.pdf = none from hk) (by simp [hp])]
  exact preIntegrandPPD_of_not_pairOnTargets t _ 0 hch rfl hon H η d

/-- **[R.15a.3.p2m.h44]** The antiquark counterterm handbags are rigid, so each vertex and
half-edge permutation contributes a distinct labelling. -/
theorem card_labellings_antiCt (f : Fin nf) :
    (labellings (antiCtCurrentLeft f)).card = Nat.factorial 3 * Nat.factorial 6 ∧
    (labellings (antiCtCurrentRight f)).card = Nat.factorial 3 * Nat.factorial 6 ∧
    (labellings (antiCtQuarkLeft f)).card = Nat.factorial 4 * Nat.factorial 8 ∧
    (labellings (antiCtQuarkRight f)).card = Nat.factorial 4 * Nat.factorial 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply card_labellings_of_rigid
  all_goals intro a b; fin_cases a <;> fin_cases b <;> simp [FieldKind.dual]

end CtGraphs

end DISFact
