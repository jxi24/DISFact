import DISFact.Assembly.PartnerIdentityRegions

/-!
# Values of the formal target-only approximation of the quark-counterterm handbags

The formal `A = {target}` approximation of the `ctQuark` handbags vanishes.
B65 (c), lead 2026-12-14, excludes this vertex set from the region sum. Its hard part contains the counterterm
vertex `i k̸` next to the propagator `i k̸/(k² + iη)` at the projected momentum `k̂ = (k̂⁺, 0, 0_T)`
of the line `ctQuark → photon`, and `k̸̂ k̸̂ = k̂² = 0`.
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open GE MeasureTheory Filter Topology

/-- **[R.15a.3.p2j.h153] Hard matrix of the left `ctQuark` handbag** [GE.E24x] at regulated
direction `0` vanishes if the line `ctQuark → photon` (half-edge `6`) carries a light-like momentum
and the `ctQuark` vertex sees the same momentum ([GE.E23a] reads `vertexMom 6`;
`k̸ k̸ = k² = 0`). -/
theorem pairHardMatD_ctQuarkLeft_eq_zero (f : Fin nf) (t : Term (ctQuarkLeft f))
    (hins : t.ins = fun _ => 1) (H : HardSplit (ctQuarkLeft f)) (hH : H.dir = 0)
    (hw : LC.dot (t.propMom 6 H.loops) (t.propMom 6 H.loops) = 0)
    (hv : t.vertexMom 6 H.loops = t.propMom 6 H.loops) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (μT : Fin 8 → Fin 4)
    (hres : ∀ e, t.res e = none := by exact fun _ => rfl) :
    pairHardMatD t H η d pm [0, 6, 2, 4] μT = 0 := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 6 = 0 := by
    simp [sqD, hl, hw]
  have hi : innerGluonReps (Γ := ctQuarkLeft f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctQuarkLeft f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  have hww : DiracModel4.γ (cvec (t.propMom 6 H.loops)) * DiracModel4.γ (cvec (t.propMom 6 H.loops))
      = 0 := by
    rw [DiracModel4.slash_mul_self, g_cvec, hw]; simp
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, hsq, hv] <;>
  first
  | rw [flatMatD_metric_ct_lT]
  | rw [flatMatD_momenta_ct_lT]
  all_goals simp [mul_assoc, hww]

/-- **[R.15a.3.p2j.h154]** In the `A = {target}` term of the left `ctQuark` handbag, the line
`ctQuark → photon` (half-edge `6`) carries the projected momentum `(c ℓ⁺, 0, 0_T)` (no `q` on it,
Q-I6), so its square vanishes. -/
theorem dot_propMom_six_ctQuarkLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkLeft f)) (hq : R.qCoeff 6 = 0)
    (L : FullLoop (ctQuarkLeft f)) :
    LC.dot ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).propMom 6 L)
      ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).propMom 6 L) = 0 := by
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨7, by simp [hardAttach], ?_⟩
    have e := congrFun (R.pair_loop 0) j
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkLeft f R j)
    change R.loopCoeff 7 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  have hc : ∀ j k', ((hardSub R {0}).comp (MomSub.id _) j k').minus = 0 ∧
      ((hardSub R {0}).comp (MomSub.id _) j k').perp = 0 := by
    intro j k'
    simp [MomSub.comp, hardSub, hin, apply_ite, CompScale.collinear]
  have hls : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).lsub 6 =
        (hardSub R {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hm : ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).propMom 6 L).minus = 0 := by
    simp [Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
      CompScale.apply, hc]
    exact Or.inl hq
  have hp : ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).propMom 6 L).perp = 0 := by
    simp [Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
      CompScale.apply, hc]
    exact Or.inl hq
  simp [LC.dot, hm, hp]

/-- **[R.15a.3.p2j.h155]** The pre-integrand [GE.E26] of the `A = {target}` term of the left
`ctQuark` handbag vanishes at regulated direction `0`: [GE.E26d] with the hard matrix `0`
([R.15a.3.p2j.h153], [R.15a.3.p2j.h154]). -/
theorem preIntegrandD_ctQuarkLeft_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (hq : R.qCoeff 6 = 0)
    (H : HardSplit (ctQuarkLeft f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d = 0 := by
  have hc0 := openChain_ctQuarkLeft f k hk R
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [0, 6, 2, 4] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := ctQuarkLeft f) [0, 6, 2, 4] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [0, 6, 2, 4] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (ctQuarkLeft f).g.nV).find?
      (fun v => (ctQuarkLeft f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hM : ∀ pm μT, pairHardMatD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d pm [0, 6, 2, 4] μT = 0 :=
    fun pm μT => pairHardMatD_ctQuarkLeft_eq_zero f _ rfl H hH
      (dot_propMom_six_ctQuarkLeft f (factorKin k) R hq H.loops)
      (Term.vertexMom_eq_propMom _ 6 (by simp [addPair, kGluonsExcept, onShellHard, momProj,
        Term.base, Term.factorTerm]) H.loops) η d pm μT
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hp, hT, ite_true]
  unfold preIntegrandPPT
  simp only [hp]
  simp [hM]

/-- **[R.15a.3.p2j.h156]** A tree term [GE.E27g] whose pre-integrand [GE.E26] vanishes at
regulated direction `0` and `l_reg² = 0` has dim-reg value [GE.15] `0` (as
[R.15a.3.p2j.h150]; the tree value reads only these), if it is not a cut-line `ctQuark` term
(`hc`, B94-2). -/
theorem termEvalD_eq_zero_of_preIntegrandD_dir {Γ : CutGraph nf} (D : DimReg) (w : Term Γ)
    (hct : w.pdfCt = none) (hS : hardShape w.route = .tree)
    (h0 : ∀ L η d, preIntegrandD w ⟨0, L, 0, true⟩ η d = 0) (ε : ℂ)
    (hc : struckCt w = none := by
      refine struckCt_eq_none_of_forall _ fun c u => ?_
      fin_cases c <;> fin_cases u <;> simp) :
    termEvalD D w ε = 0 := by
  rw [termEvalD_of_pdfCt_none _ _ hct]
  have hA : ∀ ℓ η, termEvalDAt w false 0 0 ℓ η ε = 0 := by
    intro ℓ η; simp [termEvalDAt, h0]
  have hl : limUnder (𝓝[>] (0 : ℝ)) (fun _ : ℝ => (0 : ℂ)) = 0 := tendsto_const_nhds.limUnder_eq
  unfold termEvalDBare
  rw [hS]
  simp [hA, hl, struckValueD_of_none w hc]

/-- **[R.15a.3.p2j.h157]** `q` avoids the target legs of the left `ctQuark` handbag (Q-I6,
[GE.7u]): the line `ctQuark → photon` carries no `q`. -/
theorem qCoeff_six_ctQuarkLeft (f : Fin nf) (R : MomentumRouting (ctQuarkLeft f))
    (hR : routing (ctQuarkLeft f) = some R) : R.qCoeff 6 = 0 := by
  have hD := ctQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0, 3}, isRegion_ctQuarkLeft_pair f⟩, by simp [Region.A]⟩)
  rw [(coeff_ctQuarkLeft f R).2.2.2.2.2, h0]

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h158] The `A = {target}` term of the left `ctQuark` handbag vanishes**:
`evalD(T_{0}Γ) = 0` ([R.15a.3.p2j.h155], `k̸̂ k̸̂ = 0`).
Old → new (B65 (c), lead 2026-12-14): target-only region term →
formal target-only approximation, since the target-only vertex set fails [RG.5a]. -/
theorem evalD_target_ctQuarkLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (ctQuarkLeft f) i x Q μr)) ε = 0 := by
  obtain ⟨R, hR, hS, -⟩ := routing_ctQuarkLeft f
  have hq := qCoeff_six_ctQuarkLeft f R hR
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, ctQuarkLeft_approxTerm_target, evalD_single,
    one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD_dir D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro L η d
  refine preIntegrandD_ctQuarkLeft_target f _ ?_ R hq _ ?_ η d
  · rfl
  · rfl

/-! ### The right `ctQuark` handbag: `T_{0}Γ = 0` -/

/-- **[R.15a.3.p2j.h159] Hard matrix of the right `ctQuark` handbag** [GE.E24x] at regulated
direction `0` vanishes if the line `photon → ctQuark` (half-edge `4`) carries a light-like momentum
and the `ctQuark` vertex ([GE.E23a], `vertexMom 6`) sees the same momentum (`k̸ k̸ = k² = 0`). -/
theorem pairHardMatD_ctQuarkRight_eq_zero (f : Fin nf) (t : Term (ctQuarkRight f))
    (hins : t.ins = fun _ => 1) (H : HardSplit (ctQuarkRight f)) (hH : H.dir = 0)
    (hw : LC.dot (t.propMom 4 H.loops) (t.propMom 4 H.loops) = 0)
    (hv : t.vertexMom 6 H.loops = t.propMom 4 H.loops) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (μT : Fin 8 → Fin 4)
    (hres : ∀ e, t.res e = none := by exact fun _ => rfl) :
    pairHardMatD t H η d pm [0, 2, 4, 6] μT = 0 := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := by
    intro h; simp [ltCoeff, hH]
  have hsq : sqD t H 4 = 0 := by
    simp [sqD, hl, hw]
  have hi : innerGluonReps (Γ := ctQuarkRight f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  have ht : tgtGluonReps (Γ := ctQuarkRight f) = [] := by
    simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  have hww : DiracModel4.γ (cvec (t.propMom 4 H.loops)) * DiracModel4.γ (cvec (t.propMom 4 H.loops))
      = 0 := by
    rw [DiracModel4.slash_mul_self, g_cvec, hw]; simp
  cases pm <;>
  simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hi, ht, chainElemsD, quarkLineD,
    vertexLineD, ctVertexLineD, hins, hres, matLine, fone, fmul, fsmul, momLine, hl, Canon.isCut,
    findField, Model.SM.lineRule, hList, List.finRange_succ, Chain.sideConj, hsq, hv] <;>
  first
  | rw [flatMatD_metric_ctR_lT]
  | rw [flatMatD_momenta_ctR_lT]
  all_goals first
    | simp [hww]
    | simp [mul_assoc, hww]
    | simp [← mul_assoc, hww]

/-- **[R.15a.3.p2j.h160]** Loop and `q` coefficients of the half-edges `6` (target leg at the
`ctQuark` vertex) and `4` (`photon → ctQuark`) of the right `ctQuark` handbag agree
(conservation at vertex `3`, as [R.15a.3.p2j.h30]). -/
theorem coeff_six_four_ctQuarkRight (f : Fin nf) (R : MomentumRouting (ctQuarkRight f)) :
    R.loopCoeff 6 = R.loopCoeff 4 ∧ R.qCoeff 6 = R.qCoeff 4 := by
  refine ⟨?_, ?_⟩
  · funext j
    have e3 := congrFun (R.cons_loop 3) j
    have p7 := congrFun (R.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e3 p7
    omega
  · have e3 := R.cons_q 3
    have p7 := R.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at e3 p7
    omega

/-- **[R.15a.3.p2j.h161]** In the `A = {target}` term of the right `ctQuark` handbag, the line
`photon → ctQuark` (half-edge `4`) carries the projected momentum `(c ℓ⁺, 0, 0_T)` (no `q` on it,
Q-I6), so its square vanishes; the `ctQuark` vertex (outside `A`) sees the same projected momentum
on its half-edge `6`. -/
theorem propMom_four_ctQuarkRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkRight f)) (hq : R.qCoeff 4 = 0)
    (L : FullLoop (ctQuarkRight f)) :
    LC.dot ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).propMom 4 L)
      ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).propMom 4 L) = 0 ∧
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).vertexMom 6 L =
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).propMom 4 L := by
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp [hardAttach], ?_⟩
    have e := congrFun (R.pair_loop 0) j
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkRight f R j)
    change R.loopCoeff 3 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  have hc : ∀ j k', ((hardSub R {0}).comp (MomSub.id _) j k').minus = 0 ∧
      ((hardSub R {0}).comp (MomSub.id _) j k').perp = 0 := by
    intro j k'
    simp [MomSub.comp, hardSub, hin, apply_ite, CompScale.collinear]
  have hls : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).lsub 4 =
        (hardSub R {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hvs : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).vsub ((ctQuarkRight f).g.vtx 6) =
        (hardSub R {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hm : ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).propMom 4 L).minus = 0 := by
    simp [Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
      CompScale.apply, hc]
    exact Or.inl hq
  have hp : ((addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).propMom 4 L).perp = 0 := by
    simp [Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
      CompScale.apply, hc]
    exact Or.inl hq
  refine ⟨by simp [LC.dot, hm, hp], ?_⟩
  obtain ⟨hl64, hq64⟩ := coeff_six_four_ctQuarkRight f R
  simp only [Term.vertexMom, Term.propMom, hvs, hls]
  simp only [addPair, kGluonsExcept, onShellHard, momProj, Term.base, lineMomentum, hl64, hq64]

/-- **[R.15a.3.p2j.h162]** `q` avoids the target legs of the right `ctQuark` handbag (Q-I6,
[GE.7u]): the line `photon → ctQuark` carries no `q`. -/
theorem qCoeff_four_ctQuarkRight (f : Fin nf) (R : MomentumRouting (ctQuarkRight f))
    (hR : routing (ctQuarkRight f) = some R) : R.qCoeff 4 = 0 := by
  have hD := ctQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0, 3}, isRegion_ctQuarkRight_pair f⟩, by simp [Region.A]⟩)
  rw [(coeff_ctQuarkRight f R).2.2.2.2.2, h0]

/-- **[R.15a.3.p2j.h163]** The pre-integrand [GE.E26] of the `A = {target}` term of the right
`ctQuark` handbag vanishes at regulated direction `0`: [GE.E26d] with the hard matrix `0`
([R.15a.3.p2j.h159], [R.15a.3.p2j.h161]). -/
theorem preIntegrandD_ctQuarkRight_target (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (hq : R.qCoeff 4 = 0)
    (H : HardSplit (ctQuarkRight f)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) H η d = 0 := by
  have hc0 := openChain_ctQuarkRight f k hk R
  have hc : openChain { addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))) with pairProj := [] } =
        some [0, 2, 4, 6] :=
    (openChain_congr _ (Term.base k R) rfl rfl).trans hc0
  have hT : pairOnTargets (Γ := ctQuarkRight f) [0, 2, 4, 6] [.quark 0 1] = true := rfl
  have hp : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).pairProj = [.quark 0 1] := rfl
  have hch : pairChain (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) = some [0, 2, 4, 6] := by
    simp only [pairChain, hp, hc, hT, List.isEmpty_cons, Bool.true_or, ite_true, Bool.false_eq_true,
      ite_false]
  have hfind : (List.finRange (ctQuarkRight f).g.nV).find?
      (fun v => (ctQuarkRight f).g.kind v == .target) = some 0 := by
    simp (config := {decide := true}) [List.finRange_succ, List.find?]
  have hM : ∀ pm μT, pairHardMatD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm H η d pm [0, 2, 4, 6] μT = 0 :=
    fun pm μT => pairHardMatD_ctQuarkRight_eq_zero f _ rfl H hH
      (propMom_four_ctQuarkRight f (factorKin k) R hq H.loops).1
      (propMom_four_ctQuarkRight f (factorKin k) R hq H.loops).2 η d pm μT
  rw [preIntegrandD_eq_PPD _ hk (List.cons_ne_nil _ _)]
  unfold preIntegrandPPD
  rw [hch, hfind]
  simp only [hp, hT, ite_true]
  unfold preIntegrandPPT
  simp only [hp]
  simp [hM]

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h164] The `A = {target}` term of the right `ctQuark` handbag vanishes**:
`evalD(T_{0}Γ) = 0` ([R.15a.3.p2j.h163], `k̸̂ k̸̂ = 0`; with [GE.E23a] reading the vertex
momentum, decision of the project lead 2026-12-13).
Old → new (B65 (c), lead 2026-12-14): target-only region term →
formal target-only approximation, since the target-only vertex set fails [RG.5a]. -/
theorem evalD_target_ctQuarkRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (ctQuarkRight f) i x Q μr)) ε = 0 := by
  obtain ⟨R, hR, hS, -⟩ := routing_ctQuarkRight f
  have hq := qCoeff_four_ctQuarkRight f R hR
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, ctQuarkRight_approxTerm_target, evalD_single,
    one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD_dir D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro L η d
  refine preIntegrandD_ctQuarkRight_target f _ ?_ R hq _ ?_ η d
  · rfl
  · rfl

end CtGraphs

end DISFact
