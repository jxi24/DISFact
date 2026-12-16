import DISFact.Assembly.AssemblyBornCutAnti

/-!
# Born handbag region terms as loop integrals ([P4.h7.h54]–)

`evalD` of `T_{0}Γ` of the two canonical Born handbags as the `η → 0⁺` limit of the loop
integral, and its closed Collins correlator form from [H3] ([P4.h7.h38], [P4.h7.h53]).
-/

namespace DISFact

variable {nf : ℕ}

open GE CtGraphs MeasureTheory Filter Topology

/-- **[P4.h7.h54]** Routing of the Born handbag: it exists [GE.7], has hard shape `.tree`
[GE.E27g], and no term on it is an on-shell insertion [GE.E27b] (as [R.15a.3.p2j.h16]). -/
theorem routing_bornHandbag (f : Fin nf) :
    ∃ R, routing (handbag f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (handbag f), t.route = R → onShellInsertion t = false := by
  have hD := handbag_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (handbag f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornHandbag f R j)), fun t ht => ?_⟩
  rw [onShellInsertion_eq_base, ht, Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[P4.h7.h55]** `T_{0}Γ` of the Born handbag as a loop integral ([GE.15d], [GE.15k],
precedent [R.15a.3.p2j.h222]): the coupling factor times the `η → 0⁺` limit of the integral of
[GE.E29] of the projected term over the light-front loop variables. -/
theorem evalD_target_bornHandbag_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (handbag f)} (hR : routing (handbag f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (handbag f) i x Q μr)) ε =
      FR.couplingFactor μr ε (handbag f).g.gPower *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R))))) false 0 0 ℓ
              η ε := by
  obtain ⟨R0, hR0, hS, hO⟩ := routing_bornHandbag f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_bornHandbag f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    handbag_approxTerm, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R0)))) with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := hO t hr
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  have hct : hasCt (Γ := handbag f) = false := by
    rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), ctCoeff_mul_couplingFactor_of_hasCt t hct]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxHeartbeats 1000000 in
/-- **[P4.h7.h56]** Closed form of `T_{0}Γ` of the Born handbag ([P4.h7.h55], [P4.h7.h38]): with
[H3], `q_T = 0` and `0 < −q̂⁺ < P⁺`, the `η`-limit is the (η-independent) Collins correlator form. -/
theorem evalD_target_bornHandbag (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (handbag f)} (hR : routing (handbag f) = some R)
    (hT : (disKin th ct T i x Q μr).T.CollinearScaling)
    (hq : (disKin th ct T i x Q μr).q.perp = 0)
    (hA : 0 < -(factorKin (disKin th ct T i x Q μr)).q.plus)
    (hAP : -(factorKin (disKin th ct T i x Q μr)).q.plus < (disKin th ct T i x Q μr).T.Pplus) :
    let k := disKin th ct T i x Q μr
    let d : ℂ := 4 - 2 * ε
    let ab := photonSplit d (factorKin k).projectorP (factorKin k).q (factorKin k).Q (factorKin k).i
    let v := lineMomentum R (factorKin k).q 2
      (fun j => ⟨-(factorKin k).q.plus * R.loopCoeff 2 j, 0, 0⟩)
    let M := (-ab.1) • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .metric) +
      ab.2 • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .momenta)
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (handbag f) i x Q μr)) ε =
      FR.couplingFactor μr ε (handbag f).g.gPower *
        (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          (((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| :
              ℝ) : ℂ) *
            (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
              Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) *
          ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
            k.T.treeQuarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩) := by
  intro k d ab v M
  rw [evalD_target_bornHandbag_eq D ct T f i x Q μr ε hR]
  refine congrArg (fun z : ℂ => FR.couplingFactor μr ε _ * z) ?_
  exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η =>
    (integral_termEvalDAt_bornHandbag_of_H3 f k rfl hT R hR hq hA hAP η ε).symm))

/-- **[P4.h7.h57]** Routing of the Born antiquark handbag: it exists [GE.7], has hard shape `.tree`
[GE.E27g], and no term on it is an on-shell insertion [GE.E27b] (as [R.15a.3.p2j.h16]). -/
theorem routing_bornAntiHandbag (f : Fin nf) :
    ∃ R, routing (antiHandbagB f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (antiHandbagB f), t.route = R → onShellInsertion t = false := by
  have hD : antiHandbagB f ∈ disGraphs nf 0 := BornCheck.antiHandbag_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (antiHandbagB f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornAntiHandbag f R j)), fun t ht => ?_⟩
  rw [onShellInsertion_eq_base, ht, Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut, FieldKind.dual] at H

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[P4.h7.h58]** `T_{0}Γ` of the Born antiquark handbag as a loop integral ([GE.15d], [GE.15k],
precedent [R.15a.3.p2j.h222]): the coupling factor times the `η → 0⁺` limit of the integral of
[GE.E29] of the projected term over the light-front loop variables. -/
theorem evalD_target_bornAntiHandbag_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (antiHandbagB f)} (hR : routing (antiHandbagB f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (antiHandbagB f) i x Q μr)) ε =
      FR.couplingFactor μr ε (antiHandbagB f).g.gPower *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R))))) false 0 0 ℓ
              η ε := by
  obtain ⟨R0, hR0, hS, hO⟩ := routing_bornAntiHandbag f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_bornAntiHandbag f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    (antiHandbag_approxTerm_chain f _ rfl R0).1, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R0)))) with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := hO t hr
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  have hct : hasCt (Γ := antiHandbagB f) = false := by
    rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), ctCoeff_mul_couplingFactor_of_hasCt t hct]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxHeartbeats 1000000 in
/-- **[P4.h7.h59]** Closed form of `T_{0}Γ` of the Born antiquark handbag ([P4.h7.h58], [P4.h7.h53]): with
[H3], `q_T = 0` and `0 < −q̂⁺ < P⁺`, the `η`-limit is the (η-independent) Collins correlator form. -/
theorem evalD_target_bornAntiHandbag (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (antiHandbagB f)} (hR : routing (antiHandbagB f) = some R)
    (hT : (disKin th ct T i x Q μr).T.CollinearScaling)
    (hq : (disKin th ct T i x Q μr).q.perp = 0)
    (hA : 0 < -(factorKin (disKin th ct T i x Q μr)).q.plus)
    (hAP : -(factorKin (disKin th ct T i x Q μr)).q.plus < (disKin th ct T i x Q μr).T.Pplus) :
    let k := disKin th ct T i x Q μr
    let d : ℂ := 4 - 2 * ε
    let ab := photonSplit d (factorKin k).projectorP (factorKin k).q (factorKin k).Q (factorKin k).i
    let v := lineMomentum R (factorKin k).q 2
      (fun j => ⟨-(factorKin k).q.plus * R.loopCoeff 2 j, 0, 0⟩)
    let M := (-ab.1) • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .metric) +
      ab.2 • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .momenta)
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (antiHandbagB f) i x Q μr)) ε =
      FR.couplingFactor μr ε (antiHandbagB f).g.gPower *
        (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          (((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| :
              ℝ) : ℂ) *
            (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
              Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) *
          ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
            k.T.treeAntiquarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩) := by
  intro k d ab v M
  rw [evalD_target_bornAntiHandbag_eq D ct T f i x Q μr ε hR]
  refine congrArg (fun z : ℂ => FR.couplingFactor μr ε _ * z) ?_
  exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η =>
    (integral_termEvalDAt_bornAntiHandbag_of_H3 f k rfl hT R hR hq hA hAP η ε).symm))

end DISFact
