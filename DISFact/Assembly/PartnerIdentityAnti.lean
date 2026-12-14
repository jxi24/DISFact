import DISFact.Assembly.PartnerIdentityRegions
import DISFact.Assembly.PartnerIdentityRouting

/-!
# Graph and chain data for the antiquark handbags (B63)
-/

namespace DISFact

open GE MeasureTheory Filter Topology

namespace CutGraph

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h1]** The region condition is invariant under dualizing the fields.
Connectivity, attachment sides and the cut are fixed, and duality preserves the three
species tests used in [RG.5]. -/
theorem isRegion_dual_fields (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) :
    (⟨{ Γ.g with field := fun h => (Γ.g.field h).dual }, Γ.side⟩ : CutGraph nf).IsRegion A ↔
      Γ.IsRegion A := by
  have hp (h : Fin Γ.g.nH) : isParton (Γ.g.field h).dual ↔ isParton (Γ.g.field h) := by
    cases Γ.g.field h <;> rfl
  have hq (h : Fin Γ.g.nH) : isQuarkLike (Γ.g.field h).dual ↔ isQuarkLike (Γ.g.field h) := by
    cases Γ.g.field h <;> rfl
  have hg (h : Fin Γ.g.nH) : isGhostLike (Γ.g.field h).dual ↔ isGhostLike (Γ.g.field h) := by
    cases Γ.g.field h <;> rfl
  constructor <;> intro h
  · exact {
      target_mem := h.target_mem
      current_not_mem := h.current_not_mem
      A_connected := h.A_connected
      H_connected := h.H_connected
      attach_nonempty := h.attach_nonempty
      attach_parton := fun s e he => (hp e).mp (h.attach_parton s e he)
      attach_one_quark := fun s e he e' he' eq eq' =>
        h.attach_one_quark s e he e' he' ((hq e).mpr eq) ((hq e').mpr eq')
      attach_not_cut := fun s e he eq => h.attach_not_cut s e he ((hq e).mpr eq)
      target_one_quark := fun s e he e' he' eq eq' =>
        h.target_one_quark s e he e' he' ((hq e).mpr eq) ((hq e').mpr eq')
      target_no_ghost := fun s e he eg => h.target_no_ghost s e he ((hg e).mpr eg) }
  · exact {
      target_mem := h.target_mem
      current_not_mem := h.current_not_mem
      A_connected := h.A_connected
      H_connected := h.H_connected
      attach_nonempty := h.attach_nonempty
      attach_parton := fun s e he => (hp e).mpr (h.attach_parton s e he)
      attach_one_quark := fun s e he e' he' eq eq' =>
        h.attach_one_quark s e he e' he' ((hq e).mp eq) ((hq e').mp eq')
      attach_not_cut := fun s e he eq => h.attach_not_cut s e he ((hq e).mp eq)
      target_one_quark := fun s e he e' he' eq eq' =>
        h.target_one_quark s e he e' he' ((hq e).mp eq) ((hq e').mp eq')
      target_no_ghost := fun s e he eg => h.target_no_ghost s e he ((hg e).mp eg) }

/-- **[R.15a.3.p2m.h17]** The geometric quark attachments do not depend on fermion-flow
orientation. -/
theorem quarkAttach_dual_fields (Γ : CutGraph nf) (A : Finset (Fin Γ.g.nV)) (side : Bool) :
    quarkAttach (⟨{ Γ.g with field := fun h => (Γ.g.field h).dual }, Γ.side⟩ : CutGraph nf)
      A side = quarkAttach Γ A side := by
  ext h
  simp only [quarkAttach, Finset.mem_filter]
  change (h ∈ Γ.attachments A side ∧ isQuarkLike (Γ.g.field h).dual) ↔
    (h ∈ Γ.attachments A side ∧ isQuarkLike (Γ.g.field h))
  cases Γ.g.field h <;> rfl

end CutGraph

namespace CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h2]** The antiquark current-counterterm chains traverse the cut from `5`. -/
theorem openChain_antiCtCurrent (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (Rl : MomentumRouting (antiCtCurrentLeft f)) (Rr : MomentumRouting (antiCtCurrentRight f)) :
    openChain (Term.base k Rl) = some [1, 5, 3] ∧
      openChain (Term.base k Rr) = some [1, 5, 3] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
    findField, List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]

/-- **[R.15a.3.p2m.h3]** The antiquark quark-counterterm chains follow the reversed fermion flow. -/
theorem openChain_antiCtQuark (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (Rl : MomentumRouting (antiCtQuarkLeft f)) (Rr : MomentumRouting (antiCtQuarkRight f)) :
    openChain (Term.base k Rl) = some [1, 5, 3, 7] ∧
      openChain (Term.base k Rr) = some [1, 7, 5, 3] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
    findField, List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]

/-- **[R.15a.3.p2m.h4]** Neither antiquark current-counterterm handbag has a closed fermion loop
and the physical cut representative is `2` in each. -/
theorem cut_data_antiCtCurrent (f : Fin nf) :
    closedFermionLoops (Γ := antiCtCurrentLeft f) = 0 ∧
      closedFermionLoops (Γ := antiCtCurrentRight f) = 0 ∧
      cutReps (Γ := antiCtCurrentLeft f) = [2] ∧ cutReps (Γ := antiCtCurrentRight f) = [2] := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;>
    simp (config := {decide := true}) [closedFermionLoops, walkQuark, nextQuark, findField,
      hList, List.finRange_succ, List.find?, List.filter, Canon.isCut, FieldKind.dual]

/-- **[R.15a.3.p2m.h5]** Neither antiquark quark-counterterm handbag has a closed fermion loop
and the physical cut representative is `2` in each. -/
theorem cut_data_antiCtQuark (f : Fin nf) :
    closedFermionLoops (Γ := antiCtQuarkLeft f) = 0 ∧
      closedFermionLoops (Γ := antiCtQuarkRight f) = 0 ∧
      cutReps (Γ := antiCtQuarkLeft f) = [2] ∧ cutReps (Γ := antiCtQuarkRight f) = [2] := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;>
    simp (config := {decide := true}) [closedFermionLoops, walkQuark, nextQuark, findField,
      hList, List.finRange_succ, List.find?, List.filter, Canon.isCut, FieldKind.dual]

/-- **[R.15a.3.p2m.h8]** A routing on a graph with dual fields gives a routing with the same
coefficients on the original graph. [GE.6] only uses the vertex, pairing and side data. -/
def routingOfDualFields (Γ : CutGraph nf)
    (R : MomentumRouting ⟨{ Γ.g with field := fun h => (Γ.g.field h).dual }, Γ.side⟩) :
    MomentumRouting Γ where
  loopCoeff := R.loopCoeff
  qCoeff := R.qCoeff
  pair_loop := R.pair_loop
  pair_q := R.pair_q
  cons_loop := R.cons_loop
  cons_q := R.cons_q
  coord := R.coord
  coord_loop := R.coord_loop

/-- **[R.15a.3.p2m.h9]** The left current-counterterm antiquark handbag has a tree hard part
in its DIS routing. -/
theorem routing_antiCtCurrentLeft (f : Fin nf) :
    ∃ R, routing (antiCtCurrentLeft f) = some R ∧ hardShape R = .tree := by
  have hD := antiCtCurrentLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (antiCtCurrentLeft f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl (fun j => ?_)⟩
  exact loopCoeff_ne_zero_of_pm R j 0
    (loopCoeff_pm_ctCurrentLeft f (routingOfDualFields (ctCurrentLeft f) R) j)

/-- **[R.15a.3.p2m.h10]** The right current-counterterm antiquark handbag has a tree hard part
in its DIS routing. -/
theorem routing_antiCtCurrentRight (f : Fin nf) :
    ∃ R, routing (antiCtCurrentRight f) = some R ∧ hardShape R = .tree := by
  have hD := antiCtCurrentRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (antiCtCurrentRight f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl (fun j => ?_)⟩
  exact loopCoeff_ne_zero_of_pm R j 0
    (loopCoeff_pm_ctCurrentRight f (routingOfDualFields (ctCurrentRight f) R) j)

/-- **[R.15a.3.p2m.h11]** The left quark-counterterm antiquark handbag has a tree hard part
in its DIS routing. -/
theorem routing_antiCtQuarkLeft (f : Fin nf) :
    ∃ R, routing (antiCtQuarkLeft f) = some R ∧ hardShape R = .tree := by
  have hD := antiCtQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (antiCtQuarkLeft f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 3) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl (fun j => ?_)⟩
  exact loopCoeff_ne_zero_of_pm R j 0
    (loopCoeff_pm_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R) j)

/-- **[R.15a.3.p2m.h12]** The right quark-counterterm antiquark handbag has a tree hard part
in its DIS routing. -/
theorem routing_antiCtQuarkRight (f : Fin nf) :
    ∃ R, routing (antiCtQuarkRight f) = some R ∧ hardShape R = .tree := by
  have hD := antiCtQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (antiCtQuarkRight f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 3) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl (fun j => ?_)⟩
  exact loopCoeff_ne_zero_of_pm R j 0
    (loopCoeff_pm_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R) j)

/-- **[R.15a.3.p2m.h13]** The left extended region has the reversed flow pair with positions
`(0, 2)`; adding the target pair with positions `(0, 3)` gives no strictly nested cuts. -/
theorem pairCuts_nested_antiCtQuarkLeft (f : Fin nf) :
    pairCuts (Γ := antiCtQuarkLeft f) [1, 5, 3, 7] [.quark 0 1, .quark 6 1] = none :=
  pairCuts_pair_eq_none _ _ _ (x := (0, 3)) (y := (0, 2)) rfl rfl (by decide) (by decide)

/-- **[R.15a.3.p2m.h14]** The right extended region has the reversed flow pair with positions
`(1, 3)`; adding the target pair with positions `(0, 3)` gives no strictly nested cuts. -/
theorem pairCuts_nested_antiCtQuarkRight (f : Fin nf) :
    pairCuts (Γ := antiCtQuarkRight f) [1, 7, 5, 3] [.quark 0 1, .quark 0 7] = none :=
  pairCuts_pair_eq_none _ _ _ (x := (0, 3)) (y := (1, 3)) rfl rfl (by decide) (by decide)

/-- **[R.15a.3.p2m.h15]** The antiquark left extended approximation uses the same geometric
attachment pair as [GE.15.pex2], oriented by `pairFlow` during evaluation. -/
theorem antiCtQuarkLeft_approxTerm (f : Fin nf) (t : Term (antiCtQuarkLeft f)) :
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 6 1) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨hl, hr⟩ := ctQuarkLeft_quarkAttach f
  have hl' : quarkAttach (antiCtQuarkLeft f) {0, 3} true = {6} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkLeft f) _ _).trans hl
  have hr' : quarkAttach (antiCtQuarkLeft f) {0, 3} false = {1} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkLeft f) _ _).trans hr
  simp only [approxTerm, hl', hr', Finset.toList_singleton]

/-- **[R.15a.3.p2m.h16]** The antiquark right extended approximation uses the same geometric
attachment pair as [GE.15.pex5], oriented by `pairFlow` during evaluation. -/
theorem antiCtQuarkRight_approxTerm (f : Fin nf) (t : Term (antiCtQuarkRight f)) :
    approxTerm {0, 3} t = Finsupp.single
      (addPair (.quark 0 7) (kGluonsExcept {0, 3} ∅ (onShellHard (momProj {0, 3} t)))) 1 := by
  obtain ⟨hl, hr⟩ := ctQuarkRight_quarkAttach f
  have hl' : quarkAttach (antiCtQuarkRight f) {0, 3} true = {0} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkRight f) _ _).trans hl
  have hr' : quarkAttach (antiCtQuarkRight f) {0, 3} false = {7} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkRight f) _ _).trans hr
  simp only [approxTerm, hl', hr', Finset.toList_singleton]

/-- **[R.15a.3.p2m.h18]** The target approximation keeps the geometric pair `.quark 0 1`
on the left antiquark current-counterterm handbag. -/
theorem antiCtCurrentLeft_approxTerm_target (f : Fin nf) (t : Term (antiCtCurrentLeft f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have hl : quarkAttach (ctCurrentLeft f) {0} true = {0} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hr : quarkAttach (ctCurrentLeft f) {0} false = {1} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hl' : quarkAttach (antiCtCurrentLeft f) {0} true = {0} :=
    (CutGraph.quarkAttach_dual_fields (ctCurrentLeft f) _ _).trans hl
  have hr' : quarkAttach (antiCtCurrentLeft f) {0} false = {1} :=
    (CutGraph.quarkAttach_dual_fields (ctCurrentLeft f) _ _).trans hr
  simp only [approxTerm, hl', hr', Finset.toList_singleton]

/-- **[R.15a.3.p2m.h19]** The target approximation keeps the geometric pair `.quark 0 1`
on the right antiquark current-counterterm handbag. -/
theorem antiCtCurrentRight_approxTerm_target (f : Fin nf) (t : Term (antiCtCurrentRight f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have hl : quarkAttach (ctCurrentRight f) {0} true = {0} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hr : quarkAttach (ctCurrentRight f) {0} false = {1} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hl' : quarkAttach (antiCtCurrentRight f) {0} true = {0} :=
    (CutGraph.quarkAttach_dual_fields (ctCurrentRight f) _ _).trans hl
  have hr' : quarkAttach (antiCtCurrentRight f) {0} false = {1} :=
    (CutGraph.quarkAttach_dual_fields (ctCurrentRight f) _ _).trans hr
  simp only [approxTerm, hl', hr', Finset.toList_singleton]

/-- **[R.15a.3.p2m.h20]** The target approximation keeps the geometric pair `.quark 0 1`
on the left antiquark quark-counterterm handbag. -/
theorem antiCtQuarkLeft_approxTerm_target (f : Fin nf) (t : Term (antiCtQuarkLeft f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have hl : quarkAttach (ctQuarkLeft f) {0} true = {0} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hr : quarkAttach (ctQuarkLeft f) {0} false = {1} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hl' : quarkAttach (antiCtQuarkLeft f) {0} true = {0} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkLeft f) _ _).trans hl
  have hr' : quarkAttach (antiCtQuarkLeft f) {0} false = {1} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkLeft f) _ _).trans hr
  simp only [approxTerm, hl', hr', Finset.toList_singleton]

/-- **[R.15a.3.p2m.h21]** The target approximation keeps the geometric pair `.quark 0 1`
on the right antiquark quark-counterterm handbag. -/
theorem antiCtQuarkRight_approxTerm_target (f : Fin nf) (t : Term (antiCtQuarkRight f)) :
    approxTerm {0} t = Finsupp.single
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))) 1 := by
  have hl : quarkAttach (ctQuarkRight f) {0} true = {0} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hr : quarkAttach (ctQuarkRight f) {0} false = {1} := by
    ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_insert] <;>
      simp [CutGraph.isQuarkLike]
  have hl' : quarkAttach (antiCtQuarkRight f) {0} true = {0} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkRight f) _ _).trans hl
  have hr' : quarkAttach (antiCtQuarkRight f) {0} false = {1} :=
    (CutGraph.quarkAttach_dual_fields (ctQuarkRight f) _ _).trans hr
  simp only [approxTerm, hl', hr', Finset.toList_singleton]

/-- **[R.15a.3.p2m.h22]** Sum of the region terms for [R.15a.3.c10]. -/
theorem sum_regionTerm_antiCtCurrentLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (antiCtCurrentLeft f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (antiCtCurrentLeft f) i x Q μr)) ε := by
  have hdual := CutGraph.isRegion_dual_fields (ctCurrentLeft f)
  exact sum_regionTerm_of_one D ct T _ i x Q μr ε
    ((hdual {0}).mpr (isRegion_ctCurrentLeft f))
    (fun R => region_A_ctCurrentLeft f ⟨R.1, (hdual R.1).mp R.2⟩)

/-- **[R.15a.3.p2m.h23]** Sum of the region terms for [R.15a.3.c11]. -/
theorem sum_regionTerm_antiCtCurrentRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (antiCtCurrentRight f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
        (disExpr th ct T (antiCtCurrentRight f) i x Q μr)) ε := by
  have hdual := CutGraph.isRegion_dual_fields (ctCurrentRight f)
  exact sum_regionTerm_of_one D ct T _ i x Q μr ε
    ((hdual {0}).mpr (isRegion_ctCurrentRight f))
    (fun R => region_A_ctCurrentRight f ⟨R.1, (hdual R.1).mp R.2⟩)

/-- **[R.15a.3.p2m.h24]** Sum of the region terms for [R.15a.3.c12]. -/
theorem sum_regionTerm_antiCtQuarkLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (antiCtQuarkLeft f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (antiCtQuarkLeft f) i x Q μr)) ε +
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (antiCtQuarkLeft f) i x Q μr)) ε -
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (disExpr th ct T (antiCtQuarkLeft f) i x Q μr))) ε := by
  have hdual := CutGraph.isRegion_dual_fields (ctQuarkLeft f)
  refine sum_regionTerm_of_two D ct T _ i x Q μr ε
    ((hdual {0}).mpr (isRegion_ctQuarkLeft_target f))
    ((hdual {0, 3}).mpr (isRegion_ctQuarkLeft_pair f)) ?_
    (fun R => region_A_ctQuarkLeft f ⟨R.1, (hdual R.1).mp R.2⟩)
  exact (by decide : ({0} : Finset (Fin 4)) ⊂ {0, 3})

/-- **[R.15a.3.p2m.h25]** Sum of the region terms for [R.15a.3.c13]. -/
theorem sum_regionTerm_antiCtQuarkRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    ∑ R, evalD D (regionTermExpr th ct T (antiCtQuarkRight f) i x Q μr R) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (antiCtQuarkRight f) i x Q μr)) ε +
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (antiCtQuarkRight f) i x Q μr)) ε -
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (Finsupp.linearCombination ℂ (approxTerm {0, 3})
            (disExpr th ct T (antiCtQuarkRight f) i x Q μr))) ε := by
  have hdual := CutGraph.isRegion_dual_fields (ctQuarkRight f)
  refine sum_regionTerm_of_two D ct T _ i x Q μr ε
    ((hdual {0}).mpr (isRegion_ctQuarkRight_target f))
    ((hdual {0, 3}).mpr (isRegion_ctQuarkRight_pair f)) ?_
    (fun R => region_A_ctQuarkRight f ⟨R.1, (hdual R.1).mp R.2⟩)
  exact (by decide : ({0} : Finset (Fin 4)) ⊂ {0, 3})

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h26]** The nested antiquark approximation for [R.15a.3.c12] vanishes.
Its two projections share a target line, so their flow positions are not strictly nested. -/
theorem evalD_nested_antiCtQuarkLeft (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (antiCtQuarkLeft f) i x Q μr))) ε = 0 := by
  obtain ⟨R, hR, hS⟩ := routing_antiCtQuarkLeft f
  have hc0 : openChain (Term.base (disKin th ct T i x Q μr) R) = some [1, 5, 3, 7] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, disKin, FieldKind.dual]
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, antiCtQuarkLeft_approxTerm,
    Finsupp.linearCombination_single, one_smul, antiCtQuarkLeft_approxTerm_target, evalD_single, one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro H η d
  refine preIntegrandD_eq_zero_of_pairChain _ rfl (List.cons_ne_nil _ _) ?_ H η d
  exact pairChain_eq_none_of _ [1, 5, 3, 7] ((openChain_congr _ _ rfl rfl).trans hc0) rfl
    (pairCuts_nested_antiCtQuarkLeft f)

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h27]** The nested antiquark approximation for [R.15a.3.c13] vanishes.
Its two projections share a target line, so their flow positions are not strictly nested. -/
theorem evalD_nested_antiCtQuarkRight (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (Finsupp.linearCombination ℂ (approxTerm {0, 3})
        (disExpr th ct T (antiCtQuarkRight f) i x Q μr))) ε = 0 := by
  obtain ⟨R, hR, hS⟩ := routing_antiCtQuarkRight f
  have hc0 : openChain (Term.base (disKin th ct T i x Q μr) R) = some [1, 7, 5, 3] := by
    simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
      findField, List.finRange_succ, List.find?, List.filter, disKin, FieldKind.dual]
  rw [disExpr, hR]
  dsimp only
  rw [Finsupp.linearCombination_single, one_smul, antiCtQuarkRight_approxTerm,
    Finsupp.linearCombination_single, one_smul, antiCtQuarkRight_approxTerm_target, evalD_single, one_smul]
  refine termEvalD_eq_zero_of_preIntegrandD D _ ?_ ?_ ?_ ε
  · rfl
  · exact hS
  intro H η d
  refine preIntegrandD_eq_zero_of_pairChain _ rfl (List.cons_ne_nil _ _) ?_ H η d
  exact pairChain_eq_none_of _ [1, 7, 5, 3] ((openChain_congr _ _ rfl rfl).trans hc0) rfl
    (pairCuts_nested_antiCtQuarkRight f)

end CtGraphs

end DISFact
