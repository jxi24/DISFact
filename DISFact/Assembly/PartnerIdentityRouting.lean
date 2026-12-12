import DISFact.Assembly.PartnerIdentity

/-!
# Routing and tree shape of the counterterm handbags ([R.15a.3.p2j], B61 step 1)

The routing [GE.7] of each of the four counterterm handbags [R.15a.3.c1]–[R.15a.3.c4] exists (the
canonical routing exists, [GE.7q]), and every momentum routing of these one-loop graphs has hard
shape `.tree` [GE.E27g] and no on-shell insertion [GE.E27b]: conservation around the single loop
gives every half-edge the loop coefficient `±c`, and the coordinate half-edge has `c = ±1`.
-/

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.p2j.h4]** A rational matrix with a nonzero entry has positive rank. -/
theorem Matrix.rank_pos_of_entry_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (j : Fin n) (h : A i j ≠ 0) : 0 < A.rank := by
  rw [Nat.pos_iff_ne_zero, Matrix.rank, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h0
  apply h
  have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

namespace GE

/-- **[R.15a.3.p2j.h5]** A graph without cut Wilson line whose canonical routing exists has a
routing [GE.7]. -/
theorem exists_routing_of_canonical (Γ : CutGraph nf) (hW : Canon.hasCutWilson Γ = false)
    (h : (canonicalRouting Γ).isSome = true) : ∃ R, routing Γ = some R := by
  unfold routing
  rw [hW]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    all_goals
      obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp h
      simp only [hR]
      exact ⟨R, rfl⟩

/-- **[R.15a.3.p2j.h6]** If every half-edge of a routing has loop-`j` coefficient `±c₀`, the one
of half-edge `h₀`, then `c₀ ≠ 0` (the coordinate half-edge of loop `j` has coefficient `1`). -/
theorem loopCoeff_ne_zero_of_pm {Γ : CutGraph nf} (R : MomentumRouting Γ) (j : Fin Γ.g.loops)
    (h₀ : Fin Γ.g.nH)
    (hall : ∀ h, R.loopCoeff h j = R.loopCoeff h₀ j ∨ R.loopCoeff h j = -R.loopCoeff h₀ j) :
    R.loopCoeff h₀ j ≠ 0 := by
  intro hz
  have hc := congrFun (R.coord_loop j) j
  simp only [Pi.single_eq_same] at hc
  rcases hall (R.coord j) with h | h <;> rw [hz] at h <;> simp_all

/-- **[R.15a.3.p2j.h7] Tree shape of a one-loop routing**: with one loop and a target half-edge
`h₀` of nonzero loop coefficient, there is no hard direction and the target rows have full rank. -/
theorem hardShape_eq_tree_of {Γ : CutGraph nf} (R : MomentumRouting Γ) (hL : Γ.g.loops = 1)
    (h₀ : Fin Γ.g.nH) (hT : Γ.g.kind (Γ.g.vtx h₀) = .target)
    (hC : ∀ j, R.loopCoeff h₀ j ≠ 0) : hardShape R = .tree := by
  have hD : hardDirs R = [] := by
    unfold hardDirs
    rw [List.filter_eq_nil_iff]
    intro c hc
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hc
    rcases hc with ⟨j, rfl⟩ | ⟨j, k, hjk, -⟩
    · simp only [annihTarget, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, bne_iff_ne,
        ne_eq, beq_iff_eq, not_forall, not_or, Classical.not_not]
      refine ⟨h₀, ?_⟩
      simpa [Pi.single_apply, ite_mul, hT] using hC j
    · exfalso
      have h1 := j.isLt
      have h2 := k.isLt
      rw [Fin.lt_def] at hjk
      omega
  unfold hardShape
  rw [hD]
  simp only
  rw [ite_eq_left_iff]
  intro hne
  exfalso
  apply hne
  have j0 : Fin Γ.g.loops := ⟨0, by rw [hL]; norm_num⟩
  have hpos := Matrix.rank_pos_of_entry_ne (targetRows R) h₀ j0 (by
    simp only [targetRows, hT, ite_true]
    exact_mod_cast hC j0)
  have hle := Matrix.rank_le_width (targetRows R)
  omega

/-- **[R.15a.3.p2j.h8]** The on-shell test [GE.E27b] reads a term only through its routing. -/
theorem onShellInsertion_eq_base {Γ : CutGraph nf} (t : Term Γ) :
    onShellInsertion t = onShellInsertion (Term.base t.kin t.route) := rfl

open Filter Topology in
/-- **[R.15a.3.p2j.h9] The dim-reg value of a tree DIS graph** ([GE.17], [GE.15d]): when the
routing is `R`, of tree shape, with no on-shell insertion, the value of the graph expression
[GE.19] is the counterterm coefficient times the coupling factor times the `η → 0⁺` limit of the
integral of [GE.E29] (no hard direction). -/
theorem evalD_disExpr_of_tree {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μ : ℝ)
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hS : hardShape R = .tree)
    (hO : ∀ t : Term Γ, t.route = R → onShellInsertion t = false) (ε : ℂ) :
    evalD D (disExpr th ct T Γ i x Q μ) ε =
      ctCoeff { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R } ε *
        FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ : LoopMomenta Γ,
            termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
              false 0 0 ℓ η ε
            ∂pinMeasure (pinPlus
              { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }) := by
  rw [disExpr, hR]
  simp only
  rw [evalD_single, termEvalD_of_pdfCt_none _ _ rfl, one_smul]
  set t : Term Γ := { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R } with ht
  have hO' : onShellInsertion t = false := hO t rfl
  have hS' : hardShape t.route = .tree := hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS']
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

end GE

namespace CtGraphs

open DISFact.GE

/-- **[R.15a.3.p2j.h10]** Conservation around the loop of [R.15a.3.c1]: every half-edge has
loop coefficient `±` that of the target half-edge `0`. -/
theorem loopCoeff_pm_ctCurrentLeft (f : Fin nf) (R : MomentumRouting (ctCurrentLeft f))
    (j : Fin (ctCurrentLeft f).g.loops) (h : Fin (ctCurrentLeft f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have p0 := congrFun (R.pair_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have p1 := congrFun (R.pair_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p2 := congrFun (R.pair_loop 2) j
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at *
  fin_cases h <;> simp <;> omega

/-- **[R.15a.3.p2j.h11]** Conservation around the loop of [R.15a.3.c2]: every half-edge has
loop coefficient `±` that of the target half-edge `0`. -/
theorem loopCoeff_pm_ctCurrentRight (f : Fin nf) (R : MomentumRouting (ctCurrentRight f))
    (j : Fin (ctCurrentRight f).g.loops) (h : Fin (ctCurrentRight f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have p0 := congrFun (R.pair_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have p1 := congrFun (R.pair_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p2 := congrFun (R.pair_loop 2) j
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at *
  fin_cases h <;> simp <;> omega

/-- **[R.15a.3.p2j.h12]** Conservation around the loop of [R.15a.3.c3]: every half-edge has
loop coefficient `±` that of the target half-edge `0`. -/
theorem loopCoeff_pm_ctQuarkLeft (f : Fin nf) (R : MomentumRouting (ctQuarkLeft f))
    (j : Fin (ctQuarkLeft f).g.loops) (h : Fin (ctQuarkLeft f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have p0 := congrFun (R.pair_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have p1 := congrFun (R.pair_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p2 := congrFun (R.pair_loop 2) j
  have e3 := congrFun (R.cons_loop 3) j
  have p3 := congrFun (R.pair_loop 3) j
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at *
  fin_cases h <;> simp <;> omega

/-- **[R.15a.3.p2j.h13]** Conservation around the loop of [R.15a.3.c4]: every half-edge has
loop coefficient `±` that of the target half-edge `0`. -/
theorem loopCoeff_pm_ctQuarkRight (f : Fin nf) (R : MomentumRouting (ctQuarkRight f))
    (j : Fin (ctQuarkRight f).g.loops) (h : Fin (ctQuarkRight f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have p0 := congrFun (R.pair_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have p1 := congrFun (R.pair_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p2 := congrFun (R.pair_loop 2) j
  have e3 := congrFun (R.cons_loop 3) j
  have p3 := congrFun (R.pair_loop 3) j
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at *
  fin_cases h <;> simp <;> omega

/-- **[R.15a.3.p2j.h14] Routing of [R.15a.3.c1]**: it exists [GE.7], has hard shape `.tree`
[GE.E27g], and no term on it is an on-shell insertion [GE.E27b] (every uncut line ends at the
target). -/
theorem routing_ctCurrentLeft (f : Fin nf) :
    ∃ R, routing (ctCurrentLeft f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctCurrentLeft f), t.route = R → onShellInsertion t = false := by
  have hD := ctCurrentLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctCurrentLeft f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentLeft f R j)), fun t ht => ?_⟩
  rw [onShellInsertion_eq_base, ht, Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H
/-- **[R.15a.3.p2j.h15] Routing of [R.15a.3.c2]**: it exists [GE.7], has hard shape `.tree`
[GE.E27g], and no term on it is an on-shell insertion [GE.E27b] (every uncut line ends at the
target). -/
theorem routing_ctCurrentRight (f : Fin nf) :
    ∃ R, routing (ctCurrentRight f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctCurrentRight f), t.route = R → onShellInsertion t = false := by
  have hD := ctCurrentRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctCurrentRight f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 2) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentRight f R j)), fun t ht => ?_⟩
  rw [onShellInsertion_eq_base, ht, Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H
/-- **[R.15a.3.p2j.h16] Routing of [R.15a.3.c3]**: it exists [GE.7], has hard shape `.tree`
[GE.E27g], and no term on it is an on-shell insertion [GE.E27b] (the uncut line off the target meets
the cut line at a photon vertex, which injects `q`). -/
theorem routing_ctQuarkLeft (f : Fin nf) :
    ∃ R, routing (ctQuarkLeft f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctQuarkLeft f), t.route = R → onShellInsertion t = false := by
  have hD := ctQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctQuarkLeft f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 3) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkLeft f R j)), fun t ht => ?_⟩
  rw [onShellInsertion_eq_base, ht, Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H
  all_goals
    obtain ⟨h', H⟩ := H
    have j0 : Fin (ctQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
    have hnz := loopCoeff_ne_zero_of_pm R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    have hpm := loopCoeff_pm_ctQuarkLeft f R j0 2
    have el := congrFun (R.cons_loop 1) j0
    have eq := R.cons_q 1
    have p2 := congrFun (R.pair_loop 2) j0
    have q2 := R.pair_q 2
    have pu := congrFun (R.pair_loop 3) j0
    have qu := R.pair_q 3
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at el eq p2 q2 pu qu
    try simp at hpm
    fin_cases h' <;> (try simp [Term.base] at H)
    all_goals
      rcases H with ⟨hl, hq⟩ | ⟨hl, hq⟩ <;> have := hl j0 <;> omega

/-- **[R.15a.3.p2j.h17] Routing of [R.15a.3.c4]**: it exists [GE.7], has hard shape `.tree`
[GE.E27g], and no term on it is an on-shell insertion [GE.E27b] (the uncut line off the target meets
the cut line at a photon vertex, which injects `q`). -/
theorem routing_ctQuarkRight (f : Fin nf) :
    ∃ R, routing (ctQuarkRight f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctQuarkRight f), t.route = R → onShellInsertion t = false := by
  have hD := ctQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (ctQuarkRight f) rfl
    (canonicalRouting_isSome _ hD.1.wf (Nat.zero_lt_succ 3) (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, hardShape_eq_tree_of R (by simp [FGraph.loops]) 0 rfl
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctQuarkRight f R j)), fun t ht => ?_⟩
  rw [onShellInsertion_eq_base, ht, Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut] at H
  all_goals
    obtain ⟨h', H⟩ := H
    have j0 : Fin (ctQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
    have hnz := loopCoeff_ne_zero_of_pm R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    have hpm := loopCoeff_pm_ctQuarkRight f R j0 2
    have el := congrFun (R.cons_loop 2) j0
    have eq := R.cons_q 2
    have p2 := congrFun (R.pair_loop 2) j0
    have q2 := R.pair_q 2
    have pu := congrFun (R.pair_loop 4) j0
    have qu := R.pair_q 4
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at el eq p2 q2 pu qu
    try simp at hpm
    fin_cases h' <;> (try simp [Term.base] at H)
    all_goals
      rcases H with ⟨hl, hq⟩ | ⟨hl, hq⟩ <;> have := hl j0 <;> omega

end CtGraphs

end DISFact
