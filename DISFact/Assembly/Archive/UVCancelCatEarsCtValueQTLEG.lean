-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVCancelCatEarsCtValue`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVCancelCatEarsCtValue

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.E.h2i8]** `catEarsCtQuarkLeftFG f g` has a routing, of tree shape ([R.15a.3.E.h2i7] at the
counterterm vertex `3`, legs `9` (to the target) and `8`). -/
theorem routing_catEarsCtQuarkLeftFG (f g : Fin nf) :
    ∃ R, routing (catEarsCtQuarkLeftFG f g) = some R ∧ hardShape R = .tree := by
  have hD := catEarsCtQuarkLeftFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (catEarsCtQuarkLeftFG f g) rfl
    (canonicalRouting_isSome _ hD.1.1.wf (Nat.zero_lt_succ 3)
      (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, GE.hardShape_eq_tree_of_target_lines' R (v := 3) (a := 9) (b := 8)
    (by simp) (fun x => by fin_cases x <;> simp) (by simp) (fun h => by fin_cases h <;> simp)⟩

/-- **[R.15a.3.E.h2i8]** `catEarsCtQuarkLeft'FG f g` has a routing, of tree shape ([R.15a.3.E.h2i7] at the
counterterm vertex `3`, legs `8` (to the target) and `9`). -/
theorem routing_catEarsCtQuarkLeft'FG (f g : Fin nf) :
    ∃ R, routing (catEarsCtQuarkLeft'FG f g) = some R ∧ hardShape R = .tree := by
  have hD := catEarsCtQuarkLeft'FG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (catEarsCtQuarkLeft'FG f g) rfl
    (canonicalRouting_isSome _ hD.1.1.wf (Nat.zero_lt_succ 3)
      (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, GE.hardShape_eq_tree_of_target_lines' R (v := 3) (a := 8) (b := 9)
    (by simp) (fun x => by fin_cases x <;> simp) (by simp) (fun h => by fin_cases h <;> simp)⟩

/-- **[R.15a.3.E.h2i8]** `catEarsCtQuarkRightFG f g` has a routing, of tree shape ([R.15a.3.E.h2i7] at the
counterterm vertex `3`, legs `9` (to the target) and `8`). -/
theorem routing_catEarsCtQuarkRightFG (f g : Fin nf) :
    ∃ R, routing (catEarsCtQuarkRightFG f g) = some R ∧ hardShape R = .tree := by
  have hD := catEarsCtQuarkRightFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (catEarsCtQuarkRightFG f g) rfl
    (canonicalRouting_isSome _ hD.1.1.wf (Nat.zero_lt_succ 3)
      (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, GE.hardShape_eq_tree_of_target_lines' R (v := 3) (a := 9) (b := 8)
    (by simp) (fun x => by fin_cases x <;> simp) (by simp) (fun h => by fin_cases h <;> simp)⟩

/-- **[R.15a.3.E.h2i8]** `catEarsCtQuarkRight'FG f g` has a routing, of tree shape ([R.15a.3.E.h2i7] at the
counterterm vertex `3`, legs `8` (to the target) and `9`). -/
theorem routing_catEarsCtQuarkRight'FG (f g : Fin nf) :
    ∃ R, routing (catEarsCtQuarkRight'FG f g) = some R ∧ hardShape R = .tree := by
  have hD := catEarsCtQuarkRight'FG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (catEarsCtQuarkRight'FG f g) rfl
    (canonicalRouting_isSome _ hD.1.1.wf (Nat.zero_lt_succ 3)
      (by simp [qSource, Fin.sum_univ_succ]))
  refine ⟨R, hR, GE.hardShape_eq_tree_of_target_lines' R (v := 3) (a := 8) (b := 9)
    (by simp) (fun x => by fin_cases x <;> simp) (by simp) (fun h => by fin_cases h <;> simp)⟩

/-- **[R.15a.3.E.h2i10] `evalD = δ₂ · T_G` for `catEarsCtQuarkLeft'FG`** (B67, h2i): the dim-reg value is
`ct(ctQuark f 1)(ε)` times the tree value (coupling factor times the `η → 0⁺` limit of the loop
integral of [GE.E29]). -/
theorem evalD_disExpr_catEarsCtQuarkLeft'FG {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    ∃ R, routing (catEarsCtQuarkLeft'FG f g) = some R ∧ ∀ ε,
      evalD D (disExpr th ct T (catEarsCtQuarkLeft'FG f g) i x Q μ) ε =
        ct (.ctQuark f 1) ε *
          (FR.couplingFactor μ ε ((catEarsCtQuarkLeft'FG f g).g.gPower -
              2 * ctOrderSum (Γ := catEarsCtQuarkLeft'FG f g)) *
            limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
              ∫ ℓ, termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
                  false 0 0 ℓ η ε
                ∂pinMeasure (pinPlus
                  { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R })) := by
  obtain ⟨R, hR, hS⟩ := routing_catEarsCtQuarkLeft'FG f g
  refine ⟨R, hR, fun ε => ?_⟩
  have hO : ∀ t : Term (catEarsCtQuarkLeft'FG f g), t.route = R →
      onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_catEarsCtQuarkLeft'FG f g t.kin R
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, (ctCoeff_catEarsCtFG f g ε).2.2.2.1, mul_assoc]
  rfl

/-- **[R.15a.3.E.h2i10] `evalD = δ₂ · T_G` for `catEarsCtQuarkLeftFG`** (B67, h2i): the dim-reg value is
`ct(ctQuark f 1)(ε)` times the tree value (coupling factor times the `η → 0⁺` limit of the loop
integral of [GE.E29]). -/
theorem evalD_disExpr_catEarsCtQuarkLeftFG {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    ∃ R, routing (catEarsCtQuarkLeftFG f g) = some R ∧ ∀ ε,
      evalD D (disExpr th ct T (catEarsCtQuarkLeftFG f g) i x Q μ) ε =
        ct (.ctQuark f 1) ε *
          (FR.couplingFactor μ ε ((catEarsCtQuarkLeftFG f g).g.gPower -
              2 * ctOrderSum (Γ := catEarsCtQuarkLeftFG f g)) *
            limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
              ∫ ℓ, termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
                  false 0 0 ℓ η ε
                ∂pinMeasure (pinPlus
                  { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R })) := by
  obtain ⟨R, hR, hS⟩ := routing_catEarsCtQuarkLeftFG f g
  refine ⟨R, hR, fun ε => ?_⟩
  have hO : ∀ t : Term (catEarsCtQuarkLeftFG f g), t.route = R →
      onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_catEarsCtQuarkLeftFG f g t.kin R
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, (ctCoeff_catEarsCtFG f g ε).2.2.1, mul_assoc]
  rfl

/-- **[R.15a.3.E.h2i10] `evalD = δ₂ · T_G` for `catEarsCtQuarkRight'FG`** (B67, h2i): the dim-reg value is
`ct(ctQuark f 1)(ε)` times the tree value (coupling factor times the `η → 0⁺` limit of the loop
integral of [GE.E29]). -/
theorem evalD_disExpr_catEarsCtQuarkRight'FG {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    ∃ R, routing (catEarsCtQuarkRight'FG f g) = some R ∧ ∀ ε,
      evalD D (disExpr th ct T (catEarsCtQuarkRight'FG f g) i x Q μ) ε =
        ct (.ctQuark f 1) ε *
          (FR.couplingFactor μ ε ((catEarsCtQuarkRight'FG f g).g.gPower -
              2 * ctOrderSum (Γ := catEarsCtQuarkRight'FG f g)) *
            limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
              ∫ ℓ, termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
                  false 0 0 ℓ η ε
                ∂pinMeasure (pinPlus
                  { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R })) := by
  obtain ⟨R, hR, hS⟩ := routing_catEarsCtQuarkRight'FG f g
  refine ⟨R, hR, fun ε => ?_⟩
  have hO : ∀ t : Term (catEarsCtQuarkRight'FG f g), t.route = R →
      onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_catEarsCtQuarkRight'FG f g t.kin R
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, (ctCoeff_catEarsCtFG f g ε).2.2.2.2.2.1, mul_assoc]
  rfl

/-- **[R.15a.3.E.h2i10] `evalD = δ₂ · T_G` for `catEarsCtQuarkRightFG`** (B67, h2i): the dim-reg value is
`ct(ctQuark f 1)(ε)` times the tree value (coupling factor times the `η → 0⁺` limit of the loop
integral of [GE.E29]). -/
theorem evalD_disExpr_catEarsCtQuarkRightFG {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    ∃ R, routing (catEarsCtQuarkRightFG f g) = some R ∧ ∀ ε,
      evalD D (disExpr th ct T (catEarsCtQuarkRightFG f g) i x Q μ) ε =
        ct (.ctQuark f 1) ε *
          (FR.couplingFactor μ ε ((catEarsCtQuarkRightFG f g).g.gPower -
              2 * ctOrderSum (Γ := catEarsCtQuarkRightFG f g)) *
            limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
              ∫ ℓ, termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
                  false 0 0 ℓ η ε
                ∂pinMeasure (pinPlus
                  { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R })) := by
  obtain ⟨R, hR, hS⟩ := routing_catEarsCtQuarkRightFG f g
  refine ⟨R, hR, fun ε => ?_⟩
  have hO : ∀ t : Term (catEarsCtQuarkRightFG f g), t.route = R →
      onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_catEarsCtQuarkRightFG f g t.kin R
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, (ctCoeff_catEarsCtFG f g ε).2.2.2.2.1, mul_assoc]
  rfl

