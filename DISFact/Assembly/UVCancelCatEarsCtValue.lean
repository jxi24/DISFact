import DISFact.Assembly.UVCancelCatEars
import DISFact.Assembly.PartnerIdentityAnti
import DISFact.Graphs.LowOrderUV

/-!
# [R.15a.3.E.h2i] Values of the same-side cat's-ears counterterm graphs (B67)

The two-flavor `ctCurrent` cat's ears `catEarsCtCurrent{Left,Right}FG f g` have tree hard part
(every line touches the target), no on-shell insertion, and their dim-reg value is the
counterterm coefficient `δ₁(ε) = ct(ctCurrent f 1)(ε)` times the tree value `T_G(ε)` (coupling
factor times the `η → 0⁺` limit of the loop integral of [GE.E29] with unit counterterm
coefficient), by [R.15a.3.p2j.h9] and [R.15a.3.E.h2i2]. The four `ctQuark` FG families have tree
shape too ([R.15a.3.E.h2i7], [R.15a.3.E.h2i8]); they have no cut line off the target, hence no on-shell
insertion ([R.15a.3.E.h2i9]), and `evalD = ct(ctQuark f 1)(ε) · T_G(ε)` ([R.15a.3.E.h2i10]).
-/

namespace DISFact

open GE Filter Topology

namespace CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2i3] Tree shape when every line touches the target** (B67, h2i): if each
half-edge or its partner sits at a target vertex, every routing has [GE.E27g] `hardShape = .tree`
(the target rows contain `±` the coordinate row of every loop). -/
theorem GE.hardShape_eq_tree_of_target_lines {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (hT : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) :
    hardShape R = .tree := by
  refine hardShape_eq_tree_of_ker R fun c hc => funext fun j => ?_
  rcases hT (R.coord j) with h | h
  · simpa [R.coord_loop, Pi.single_apply] using hc _ h
  · have := hc _ h
    simp only [R.pair_loop, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
      neg_eq_zero] at this
    simpa [R.coord_loop, Pi.single_apply] using this

/-- **[R.15a.3.E.h2i7] Tree shape with one bivalent vertex off the target** (B67, h2i): if every
line touches the target except the line of the leg `b` of a vertex `v` with exactly the two legs
`a`, `b`, and the line of `a` touches the target, every routing has `hardShape = .tree`
(conservation at `v` carries the vanishing from the line of `a` to that of `b`). -/
theorem GE.hardShape_eq_tree_of_target_lines' {Γ : CutGraph nf} (R : MomentumRouting Γ)
    {v : Fin Γ.g.nV} {a b : Fin Γ.g.nH} (hab : a ≠ b)
    (hv : ∀ x, Γ.g.vtx x = v ↔ x = a ∨ x = b)
    (ha : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) = .target)
    (hT : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨
      h = b ∨ Γ.g.pair h = b) :
    hardShape R = .tree := by
  classical
  refine hardShape_eq_tree_of_ker R fun c hc => ?_
  have hneg : ∀ h, ∑ k, (R.loopCoeff (Γ.g.pair h) k : ℚ) * c k =
      -∑ k, (R.loopCoeff h k : ℚ) * c k := fun h => by
    simp only [R.pair_loop, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  have h0a : ∑ k, (R.loopCoeff a k : ℚ) * c k = 0 := by
    have := hc _ ha
    rw [hneg] at this
    exact neg_eq_zero.mp this
  have hs : Γ.g.halfEdgesAt v = {a, b} := by
    ext x
    simp [FGraph.halfEdgesAt, hv]
  have hcons : ∑ h ∈ Γ.g.halfEdgesAt v, ∑ k, (R.loopCoeff h k : ℚ) * c k = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul]
    have h0 := congrFun (R.cons_loop v) k
    simp only [Finset.sum_apply, Pi.zero_apply] at h0
    have : (∑ h ∈ Γ.g.halfEdgesAt v, (R.loopCoeff h k : ℚ)) = 0 := by exact_mod_cast h0
    rw [this, zero_mul]
  rw [hs, Finset.sum_pair hab, h0a, zero_add] at hcons
  have hall : ∀ h, ∑ k, (R.loopCoeff h k : ℚ) * c k = 0 := by
    intro h
    rcases hT h with e | e | e | e
    · exact hc _ e
    · have := hc _ e
      rw [hneg] at this
      exact neg_eq_zero.mp this
    · rw [e]; exact hcons
    · have := hneg h
      rw [e, hcons] at this
      linarith
  funext j
  simpa [R.coord_loop, Pi.single_apply] using hall (R.coord j)

/-- **[R.15a.3.E.h2i4]** `catEarsCtCurrentLeftFG f g` has a routing, of tree shape. -/
theorem routing_catEarsCtCurrentLeftFG (f g : Fin nf) :
    ∃ R, routing (catEarsCtCurrentLeftFG f g) = some R ∧ hardShape R = .tree := by
  have hD := catEarsCtCurrentLeftFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (catEarsCtCurrentLeftFG f g) rfl
    (canonicalRouting_isSome _ hD.1.1.wf (Nat.zero_lt_succ 2)
      (by simp [qSource, Fin.sum_univ_succ]))
  exact ⟨R, hR, GE.hardShape_eq_tree_of_target_lines R (fun h => by fin_cases h <;> simp)⟩

/-- **[R.15a.3.E.h2i4]** `catEarsCtCurrentRightFG f g` has a routing, of tree shape. -/
theorem routing_catEarsCtCurrentRightFG (f g : Fin nf) :
    ∃ R, routing (catEarsCtCurrentRightFG f g) = some R ∧ hardShape R = .tree := by
  have hD := catEarsCtCurrentRightFG_mem_disGraphs f g
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  obtain ⟨R, hR⟩ := exists_routing_of_canonical (catEarsCtCurrentRightFG f g) rfl
    (canonicalRouting_isSome _ hD.1.1.wf (Nat.zero_lt_succ 2)
      (by simp [qSource, Fin.sum_univ_succ]))
  exact ⟨R, hR, GE.hardShape_eq_tree_of_target_lines R (fun h => by fin_cases h <;> simp)⟩

/-- **[R.15a.3.E.h2i5]** `catEarsCtCurrentLeftFG f g` has no on-shell insertion. -/
theorem onShellInsertion_catEarsCtCurrentLeftFG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtCurrentLeftFG f g)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut, FieldKind.dual] at H

/-- **[R.15a.3.E.h2i5]** `catEarsCtCurrentRightFG f g` has no on-shell insertion. -/
theorem onShellInsertion_catEarsCtCurrentRightFG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtCurrentRightFG f g)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut, FieldKind.dual] at H

/-- **[R.15a.3.E.h2i6] `evalD = δ₁ · T_G` for `catEarsCtCurrentLeftFG`** (B67, h2i): the dim-reg
value of the left `ctCurrent` cat's ears is `ct(ctCurrent f 1)(ε)` times its tree value
(coupling factor times the `η → 0⁺` limit of the loop integral of [GE.E29]). -/
theorem evalD_disExpr_catEarsCtCurrentLeftFG {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    ∃ R, routing (catEarsCtCurrentLeftFG f g) = some R ∧ ∀ ε,
      evalD D (disExpr th ct T (catEarsCtCurrentLeftFG f g) i x Q μ) ε =
        ct (.ctCurrent f 1) ε *
          (FR.couplingFactor μ ε ((catEarsCtCurrentLeftFG f g).g.gPower -
              2 * ctOrderSum (Γ := catEarsCtCurrentLeftFG f g)) *
            limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
              ∫ ℓ, termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
                  false 0 0 ℓ η ε
                ∂pinMeasure (pinPlus
                  { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R })) := by
  obtain ⟨R, hR, hS⟩ := routing_catEarsCtCurrentLeftFG f g
  refine ⟨R, hR, fun ε => ?_⟩
  have hO : ∀ t : Term (catEarsCtCurrentLeftFG f g), t.route = R →
      onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_catEarsCtCurrentLeftFG f g t.kin R
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, (ctCoeff_catEarsCtFG f g ε).1, mul_assoc]
  rfl

/-- **[R.15a.3.E.h2i6] `evalD = δ₁ · T_G` for `catEarsCtCurrentRightFG`** (B67, h2i). -/
theorem evalD_disExpr_catEarsCtCurrentRightFG {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) :
    ∃ R, routing (catEarsCtCurrentRightFG f g) = some R ∧ ∀ ε,
      evalD D (disExpr th ct T (catEarsCtCurrentRightFG f g) i x Q μ) ε =
        ct (.ctCurrent f 1) ε *
          (FR.couplingFactor μ ε ((catEarsCtCurrentRightFG f g).g.gPower -
              2 * ctOrderSum (Γ := catEarsCtCurrentRightFG f g)) *
            limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
              ∫ ℓ, termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
                  false 0 0 ℓ η ε
                ∂pinMeasure (pinPlus
                  { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R })) := by
  obtain ⟨R, hR, hS⟩ := routing_catEarsCtCurrentRightFG f g
  refine ⟨R, hR, fun ε => ?_⟩
  have hO : ∀ t : Term (catEarsCtCurrentRightFG f g), t.route = R →
      onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_catEarsCtCurrentRightFG f g t.kin R
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, (ctCoeff_catEarsCtFG f g ε).2.1, mul_assoc]
  rfl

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

/-- **[R.15a.3.E.h2i9]** `catEarsCtQuarkLeftFG f g` has no on-shell insertion: it has no cut line off the
target (the only line between non-target vertices, `5`–`8` (vertices `1`, `3`, both on the left), does not cross the cut). -/
theorem onShellInsertion_catEarsCtQuarkLeftFG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtQuarkLeftFG f g)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true] at H
  obtain ⟨-, -, h', ⟨hc, -⟩, -⟩ := H
  fin_cases h' <;> simp [Canon.isCut] at hc

/-- **[R.15a.3.E.h2i9]** `catEarsCtQuarkLeft'FG f g` has no on-shell insertion: it has no cut line off the
target (the only line between non-target vertices, `1`–`8` (vertices `1`, `3`, both on the left), does not cross the cut). -/
theorem onShellInsertion_catEarsCtQuarkLeft'FG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtQuarkLeft'FG f g)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true] at H
  obtain ⟨-, -, h', ⟨hc, -⟩, -⟩ := H
  fin_cases h' <;> simp [Canon.isCut] at hc

/-- **[R.15a.3.E.h2i9]** `catEarsCtQuarkRightFG f g` has no on-shell insertion: it has no cut line off the
target (the only line between non-target vertices, `7`–`8` (vertices `2`, `3`, both on the right), does not cross the cut). -/
theorem onShellInsertion_catEarsCtQuarkRightFG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtQuarkRightFG f g)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true] at H
  obtain ⟨-, -, h', ⟨hc, -⟩, -⟩ := H
  fin_cases h' <;> simp [Canon.isCut] at hc

/-- **[R.15a.3.E.h2i9]** `catEarsCtQuarkRight'FG f g` has no on-shell insertion: it has no cut line off the
target (the only line between non-target vertices, `3`–`8` (vertices `2`, `3`, both on the right), does not cross the cut). -/
theorem onShellInsertion_catEarsCtQuarkRight'FG (f g : Fin nf) (k : Kin nf)
    (R : MomentumRouting (catEarsCtQuarkRight'FG f g)) :
    onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true] at H
  obtain ⟨-, -, h', ⟨hc, -⟩, -⟩ := H
  fin_cases h' <;> simp [Canon.isCut] at hc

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

/-- **[R.15a.3.E.h2i11] `F1` projector split scales as `1/(d − 2)`** (B67, E.h2j progress 6): both
components of [GE.E23b] for `F1` are `2/(d − 2)` times their `d = 4` values. In the cat's-ears
counterterm graphs the chains are `d`-independent at tree level (`dir = 0`, `lsq = 0`) and the photon
index across the two chains is summed over four dimensions (Q-B60-4q (b)), so this is the whole
`ε`-dependence of `T_G` for `F1`: `(1 − ε) T_G(ε)` is constant. -/
theorem photonSplit_F1_eq_smul (d : ℂ) (P q : LC) (Q : ℝ) :
    photonSplit d P q Q .F1 = (2 / (d - 2)) • photonSplit 4 P q Q .F1 := by
  simp only [photonSplit]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_div, mul_inv] <;> ring

end CtGraphs

end DISFact
