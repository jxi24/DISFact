-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVCatEarsCutRelabel`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVCatEarsCutRelabel

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.E.h2s8a] Relabelling invariance of the dim-reg value of `catEarsCtQuarkLeftCut`, given
the pre-integrand transport** ([R.15a.3.E.h2s5] with [R.15a.3.E.h2q10a], [R.15a.3.E.h2r9a]; cut line
`5`; the side facts are decided on the skeleton). -/
theorem evalD_disExpr_catEarsCtQuarkLeftCut_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftCut f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftCut f g).g.nH))
    (hpre : ∀ k : Kin th.nf, k.pdf = none →
      ∀ (R : MomentumRouting ((catEarsCtQuarkLeftCut f g).relabel σV σH)) (η : ℝ) (ε : ℂ)
        (L : FullLoop (catEarsCtQuarkLeftCut f g)),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkLeftCut f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkLeftCut f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkLeftCut_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_oneCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 0 1 (by decide) (5 : Fin 10) (comb_catEarsCtQuarkLeftCut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> simp) catEarsCombAL catEarsCombBL
    (comb_catEarsCtQuarkLeftCut f g).2
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide)) (-1) (Or.inr rfl) (by decide)
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkLeftCut_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH hpre i x Q μ ε

/-- **[R.15a.3.E.h2s8b] Relabelling invariance of the dim-reg value of `catEarsCtQuarkLeft'Cut`, given
the pre-integrand transport** ([R.15a.3.E.h2s5] with [R.15a.3.E.h2q10b], [R.15a.3.E.h2r9b]; cut line
`4`; the side facts are decided on the skeleton). -/
theorem evalD_disExpr_catEarsCtQuarkLeft'Cut_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'Cut f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'Cut f g).g.nH))
    (hpre : ∀ k : Kin th.nf, k.pdf = none →
      ∀ (R : MomentumRouting ((catEarsCtQuarkLeft'Cut f g).relabel σV σH)) (η : ℝ) (ε : ℂ)
        (L : FullLoop (catEarsCtQuarkLeft'Cut f g)),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkLeft'Cut f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkLeft'Cut f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkLeft'Cut_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_oneCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 0 1 (by decide) (4 : Fin 10) (comb_catEarsCtQuarkLeft'Cut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> simp) catEarsCombAL catEarsCombBL'
    (comb_catEarsCtQuarkLeft'Cut f g).2
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide)) (1) (Or.inl rfl) (by decide)
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkLeft'Cut_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH hpre i x Q μ ε

/-- **[R.15a.3.E.h2s8c] Relabelling invariance of the dim-reg value of `catEarsCtQuarkRightCut`, given
the pre-integrand transport** ([R.15a.3.E.h2s5] with [R.15a.3.E.h2q10c], [R.15a.3.E.h2r9c]; cut line
`8`; the side facts are decided on the skeleton). -/
theorem evalD_disExpr_catEarsCtQuarkRightCut_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightCut f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkRightCut f g).g.nH))
    (hpre : ∀ k : Kin th.nf, k.pdf = none →
      ∀ (R : MomentumRouting ((catEarsCtQuarkRightCut f g).relabel σV σH)) (η : ℝ) (ε : ℂ)
        (L : FullLoop (catEarsCtQuarkRightCut f g)),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkRightCut f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkRightCut f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkRightCut_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_oneCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 1 0 (by decide) (8 : Fin 10) (comb_catEarsCtQuarkRightCut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> simp) catEarsCombAR catEarsCombBL
    (comb_catEarsCtQuarkRightCut f g).2
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide)) (1) (Or.inl rfl) (by decide)
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkRightCut_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH hpre i x Q μ ε

/-- **[R.15a.3.E.h2s8d] Relabelling invariance of the dim-reg value of `catEarsCtQuarkRight'Cut`, given
the pre-integrand transport** ([R.15a.3.E.h2s5] with [R.15a.3.E.h2q10d], [R.15a.3.E.h2r9d]; cut line
`9`; the side facts are decided on the skeleton). -/
theorem evalD_disExpr_catEarsCtQuarkRight'Cut_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'Cut f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'Cut f g).g.nH))
    (hpre : ∀ k : Kin th.nf, k.pdf = none →
      ∀ (R : MomentumRouting ((catEarsCtQuarkRight'Cut f g).relabel σV σH)) (η : ℝ) (ε : ℂ)
        (L : FullLoop (catEarsCtQuarkRight'Cut f g)),
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
        preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkRight'Cut f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkRight'Cut f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkRight'Cut_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_oneCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 1 0 (by decide) (9 : Fin 10) (comb_catEarsCtQuarkRight'Cut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl) (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> simp) catEarsCombAR catEarsCombBR'
    (comb_catEarsCtQuarkRight'Cut f g).2
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide)) (-1) (Or.inr rfl) (by decide)
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkRight'Cut_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH hpre i x Q μ ε

/-- **[R.15a.3.E.h2s9c] Relabelling invariance of the dim-reg value of `catEarsCtQuarkLeftFG`**
([R.15a.3.E.h2s6] with [R.15a.3.E.h2q9c], [R.15a.3.E.h2q11c]; the
side facts are decided on the skeleton, `hpre` is [R.15a.3.E.h2p14]). -/
theorem evalD_disExpr_catEarsCtQuarkLeftFG_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkLeftFG f g).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkLeftFG f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkLeftFG f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkLeftFG_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_noCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 0 1 (by decide) (cutReps_catEarsCtFG f g).2.2.1
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)
    catEarsCombAL catEarsCombBL (comb_catEarsCtQuarkLeftFG f g)
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide))
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkLeftFG_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH (fun k hk R η ε L =>
      preIntegrandD_catEarsCtQuarkLeftFG_unrelabel f g σV σH k hk R L η _)
    i x Q μ ε

/-- **[R.15a.3.E.h2s9d] Relabelling invariance of the dim-reg value of `catEarsCtQuarkLeft'FG`**
([R.15a.3.E.h2s6] with [R.15a.3.E.h2q9d], [R.15a.3.E.h2q11d]; the
side facts are decided on the skeleton, `hpre` is [R.15a.3.E.h2p14]). -/
theorem evalD_disExpr_catEarsCtQuarkLeft'FG_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkLeft'FG f g).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkLeft'FG f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkLeft'FG f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkLeft'FG_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_noCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 0 1 (by decide) (cutReps_catEarsCtFG f g).2.2.2.1
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)
    catEarsCombAL catEarsCombBL' (comb_catEarsCtQuarkLeft'FG f g)
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide))
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkLeft'FG_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH (fun k hk R η ε L =>
      preIntegrandD_catEarsCtQuarkLeft'FG_unrelabel f g σV σH k hk R L η _)
    i x Q μ ε

/-- **[R.15a.3.E.h2s9e] Relabelling invariance of the dim-reg value of `catEarsCtQuarkRightFG`**
([R.15a.3.E.h2s6] with [R.15a.3.E.h2q9e], [R.15a.3.E.h2q11e]; the
side facts are decided on the skeleton, `hpre` is [R.15a.3.E.h2p14]). -/
theorem evalD_disExpr_catEarsCtQuarkRightFG_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkRightFG f g).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkRightFG f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkRightFG f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkRightFG_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_noCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 0 1 (by decide) (cutReps_catEarsCtFG f g).2.2.2.2.1
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)
    catEarsCombAR catEarsCombBL (comb_catEarsCtQuarkRightFG f g)
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide))
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkRightFG_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH (fun k hk R η ε L =>
      preIntegrandD_catEarsCtQuarkRightFG_unrelabel f g σV σH k hk R L η _)
    i x Q μ ε

/-- **[R.15a.3.E.h2s9f] Relabelling invariance of the dim-reg value of `catEarsCtQuarkRight'FG`**
([R.15a.3.E.h2s6] with [R.15a.3.E.h2q9f], [R.15a.3.E.h2q11f]; the
side facts are decided on the skeleton, `hpre` is [R.15a.3.E.h2p14]). -/
theorem evalD_disExpr_catEarsCtQuarkRight'FG_relabel_eq {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf)
    (σV : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nV)) (σH : Equiv.Perm (Fin (catEarsCtQuarkRight'FG f g).g.nH))
    (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T ((catEarsCtQuarkRight'FG f g).relabel σV σH) i x Q μ) ε =
      evalD D (disExpr th ct T (catEarsCtQuarkRight'FG f g) i x Q μ) ε := by
  have hD := (catEarsCtQuarkRight'FG_mem_disGraphs f g).1
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  exact evalD_disExpr_relabel_of_noCut_two D ct T (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) 0 1 (by decide) (cutReps_catEarsCtFG f g).2.2.2.2.2
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> simp)
    catEarsCombAR catEarsCombBR' (comb_catEarsCtQuarkRight'FG f g)
    (fun h : Fin 10 => signedUnit_of_two _ (by revert h; decide))
    (fun k R R' η ε => integral_termEvalDAt_catEarsCtQuarkRight'FG_eq f g k R R' η ε)
    hD.1.wf (Nat.zero_lt_succ _) (by simp [qSource, Fin.sum_univ_succ]) rfl
    (fun k R => onShellInsertion_eq_false_of_target _ fun h => by
      fin_cases h <;> simp [Canon.isCut, Fin.forall_fin_succ])
    σV σH (fun k hk R η ε L =>
      preIntegrandD_catEarsCtQuarkRight'FG_unrelabel f g σV σH k hk R L η _)
    i x Q μ ε

/-- **[R.15a.3.E.h2s10d] The dim-reg value of `disExpr` is constant on the labellings of
`catEarsCtQuarkLeft'FG`** ([R.15a.3.E.h2s10] with [R.15a.3.E.h2s9d]). -/
theorem evalD_disExpr_catEarsCtQuarkLeft'FG_labellings {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) :
    (∀ Γ ∈ labellings (catEarsCtQuarkLeft'FG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        evalD D (disExpr th ct T (catEarsCtQuarkLeft'FG f g) i x Q μ) ε) ∧
      ∑ Γ ∈ labellings (catEarsCtQuarkLeft'FG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        (labellings (catEarsCtQuarkLeft'FG f g)).card •
          evalD D (disExpr th ct T (catEarsCtQuarkLeft'FG f g) i x Q μ) ε :=
  eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
    fun σV σH => evalD_disExpr_catEarsCtQuarkLeft'FG_relabel_eq D ct T f g σV σH i x Q μ ε

/-- **[R.15a.3.E.h2s10c] The dim-reg value of `disExpr` is constant on the labellings of
`catEarsCtQuarkLeftFG`** ([R.15a.3.E.h2s10] with [R.15a.3.E.h2s9c]). -/
theorem evalD_disExpr_catEarsCtQuarkLeftFG_labellings {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) :
    (∀ Γ ∈ labellings (catEarsCtQuarkLeftFG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        evalD D (disExpr th ct T (catEarsCtQuarkLeftFG f g) i x Q μ) ε) ∧
      ∑ Γ ∈ labellings (catEarsCtQuarkLeftFG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        (labellings (catEarsCtQuarkLeftFG f g)).card •
          evalD D (disExpr th ct T (catEarsCtQuarkLeftFG f g) i x Q μ) ε :=
  eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
    fun σV σH => evalD_disExpr_catEarsCtQuarkLeftFG_relabel_eq D ct T f g σV σH i x Q μ ε

/-- **[R.15a.3.E.h2s10f] The dim-reg value of `disExpr` is constant on the labellings of
`catEarsCtQuarkRight'FG`** ([R.15a.3.E.h2s10] with [R.15a.3.E.h2s9f]). -/
theorem evalD_disExpr_catEarsCtQuarkRight'FG_labellings {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) :
    (∀ Γ ∈ labellings (catEarsCtQuarkRight'FG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        evalD D (disExpr th ct T (catEarsCtQuarkRight'FG f g) i x Q μ) ε) ∧
      ∑ Γ ∈ labellings (catEarsCtQuarkRight'FG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        (labellings (catEarsCtQuarkRight'FG f g)).card •
          evalD D (disExpr th ct T (catEarsCtQuarkRight'FG f g) i x Q μ) ε :=
  eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
    fun σV σH => evalD_disExpr_catEarsCtQuarkRight'FG_relabel_eq D ct T f g σV σH i x Q μ ε

/-- **[R.15a.3.E.h2s10e] The dim-reg value of `disExpr` is constant on the labellings of
`catEarsCtQuarkRightFG`** ([R.15a.3.E.h2s10] with [R.15a.3.E.h2s9e]). -/
theorem evalD_disExpr_catEarsCtQuarkRightFG_labellings {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f g : Fin th.nf) (i : StructFn)
    (x Q μ : ℝ) (ε : ℂ) :
    (∀ Γ ∈ labellings (catEarsCtQuarkRightFG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        evalD D (disExpr th ct T (catEarsCtQuarkRightFG f g) i x Q μ) ε) ∧
      ∑ Γ ∈ labellings (catEarsCtQuarkRightFG f g), evalD D (disExpr th ct T Γ i x Q μ) ε =
        (labellings (catEarsCtQuarkRightFG f g)).card •
          evalD D (disExpr th ct T (catEarsCtQuarkRightFG f g) i x Q μ) ε :=
  eq_and_sum_labellings_of_relabel (fun Γ => evalD D (disExpr th ct T Γ i x Q μ) ε)
    fun σV σH => evalD_disExpr_catEarsCtQuarkRightFG_relabel_eq D ct T f g σV σH i x Q μ ε

