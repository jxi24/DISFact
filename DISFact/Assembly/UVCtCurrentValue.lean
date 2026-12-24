import DISFact.Assembly.UVCtCurrentBorn

/-!
# [R.15a.3.p2.v122]–[R.15a.3.p2.v124] The `ctCurrent` handbags as `δ₁` times the Born handbags

Rung V10 of [R.15a.3.p2] at `k = 2` (`NOTES/blockers/B62.md`): on every one of the four `ctCurrent` handbags the
dim-reg value [GE.17] of the graph and of its region term `T_{0}` is the counterterm coefficient times the one of the
order-zero handbag with the same fermion flow, for every `ε`.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ}

/-- **[R.15a.3.p2.v122a]** The Dirac projection [R.15a.3.p2j.h171] as a trace. -/
theorem projTr_eq_trace (M : Matrix (Fin 4) (Fin 4) ℂ) :
    projTr M = Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := by
  simp only [projTr, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, one_div]

/-- **[R.15a.3.p2.v122b] Integrand of the projected Born handbag** over the light-front part `p` of the cut
momentum: cut Jacobian, labelling factor, projected Born trace at `v̂ = (0, q̂⁻, 0)`, and the tree density `dens`. -/
noncomputable def bornTargetVal (k : Kin nf) (f : Fin nf) (dens : LC → ℂ) (d : ℂ) (p : LF.Momentum) : ℂ :=
  ((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
    (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (projTr (((k.charge f : ℂ) ^ 2) • handbagMat (factorKin k) d ⟨0, (factorKin k).q.minus, 0⟩) *
        dens ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩))

/-- **[R.15a.3.p2.v122c]** The common prefactor `(2π)⁻⁴ / (3! 6! 4π)` of the bare handbags. -/
noncomputable def handbagConst : ℂ :=
  ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)))

/-- **[R.15a.3.p2.v122d]** The target leg of the projected handbag at the hard map: minus and transverse part. -/
theorem legMom_target (q : LC) (hq : q.perp = 0) (p : LF.Momentum) :
    (legMom q p).minus = ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -q.minus ∧ (legMom q p).perp = p.2 := by
  constructor
  · simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  · simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]

/-- **[R.15a.3.p2.v123a]** Loop integral of the bare `ctCurrentLeft`: `(2π)⁻⁴/(3! 6! 4π)` times the integral of
[R.15a.3.p2j.h110] ([R.15a.3.p2.v121]). -/
theorem integral_termEvalDAt_ctCurrentLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      handbagConst * ∫ p, ctCurrentVal k f (4 - 2 * ε) p := by
  rw [integral_termEvalDAt_bare k R (by simp [FGraph.loops]) 2 0 1 ((cutReps_ctHandbags f).1)
    (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentLeft f R j)
        rwa [(coeff_ctCurrentLeft f R).2.2.1 j] at this)
    ((eikCoord_ctHandbags f).1 R) (coeff_ctCurrentLeft f R)
    (fun d m0 m1 v => 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m0 m1 x *
        (((k.charge f : ℂ) ^ 2) • handbagMat k d v) x.2.2 x.2.1)
    (fun L η d => preIntegrandD_ctCurrentLeft f k hk R _ rfl η d) η ε]
  rw [handbagConst, mul_assoc]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (integral_const_mul
    (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) _))
  simp only [ctCurrentVal]
  ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p2.v122e]** Loop integral of the projected `ctCurrentLeft` ([R.15a.3.p2.v122b]). -/
theorem integral_termEvalDAt_target_ctCurrentLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) (hR : routing (ctCurrentLeft f) = some R) (hq : k.q.perp = 0)
    (hq' : (factorKin k).q.perp = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (k.T.treeQuarkDensity f) (4 - 2 * ε) p := by
  let j0 : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (by simp [FGraph.loops]) j j0
  have ha : ∀ j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentLeft f R j)
        rwa [(coeff_ctCurrentLeft f R).2.2.1 j] at this)
  rw [← integral_const_mul, ← integral_of_lfMom R k.q 2 j0 hj (ha j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  dsimp only
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_ctCurrentLeft f k R hR hq ℓ j0
  have hplus := fun j => (hardMap_target_ctCurrentLeft f k R hR hq ℓ j).1
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R)))) with ht
  set Lh := (hardMap t 0 0 ℓ 0).1 with hLh
  rw [termEvalDAt_target_ctCurrentLeft, hardMap_snd_target_ctCurrentLeft f k R hR,
    preIntegrandD_ctCurrentLeft_target f k hk R _ rfl]
  dsimp only
  rw [show (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm =
      addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_ctCurrentLeft f (factorKin k) R, ← ht, ← hLh, hv0, hv1]
  simp only [hplus]
  have hg : D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := gamma_cvec_n_eq_gammaPlus
  rw [lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_ctCurrentLeft f R hR) ha _ hq',
    (legMom_target k.q hq _).1, (legMom_target k.q hq _).2, bornTargetVal, treeQuarkDensity_eq_sum_handbagAmp,
    show (4 * (ctCurrentLeft f).g.loops) = 4 by simp [FGraph.loops], hg,
    Finset.mul_sum (a := projTr _)]
  refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
  simp only [Matrix.smul_apply, smul_eq_mul, one_div]
  ring

/-- **[R.15a.3.p2.v124a]** Dim-reg value of `ctCurrentLeft` and of its region term `T_{0}` for every `ε`. -/
theorem evalD_ctCurrentLeft_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (ctCurrentLeft f) i x Q μr) ε =
        ct (.ctCurrent f 1) ε * (handbagConst * ∫ p, ctCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (ctCurrentLeft f) i x Q μr)) ε =
        ct (.ctCurrent f 1) ε * (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (T.treeQuarkDensity f) (4 - 2 * ε) p) := by
  obtain ⟨R, hR, hS, hO⟩ := routing_ctCurrentLeft f
  set k := disKin th ct T i x Q μr with hkdef
  have hk : k.pdf = none := rfl
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentLeft f R j))
  have hcc : ctCoeff (Term.base k R) ε = ct (.ctCurrent f 1) ε := by rw [(ctCoeff_ctHandbags f ε).1]; rfl
  constructor
  · have hcf : FR.couplingFactor μr ε ((ctCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentLeft f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_disExpr_of_tree D ct T i x Q μr hR hS hO ε, hu, base_with_uvSub_nil, ← hkdef, hcc, hcf,
      pinMeasure_of_none _ (pinPlus_dis _ hk)]
    simp only [integral_termEvalDAt_ctCurrentLeft_eq f k hk R]
    rw [tendsto_const_nhds.limUnder_eq]
    ring
  · have hcf : FR.couplingFactor μr ε ((ctCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentLeft f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_target_ctCurrentLeft_eq D ct T f i x Q μr ε hR, ← hkdef, hcf]
    simp only [integral_termEvalDAt_target_ctCurrentLeft_eq f k hk R hR (by simp [hkdef, disKin, Kin.q, photonMom])
      (by simp [hkdef, factorKin_disKin_q_projectorP]), show k.T = T from rfl]
    rw [tendsto_const_nhds.limUnder_eq]
    first | rfl | ring

/-- **[R.15a.3.p2.v123b]** Loop integral of the bare `ctCurrentRight`: `(2π)⁻⁴/(3! 6! 4π)` times the integral of
[R.15a.3.p2j.h110] ([R.15a.3.p2.v121]). -/
theorem integral_termEvalDAt_ctCurrentRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      handbagConst * ∫ p, ctCurrentVal k f (4 - 2 * ε) p := by
  rw [integral_termEvalDAt_bare k R (by simp [FGraph.loops]) 2 0 1 ((cutReps_ctHandbags f).2.1)
    (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentRight f R j)
        rwa [(coeff_ctCurrentRight f R).2.2.1 j] at this)
    ((eikCoord_ctHandbags f).2.1 R) (coeff_ctCurrentRight f R)
    (fun d m0 m1 v => 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m0 m1 x *
        (((k.charge f : ℂ) ^ 2) • handbagMat k d v) x.2.2 x.2.1)
    (fun L η d => preIntegrandD_ctCurrentRight f k hk R _ rfl η d) η ε]
  rw [handbagConst, mul_assoc]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (integral_const_mul
    (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) _))
  simp only [ctCurrentVal]
  ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p2.v122f]** Loop integral of the projected `ctCurrentRight` ([R.15a.3.p2.v122b]). -/
theorem integral_termEvalDAt_target_ctCurrentRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (hR : routing (ctCurrentRight f) = some R) (hq : k.q.perp = 0)
    (hq' : (factorKin k).q.perp = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (k.T.treeQuarkDensity f) (4 - 2 * ε) p := by
  let j0 : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (by simp [FGraph.loops]) j j0
  have ha : ∀ j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_ctCurrentRight f R j)
        rwa [(coeff_ctCurrentRight f R).2.2.1 j] at this)
  rw [← integral_const_mul, ← integral_of_lfMom R k.q 2 j0 hj (ha j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  dsimp only
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_ctCurrentRight f k R hR hq ℓ j0
  have hplus := fun j => (hardMap_target_ctCurrentRight f k R hR hq ℓ j).1
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R)))) with ht
  set Lh := (hardMap t 0 0 ℓ 0).1 with hLh
  rw [termEvalDAt_target_ctCurrentRight, hardMap_snd_target_ctCurrentRight f k R hR,
    preIntegrandD_ctCurrentRight_target f k hk R _ rfl]
  dsimp only
  rw [show (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm =
      addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_ctCurrentRight f (factorKin k) R, ← ht, ← hLh, hv0, hv1]
  simp only [hplus]
  have hg : D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := gamma_cvec_n_eq_gammaPlus
  rw [lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_ctCurrentRight f R hR) ha _ hq',
    (legMom_target k.q hq _).1, (legMom_target k.q hq _).2, bornTargetVal, treeQuarkDensity_eq_sum_handbagAmp,
    show (4 * (ctCurrentRight f).g.loops) = 4 by simp [FGraph.loops], hg,
    Finset.mul_sum (a := projTr _)]
  refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
  simp only [Matrix.smul_apply, smul_eq_mul, one_div]
  ring

/-- **[R.15a.3.p2.v124b]** Dim-reg value of `ctCurrentRight` and of its region term `T_{0}` for every `ε`. -/
theorem evalD_ctCurrentRight_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (ctCurrentRight f) i x Q μr) ε =
        ct (.ctCurrent f 1) ε * (handbagConst * ∫ p, ctCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (ctCurrentRight f) i x Q μr)) ε =
        ct (.ctCurrent f 1) ε * (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (T.treeQuarkDensity f) (4 - 2 * ε) p) := by
  obtain ⟨R, hR, hS, hO⟩ := routing_ctCurrentRight f
  set k := disKin th ct T i x Q μr with hkdef
  have hk : k.pdf = none := rfl
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_ctCurrentRight f R j))
  have hcc : ctCoeff (Term.base k R) ε = ct (.ctCurrent f 1) ε := by rw [(ctCoeff_ctHandbags f ε).2.1]; rfl
  constructor
  · have hcf : FR.couplingFactor μr ε ((ctCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentRight f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_disExpr_of_tree D ct T i x Q μr hR hS hO ε, hu, base_with_uvSub_nil, ← hkdef, hcc, hcf,
      pinMeasure_of_none _ (pinPlus_dis _ hk)]
    simp only [integral_termEvalDAt_ctCurrentRight_eq f k hk R]
    rw [tendsto_const_nhds.limUnder_eq]
    ring
  · have hcf : FR.couplingFactor μr ε ((ctCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentRight f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_target_ctCurrentRight_eq D ct T f i x Q μr ε hR, ← hkdef, hcf]
    simp only [integral_termEvalDAt_target_ctCurrentRight_eq f k hk R hR (by simp [hkdef, disKin, Kin.q, photonMom])
      (by simp [hkdef, factorKin_disKin_q_projectorP]), show k.T = T from rfl]
    rw [tendsto_const_nhds.limUnder_eq]
    first | rfl | ring

/-- **[R.15a.3.p2.v123c]** Loop integral of the bare `antiCtCurrentLeft`: `(2π)⁻⁴/(3! 6! 4π)` times the integral of
[R.15a.3.p2j.h110] ([R.15a.3.p2.v121]). -/
theorem integral_termEvalDAt_antiCtCurrentLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentLeft f)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      handbagConst * ∫ p, antiCtCurrentVal k f (4 - 2 * ε) p := by
  rw [integral_termEvalDAt_bare k R (by simp [FGraph.loops]) 2 0 1 ((cut_data_antiCtCurrent f).2.2.1)
    (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentLeft f R j)
        rwa [(coeff_antiCtCurrentLeft f R).2.2.1 j] at this)
    ((eikCoord_antiCtHandbags f).1 R) (coeff_antiCtCurrentLeft f R)
    (fun d m0 m1 v => 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m0 m1 x *
        (((k.charge f : ℂ) ^ 2) • handbagMat k d v) x.2.1 x.2.2)
    (fun L η d => preIntegrandD_antiCtCurrentLeft f k hk R _ rfl η d) η ε]
  rw [handbagConst, mul_assoc]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (integral_const_mul
    (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) _))
  simp only [antiCtCurrentVal]
  ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p2.v122g]** Loop integral of the projected `antiCtCurrentLeft` ([R.15a.3.p2.v122b]). -/
theorem integral_termEvalDAt_target_antiCtCurrentLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentLeft f)) (hR : routing (antiCtCurrentLeft f) = some R) (hq : k.q.perp = 0)
    (hq' : (factorKin k).q.perp = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (k.T.treeAntiquarkDensity f) (4 - 2 * ε) p := by
  let j0 : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (by simp [FGraph.loops]) j j0
  have ha : ∀ j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentLeft f R j)
        rwa [(coeff_antiCtCurrentLeft f R).2.2.1 j] at this)
  rw [← integral_const_mul, ← integral_of_lfMom R k.q 2 j0 hj (ha j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  dsimp only
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_antiCtCurrentLeft f k R hR hq ℓ j0
  have hplus := fun j => (hardMap_target_antiCtCurrentLeft f k R hR hq ℓ j).1
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R)))) with ht
  set Lh := (hardMap t 0 0 ℓ 0).1 with hLh
  rw [termEvalDAt_target_antiCtCurrentLeft, hardMap_snd_target_antiCtCurrentLeft f k R hR,
    preIntegrandD_antiCtCurrentLeft_target f k hk R _ rfl]
  dsimp only
  rw [show (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm =
      addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_antiCtCurrentLeft f (factorKin k) R, ← ht, ← hLh, hv0, hv1]
  simp only [hplus]
  have hg : D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := gamma_cvec_n_eq_gammaPlus
  rw [lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_antiCtCurrentLeft f R hR) ha _ hq',
    (legMom_target k.q hq _).1, (legMom_target k.q hq _).2, bornTargetVal, treeAntiquarkDensity_eq_sum_antiHandbagAmp,
    show (4 * (antiCtCurrentLeft f).g.loops) = 4 by simp [FGraph.loops], hg,
    Finset.mul_sum (a := projTr _)]
  refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
  simp only [Matrix.smul_apply, smul_eq_mul, one_div]
  ring

/-- **[R.15a.3.p2.v124c]** Dim-reg value of `antiCtCurrentLeft` and of its region term `T_{0}` for every `ε`. -/
theorem evalD_antiCtCurrentLeft_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (antiCtCurrentLeft f) i x Q μr) ε =
        ct (.ctCurrent f 1) ε * (handbagConst * ∫ p, antiCtCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (antiCtCurrentLeft f) i x Q μr)) ε =
        ct (.ctCurrent f 1) ε * (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (T.treeAntiquarkDensity f) (4 - 2 * ε) p) := by
  obtain ⟨R, hR, hS⟩ := routing_antiCtCurrentLeft f
  have hO : ∀ t : Term (antiCtCurrentLeft f), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_antiCtCurrentLeft f t.kin R
  set k := disKin th ct T i x Q μr with hkdef
  have hk : k.pdf = none := rfl
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtCurrentLeft f R j))
  have hcc : ctCoeff (Term.base k R) ε = ct (.ctCurrent f 1) ε := by rw [(ctCoeff_antiCtHandbags f ε).1]; rfl
  constructor
  · have hcf : FR.couplingFactor μr ε ((antiCtCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentLeft f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_disExpr_of_tree D ct T i x Q μr hR hS hO ε, hu, base_with_uvSub_nil, ← hkdef, hcc, hcf,
      pinMeasure_of_none _ (pinPlus_dis _ hk)]
    simp only [integral_termEvalDAt_antiCtCurrentLeft_eq f k hk R]
    rw [tendsto_const_nhds.limUnder_eq]
    ring
  · have hcf : FR.couplingFactor μr ε ((antiCtCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentLeft f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_target_antiCtCurrentLeft_eq D ct T f i x Q μr ε hR, ← hkdef, hcf]
    simp only [integral_termEvalDAt_target_antiCtCurrentLeft_eq f k hk R hR (by simp [hkdef, disKin, Kin.q, photonMom])
      (by simp [hkdef, factorKin_disKin_q_projectorP]), show k.T = T from rfl]
    rw [tendsto_const_nhds.limUnder_eq]
    first | rfl | ring

/-- **[R.15a.3.p2.v123d]** Loop integral of the bare `antiCtCurrentRight`: `(2π)⁻⁴/(3! 6! 4π)` times the integral of
[R.15a.3.p2j.h110] ([R.15a.3.p2.v121]). -/
theorem integral_termEvalDAt_antiCtCurrentRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentRight f)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      handbagConst * ∫ p, antiCtCurrentVal k f (4 - 2 * ε) p := by
  rw [integral_termEvalDAt_bare k R (by simp [FGraph.loops]) 2 0 1 ((cut_data_antiCtCurrent f).2.2.2)
    (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentRight f R j)
        rwa [(coeff_antiCtCurrentRight f R).2.2.1 j] at this)
    ((eikCoord_antiCtHandbags f).2.1 R) (coeff_antiCtCurrentRight f R)
    (fun d m0 m1 v => 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m0 m1 x *
        (((k.charge f : ℂ) ^ 2) • handbagMat k d v) x.2.1 x.2.2)
    (fun L η d => preIntegrandD_antiCtCurrentRight f k hk R _ rfl η d) η ε]
  rw [handbagConst, mul_assoc]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (integral_const_mul
    (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) _))
  simp only [antiCtCurrentVal]
  ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p2.v122h]** Loop integral of the projected `antiCtCurrentRight` ([R.15a.3.p2.v122b]). -/
theorem integral_termEvalDAt_target_antiCtCurrentRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentRight f)) (hR : routing (antiCtCurrentRight f) = some R) (hq : k.q.perp = 0)
    (hq' : (factorKin k).q.perp = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (k.T.treeAntiquarkDensity f) (4 - 2 * ε) p := by
  let j0 : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (by simp [FGraph.loops]) j j0
  have ha : ∀ j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_antiCtCurrentRight f R j)
        rwa [(coeff_antiCtCurrentRight f R).2.2.1 j] at this)
  rw [← integral_const_mul, ← integral_of_lfMom R k.q 2 j0 hj (ha j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  dsimp only
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_antiCtCurrentRight f k R hR hq ℓ j0
  have hplus := fun j => (hardMap_target_antiCtCurrentRight f k R hR hq ℓ j).1
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R)))) with ht
  set Lh := (hardMap t 0 0 ℓ 0).1 with hLh
  rw [termEvalDAt_target_antiCtCurrentRight, hardMap_snd_target_antiCtCurrentRight f k R hR,
    preIntegrandD_antiCtCurrentRight_target f k hk R _ rfl]
  dsimp only
  rw [show (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm =
      addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_antiCtCurrentRight f (factorKin k) R, ← ht, ← hLh, hv0, hv1]
  simp only [hplus]
  have hg : D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := gamma_cvec_n_eq_gammaPlus
  rw [lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_antiCtCurrentRight f R hR) ha _ hq',
    (legMom_target k.q hq _).1, (legMom_target k.q hq _).2, bornTargetVal, treeAntiquarkDensity_eq_sum_antiHandbagAmp,
    show (4 * (antiCtCurrentRight f).g.loops) = 4 by simp [FGraph.loops], hg,
    Finset.mul_sum (a := projTr _)]
  refine congrArg _ (congrArg _ (congrArg _ (Finset.sum_congr rfl fun x _ => ?_)))
  simp only [Matrix.smul_apply, smul_eq_mul, one_div]
  ring

/-- **[R.15a.3.p2.v124d]** Dim-reg value of `antiCtCurrentRight` and of its region term `T_{0}` for every `ε`. -/
theorem evalD_antiCtCurrentRight_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (antiCtCurrentRight f) i x Q μr) ε =
        ct (.ctCurrent f 1) ε * (handbagConst * ∫ p, antiCtCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (antiCtCurrentRight f) i x Q μr)) ε =
        ct (.ctCurrent f 1) ε * (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (T.treeAntiquarkDensity f) (4 - 2 * ε) p) := by
  obtain ⟨R, hR, hS⟩ := routing_antiCtCurrentRight f
  have hO : ∀ t : Term (antiCtCurrentRight f), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_antiCtCurrentRight f t.kin R
  set k := disKin th ct T i x Q μr with hkdef
  have hk : k.pdf = none := rfl
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtCurrentRight f R j))
  have hcc : ctCoeff (Term.base k R) ε = ct (.ctCurrent f 1) ε := by rw [(ctCoeff_antiCtHandbags f ε).2.1]; rfl
  constructor
  · have hcf : FR.couplingFactor μr ε ((antiCtCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentRight f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_disExpr_of_tree D ct T i x Q μr hR hS hO ε, hu, base_with_uvSub_nil, ← hkdef, hcc, hcf,
      pinMeasure_of_none _ (pinPlus_dis _ hk)]
    simp only [integral_termEvalDAt_antiCtCurrentRight_eq f k hk R]
    rw [tendsto_const_nhds.limUnder_eq]
    ring
  · have hcf : FR.couplingFactor μr ε ((antiCtCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentRight f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_target_antiCtCurrentRight_eq D ct T f i x Q μr ε hR, ← hkdef, hcf]
    simp only [integral_termEvalDAt_target_antiCtCurrentRight_eq f k hk R hR (by simp [hkdef, disKin, Kin.q, photonMom])
      (by simp [hkdef, factorKin_disKin_q_projectorP]), show k.T = T from rfl]
    rw [tendsto_const_nhds.limUnder_eq]
    first | rfl | ring

/-- **[R.15a.3.p2.v123e]** Loop integral of the bare `handbag`: `(2π)⁻⁴/(3! 6! 4π)` times the integral of
[R.15a.3.p2j.h110] ([R.15a.3.p2.v121]). -/
theorem integral_termEvalDAt_handbag_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      handbagConst * ∫ p, ctCurrentVal k f (4 - 2 * ε) p := by
  rw [integral_termEvalDAt_bare k R (by simp [FGraph.loops]) 2 0 1 (cutReps_bornHandbag f)
    (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornHandbag f R j)
        rwa [(coeff_bornHandbag f R).2.2.1 j] at this)
    (eikCoord_bornHandbag f R) (coeff_bornHandbag f R)
    (fun d m0 m1 v => 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp k f m0 m1 x *
        (((k.charge f : ℂ) ^ 2) • handbagMat k d v) x.2.2 x.2.1)
    (fun L η d => preIntegrandD_handbag f k hk R _ rfl η d) η ε]
  rw [handbagConst, mul_assoc]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (integral_const_mul
    (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) _))
  simp only [ctCurrentVal]
  ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p2.v122i]** Loop integral of the projected `handbag` ([R.15a.3.p2.v122b]). -/
theorem integral_termEvalDAt_target_handbag_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) (hR : routing (handbag f) = some R) (hq : k.q.perp = 0)
    (hq' : (factorKin k).q.perp = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (k.T.treeQuarkDensity f) (4 - 2 * ε) p := by
  let j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (by simp [FGraph.loops]) j j0
  have ha : ∀ j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornHandbag f R j)
        rwa [(coeff_bornHandbag f R).2.2.1 j] at this)
  rw [← integral_const_mul, ← integral_of_lfMom R k.q 2 j0 hj (ha j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  dsimp only
  rw [termEvalDAt_bornHandbag_density f k hk R hR hq ℓ η ε, bornTargetVal, projTr_eq_trace,
    lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_bornHandbag f R hR) ha _ hq', handbagMat, smul_add,
    smul_comm ((k.charge f : ℂ) ^ 2), smul_comm ((k.charge f : ℂ) ^ 2)]

/-- **[R.15a.3.p2.v124e]** Dim-reg value of `handbag` and of its region term `T_{0}` for every `ε`. -/
theorem evalD_handbag_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (handbag f) i x Q μr) ε =
        (handbagConst * ∫ p, ctCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (handbag f) i x Q μr)) ε =
        (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (T.treeQuarkDensity f) (4 - 2 * ε) p) := by
  obtain ⟨R, hR, hS, hO⟩ := routing_bornHandbag f
  set k := disKin th ct T i x Q μr with hkdef
  have hk : k.pdf = none := rfl
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornHandbag f R j))
  have hcc : ctCoeff (Term.base k R) ε = 1 := by
    simp (config := {decide := true}) [ctCoeff, Fin.prod_univ_succ, List.finRange_succ, VertexKind.ctOrder]
  constructor
  · have hcf : FR.couplingFactor μr ε ((handbag f).g.gPower - 2 * ctOrderSum (Γ := handbag f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_disExpr_of_tree D ct T i x Q μr hR hS hO ε, hu, base_with_uvSub_nil, ← hkdef, hcc, hcf,
      pinMeasure_of_none _ (pinPlus_dis _ hk)]
    simp only [integral_termEvalDAt_handbag_eq f k hk R]
    rw [tendsto_const_nhds.limUnder_eq]
    ring
  · have hcf : FR.couplingFactor μr ε (handbag f).g.gPower = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_target_bornHandbag_eq D ct T f i x Q μr ε hR, ← hkdef, hcf]
    simp only [integral_termEvalDAt_target_handbag_eq f k hk R hR (by simp [hkdef, disKin, Kin.q, photonMom])
      (by simp [hkdef, factorKin_disKin_q_projectorP]), show k.T = T from rfl]
    rw [tendsto_const_nhds.limUnder_eq]
    first | rfl | ring

/-- **[R.15a.3.p2.v123f]** Loop integral of the bare `antiHandbagB`: `(2π)⁻⁴/(3! 6! 4π)` times the integral of
[R.15a.3.p2j.h110] ([R.15a.3.p2.v121]). -/
theorem integral_termEvalDAt_antiHandbagB_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiHandbagB f)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      handbagConst * ∫ p, antiCtCurrentVal k f (4 - 2 * ε) p := by
  rw [integral_termEvalDAt_bare k R (by simp [FGraph.loops]) 2 0 1 (cutReps_bornAntiHandbag f)
    (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
        rwa [(coeff_bornAntiHandbag f R).2.2.1 j] at this)
    (eikCoord_bornAntiHandbag f R) (coeff_bornAntiHandbag f R)
    (fun d m0 m1 v => 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m0 m1 x *
        (((k.charge f : ℂ) ^ 2) • handbagMat k d v) x.2.1 x.2.2)
    (fun L η d => preIntegrandD_antiHandbagB f k hk R _ rfl η d) η ε]
  rw [handbagConst, mul_assoc]
  refine congrArg _ (Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (integral_const_mul
    (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) _))
  simp only [antiCtCurrentVal]
  ring

set_option maxHeartbeats 800000 in
/-- **[R.15a.3.p2.v122j]** Loop integral of the projected `antiHandbagB` ([R.15a.3.p2.v122b]). -/
theorem integral_termEvalDAt_target_antiHandbagB_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiHandbagB f)) (hR : routing (antiHandbagB f) = some R) (hq : k.q.perp = 0)
    (hq' : (factorKin k).q.perp = 0) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p, bornTargetVal k f (k.T.treeAntiquarkDensity f) (4 - 2 * ε) p := by
  let j0 : Fin (antiHandbagB f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hj : ∀ j, j = j0 := fun j => loop_eq_of_loops_one (by simp [FGraph.loops]) j j0
  have ha : ∀ j, R.loopCoeff 2 j = 1 ∨ R.loopCoeff 2 j = -1 := (fun j => by
        have := loopCoeff_eq_pm_one R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
        rwa [(coeff_bornAntiHandbag f R).2.2.1 j] at this)
  rw [← integral_const_mul, ← integral_of_lfMom R k.q 2 j0 hj (ha j0)]
  refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
  dsimp only
  rw [termEvalDAt_bornAntiHandbag_density f k hk R hR hq ℓ η ε, bornTargetVal, projTr_eq_trace,
    lineMomentum_bornCut R (by simp [FGraph.loops]) 2 (qCoeff_two_bornAntiHandbag f R hR) ha _ hq', handbagMat, smul_add,
    smul_comm ((k.charge f : ℂ) ^ 2), smul_comm ((k.charge f : ℂ) ^ 2)]

/-- **[R.15a.3.p2.v124f]** Dim-reg value of `antiHandbagB` and of its region term `T_{0}` for every `ε`. -/
theorem evalD_antiHandbagB_eq {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD D (disExpr th ct T (antiHandbagB f) i x Q μr) ε =
        (handbagConst * ∫ p, antiCtCurrentVal (disKin th ct T i x Q μr) f (4 - 2 * ε) p) ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm {0}) (disExpr th ct T (antiHandbagB f) i x Q μr)) ε =
        (((2 * Real.pi : ℂ) ^ 4)⁻¹ *
          ∫ p, bornTargetVal (disKin th ct T i x Q μr) f (T.treeAntiquarkDensity f) (4 - 2 * ε) p) := by
  obtain ⟨R, hR, hS, hO⟩ := routing_bornAntiHandbag f
  set k := disKin th ct T i x Q μr with hkdef
  have hk : k.pdf = none := rfl
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornAntiHandbag f R j))
  have hcc : ctCoeff (Term.base k R) ε = 1 := by
    simp (config := {decide := true}) [ctCoeff, Fin.prod_univ_succ, List.finRange_succ, VertexKind.ctOrder]
  constructor
  · have hcf : FR.couplingFactor μr ε ((antiHandbagB f).g.gPower - 2 * ctOrderSum (Γ := antiHandbagB f)) = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_disExpr_of_tree D ct T i x Q μr hR hS hO ε, hu, base_with_uvSub_nil, ← hkdef, hcc, hcf,
      pinMeasure_of_none _ (pinPlus_dis _ hk)]
    simp only [integral_termEvalDAt_antiHandbagB_eq f k hk R]
    rw [tendsto_const_nhds.limUnder_eq]
    ring
  · have hcf : FR.couplingFactor μr ε (antiHandbagB f).g.gPower = 1 := by
      simp [FR.couplingFactor, FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
    rw [evalD_target_bornAntiHandbag_eq D ct T f i x Q μr ε hR, ← hkdef, hcf]
    simp only [integral_termEvalDAt_target_antiHandbagB_eq f k hk R hR (by simp [hkdef, disKin, Kin.q, photonMom])
      (by simp [hkdef, factorKin_disKin_q_projectorP]), show k.T = T from rfl]
    rw [tendsto_const_nhds.limUnder_eq]
    first | rfl | ring

end DISFact.CtGraphs
