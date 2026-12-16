import DISFact.Assembly.PartnerIdentityProjectedR
import DISFact.Assembly.PartnerIdentityLimit

/-!
# The `η → 0⁺` limit of the projected partner identity ([R.15a.3.p2j], B61 step 4 (d))

The region terms `T_{0}Γ_cur` and `T_{03}Γ_q` of the counterterm handbags as loop integrals
(as [R.15a.3.p2j.h9] for the base terms), and the partner identity of their values given the
analytic inputs (integrability of `T_{0}Γ_cur`, `k²` measurable and almost everywhere nonzero).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open GE MeasureTheory Filter Topology

/-- **[R.15a.3.p2j.h219]** In the routing of the right `ctCurrent` handbag the cut line `2` carries
`q` once (`q` avoids the target legs, [GE.7u]). -/
theorem qCoeff_two_ctCurrentRight (f : Fin nf) (R : MomentumRouting (ctCurrentRight f))
    (hR : routing (ctCurrentRight f) = some R) : R.qCoeff 2 = 1 := by
  have hD := ctCurrentRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0}, isRegion_ctCurrentRight f⟩, Finset.mem_singleton_self _⟩)
  have := (coeff_ctCurrentRight f R).2.2.2
  omega

/-- **[R.15a.3.p2j.h220]** In the routing of the right `ctQuark` handbag the cut line `2` carries
`q` once. -/
theorem qCoeff_two_ctQuarkRight (f : Fin nf) (R : MomentumRouting (ctQuarkRight f))
    (hR : routing (ctQuarkRight f) = some R) : R.qCoeff 2 = 1 := by
  have hD := ctQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0, 3}, isRegion_ctQuarkRight_pair f⟩, by simp [Region.A]⟩)
  have := (coeff_ctQuarkRight f R).2.2.2.1
  omega

/-- **[R.15a.3.p2j.h221]** The value [GE.E29] of `T_{0}Γ` of the right `ctCurrent` handbag does
not depend on `η` ([R.15a.3.p2j.h84] with [R.15a.3.p2j.h193]). -/
theorem termEvalDAt_target_ctCurrentRight_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentRight f)) (ℓ : LoopMomenta (ctCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_ctCurrentRight_target f k hk R H hH η d,
      preIntegrandD_ctCurrentRight_target f k hk R H hH η' d])
    false 0 ℓ η 0 ε

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h222] `T_{0}Γ` of the right `ctCurrent` handbag as a loop integral** ([GE.15d],
[R.15a.3.p2j.h144]): `δ₁` times the coupling factor times the `η → 0⁺` limit of the integral
of [GE.E29] of the projected term over the light-front loop variables. -/
theorem evalD_target_ctCurrentRight_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (ctCurrentRight f)} (hR : routing (ctCurrentRight f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (ctCurrentRight f) i x Q μr)) ε =
      ct (.ctCurrent f 1) ε *
        FR.couplingFactor μr ε
          ((ctCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentRight f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R))))) false 0 0 ℓ
              η ε
              := by
  obtain ⟨R0, hR0, hS, hO⟩ := routing_ctCurrentRight f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_ctCurrentRight f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    ctCurrentRight_approxTerm_target, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R0)))) with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := hO t hr
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_ctHandbags f ε).2.1 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h223] `T_{03}Γ` of the right `ctQuark` handbag as a loop integral** ([GE.15d],
[GE.15.pex5]): `δ₂` times the coupling factor times the `η → 0⁺` limit of the integral of
[GE.E29] of the projected term over the light-front loop variables. -/
theorem evalD_pairTermRight_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (ctQuarkRight f)} (hR : routing (ctQuarkRight f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
      (disExpr th ct T (ctQuarkRight f) i x Q μr)) ε =
      ct (.ctQuark f 1) ε *
        FR.couplingFactor μr ε
          ((ctQuarkRight f).g.gPower - 2 * ctOrderSum (Γ := ctQuarkRight f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (pairTermRight f (disKin th ct T i x Q μr) R) false 0 0 ℓ η
            ε := by
  obtain ⟨R0, hR0, hS, hO⟩ := routing_ctQuarkRight f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_ctQuarkRight f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    ctQuarkRight_approxTerm, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := pairTermRight f (disKin th ct T i x Q μr) R0 with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := hO t hr
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_ctHandbags f ε).2.2.2 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **[R.15a.3.p2j.h232]** Sign form of [R.15a.3.p2j.h212]: on one-loop graphs, half-edges whose
loop coefficients differ by a sign `s = ±1`, with equal `q` coefficients, carry equal momenta when
the loop momenta differ by the same sign. -/
theorem lineMomentum_congr_oneLoop_sign {Γ Γ' : CutGraph nf} (R : MomentumRouting Γ)
    (R' : MomentumRouting Γ') (q : LC) (h : Fin Γ.g.nH) (h' : Fin Γ'.g.nH) (j0 : Fin Γ.g.loops)
    (j0' : Fin Γ'.g.loops) (hj : ∀ j, j = j0) (hj' : ∀ j, j = j0') (s : ℤ) (hss : s * s = 1)
    (hl : R.loopCoeff h j0 = s * R'.loopCoeff h' j0') (hq : R.qCoeff h = R'.qCoeff h')
    (L : FullLoop Γ) (L' : FullLoop Γ') (hL : L j0 = lcZsmul s (L' j0')) :
    lineMomentum R q h L = lineMomentum R' q h' L' := by
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun j h => (h (hj j)).elim)
  have hs' : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ'.g.loops → M), ∑ j, g j = g j0' :=
    fun _ _ g => Fintype.sum_eq_single j0' (fun j h => (h (hj' j)).elim)
  have hsR : (s : ℝ) * s = 1 := by exact_mod_cast hss
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, hs', hl, hq, hL, LC.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    linear_combination (R'.loopCoeff h' j0' : ℝ) * (L' j0').plus * hsR
  · push_cast
    linear_combination (R'.loopCoeff h' j0' : ℝ) * (L' j0').minus * hsR
  · rw [smul_smul]
    congr 2
    push_cast
    linear_combination (R'.loopCoeff h' j0' : ℝ) * hsR

/-- **[R.15a.3.p2j.h233]** Sign form of [R.15a.3.p2j.h209]: with one loop and one cut line of
coefficient `±1`, loop coefficients of the cut lines differing by `s = ±1`, equal `q` data and
light-front loop variables differing by `s`, the cut momenta agree and the solved loop momenta
differ by `s`. -/
theorem assembleD_loop_congr_of_oneCut_sign {Γ Γ' : CutGraph nf} (t : Term Γ) (t' : Term Γ')
    (c : Fin Γ.g.nH) (c' : Fin Γ'.g.nH) (j0 : Fin Γ.g.loops) (j0' : Fin Γ'.g.loops)
    (hj : ∀ j, j = j0) (hj' : ∀ j, j = j0') (hc : cutReps (Γ := Γ) = [c])
    (hc' : cutReps (Γ := Γ') = [c'])
    (ha : t.route.loopCoeff c j0 = 1 ∨ t.route.loopCoeff c j0 = -1)
    (heik : eikCoord t.route j0 = false) (heik' : eikCoord t'.route j0' = false)
    (s : ℤ) (hss : s * s = 1)
    (hca : t.route.loopCoeff c j0 = s * t'.route.loopCoeff c' j0')
    (hcq : t.route.qCoeff c = t'.route.qCoeff c') (hq : t.kin.q = t'.kin.q)
    (ℓ : LoopMomenta Γ) (ℓ' : LoopMomenta Γ') (hℓ : ℓ j0 = (s : ℝ) • ℓ' j0') :
    lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ 0) =
        lineMomentum t'.route t'.kin.q c' (assembleD t' 0 0 ℓ' 0) ∧
      assembleD t 0 0 ℓ 0 j0 = lcZsmul s (assembleD t' 0 0 ℓ' 0 j0') := by
  have hne : t.route.loopCoeff c j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hne' : t'.route.loopCoeff c' j0' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hca; exact hne hca
  have hsR : (s : ℝ) * s = 1 := by exact_mod_cast hss
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun j h => (h (hj j)).elim)
  have hs' : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ'.g.loops → M), ∑ j, g j = g j0' :=
    fun _ _ g => Fintype.sum_eq_single j0' (fun j h => (h (hj' j)).elim)
  have hlm : lineMomentum t.route t.kin.q c (assembleD t 0 0 ℓ 0) =
      lineMomentum t'.route t'.kin.q c' (assembleD t' 0 0 ℓ' 0) := by
    rw [lineMomentum_assembleD_of_oneCut t c j0 hj hc hne heik,
      lineMomentum_assembleD_of_oneCut t' c' j0' hj' hc' hne' heik', hq,
      lineMomentum_congr_oneLoop_sign t.route t'.route t'.kin.q c c' j0 j0' hj hj' s hss hca hcq
        (fullOf ℓ 0) (fullOf ℓ' 0) (by simp [fullOf, lcZsmul, hℓ])]
  refine ⟨hlm, ?_⟩
  have e := hlm
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, hs', hca, hcq, hq, LC.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have ha' : (t'.route.loopCoeff c' j0' : ℝ) ≠ 0 := by exact_mod_cast hne'
  rcases hA : assembleD t 0 0 ℓ 0 j0 with ⟨x1, x2, x3⟩
  rcases hB : assembleD t' 0 0 ℓ' 0 j0' with ⟨y1, y2, y3⟩
  rw [hA, hB] at e1 e2 e3
  simp only at e1 e2 e3
  push_cast at e1 e2 e3
  simp only [lcZsmul, LC.mk.injEq]
  refine ⟨mul_left_cancel₀ ha' ?_, mul_left_cancel₀ ha' ?_, smul_right_injective _ ha' ?_⟩
  · linear_combination (s : ℝ) * e1 - (t'.route.loopCoeff c' j0' : ℝ) * x1 * hsR
  · linear_combination (s : ℝ) * e2 - (t'.route.loopCoeff c' j0' : ℝ) * x2 * hsR
  · have e3' := congrArg (fun v => (s : ℝ) • v) (add_right_cancel e3)
    simp only [smul_smul] at e3'
    have key : (s : ℝ) * ((s : ℝ) * (t'.route.loopCoeff c' j0' : ℝ)) =
        (t'.route.loopCoeff c' j0' : ℝ) := by
      linear_combination (t'.route.loopCoeff c' j0' : ℝ) * hsR
    rw [key] at e3'
    change (t'.route.loopCoeff c' j0' : ℝ) • x3 =
      (t'.route.loopCoeff c' j0' : ℝ) • ((s : ℝ) • y3)
    rw [e3', smul_smul, mul_comm]

/-- **[R.15a.3.p2j.h234]** Sign form of [R.15a.3.p2j.h211]: for two one-loop, one-cut `hardPlus`
terms whose cut-line loop coefficients and plus coefficients differ by `s = ±1` (equal `q` data,
equal substituted cut momenta at `ℓ⁺ = 0`), light-front loop variables differing by `s` give
equal Jacobian factors [GE.E14m] and hard loop momenta differing by `s`. -/
theorem hardMap_congr_of_oneCut_sign {Γ Γ' : CutGraph nf} (t : Term Γ) (t' : Term Γ')
    (c : Fin Γ.g.nH) (c' : Fin Γ'.g.nH) (j0 : Fin Γ.g.loops) (j0' : Fin Γ'.g.loops)
    (hj : ∀ j, j = j0) (hj' : ∀ j, j = j0') (hc : cutReps (Γ := Γ) = [c])
    (hc' : cutReps (Γ := Γ') = [c'])
    (ha : t.route.loopCoeff c j0 = 1 ∨ t.route.loopCoeff c j0 = -1)
    (heik : eikCoord t.route j0 = false) (heik' : eikCoord t'.route j0' = false)
    (hp : t.hardPlus = some j0) (hp' : t'.hardPlus = some j0') (s : ℤ) (hss : s * s = 1)
    (hα : plusCoeff t j0 c ≠ 0) (hαe : plusCoeff t j0 c = s * plusCoeff t' j0' c')
    (hca : t.route.loopCoeff c j0 = s * t'.route.loopCoeff c' j0')
    (hcq : t.route.qCoeff c = t'.route.qCoeff c') (hq : t.kin.q = t'.kin.q)
    (hqFactor : t.factorTerm.kin.q = t'.factorTerm.kin.q)
    (hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 → t.propMom c L = t'.propMom c' L')
    (ℓ : LoopMomenta Γ) (ℓ' : LoopMomenta Γ') (hℓ : ℓ j0 = (s : ℝ) • ℓ' j0') :
    (hardMap t 0 0 ℓ 0).2 = (hardMap t' 0 0 ℓ' 0).2 ∧
      (hardMap t 0 0 ℓ 0).1 j0 = lcZsmul s ((hardMap t' 0 0 ℓ' 0).1 j0') := by
  have hne : t.route.loopCoeff c j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hne' : t'.route.loopCoeff c' j0' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hca; exact hne hca
  have hα' : plusCoeff t' j0' c' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hαe; exact hα hαe
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut t c hc j0 hα
  obtain ⟨i', hi'⟩ := hardCut_isSome_of_oneCut t' c' hc' j0' hα'
  obtain ⟨hlm, hL⟩ := assembleD_loop_congr_of_oneCut_sign t t' c c' j0 j0' hj hj' hc hc' ha heik
    heik' s hss hca hcq hq ℓ ℓ' hℓ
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
  have hsR : (s : ℝ) * s = 1 := by exact_mod_cast hss
  have habs : |(s : ℝ)| = 1 := by
    have : |(s : ℝ)| * |(s : ℝ)| = 1 := by rw [← abs_mul, hsR, abs_one]
    nlinarith [abs_nonneg (s : ℝ)]
  unfold hardMap
  simp only [hp, hp', hi, hi', hcl, hcl', dif_pos hidx, dif_pos hidx', if_true,
    cutReps_get_of_oneCut c hc, cutReps_get_of_oneCut c' hc',
    cutSlope_of_oneCut t c j0 hj hc hne heik, cutSlope_of_oneCut t' c' j0' hj' hc' hne' heik']
  rw [hp0', hαe, hct, hlm, hca, hL]
  have key : ∀ X a : ℝ, X / ((s : ℝ) * a) = (s : ℝ) * (X / a) := by
    intro X a
    rw [div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right hsR]
    ring
  simp only [Function.update_self, lcZsmul, LC.mk.injEq, Int.cast_mul, abs_mul, habs, one_mul,
    mul_zero, sub_zero, and_true, true_and]
  exact key _ _

/-- **[R.15a.3.p2j.h235]** Sign form of [R.15a.3.p2j.h215]: if the loop coefficients of the cut
line `2` differ by a sign `s = ±1` (equal `q` coefficients) and the light-front loop variables
differ by the same sign, the pointwise partner identity of the projected right terms holds. -/
theorem termEvalDAt_pairTermRight_eq_sign (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (R' : MomentumRouting (ctCurrentRight f))
    (j0 : Fin (ctQuarkRight f).g.loops) (j0' : Fin (ctCurrentRight f).g.loops)
    (s : ℤ) (hss : s * s = 1)
    (hca : R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0') (hcq : R.qCoeff 2 = R'.qCoeff 2)
    (ℓ : LoopMomenta (ctQuarkRight f)) (ℓ' : LoopMomenta (ctCurrentRight f))
    (hℓ : ℓ j0 = (s : ℝ) • ℓ' j0')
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
  have hαe : plusCoeff (pairTermRight f k R) j0 2 = s * plusCoeff (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) j0' 2 := by
    rw [plusCoeff_pairTermRight, plusCoeff_target_ctCurrentRight, hca]
    exact Int.cast_mul _ _
  have hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 →
      (pairTermRight f k R).propMom 2 L = (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).propMom 2 L' := by
    intro L L' h1 h2
    rw [propMom_two_pairTermRight, propMom_two_target_ctCurrentRight]
    exact lineMomentum_congr_oneLoop_sign R R' k.q 2 2 j0 j0' (hj · j0) (hj' · j0') s hss hca
      hcq _ _
      (by simp [lcZsmul, h1, h2])
  obtain ⟨h2eq, hLeq⟩ := hardMap_congr_of_oneCut_sign (pairTermRight f k R) (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 2 2 j0 j0'
    (hj · j0) (hj' · j0') (cutReps_ctHandbags f).2.2.2 (cutReps_ctHandbags f).2.1
    (by rw [hr]; exact ha) (by rw [hr]; exact (eikCoord_ctHandbags f).2.2.2 R j0)
    (by rw [hr']; exact (eikCoord_ctHandbags f).2.1 R' j0')
    (hardPlus_pairTermRight f k R j0) (hardPlus_target_ctCurrentRight f k R' j0') s hss hα hαe
    (by rw [hr, hr']; exact hca) (by rw [hr, hr']; exact hcq) (by rw [hkq, hkq']) rfl hp0 ℓ ℓ' hℓ
  have hvb : ∀ (Γ : CutGraph nf) (ρ : MomentumRouting Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ),
      (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro Γ ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hm0 := lineMomentum_congr_oneLoop_sign R R' k.q 0 0 j0 j0' (hj · j0) (hj' · j0') s hss
    (by rw [C3, C3', hca]) (by rw [Q3, Q3', hcq]) _ _ hLeq
  have hm1 := lineMomentum_congr_oneLoop_sign R R' k.q 1 1 j0 j0' (hj · j0) (hj' · j0') s hss
    (by rw [C1, C1', C3, C3', hca]; ring) (by rw [Q1, Q1', Q3, Q3', hcq]) _ _ hLeq
  have hcut := lineMomentum_congr_oneLoop_sign R R' (factorKin k).q 2 2 j0 j0' (hj · j0) (hj' · j0') s hss
    hca hcq
    (fun j => (⟨((hardMap (pairTermRight f k R) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus,
            0, 0⟩ : LC)) (by simp [hLeq, lcZsmul])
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

/-- **[R.15a.3.p2j.h236]** Sign form of [R.15a.3.p2j.h218]: if the loop coefficients of the cut
line `2` differ by a sign `s = ±1` (equal `q` coefficients) and the light-front loop variables
differ by the same sign, the pointwise partner identity of the projected left terms holds. -/
theorem termEvalDAt_pairTermLeft_eq_sign (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (R' : MomentumRouting (ctCurrentLeft f))
    (j0 : Fin (ctQuarkLeft f).g.loops) (j0' : Fin (ctCurrentLeft f).g.loops)
    (s : ℤ) (hss : s * s = 1)
    (hca : R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0') (hcq : R.qCoeff 2 = R'.qCoeff 2)
    (ℓ : LoopMomenta (ctQuarkLeft f)) (ℓ' : LoopMomenta (ctCurrentLeft f))
    (hℓ : ℓ j0 = (s : ℝ) • ℓ' j0')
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
  have hαe : plusCoeff (pairTermLeft f k R) j0 2 = s * plusCoeff (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) j0' 2 := by
    rw [plusCoeff_pairTermLeft, plusCoeff_target_ctCurrentLeft, hca]
    exact Int.cast_mul _ _
  have hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 →
      (pairTermLeft f k R).propMom 2 L = (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).propMom 2 L' := by
    intro L L' h1 h2
    rw [propMom_two_pairTermLeft, propMom_two_target_ctCurrentLeft]
    exact lineMomentum_congr_oneLoop_sign R R' k.q 2 2 j0 j0' (hj · j0) (hj' · j0') s hss hca
      hcq _ _
      (by simp [lcZsmul, h1, h2])
  obtain ⟨h2eq, hLeq⟩ := hardMap_congr_of_oneCut_sign (pairTermLeft f k R) (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 2 2 j0 j0'
    (hj · j0) (hj' · j0') (cutReps_ctHandbags f).2.2.1 (cutReps_ctHandbags f).1
    (by rw [hr]; exact ha) (by rw [hr]; exact (eikCoord_ctHandbags f).2.2.1 R j0)
    (by rw [hr']; exact (eikCoord_ctHandbags f).1 R' j0')
    (hardPlus_pairTermLeft f k R j0) (hardPlus_target_ctCurrentLeft f k R' j0') s hss hα hαe
    (by rw [hr, hr']; exact hca) (by rw [hr, hr']; exact hcq) (by rw [hkq, hkq']) rfl hp0 ℓ ℓ' hℓ
  have hvb : ∀ (Γ : CutGraph nf) (ρ : MomentumRouting Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ),
      (Term.base k ρ).vertexMom h L = lineMomentum ρ k.q h L := by
    intro Γ ρ h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hm0 := lineMomentum_congr_oneLoop_sign R R' k.q 0 0 j0 j0' (hj · j0) (hj' · j0') s hss
    (by rw [C3, C3', hca]) (by rw [Q3, Q3', hcq]) _ _ hLeq
  have hm1 := lineMomentum_congr_oneLoop_sign R R' k.q 1 1 j0 j0' (hj · j0) (hj' · j0') s hss
    (by rw [C1, C1', C3, C3', hca]; ring) (by rw [Q1, Q1', Q3, Q3', hcq]) _ _ hLeq
  have hcut := lineMomentum_congr_oneLoop_sign R R' (factorKin k).q 2 2 j0 j0' (hj · j0) (hj' · j0') s hss
    hca hcq
    (fun j => (⟨((hardMap (pairTermLeft f k R) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus,
            0, 0⟩ : LC)) (by simp [hLeq, lcZsmul])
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

/-- **[R.15a.3.p2j.h237]** In `T_{03}Γ` of the right `ctQuark` handbag, the momentum `k̂` of the
line `photon → ctQuark` at the hard light-front map [GE.E14m] is the exact target-leg momentum
[R.15a.3.p2j.h77] with its plus component replaced by `−q⁺` (`q_T = 0`). -/
theorem propMom_four_hardMap_pairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkRight f)) (hR : routing (ctQuarkRight f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (ctQuarkRight f)) :
    (pairTermRight f k R).propMom 4 (hardMap (pairTermRight f k R) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, Q3, C5, Q5⟩ := coeff_ctQuarkRight f R
  have hq2 := qCoeff_two_ctQuarkRight f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    rwa [C3] at this
  have hne : R.loopCoeff 2 j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hr : (pairTermRight f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (pairTermRight f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (pairTermRight f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_pairTermRight]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut (pairTermRight f k R) 2
    (cutReps_ctHandbags f).2.2.2 j0 hα
  have h4 : ∀ L, (pairTermRight f k R).propMom 4 L = lineMomentum R k.q 4 L := by
    intro L
    have e2 : (pairTermRight f k R).propMom 4 L = (Term.base k R).propMom 4 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc
      · exact absurd hc (by simp)
      · rfl
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (pairTermRight f k R) 2 j0 (hj · j0)
    (cutReps_ctHandbags f).2.2.2 (by rw [hr]; exact hne)
    (by rw [hr]; exact (eikCoord_ctHandbags f).2.2.2 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom]
  rw [← hasm, h4]
  have hP2 : ∀ L, (pairTermRight f k R).factorTerm.propMom 2 L =
      lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
    fun L => propMom_two_pairTermRight f (factorKin k) R L
  have hqF : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_pairTermRight f k R j0, hi, cutReps_get_of_oneCut 2
    (cutReps_ctHandbags f).2.2.2, hP2, propMom_two_pairTermRight, plusCoeff_pairTermRight]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctQuarkRight f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, Function.update_self, LC.mk.injEq, C5 j0,
    C3 j0, Q5, Q3, hq2, hq, hqF]
  rcases ha with h | h <;> simp [h] <;> ring_nf

/-- **[GE.12.h3]** On a line with no photon component (`qCoeff = 0`) the factor term [GE.12.h1]
has the same momentum as the term (the two differ only in the photon kinematics). -/
theorem Term.factorTerm_propMom_of_qCoeff_zero {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH)
    (hq : t.route.qCoeff h = 0) (L : FullLoop Γ) : t.factorTerm.propMom h L = t.propMom h L := by
  have e : t.factorTerm.route = t.route := rfl
  simp only [Term.propMom, lineMomentum, lcZsmul, e, hq, Int.cast_zero, zero_mul, zero_smul]
  rfl

/-- **[R.15a.3.p2j.h237.f]** [R.15a.3.p2j.h237] on the factor term [GE.12.h1] (B70 (A)): the
factor term has the same routing and photon momentum, so the line momentum at the hard map is the
same. -/
theorem propMom_four_hardMap_pairTermRight_factorTerm (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkRight f)) (hR : routing (ctQuarkRight f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (ctQuarkRight f)) :
    (pairTermRight f k R).factorTerm.propMom 4 (hardMap (pairTermRight f k R) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus,
        (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  obtain ⟨-, -, -, Q3, -, Q5⟩ := coeff_ctQuarkRight f R
  have hq2 := qCoeff_two_ctQuarkRight f R hR
  have hr : (pairTermRight f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have h0 : (pairTermRight f k R).route.qCoeff 4 = 0 := by
    rw [hr, Q5, Q3, hq2]; norm_num
  rw [Term.factorTerm_propMom_of_qCoeff_zero _ _ h0]
  exact propMom_four_hardMap_pairTermRight f k R hR hq ℓ

/-- **[R.15a.3.p2j.h238]** The square of the target-leg momentum with its plus component fixed to
`c₀` is a measurable function of the light-front variables of the cut line. -/
theorem measurable_projLeg_sq (q : LC) (c0 : ℝ) :
    Measurable fun p : LF.Momentum =>
      LC.dot (⟨c0, (legMom q p).minus, (legMom q p).perp⟩ : LC)
        ⟨c0, (legMom q p).minus, (legMom q p).perp⟩ := by
  simp only [LC.dot, legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]
  fun_prop

/-- **[R.15a.3.p2j.h239]** On a line of fixed transverse momentum, the projected `k̂² = 0`
(plus component `c₀ ≠ 0`, `q_T = 0`, `q⁻ ≠ 0`) has at most two solutions in the plus component
of the cut line. -/
theorem finite_projLeg_sq_eq_zero (q : LC) (hq : q.perp = 0) (hm : q.minus ≠ 0) (c0 : ℝ)
    (hc0 : c0 ≠ 0) (s b : ℝ) (hs : s ≠ 0) (pT : EuclideanSpace ℝ (Fin 2)) :
    {x : ℝ | LC.dot (⟨c0, (legMom q (s * x + b, pT)).minus, (legMom q (s * x + b, pT)).perp⟩ : LC)
        ⟨c0, (legMom q (s * x + b, pT)).minus, (legMom q (s * x + b, pT)).perp⟩ = 0}.Finite := by
  set t : ℝ := ‖pT‖ ^ 2 with ht
  have hsub : {x : ℝ | LC.dot
      (⟨c0, (legMom q (s * x + b, pT)).minus, (legMom q (s * x + b, pT)).perp⟩ : LC)
        ⟨c0, (legMom q (s * x + b, pT)).minus, (legMom q (s * x + b, pT)).perp⟩ = 0} ⊆
      (fun x => s * x + b) ⁻¹' {0, c0 * t / (2 * c0 * q.minus + t)} := by
    intro x hx
    set y := s * x + b with hy
    simp only [Set.mem_setOf_eq, LC.dot, legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus, hq,
      smul_zero, add_zero, real_inner_self_eq_norm_sq] at hx
    have hx' : 2 * c0 * (t / (2 * y) - q.minus) - t = 0 := by
      rw [← hx, ht]; push_cast; ring
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    right
    have e1 : t / (2 * y) * (2 * y) = t := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy0)
    have key : y * (2 * c0 * q.minus + t) = c0 * t := by
      linear_combination (-y) * hx' + c0 * e1
    have hD : 2 * c0 * q.minus + t ≠ 0 := by
      intro hD
      rw [hD, mul_zero] at key
      have ht0 : t = 0 := by
        rcases mul_eq_zero.mp key.symm with h | h
        · exact absurd h hc0
        · exact h
      rw [ht0, add_zero] at hD
      exact mul_ne_zero (mul_ne_zero two_ne_zero hc0) hm hD
    rw [eq_div_iff hD]
    exact key
  refine Set.Finite.subset (Set.Finite.preimage ?_ (Set.toFinite _)) hsub
  intro x _ y _ hxy
  simpa [hs] using hxy

/-- **[R.15a.3.p2j.h240]** With one loop, the projected `k̂²` (plus component `c₀ ≠ 0`) is
nonzero almost everywhere in the loop variables (`q_T = 0`, `q⁻ ≠ 0`; [R.15a.3.p2j.h98],
[R.15a.3.p2j.h239]). -/
theorem ae_projLeg_sq_ne_zero {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC)
    (hq : q.perp = 0) (hm : q.minus ≠ 0) (c0 : ℝ) (hc0 : c0 ≠ 0) (h : Fin Γ.g.nH)
    (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) (hc : R.loopCoeff h j0 ≠ 0) :
    ∀ᵐ ℓ ∂(volume : Measure (LoopMomenta Γ)),
      LC.dot (⟨c0, (legMom q (lfMom R q h ℓ)).minus, (legMom q (lfMom R q h ℓ)).perp⟩ : LC)
        ⟨c0, (legMom q (lfMom R q h ℓ)).minus, (legMom q (lfMom R q h ℓ)).perp⟩ ≠ 0 := by
  set G : LF.Momentum → ℝ := fun z =>
    LC.dot (⟨c0, (legMom q ((R.loopCoeff h j0 : ℝ) • z + (R.qCoeff h : ℝ) • (q.plus, q.perp))).minus,
        (legMom q ((R.loopCoeff h j0 : ℝ) • z + (R.qCoeff h : ℝ) • (q.plus, q.perp))).perp⟩ : LC)
      ⟨c0, (legMom q ((R.loopCoeff h j0 : ℝ) • z + (R.qCoeff h : ℝ) • (q.plus, q.perp))).minus,
        (legMom q ((R.loopCoeff h j0 : ℝ) • z + (R.qCoeff h : ℝ) • (q.plus, q.perp))).perp⟩
    with hG
  have hGm : Measurable G := (measurable_projLeg_sq q c0).comp (by fun_prop)
  have hGae : ∀ᵐ z ∂(volume : Measure LF.Momentum), G z ≠ 0 := by
    refine ae_ne_zero_of_finite_slices G hGm fun y => ?_
    have hc' : ((R.loopCoeff h j0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
    convert finite_projLeg_sq_eq_zero q hq hm c0 hc0 (R.loopCoeff h j0 : ℝ)
      ((R.qCoeff h : ℝ) * q.plus) hc' ((R.loopCoeff h j0 : ℝ) • y + (R.qCoeff h : ℝ) • q.perp)
      using 3
  rw [ae_iff] at hGae ⊢
  have e : {ℓ : LoopMomenta Γ | ¬ LC.dot
      (⟨c0, (legMom q (lfMom R q h ℓ)).minus, (legMom q (lfMom R q h ℓ)).perp⟩ : LC)
        ⟨c0, (legMom q (lfMom R q h ℓ)).minus, (legMom q (lfMom R q h ℓ)).perp⟩ ≠ 0}
      = (fun ℓ : LoopMomenta Γ => ℓ j0) ⁻¹' {z | ¬ G z ≠ 0} := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hG, lfMom_eq R q h j0 hj ℓ]
  rw [e, volume_pi]
  exact Measure.pi_eval_preimage_null _ hGae

/-- **[R.15a.3.p2j.h224]** Integrability on a one-point loop space of `ℓ ↦ G(ℓ_{i0})` gives
the integrability of `G` (converse of [R.15a.3.p2j.h121] at `s = 1`, `w = 0`). -/
theorem integrable_of_comp_loop {ι : Type*} [Fintype ι] (i0 : ι) (hi : ∀ i, i = i0)
    (G : LF.Momentum → ℂ) (hG : Integrable (fun ℓ : ι → LF.Momentum => G (ℓ i0))) :
    Integrable G := by
  let _ : Unique ι := ⟨⟨i0⟩, hi⟩
  have e : (inferInstance : Fintype ι) = Unique.fintype := Subsingleton.elim _ _
  subst e
  exact ((volume_preserving_funUnique ι LF.Momentum).integrable_comp_emb
    (MeasurableEquiv.funUnique ι LF.Momentum).measurableEmbedding).1 hG

/-- **[R.15a.3.p2j.h225] The projected partner identity, right side, given the analytic inputs**
([R.15a.3.p2j.h215], [R.15a.3.p2j.h87], [R.15a.3.p2j.h82]): with `δ₁ = δ₂` at `ε` ([H2.w]),
the integrability of the `T_{0}Γ`
value of the `ctCurrent` handbag at `η = 0`, and `k̂²` measurable and almost everywhere nonzero,
the summed region values `T_{0}Γ_cur` and `T_{03}Γ_q` of the right partners cancel. -/
theorem partner_sum_projected_right_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (ctQuarkRight f)} (hR : routing (ctQuarkRight f) = some R)
    {R' : MomentumRouting (ctCurrentRight f)} (hR' : routing (ctCurrentRight f) = some R')
    (j0 : Fin (ctQuarkRight f).g.loops) (j0' : Fin (ctCurrentRight f).g.loops)
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε))
    (hg : Measurable fun ℓ : LoopMomenta (ctQuarkRight f) =>
      LC.dot ((pairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 4
          (hardMap (pairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 4
          (hardMap (pairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1))
    (h0 : ∀ᵐ ℓ : LoopMomenta (ctQuarkRight f),
      LC.dot ((pairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 4
          (hardMap (pairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 4
          (hardMap (pairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1) ≠ 0) :
    ((labellings (ctCurrentRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (ctCurrentRight f) i x Q μ)) ε +
      ((labellings (ctQuarkRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (ctQuarkRight f) i x Q μ)) ε = 0 := by
  rw [evalD_target_ctCurrentRight_eq D ct T f i x Q μ ε hR',
    evalD_pairTermRight_eq D ct T f i x Q μ ε hR]
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkRight f R
  obtain ⟨-, -, C3', -⟩ := coeff_ctCurrentRight f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    rwa [C3] at this
  have ha' : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentRight f R' j0')
    rwa [C3'] at this
  obtain ⟨s, hss, hca, hs1⟩ : ∃ s : ℤ, s * s = 1 ∧ R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0' ∧
      ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := by
    rcases ha with h | h <;> rcases ha' with h' | h' <;> rw [h, h']
    exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
  have hsR : (s : ℝ) * s = 1 := by exact_mod_cast hss
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  set F : LoopMomenta (ctCurrentRight f) → ℝ → ℂ := fun ℓ' η =>
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η ε with hF
  set V : LoopMomenta (ctQuarkRight f) → LC := fun ℓ =>
    (pairTermRight f k R).factorTerm.propMom 4 (hardMap (pairTermRight f k R) 0 0 ℓ 0).1 with hV
  set c : ℂ := (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)
    with hc
  set e : LoopMomenta (ctQuarkRight f) → LoopMomenta (ctCurrentRight f) :=
    fun ℓ _ => (s : ℝ) • ℓ j0 + 0 with he
  have hC : limUnder (𝓝[>] (0 : ℝ)) (fun η => ∫ ℓ', F ℓ' η) = ∫ ℓ', F ℓ' 0 := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_target_ctCurrentRight_eta f k hk R' ℓ' η ε).symm)
  have hG : Integrable fun p : LF.Momentum => F (fun _ => p) 0 := by
    refine integrable_of_comp_loop j0' (hj' · j0') _ (hi.congr (ae_of_all _ fun ℓ' => ?_))
    have : ℓ' = fun _ => ℓ' j0' := funext fun j => by rw [hj' j]
    exact congrArg (fun m => F m 0) this
  have hi' : Integrable (fun ℓ => F (e ℓ) 0) :=
    integrable_comp_affine_loop j0 (hj · j0) _ hG hs0 0
  have hint : ∫ ℓ, F (e ℓ) 0 = ∫ ℓ', F ℓ' 0 :=
    integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' => F ℓ' 0) (s : ℝ) hs1 0
  have L := tendsto_const_mul_integral_neg_selfRatio c false V (fun ℓ η => F (e ℓ) η)
    (fun ℓ η => termEvalDAt_target_ctCurrentRight_eta f k hk R' (e ℓ) η ε) hi' hg h0
  have hcq : R.qCoeff 2 = R'.qCoeff 2 := by
    rw [qCoeff_two_ctQuarkRight f R hR, qCoeff_two_ctCurrentRight f R' hR']
  have hQ : Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (pairTermRight f k R) false 0 0 ℓ η ε)
      (𝓝[>] 0) (𝓝 (c * -∫ ℓ', F ℓ' 0)) := by
    rw [← hint]
    refine L.congr' (Eventually.of_forall fun η => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
    beta_reduce
    rw [termEvalDAt_pairTermRight_eq_sign f k hk R R' j0 j0' s hss hca hcq ℓ (e ℓ)
      (by simp [he, smul_smul, hsR]) η ε]
    simp only [hF, hV, hc]
    ring
  rw [hC, hQ.limUnder_eq]
  have hcf : (ctCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentRight f) =
      (ctQuarkRight f).g.gPower - 2 * ctOrderSum (Γ := ctQuarkRight f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (ctCurrentRight f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    card_labellings_rep f 1
  have c2 : (labellings (ctQuarkRight f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    card_labellings_rep f 3
  rw [hw, hcf, c1, c2, hc]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

/-- **[R.15a.3.p2j.h226]** In the routing of the left `ctCurrent` handbag the cut line `2` carries
`q` once (`q` avoids the target legs, [GE.7u]). -/
theorem qCoeff_two_ctCurrentLeft (f : Fin nf) (R : MomentumRouting (ctCurrentLeft f))
    (hR : routing (ctCurrentLeft f) = some R) : R.qCoeff 2 = 1 := by
  have hD := ctCurrentLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0}, isRegion_ctCurrentLeft f⟩, Finset.mem_singleton_self _⟩)
  have := (coeff_ctCurrentLeft f R).2.2.2
  omega

/-- **[R.15a.3.p2j.h227]** In the routing of the left `ctQuark` handbag the cut line `2` carries
`q` once. -/
theorem qCoeff_two_ctQuarkLeft (f : Fin nf) (R : MomentumRouting (ctQuarkLeft f))
    (hR : routing (ctQuarkLeft f) = some R) : R.qCoeff 2 = 1 := by
  have hD := ctQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0, 3}, isRegion_ctQuarkLeft_pair f⟩, by simp [Region.A]⟩)
  have := (coeff_ctQuarkLeft f R).2.2.2.1
  omega

/-- **[R.15a.3.p2j.h228]** The value [GE.E29] of `T_{0}Γ` of the left `ctCurrent` handbag does
not depend on `η` ([R.15a.3.p2j.h84] with [R.15a.3.p2j.h177]). -/
theorem termEvalDAt_target_ctCurrentLeft_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctCurrentLeft f)) (ℓ : LoopMomenta (ctCurrentLeft f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_ctCurrentLeft_target f k hk R H hH η d,
      preIntegrandD_ctCurrentLeft_target f k hk R H hH η' d])
    false 0 ℓ η 0 ε

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h229] `T_{0}Γ` of the left `ctCurrent` handbag as a loop integral** ([GE.15d],
[R.15a.3.p2j.h143]): `δ₁` times the coupling factor times the `η → 0⁺` limit of the integral
of [GE.E29] of the projected term over the light-front loop variables. -/
theorem evalD_target_ctCurrentLeft_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (ctCurrentLeft f)} (hR : routing (ctCurrentLeft f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (ctCurrentLeft f) i x Q μr)) ε =
      ct (.ctCurrent f 1) ε *
        FR.couplingFactor μr ε
          ((ctCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentLeft f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R))))) false 0 0 ℓ
              η ε
              := by
  obtain ⟨R0, hR0, hS, hO⟩ := routing_ctCurrentLeft f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_ctCurrentLeft f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    ctCurrentLeft_approxTerm_target, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R0)))) with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := hO t hr
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_ctHandbags f ε).1 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

-- the `routing` match in `disExpr` and the projected term need extra unfolding
set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2j.h230] `T_{03}Γ` of the left `ctQuark` handbag as a loop integral** ([GE.15d],
[GE.15.pex2]): `δ₂` times the coupling factor times the `η → 0⁺` limit of the integral of
[GE.E29] of the projected term over the light-front loop variables. -/
theorem evalD_pairTermLeft_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (ctQuarkLeft f)} (hR : routing (ctQuarkLeft f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
      (disExpr th ct T (ctQuarkLeft f) i x Q μr)) ε =
      ct (.ctQuark f 1) ε *
        FR.couplingFactor μr ε
          ((ctQuarkLeft f).g.gPower - 2 * ctOrderSum (Γ := ctQuarkLeft f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (pairTermLeft f (disKin th ct T i x Q μr) R) false 0 0 ℓ η
            ε := by
  obtain ⟨R0, hR0, hS, hO⟩ := routing_ctQuarkLeft f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_ctQuarkLeft f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    ctQuarkLeft_approxTerm, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := pairTermLeft f (disKin th ct T i x Q μr) R0 with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := hO t hr
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_ctHandbags f ε).2.2.1 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **[R.15a.3.p2j.h231] The projected partner identity, left side, given the analytic inputs**
([R.15a.3.p2j.h218], [R.15a.3.p2j.h87], [R.15a.3.p2j.h82]): with `δ₁ = δ₂` at `ε` ([H2.w]),
the integrability of the `T_{0}Γ`
value of the `ctCurrent` handbag at `η = 0`, and `k̂²` measurable and almost everywhere nonzero,
the summed region values `T_{0}Γ_cur` and `T_{03}Γ_q` of the left partners cancel. -/
theorem partner_sum_projected_left_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (ctQuarkLeft f)} (hR : routing (ctQuarkLeft f) = some R)
    {R' : MomentumRouting (ctCurrentLeft f)} (hR' : routing (ctCurrentLeft f) = some R')
    (j0 : Fin (ctQuarkLeft f).g.loops) (j0' : Fin (ctCurrentLeft f).g.loops)
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε))
    (hg : Measurable fun ℓ : LoopMomenta (ctQuarkLeft f) =>
      LC.dot ((pairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 6
          (hardMap (pairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 6
          (hardMap (pairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1))
    (h0 : ∀ᵐ ℓ : LoopMomenta (ctQuarkLeft f),
      LC.dot ((pairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 6
          (hardMap (pairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 6
          (hardMap (pairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1) ≠ 0) :
    ((labellings (ctCurrentLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (ctCurrentLeft f) i x Q μ)) ε +
      ((labellings (ctQuarkLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (ctQuarkLeft f) i x Q μ)) ε = 0 := by
  rw [evalD_target_ctCurrentLeft_eq D ct T f i x Q μ ε hR',
    evalD_pairTermLeft_eq D ct T f i x Q μ ε hR]
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkLeft f R
  obtain ⟨-, -, C3', -⟩ := coeff_ctCurrentLeft f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    rwa [C3] at this
  have ha' : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentLeft f R' j0')
    rwa [C3'] at this
  obtain ⟨s, hss, hca, hs1⟩ : ∃ s : ℤ, s * s = 1 ∧ R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0' ∧
      ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := by
    rcases ha with h | h <;> rcases ha' with h' | h' <;> rw [h, h']
    exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
  have hsR : (s : ℝ) * s = 1 := by exact_mod_cast hss
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  set F : LoopMomenta (ctCurrentLeft f) → ℝ → ℂ := fun ℓ' η =>
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η ε with hF
  set V : LoopMomenta (ctQuarkLeft f) → LC := fun ℓ =>
    (pairTermLeft f k R).factorTerm.propMom 6 (hardMap (pairTermLeft f k R) 0 0 ℓ 0).1 with hV
  set c : ℂ := (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)
    with hc
  set e : LoopMomenta (ctQuarkLeft f) → LoopMomenta (ctCurrentLeft f) :=
    fun ℓ _ => (s : ℝ) • ℓ j0 + 0 with he
  have hC : limUnder (𝓝[>] (0 : ℝ)) (fun η => ∫ ℓ', F ℓ' η) = ∫ ℓ', F ℓ' 0 := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_target_ctCurrentLeft_eta f k hk R' ℓ' η ε).symm)
  have hG : Integrable fun p : LF.Momentum => F (fun _ => p) 0 := by
    refine integrable_of_comp_loop j0' (hj' · j0') _ (hi.congr (ae_of_all _ fun ℓ' => ?_))
    have : ℓ' = fun _ => ℓ' j0' := funext fun j => by rw [hj' j]
    exact congrArg (fun m => F m 0) this
  have hi' : Integrable (fun ℓ => F (e ℓ) 0) :=
    integrable_comp_affine_loop j0 (hj · j0) _ hG hs0 0
  have hint : ∫ ℓ, F (e ℓ) 0 = ∫ ℓ', F ℓ' 0 :=
    integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' => F ℓ' 0) (s : ℝ) hs1 0
  have L := tendsto_const_mul_integral_neg_selfRatio c true V (fun ℓ η => F (e ℓ) η)
    (fun ℓ η => termEvalDAt_target_ctCurrentLeft_eta f k hk R' (e ℓ) η ε) hi' hg h0
  have hcq : R.qCoeff 2 = R'.qCoeff 2 := by
    rw [qCoeff_two_ctQuarkLeft f R hR, qCoeff_two_ctCurrentLeft f R' hR']
  have hQ : Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (pairTermLeft f k R) false 0 0 ℓ η ε)
      (𝓝[>] 0) (𝓝 (c * -∫ ℓ', F ℓ' 0)) := by
    rw [← hint]
    refine L.congr' (Eventually.of_forall fun η => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
    beta_reduce
    rw [termEvalDAt_pairTermLeft_eq_sign f k hk R R' j0 j0' s hss hca hcq ℓ (e ℓ)
      (by simp [he, smul_smul, hsR]) η ε]
    simp only [hF, hV, hc]
    ring
  rw [hC, hQ.limUnder_eq]
  have hcf : (ctCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := ctCurrentLeft f) =
      (ctQuarkLeft f).g.gPower - 2 * ctOrderSum (Γ := ctQuarkLeft f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (ctCurrentLeft f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    card_labellings_rep f 0
  have c2 : (labellings (ctQuarkLeft f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    card_labellings_rep f 2
  rw [hw, hcf, c1, c2, hc]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

/-- **[R.15a.3.p2j.h241]** In `T_{03}Γ` of the left `ctQuark` handbag, the momentum `k̂` of the
line `photon → ctQuark` at the hard light-front map [GE.E14m] is the exact target-leg momentum
[R.15a.3.p2j.h77] with its plus component replaced by `−q⁺` (`q_T = 0`). -/
theorem propMom_six_hardMap_pairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkLeft f)) (hR : routing (ctQuarkLeft f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (ctQuarkLeft f)) :
    (pairTermLeft f k R).propMom 6 (hardMap (pairTermLeft f k R) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, Q3, C6, Q6⟩ := coeff_ctQuarkLeft f R
  have hq2 := qCoeff_two_ctQuarkLeft f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    rwa [C3] at this
  have hne : R.loopCoeff 2 j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hr : (pairTermLeft f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (pairTermLeft f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (pairTermLeft f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_pairTermLeft]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut (pairTermLeft f k R) 2
    (cutReps_ctHandbags f).2.2.1 j0 hα
  have h6 : ∀ L, (pairTermLeft f k R).propMom 6 L = lineMomentum R k.q 6 L := by
    intro L
    have e2 : (pairTermLeft f k R).propMom 6 L = (Term.base k R).propMom 6 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc
      · exact absurd hc (by simp)
      · rfl
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (pairTermLeft f k R) 2 j0 (hj · j0)
    (cutReps_ctHandbags f).2.2.1 (by rw [hr]; exact hne)
    (by rw [hr]; exact (eikCoord_ctHandbags f).2.2.1 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom]
  rw [← hasm, h6]
  have hP2 : ∀ L, (pairTermLeft f k R).factorTerm.propMom 2 L =
      lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
    fun L => propMom_two_pairTermLeft f (factorKin k) R L
  have hqF : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_pairTermLeft f k R j0, hi, cutReps_get_of_oneCut 2
    (cutReps_ctHandbags f).2.2.1, hP2, propMom_two_pairTermLeft, plusCoeff_pairTermLeft]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctQuarkLeft f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, Function.update_self, LC.mk.injEq, C6 j0,
    C3 j0, Q6, Q3, hq2, hq, hqF]
  rcases ha with h | h <;> simp [h] <;> ring_nf

/-- **[R.15a.3.p2j.h241.f]** [R.15a.3.p2j.h241] on the factor term [GE.12.h1] (B70 (A)): the
factor term has the same routing and photon momentum, so the line momentum at the hard map is the
same. -/
theorem propMom_six_hardMap_pairTermLeft_factorTerm (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctQuarkLeft f)) (hR : routing (ctQuarkLeft f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (ctQuarkLeft f)) :
    (pairTermLeft f k R).factorTerm.propMom 6 (hardMap (pairTermLeft f k R) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus,
        (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  obtain ⟨-, -, -, Q3, -, Q6⟩ := coeff_ctQuarkLeft f R
  have hq2 := qCoeff_two_ctQuarkLeft f R hR
  have hr : (pairTermLeft f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have h0 : (pairTermLeft f k R).route.qCoeff 6 = 0 := by
    rw [hr, Q6, Q3, hq2]; norm_num
  rw [Term.factorTerm_propMom_of_qCoeff_zero _ _ h0]
  exact propMom_six_hardMap_pairTermLeft f k R hR hq ℓ

/-- **[R.15a.3.p2j.h242]** [R.15a.3.p2j.h225] with the conditions on `k̂²` discharged
([R.15a.3.p2j.h238], [R.15a.3.p2j.h240], `k̂⁺ = −q⁺`): `0 < x`, `Q ≠ 0`. -/
theorem partner_sum_projected_right_of_integrable {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    {x Q : ℝ} (μ : ℝ) (ε : ℂ) (hx : 0 < x) (hQ : Q ≠ 0)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (ctQuarkRight f)} (hR : routing (ctQuarkRight f) = some R)
    {R' : MomentumRouting (ctCurrentRight f)} (hR' : routing (ctCurrentRight f) = some R')
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε)) :
    ((labellings (ctCurrentRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (ctCurrentRight f) i x Q μ)) ε +
      ((labellings (ctQuarkRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (ctQuarkRight f) i x Q μ)) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkRight f R
  have hne : R.loopCoeff 2 j0 ≠ 0 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    rw [C3] at this
    rcases this with h | h <;> simp [h]
  set q := (disKin th ct T i x Q μ).q with hqdef
  have hqT : q.perp = 0 := rfl
  have hqm : q.minus ≠ 0 := disKin_q_minus_ne_zero ct T i μ hx hQ
  have hc0 : -(factorKin (disKin th ct T i x Q μ)).q.plus ≠ 0 := by
    have hzero : xNachtmann 0 x Q = x := by norm_num [xNachtmann]
    have hplus : -(factorKin (disKin th ct T i x Q μ)).q.plus = x * T.Pplus := by
      first
        | (show -(-(xNachtmann 0 x Q * T.Pplus)) = x * T.Pplus; rw [neg_neg, hzero])
        | simp [Kin.q, photonMom, hzero, disKin]
    rw [hplus]; exact (mul_pos hx T.Pplus_pos).ne'
  have hm : Measurable fun ℓ : LoopMomenta (ctQuarkRight f) => lfMom R q 2 ℓ := by
    rw [show (fun ℓ : LoopMomenta (ctQuarkRight f) => lfMom R q 2 ℓ) = fun ℓ =>
      (R.loopCoeff 2 j0 : ℝ) • ℓ j0 + (R.qCoeff 2 : ℝ) • (q.plus, q.perp) from
        funext (lfMom_eq R q 2 j0 (hj · j0))]
    fun_prop
  refine partner_sum_projected_right_of D ct T f i x Q μ ε hw hR hR' j0 j0' hi ?_ ?_
  · simp only [propMom_four_hardMap_pairTermRight_factorTerm f _ R hR hqT]
    exact (measurable_projLeg_sq q (-(factorKin (disKin th ct T i x Q μ)).q.plus)).comp hm
  · simp only [propMom_four_hardMap_pairTermRight_factorTerm f _ R hR hqT]
    exact ae_projLeg_sq_ne_zero R q hqT hqm (-(factorKin (disKin th ct T i x Q μ)).q.plus) hc0 2 j0 (hj · j0) hne

/-- **[R.15a.3.p2j.h243]** [R.15a.3.p2j.h231] with the conditions on `k̂²` discharged
([R.15a.3.p2j.h238], [R.15a.3.p2j.h240], `k̂⁺ = −q⁺`): `0 < x`, `Q ≠ 0`. -/
theorem partner_sum_projected_left_of_integrable {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    {x Q : ℝ} (μ : ℝ) (ε : ℂ) (hx : 0 < x) (hQ : Q ≠ 0)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (ctQuarkLeft f)} (hR : routing (ctQuarkLeft f) = some R)
    {R' : MomentumRouting (ctCurrentLeft f)} (hR' : routing (ctCurrentLeft f) = some R')
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε)) :
    ((labellings (ctCurrentLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (ctCurrentLeft f) i x Q μ)) ε +
      ((labellings (ctQuarkLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (ctQuarkLeft f) i x Q μ)) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkLeft f R
  have hne : R.loopCoeff 2 j0 ≠ 0 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    rw [C3] at this
    rcases this with h | h <;> simp [h]
  set q := (disKin th ct T i x Q μ).q with hqdef
  have hqT : q.perp = 0 := rfl
  have hqm : q.minus ≠ 0 := disKin_q_minus_ne_zero ct T i μ hx hQ
  have hc0 : -(factorKin (disKin th ct T i x Q μ)).q.plus ≠ 0 := by
    have hzero : xNachtmann 0 x Q = x := by norm_num [xNachtmann]
    have hplus : -(factorKin (disKin th ct T i x Q μ)).q.plus = x * T.Pplus := by
      first
        | (show -(-(xNachtmann 0 x Q * T.Pplus)) = x * T.Pplus; rw [neg_neg, hzero])
        | simp [Kin.q, photonMom, hzero, disKin]
    rw [hplus]; exact (mul_pos hx T.Pplus_pos).ne'
  have hm : Measurable fun ℓ : LoopMomenta (ctQuarkLeft f) => lfMom R q 2 ℓ := by
    rw [show (fun ℓ : LoopMomenta (ctQuarkLeft f) => lfMom R q 2 ℓ) = fun ℓ =>
      (R.loopCoeff 2 j0 : ℝ) • ℓ j0 + (R.qCoeff 2 : ℝ) • (q.plus, q.perp) from
        funext (lfMom_eq R q 2 j0 (hj · j0))]
    fun_prop
  refine partner_sum_projected_left_of D ct T f i x Q μ ε hw hR hR' j0 j0' hi ?_ ?_
  · simp only [propMom_six_hardMap_pairTermLeft_factorTerm f _ R hR hqT]
    exact (measurable_projLeg_sq q (-(factorKin (disKin th ct T i x Q μ)).q.plus)).comp hm
  · simp only [propMom_six_hardMap_pairTermLeft_factorTerm f _ R hR hqT]
    exact ae_projLeg_sq_ne_zero R q hqT hqm (-(factorKin (disKin th ct T i x Q μ)).q.plus) hc0 2 j0 (hj · j0) hne

end CtGraphs

end DISFact
