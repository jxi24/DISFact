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
    ⟨⟨{0}, isRegion_ctQuarkRight_target f⟩, Finset.mem_singleton_self _⟩)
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

/-- **[R.15a.3.p2j.h224]** Integrability on a one-point loop space of `ℓ ↦ G(ℓ_{i0})` gives
the integrability of `G` (converse of [R.15a.3.p2j.h121] at `s = 1`, `w = 0`). -/
theorem integrable_of_comp_loop {ι : Type*} [Fintype ι] (i0 : ι) (hi : ∀ i, i = i0)
    (G : LF.Momentum → ℂ) (hG : Integrable (fun ℓ : ι → LF.Momentum => G (ℓ i0))) :
    Integrable G := by
  letI : Unique ι := ⟨⟨i0⟩, hi⟩
  have e : (inferInstance : Fintype ι) = Unique.fintype := Subsingleton.elim _ _
  subst e
  exact ((volume_preserving_funUnique ι LF.Momentum).integrable_comp_emb
    (MeasurableEquiv.funUnique ι LF.Momentum).measurableEmbedding).1 hG

/-- **[R.15a.3.p2j.h225] The projected partner identity, right side, given the analytic inputs**
([R.15a.3.p2j.h215], [R.15a.3.p2j.h87], [R.15a.3.p2j.h82]): with `δ₁ = δ₂` at `ε` ([H2.w]),
equal loop coefficients of the cut line `2` in the two routings, the integrability of the `T_{0}Γ`
value of the `ctCurrent` handbag at `η = 0`, and `k̂²` measurable and almost everywhere nonzero,
the summed region values `T_{0}Γ_cur` and `T_{03}Γ_q` of the right partners cancel. -/
theorem partner_sum_projected_right_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (ctQuarkRight f)} (hR : routing (ctQuarkRight f) = some R)
    {R' : MomentumRouting (ctCurrentRight f)} (hR' : routing (ctCurrentRight f) = some R')
    (j0 : Fin (ctQuarkRight f).g.loops) (j0' : Fin (ctCurrentRight f).g.loops)
    (hca : R.loopCoeff 2 j0 = R'.loopCoeff 2 j0')
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε))
    (hg : Measurable fun ℓ : LoopMomenta (ctQuarkRight f) =>
      LC.dot ((pairTermRight f (disKin th ct T i x Q μ) R).propMom 4
          (hardMap (pairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermRight f (disKin th ct T i x Q μ) R).propMom 4
          (hardMap (pairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1))
    (h0 : ∀ᵐ ℓ : LoopMomenta (ctQuarkRight f),
      LC.dot ((pairTermRight f (disKin th ct T i x Q μ) R).propMom 4
          (hardMap (pairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermRight f (disKin th ct T i x Q μ) R).propMom 4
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
  set F : LoopMomenta (ctCurrentRight f) → ℝ → ℂ := fun ℓ' η =>
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η ε with hF
  set V : LoopMomenta (ctQuarkRight f) → LC := fun ℓ =>
    (pairTermRight f k R).propMom 4 (hardMap (pairTermRight f k R) 0 0 ℓ 0).1 with hV
  set c : ℂ := (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)
    with hc
  set e : LoopMomenta (ctQuarkRight f) → LoopMomenta (ctCurrentRight f) :=
    fun ℓ _ => (1 : ℝ) • ℓ j0 + 0 with he
  have hC : limUnder (𝓝[>] (0 : ℝ)) (fun η => ∫ ℓ', F ℓ' η) = ∫ ℓ', F ℓ' 0 := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_target_ctCurrentRight_eta f k hk R' ℓ' η ε).symm)
  have hG : Integrable fun p : LF.Momentum => F (fun _ => p) 0 := by
    refine integrable_of_comp_loop j0' (hj' · j0') _ (hi.congr (ae_of_all _ fun ℓ' => ?_))
    have : ℓ' = fun _ => ℓ' j0' := funext fun j => by rw [hj' j]
    exact congrArg (fun m => F m 0) this
  have hi' : Integrable (fun ℓ => F (e ℓ) 0) :=
    integrable_comp_affine_loop j0 (hj · j0) _ hG one_ne_zero 0
  have hint : ∫ ℓ, F (e ℓ) 0 = ∫ ℓ', F ℓ' 0 :=
    integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' => F ℓ' 0) 1 (Or.inl rfl) 0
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
    rw [termEvalDAt_pairTermRight_eq f k hk R R' j0 j0' hca hcq ℓ (e ℓ) (by simp [he]) η ε]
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
    ⟨⟨{0}, isRegion_ctQuarkLeft_target f⟩, Finset.mem_singleton_self _⟩)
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
equal loop coefficients of the cut line `2` in the two routings, the integrability of the `T_{0}Γ`
value of the `ctCurrent` handbag at `η = 0`, and `k̂²` measurable and almost everywhere nonzero,
the summed region values `T_{0}Γ_cur` and `T_{03}Γ_q` of the left partners cancel. -/
theorem partner_sum_projected_left_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (ctQuarkLeft f)} (hR : routing (ctQuarkLeft f) = some R)
    {R' : MomentumRouting (ctCurrentLeft f)} (hR' : routing (ctCurrentLeft f) = some R')
    (j0 : Fin (ctQuarkLeft f).g.loops) (j0' : Fin (ctCurrentLeft f).g.loops)
    (hca : R.loopCoeff 2 j0 = R'.loopCoeff 2 j0')
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε))
    (hg : Measurable fun ℓ : LoopMomenta (ctQuarkLeft f) =>
      LC.dot ((pairTermLeft f (disKin th ct T i x Q μ) R).propMom 6
          (hardMap (pairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermLeft f (disKin th ct T i x Q μ) R).propMom 6
          (hardMap (pairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1))
    (h0 : ∀ᵐ ℓ : LoopMomenta (ctQuarkLeft f),
      LC.dot ((pairTermLeft f (disKin th ct T i x Q μ) R).propMom 6
          (hardMap (pairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((pairTermLeft f (disKin th ct T i x Q μ) R).propMom 6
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
  set F : LoopMomenta (ctCurrentLeft f) → ℝ → ℂ := fun ℓ' η =>
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η ε with hF
  set V : LoopMomenta (ctQuarkLeft f) → LC := fun ℓ =>
    (pairTermLeft f k R).propMom 6 (hardMap (pairTermLeft f k R) 0 0 ℓ 0).1 with hV
  set c : ℂ := (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)
    with hc
  set e : LoopMomenta (ctQuarkLeft f) → LoopMomenta (ctCurrentLeft f) :=
    fun ℓ _ => (1 : ℝ) • ℓ j0 + 0 with he
  have hC : limUnder (𝓝[>] (0 : ℝ)) (fun η => ∫ ℓ', F ℓ' η) = ∫ ℓ', F ℓ' 0 := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_target_ctCurrentLeft_eta f k hk R' ℓ' η ε).symm)
  have hG : Integrable fun p : LF.Momentum => F (fun _ => p) 0 := by
    refine integrable_of_comp_loop j0' (hj' · j0') _ (hi.congr (ae_of_all _ fun ℓ' => ?_))
    have : ℓ' = fun _ => ℓ' j0' := funext fun j => by rw [hj' j]
    exact congrArg (fun m => F m 0) this
  have hi' : Integrable (fun ℓ => F (e ℓ) 0) :=
    integrable_comp_affine_loop j0 (hj · j0) _ hG one_ne_zero 0
  have hint : ∫ ℓ, F (e ℓ) 0 = ∫ ℓ', F ℓ' 0 :=
    integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' => F ℓ' 0) 1 (Or.inl rfl) 0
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
    rw [termEvalDAt_pairTermLeft_eq f k hk R R' j0 j0' hca hcq ℓ (e ℓ) (by simp [he]) η ε]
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

end CtGraphs

end DISFact
