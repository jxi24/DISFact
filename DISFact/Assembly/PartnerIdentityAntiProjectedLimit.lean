import DISFact.Assembly.PartnerIdentityAntiProjectedCompare

/-! # Regulator limit of the projected antiquark counterterm partners -/

namespace DISFact

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology
open scoped BigOperators

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h145]** The square of the self-energy momentum is orientation independent. -/
theorem dot_lcNeg_self (p : LC) : LC.dot (lcNeg p) (lcNeg p) = LC.dot p p := by
  simp [LC.dot, lcNeg]

/-- **[R.15a.3.p2m.h120]** The routed current-counterterm cut carries the photon momentum once. -/
theorem qCoeff_two_antiCtCurrentLeft (f : Fin nf) (R : MomentumRouting (antiCtCurrentLeft f))
    (hR : routing (antiCtCurrentLeft f) = some R) : R.qCoeff 2 = 1 := by
  have hD := antiCtCurrentLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have hRegion := (CutGraph.isRegion_dual_fields (ctCurrentLeft f) {0}).2 (isRegion_ctCurrentLeft f)
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0}, hRegion⟩, Finset.mem_singleton_self _⟩)
  have := (coeff_antiCtCurrentLeft f R).2.2.2
  omega

/-- **[R.15a.3.p2m.h121]** The routed quark-counterterm cut carries the photon momentum once. -/
theorem qCoeff_two_antiCtQuarkLeft (f : Fin nf) (R : MomentumRouting (antiCtQuarkLeft f))
    (hR : routing (antiCtQuarkLeft f) = some R) : R.qCoeff 2 = 1 := by
  have hD := antiCtQuarkLeft_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have hRegion :=
    (CutGraph.isRegion_dual_fields (ctQuarkLeft f) {0, 3}).2 (isRegion_ctQuarkLeft_pair f)
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0, 3}, hRegion⟩, Finset.mem_insert_self _ _⟩)
  have := (coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)).2.2.2.1
  change R.qCoeff 0 = R.qCoeff 2 + -1 at this
  omega

/-- **[R.15a.3.p2m.h122]** The projected current counterterm is independent of the regulator. -/
theorem termEvalDAt_target_antiCtCurrentLeft_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentLeft f)) (ℓ : LoopMomenta (antiCtCurrentLeft f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_antiCtCurrentLeft_target f k hk R H hH η d,
      preIntegrandD_antiCtCurrentLeft_target f k hk R H hH η' d])
    false 0 ℓ η 0 ε

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h123]** The projected current counterterm as a regulated loop integral. -/
theorem evalD_target_antiCtCurrentLeft_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (antiCtCurrentLeft f)} (hR : routing (antiCtCurrentLeft f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (antiCtCurrentLeft f) i x Q μr)) ε =
      ct (.ctCurrent f 1) ε *
        FR.couplingFactor μr ε
          ((antiCtCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentLeft f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R))))) false 0 0 ℓ
              η ε
              := by
  obtain ⟨R0, hR0, hS⟩ := routing_antiCtCurrentLeft f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_antiCtCurrentLeft f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    antiCtCurrentLeft_approxTerm_target, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R0)))) with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := by
    rw [onShellInsertion_eq_base, hr]
    exact onShellInsertion_antiCtCurrentLeft f t.kin R0
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_antiCtHandbags f ε).1 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h124]** The projected quark counterterm as a regulated loop integral. -/
theorem evalD_antiPairTermLeft_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (antiCtQuarkLeft f)} (hR : routing (antiCtQuarkLeft f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
      (disExpr th ct T (antiCtQuarkLeft f) i x Q μr)) ε =
      ct (.ctQuark f 1) ε *
        FR.couplingFactor μr ε
          ((antiCtQuarkLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtQuarkLeft f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (antiPairTermLeft f (disKin th ct T i x Q μr) R) false 0 0 ℓ η
            ε := by
  obtain ⟨R0, hR0, hS⟩ := routing_antiCtQuarkLeft f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_antiCtQuarkLeft f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    antiCtQuarkLeft_approxTerm, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := antiPairTermLeft f (disKin th ct T i x Q μr) R0 with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := by
    rw [onShellInsertion_eq_base, hr]
    exact onShellInsertion_antiCtQuarkLeft f t.kin R0
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_antiCtHandbags f ε).2.2.1 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **[R.15a.3.p2m.h125]** The projected partners cancel given the integrability and regulator-limit inputs. -/
theorem partner_sum_projected_anti_left_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (antiCtQuarkLeft f)} (hR : routing (antiCtQuarkLeft f) = some R)
    {R' : MomentumRouting (antiCtCurrentLeft f)} (hR' : routing (antiCtCurrentLeft f) = some R')
    (j0 : Fin (antiCtQuarkLeft f).g.loops) (j0' : Fin (antiCtCurrentLeft f).g.loops)
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε))
    (hg : Measurable fun ℓ : LoopMomenta (antiCtQuarkLeft f) =>
      LC.dot ((antiPairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 3
          (hardMap (antiPairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((antiPairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 3
          (hardMap (antiPairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1))
    (h0 : ∀ᵐ ℓ : LoopMomenta (antiCtQuarkLeft f),
      LC.dot ((antiPairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 3
          (hardMap (antiPairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((antiPairTermLeft f (disKin th ct T i x Q μ) R).factorTerm.propMom 3
          (hardMap (antiPairTermLeft f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1) ≠ 0) :
    ((labellings (antiCtCurrentLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (antiCtCurrentLeft f) i x Q μ)) ε +
      ((labellings (antiCtQuarkLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (antiCtQuarkLeft f) i x Q μ)) ε = 0 := by
  rw [evalD_target_antiCtCurrentLeft_eq D ct T f i x Q μ ε hR',
    evalD_antiPairTermLeft_eq D ct T f i x Q μ ε hR]
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  obtain ⟨-, -, C3', -⟩ := coeff_antiCtCurrentLeft f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkLeft f R j0)
    rwa [C3] at this
  have ha' : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_antiCtCurrentLeft f R' j0')
    rwa [C3'] at this
  obtain ⟨s, hss, hca, hs1⟩ : ∃ s : ℤ, s * s = 1 ∧ R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0' ∧
      ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := by
    rcases ha with h | h <;> rcases ha' with h' | h' <;> rw [h, h']
    exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
  have hsR : (s : ℝ) * s = 1 := by exact_mod_cast hss
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  set F : LoopMomenta (antiCtCurrentLeft f) → ℝ → ℂ := fun ℓ' η =>
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η ε with hF
  set V : LoopMomenta (antiCtQuarkLeft f) → LC := fun ℓ =>
    (antiPairTermLeft f k R).factorTerm.propMom 3 (hardMap (antiPairTermLeft f k R) 0 0 ℓ 0).1 with hV
  set c : ℂ := (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)
    with hc
  set e : LoopMomenta (antiCtQuarkLeft f) → LoopMomenta (antiCtCurrentLeft f) :=
    fun ℓ _ => (s : ℝ) • ℓ j0 + 0 with he
  have hC : limUnder (𝓝[>] (0 : ℝ)) (fun η => ∫ ℓ', F ℓ' η) = ∫ ℓ', F ℓ' 0 := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_target_antiCtCurrentLeft_eta f k hk R' ℓ' η ε).symm)
  have hG : Integrable fun p : LF.Momentum => F (fun _ => p) 0 := by
    refine integrable_of_comp_loop j0' (hj' · j0') _ (hi.congr (ae_of_all _ fun ℓ' => ?_))
    have : ℓ' = fun _ => ℓ' j0' := funext fun j => by rw [hj' j]
    exact congrArg (fun m => F m 0) this
  have hi' : Integrable (fun ℓ => F (e ℓ) 0) :=
    integrable_comp_affine_loop j0 (hj · j0) _ hG hs0 0
  have hint : ∫ ℓ, F (e ℓ) 0 = ∫ ℓ', F ℓ' 0 :=
    integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' => F ℓ' 0) (s : ℝ) hs1 0
  have L := tendsto_const_mul_integral_neg_selfRatio c true V (fun ℓ η => F (e ℓ) η)
    (fun ℓ η => termEvalDAt_target_antiCtCurrentLeft_eta f k hk R' (e ℓ) η ε) hi' hg h0
  have hcq : R.qCoeff 2 = R'.qCoeff 2 := by
    rw [qCoeff_two_antiCtQuarkLeft f R hR, qCoeff_two_antiCtCurrentLeft f R' hR']
  have hQ : Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (antiPairTermLeft f k R) false 0 0 ℓ η ε)
      (𝓝[>] 0) (𝓝 (c * -∫ ℓ', F ℓ' 0)) := by
    rw [← hint]
    refine L.congr' (Eventually.of_forall fun η => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
    beta_reduce
    rw [termEvalDAt_antiPairTermLeft_eq_sign f k hk R R' j0 j0' s hss hca hcq ℓ (e ℓ)
      (by simp [he, smul_smul, hsR]) η ε]
    simp only [hF, hV, hc]
    ring
  rw [hC, hQ.limUnder_eq]
  have hcf : (antiCtCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentLeft f) =
      (antiCtQuarkLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtQuarkLeft f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (antiCtCurrentLeft f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    (card_labellings_antiCt f).1
  have c2 : (labellings (antiCtQuarkLeft f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    (card_labellings_antiCt f).2.2.1
  rw [hw, hcf, c1, c2, hc]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h126]** The self-energy line at the hard map carries the negative
of the projected target momentum. -/
theorem projLeg_hardMap_antiPairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkLeft f)) (hR : routing (antiCtQuarkLeft f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (antiCtQuarkLeft f)) :
    (antiPairTermLeft f k R).factorTerm.propMom 3 (hardMap (antiPairTermLeft f k R) 0 0 ℓ 0).1 =
      lcNeg ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, Q3, C6, Q6⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  change (∀ j, R.loopCoeff 6 j = R.loopCoeff 0 j) at C6
  change R.qCoeff 6 = R.qCoeff 0 at Q6
  change R.qCoeff 0 = R.qCoeff 2 + -1 at Q3
  have hq2 := qCoeff_two_antiCtQuarkLeft f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkLeft f R j0)
    rwa [C3] at this
  have hne : R.loopCoeff 2 j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hr : (antiPairTermLeft f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (antiPairTermLeft f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (antiPairTermLeft f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_antiPairTermLeft]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut (antiPairTermLeft f k R) 2
    (cut_data_antiCtQuark f).2.2.1 j0 hα
  have h6k : ∀ (k : Kin nf) L, (antiPairTermLeft f k R).propMom 3 L =
      lcNeg (lineMomentum R k.q 6 L) := by
    intro k L
    have e2 : (antiPairTermLeft f k R).propMom 3 L = (Term.base k R).propMom 3 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc
      · exact absurd hc (by simp)
      · rfl
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
    apply lineMomentum_of_neg
    · intro j
      exact congrFun (R.pair_loop (6 : Fin 8)) j
    · exact R.pair_q (6 : Fin 8)
  have h6 : ∀ L, (antiPairTermLeft f k R).factorTerm.propMom 3 L =
      lcNeg (lineMomentum R k.q 6 L) := by
    intro L
    rw [show (antiPairTermLeft f k R).factorTerm = antiPairTermLeft f (factorKin k) R from rfl, h6k]
    simp [lineMomentum, lcZsmul, Q6, Q3, hq2]
  have hP2 : ∀ L, (antiPairTermLeft f k R).factorTerm.propMom 2 L =
      lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
    fun L => propMom_two_antiPairTermLeft f (factorKin k) R L
  have hqF : (factorKin k).q.perp = 0 := rfl
  have hasm := lineMomentum_assembleD_of_oneCut (antiPairTermLeft f k R) 2 j0 (hj · j0)
    (cut_data_antiCtQuark f).2.2.1 (by rw [hr]; exact hne)
    (by rw [hr]; exact (eikCoord_antiCtHandbags f).2.2.1 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom]
  rw [← hasm, h6]
  unfold hardMap
  simp only [hardPlus_antiPairTermLeft f k R j0, hi, cutReps_get_of_oneCut 2
    (cut_data_antiCtQuark f).2.2.1, hP2, propMom_two_antiPairTermLeft, plusCoeff_antiPairTermLeft]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiCtQuarkLeft f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  apply congrArg lcNeg
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, Function.update_self, LC.mk.injEq, C6 j0,
    C3 j0, Q6, Q3, hq2, hq, hqF]
  rcases ha with h | h <;> simp [h]

/-- **[R.15a.3.p2m.h127]** The projected cancellation with the slice conditions discharged. -/
theorem partner_sum_projected_anti_left_of_integrable {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    {x Q : ℝ} (μ : ℝ) (ε : ℂ) (hx : 0 < x) (hQ : Q ≠ 0)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (antiCtQuarkLeft f)} (hR : routing (antiCtQuarkLeft f) = some R)
    {R' : MomentumRouting (antiCtCurrentLeft f)} (hR' : routing (antiCtCurrentLeft f) = some R')
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε)) :
    ((labellings (antiCtCurrentLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (antiCtCurrentLeft f) i x Q μ)) ε +
      ((labellings (antiCtQuarkLeft f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (antiCtQuarkLeft f) i x Q μ)) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  have hne : R.loopCoeff 2 j0 ≠ 0 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkLeft f R j0)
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
  have hm : Measurable fun ℓ : LoopMomenta (antiCtQuarkLeft f) => lfMom R q 2 ℓ := by
    rw [show (fun ℓ : LoopMomenta (antiCtQuarkLeft f) => lfMom R q 2 ℓ) = fun ℓ =>
      (R.loopCoeff 2 j0 : ℝ) • ℓ j0 + (R.qCoeff 2 : ℝ) • (q.plus, q.perp) from
        funext (lfMom_eq R q 2 j0 (hj · j0))]
    fun_prop
  refine partner_sum_projected_anti_left_of D ct T f i x Q μ ε hw hR hR' j0 j0' hi ?_ ?_
  · simp only [projLeg_hardMap_antiPairTermLeft f _ R hR hqT, dot_lcNeg_self]
    exact (measurable_projLeg_sq q (-(factorKin (disKin th ct T i x Q μ)).q.plus)).comp hm
  · simp only [projLeg_hardMap_antiPairTermLeft f _ R hR hqT, dot_lcNeg_self]
    exact ae_projLeg_sq_ne_zero R q hqT hqm (-(factorKin (disKin th ct T i x Q μ)).q.plus) hc0 2 j0 (hj · j0) hne

/-- **[R.15a.3.p2m.h128]** The routed current-counterterm cut carries the photon momentum once. -/
theorem qCoeff_two_antiCtCurrentRight (f : Fin nf) (R : MomentumRouting (antiCtCurrentRight f))
    (hR : routing (antiCtCurrentRight f) = some R) : R.qCoeff 2 = 1 := by
  have hD := antiCtCurrentRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have hRegion := (CutGraph.isRegion_dual_fields (ctCurrentRight f) {0}).2 (isRegion_ctCurrentRight f)
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0}, hRegion⟩, Finset.mem_singleton_self _⟩)
  have := (coeff_antiCtCurrentRight f R).2.2.2
  omega

/-- **[R.15a.3.p2m.h129]** The routed quark-counterterm cut carries the photon momentum once. -/
theorem qCoeff_two_antiCtQuarkRight (f : Fin nf) (R : MomentumRouting (antiCtQuarkRight f))
    (hR : routing (antiCtQuarkRight f) = some R) : R.qCoeff 2 = 1 := by
  have hD := antiCtQuarkRight_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 hD.2.le R hR
  have hRegion :=
    (CutGraph.isRegion_dual_fields (ctQuarkRight f) {0, 3}).2 (isRegion_ctQuarkRight_pair f)
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0, 3}, hRegion⟩, Finset.mem_insert_self _ _⟩)
  have := (coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)).2.2.2.1
  change R.qCoeff 0 = R.qCoeff 2 + -1 at this
  omega

/-- **[R.15a.3.p2m.h130]** The projected current counterterm is independent of the regulator. -/
theorem termEvalDAt_target_antiCtCurrentRight_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentRight f)) (ℓ : LoopMomenta (antiCtCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_antiCtCurrentRight_target f k hk R H hH η d,
      preIntegrandD_antiCtCurrentRight_target f k hk R H hH η' d])
    false 0 ℓ η 0 ε

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h131]** The projected current counterterm as a regulated loop integral. -/
theorem evalD_target_antiCtCurrentRight_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (antiCtCurrentRight f)} (hR : routing (antiCtCurrentRight f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
      (disExpr th ct T (antiCtCurrentRight f) i x Q μr)) ε =
      ct (.ctCurrent f 1) ε *
        FR.couplingFactor μr ε
          ((antiCtCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentRight f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R))))) false 0 0 ℓ
              η ε
              := by
  obtain ⟨R0, hR0, hS⟩ := routing_antiCtCurrentRight f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_antiCtCurrentRight f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    antiCtCurrentRight_approxTerm_target, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μr) R0)))) with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := by
    rw [onShellInsertion_eq_base, hr]
    exact onShellInsertion_antiCtCurrentRight f t.kin R0
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_antiCtHandbags f ε).2.1 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h132]** The projected quark counterterm as a regulated loop integral. -/
theorem evalD_antiPairTermRight_eq (D : DimReg) {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) (ε : ℂ)
    {R : MomentumRouting (antiCtQuarkRight f)} (hR : routing (antiCtQuarkRight f) = some R) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
      (disExpr th ct T (antiCtQuarkRight f) i x Q μr)) ε =
      ct (.ctQuark f 1) ε *
        FR.couplingFactor μr ε
          ((antiCtQuarkRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtQuarkRight f)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ, termEvalDAt (antiPairTermRight f (disKin th ct T i x Q μr) R) false 0 0 ℓ η
            ε := by
  obtain ⟨R0, hR0, hS⟩ := routing_antiCtQuarkRight f
  obtain rfl : R0 = R := Option.some_injective _ (hR0.symm.trans hR)
  have hu : uvSubsOf R0 = [] := uvSubsOf_eq_nil_of_target R0 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R0 j 0 (loopCoeff_pm_antiCtQuarkRight f R0 j))
  rw [disExpr, hR0]
  dsimp only
  rw [hu, base_with_uvSub_nil, Finsupp.linearCombination_single, one_smul,
    antiCtQuarkRight_approxTerm, evalD_single, one_smul, termEvalD_of_pdfCt_none _ _ rfl]
  set t := antiPairTermRight f (disKin th ct T i x Q μr) R0 with ht
  have hr : t.route = R0 := by
    simp [ht, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hO' : onShellInsertion t = false := by
    rw [onShellInsertion_eq_base, hr]
    exact onShellInsertion_antiCtQuarkRight f t.kin R0
  have hS' : hardShape t.route = .tree := hr ▸ hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS', pinMeasure_of_none _ (pinPlus_dis _ rfl), (ctCoeff_antiCtHandbags f ε).2.2.2 t]
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **[R.15a.3.p2m.h133]** The projected partners cancel given the integrability and regulator-limit inputs. -/
theorem partner_sum_projected_anti_right_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (antiCtQuarkRight f)} (hR : routing (antiCtQuarkRight f) = some R)
    {R' : MomentumRouting (antiCtCurrentRight f)} (hR' : routing (antiCtCurrentRight f) = some R')
    (j0 : Fin (antiCtQuarkRight f).g.loops) (j0' : Fin (antiCtCurrentRight f).g.loops)
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε))
    (hg : Measurable fun ℓ : LoopMomenta (antiCtQuarkRight f) =>
      LC.dot ((antiPairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 7
          (hardMap (antiPairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((antiPairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 7
          (hardMap (antiPairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1))
    (h0 : ∀ᵐ ℓ : LoopMomenta (antiCtQuarkRight f),
      LC.dot ((antiPairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 7
          (hardMap (antiPairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1)
        ((antiPairTermRight f (disKin th ct T i x Q μ) R).factorTerm.propMom 7
          (hardMap (antiPairTermRight f (disKin th ct T i x Q μ) R) 0 0 ℓ 0).1) ≠ 0) :
    ((labellings (antiCtCurrentRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (antiCtCurrentRight f) i x Q μ)) ε +
      ((labellings (antiCtQuarkRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (antiCtQuarkRight f) i x Q μ)) ε = 0 := by
  rw [evalD_target_antiCtCurrentRight_eq D ct T f i x Q μ ε hR',
    evalD_antiPairTermRight_eq D ct T f i x Q μ ε hR]
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  obtain ⟨-, -, C3', -⟩ := coeff_antiCtCurrentRight f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkRight f R j0)
    rwa [C3] at this
  have ha' : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_antiCtCurrentRight f R' j0')
    rwa [C3'] at this
  obtain ⟨s, hss, hca, hs1⟩ : ∃ s : ℤ, s * s = 1 ∧ R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0' ∧
      ((s : ℝ) = 1 ∨ (s : ℝ) = -1) := by
    rcases ha with h | h <;> rcases ha' with h' | h' <;> rw [h, h']
    exacts [⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩]
  have hsR : (s : ℝ) * s = 1 := by exact_mod_cast hss
  have hs0 : (s : ℝ) ≠ 0 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  set F : LoopMomenta (antiCtCurrentRight f) → ℝ → ℂ := fun ℓ' η =>
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η ε with hF
  set V : LoopMomenta (antiCtQuarkRight f) → LC := fun ℓ =>
    (antiPairTermRight f k R).factorTerm.propMom 7 (hardMap (antiPairTermRight f k R) 0 0 ℓ 0).1 with hV
  set c : ℂ := (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)
    with hc
  set e : LoopMomenta (antiCtQuarkRight f) → LoopMomenta (antiCtCurrentRight f) :=
    fun ℓ _ => (s : ℝ) • ℓ j0 + 0 with he
  have hC : limUnder (𝓝[>] (0 : ℝ)) (fun η => ∫ ℓ', F ℓ' η) = ∫ ℓ', F ℓ' 0 := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_target_antiCtCurrentRight_eta f k hk R' ℓ' η ε).symm)
  have hG : Integrable fun p : LF.Momentum => F (fun _ => p) 0 := by
    refine integrable_of_comp_loop j0' (hj' · j0') _ (hi.congr (ae_of_all _ fun ℓ' => ?_))
    have : ℓ' = fun _ => ℓ' j0' := funext fun j => by rw [hj' j]
    exact congrArg (fun m => F m 0) this
  have hi' : Integrable (fun ℓ => F (e ℓ) 0) :=
    integrable_comp_affine_loop j0 (hj · j0) _ hG hs0 0
  have hint : ∫ ℓ, F (e ℓ) 0 = ∫ ℓ', F ℓ' 0 :=
    integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' => F ℓ' 0) (s : ℝ) hs1 0
  have L := tendsto_const_mul_integral_neg_selfRatio c false V (fun ℓ η => F (e ℓ) η)
    (fun ℓ η => termEvalDAt_target_antiCtCurrentRight_eta f k hk R' (e ℓ) η ε) hi' hg h0
  have hcq : R.qCoeff 2 = R'.qCoeff 2 := by
    rw [qCoeff_two_antiCtQuarkRight f R hR, qCoeff_two_antiCtCurrentRight f R' hR']
  have hQ : Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (antiPairTermRight f k R) false 0 0 ℓ η ε)
      (𝓝[>] 0) (𝓝 (c * -∫ ℓ', F ℓ' 0)) := by
    rw [← hint]
    refine L.congr' (Eventually.of_forall fun η => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ℓ => ?_)
    beta_reduce
    rw [termEvalDAt_antiPairTermRight_eq_sign f k hk R R' j0 j0' s hss hca hcq ℓ (e ℓ)
      (by simp [he, smul_smul, hsR]) η ε]
    simp only [hF, hV, hc]
    ring
  rw [hC, hQ.limUnder_eq]
  have hcf : (antiCtCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentRight f) =
      (antiCtQuarkRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtQuarkRight f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (antiCtCurrentRight f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    (card_labellings_antiCt f).2.1
  have c2 : (labellings (antiCtQuarkRight f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    (card_labellings_antiCt f).2.2.2
  rw [hw, hcf, c1, c2, hc]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p2m.h134]** The self-energy line at the hard map carries the negative
of the projected target momentum. -/
theorem projLeg_hardMap_antiPairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkRight f)) (hR : routing (antiCtQuarkRight f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (antiCtQuarkRight f)) :
    (antiPairTermRight f k R).factorTerm.propMom 7 (hardMap (antiPairTermRight f k R) 0 0 ℓ 0).1 =
      lcNeg ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, Q3, C5, Q5⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  change (∀ j, R.loopCoeff 4 j = R.loopCoeff 0 j) at C5
  change R.qCoeff 4 = R.qCoeff 0 at Q5
  change R.qCoeff 0 = R.qCoeff 2 + -1 at Q3
  have hq2 := qCoeff_two_antiCtQuarkRight f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkRight f R j0)
    rwa [C3] at this
  have hne : R.loopCoeff 2 j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hr : (antiPairTermRight f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (antiPairTermRight f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (antiPairTermRight f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_antiPairTermRight]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut (antiPairTermRight f k R) 2
    (cut_data_antiCtQuark f).2.2.2 j0 hα
  have h4k : ∀ (k : Kin nf) L, (antiPairTermRight f k R).propMom 7 L =
      lcNeg (lineMomentum R k.q 4 L) := by
    intro k L
    have e2 : (antiPairTermRight f k R).propMom 7 L = (Term.base k R).propMom 7 L := by
      simp only [Term.propMom, momProj, addPair, kGluonsExcept, onShellHard]
      split_ifs with hc
      · exact absurd hc (by simp)
      · rfl
    rw [e2]
    simp only [Term.propMom, Term.base, MomSub.id_apply]
    apply lineMomentum_of_neg
    · intro j
      exact congrFun (R.pair_loop (4 : Fin 8)) j
    · exact R.pair_q (4 : Fin 8)
  have h4 : ∀ L, (antiPairTermRight f k R).factorTerm.propMom 7 L =
      lcNeg (lineMomentum R k.q 4 L) := by
    intro L
    rw [show (antiPairTermRight f k R).factorTerm = antiPairTermRight f (factorKin k) R from rfl, h4k]
    simp [lineMomentum, lcZsmul, Q5, Q3, hq2]
  have hP2 : ∀ L, (antiPairTermRight f k R).factorTerm.propMom 2 L =
      lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
    fun L => propMom_two_antiPairTermRight f (factorKin k) R L
  have hqF : (factorKin k).q.perp = 0 := rfl
  have hasm := lineMomentum_assembleD_of_oneCut (antiPairTermRight f k R) 2 j0 (hj · j0)
    (cut_data_antiCtQuark f).2.2.2 (by rw [hr]; exact hne)
    (by rw [hr]; exact (eikCoord_antiCtHandbags f).2.2.2 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom]
  rw [← hasm, h4]
  unfold hardMap
  simp only [hardPlus_antiPairTermRight f k R j0, hi, cutReps_get_of_oneCut 2
    (cut_data_antiCtQuark f).2.2.2, hP2, propMom_two_antiPairTermRight, plusCoeff_antiPairTermRight]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiCtQuarkRight f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  apply congrArg lcNeg
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hs, Function.update_self, LC.mk.injEq, C5 j0,
    C3 j0, Q5, Q3, hq2, hq, hqF]
  rcases ha with h | h <;> simp [h]

/-- **[R.15a.3.p2m.h135]** The projected cancellation with the slice conditions discharged. -/
theorem partner_sum_projected_anti_right_of_integrable {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    {x Q : ℝ} (μ : ℝ) (ε : ℂ) (hx : 0 < x) (hQ : Q ≠ 0)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    {R : MomentumRouting (antiCtQuarkRight f)} (hR : routing (antiCtQuarkRight f) = some R)
    {R' : MomentumRouting (antiCtCurrentRight f)} (hR' : routing (antiCtCurrentRight f) = some R')
    (hi : Integrable (fun ℓ' => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base (disKin th ct T i x Q μ) R'))))) false 0 0 ℓ' 0 ε)) :
    ((labellings (antiCtCurrentRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0})
          (disExpr th ct T (antiCtCurrentRight f) i x Q μ)) ε +
      ((labellings (antiCtQuarkRight f)).card : ℂ) *
        evalD D (Finsupp.linearCombination ℂ (approxTerm {0, 3})
          (disExpr th ct T (antiCtQuarkRight f) i x Q μ)) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  have hne : R.loopCoeff 2 j0 ≠ 0 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkRight f R j0)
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
  have hm : Measurable fun ℓ : LoopMomenta (antiCtQuarkRight f) => lfMom R q 2 ℓ := by
    rw [show (fun ℓ : LoopMomenta (antiCtQuarkRight f) => lfMom R q 2 ℓ) = fun ℓ =>
      (R.loopCoeff 2 j0 : ℝ) • ℓ j0 + (R.qCoeff 2 : ℝ) • (q.plus, q.perp) from
        funext (lfMom_eq R q 2 j0 (hj · j0))]
    fun_prop
  refine partner_sum_projected_anti_right_of D ct T f i x Q μ ε hw hR hR' j0 j0' hi ?_ ?_
  · simp only [projLeg_hardMap_antiPairTermRight f _ R hR hqT, dot_lcNeg_self]
    exact (measurable_projLeg_sq q (-(factorKin (disKin th ct T i x Q μ)).q.plus)).comp hm
  · simp only [projLeg_hardMap_antiPairTermRight f _ R hR hqT, dot_lcNeg_self]
    exact ae_projLeg_sq_ne_zero R q hqT hqm (-(factorKin (disKin th ct T i x Q μ)).q.plus) hc0 2 j0 (hj · j0) hne

end CtGraphs

end DISFact
