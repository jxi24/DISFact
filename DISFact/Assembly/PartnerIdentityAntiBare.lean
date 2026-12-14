import DISFact.Assembly.PartnerIdentityAntiLift
import DISFact.Assembly.PartnerIdentityIntegrable

/-!
# Bare antiquark handbag limits (B63)
-/

namespace DISFact

open GE MeasureTheory Filter Topology
open scoped ENNReal

namespace CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h98]** Loop coefficients of [R.15a.3.c10] agree up to sign
(via the dual-field routing [R.15a.3.p2m]). -/
theorem loopCoeff_pm_antiCtCurrentLeft (f : Fin nf) (R : MomentumRouting (antiCtCurrentLeft f))
    (j : Fin (antiCtCurrentLeft f).g.loops) (h : Fin (antiCtCurrentLeft f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j :=
  loopCoeff_pm_ctCurrentLeft f (routingOfDualFields (ctCurrentLeft f) R) j h

/-- **[R.15a.3.p2m.h98]** Loop coefficients of [R.15a.3.c11] agree up to sign. -/
theorem loopCoeff_pm_antiCtCurrentRight (f : Fin nf) (R : MomentumRouting (antiCtCurrentRight f))
    (j : Fin (antiCtCurrentRight f).g.loops) (h : Fin (antiCtCurrentRight f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j :=
  loopCoeff_pm_ctCurrentRight f (routingOfDualFields (ctCurrentRight f) R) j h

/-- **[R.15a.3.p2m.h98]** Loop coefficients of [R.15a.3.c12] agree up to sign. -/
theorem loopCoeff_pm_antiCtQuarkLeft (f : Fin nf) (R : MomentumRouting (antiCtQuarkLeft f))
    (j : Fin (antiCtQuarkLeft f).g.loops) (h : Fin (antiCtQuarkLeft f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j :=
  loopCoeff_pm_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R) j h

/-- **[R.15a.3.p2m.h98]** Loop coefficients of [R.15a.3.c13] agree up to sign. -/
theorem loopCoeff_pm_antiCtQuarkRight (f : Fin nf) (R : MomentumRouting (antiCtQuarkRight f))
    (j : Fin (antiCtQuarkRight f).g.loops) (h : Fin (antiCtQuarkRight f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j :=
  loopCoeff_pm_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R) j h

/-- **[R.15a.3.p2m.h99]** The routing coefficients of [R.15a.3.c10] (as for its quark partner). -/
theorem coeff_antiCtCurrentLeft (f : Fin nf) (R : MomentumRouting (antiCtCurrentLeft f)) :
    (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) ∧ R.qCoeff 1 = -R.qCoeff 0 ∧
      (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ R.qCoeff 0 = R.qCoeff 2 + -1 :=
  coeff_ctCurrentLeft f (routingOfDualFields (ctCurrentLeft f) R)

/-- **[R.15a.3.p2m.h99]** The routing coefficients of [R.15a.3.c11] (as for its quark partner). -/
theorem coeff_antiCtCurrentRight (f : Fin nf) (R : MomentumRouting (antiCtCurrentRight f)) :
    (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) ∧ R.qCoeff 1 = -R.qCoeff 0 ∧
      (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ R.qCoeff 0 = R.qCoeff 2 + -1 :=
  coeff_ctCurrentRight f (routingOfDualFields (ctCurrentRight f) R)

/-- **[R.15a.3.p2m.h94]** No antiquark counterterm handbag has an eikonal-cut loop. -/
theorem eikCoord_antiCtHandbags (f : Fin nf) :
    (∀ (R : MomentumRouting (antiCtCurrentLeft f)) j, eikCoord R j = false) ∧
    (∀ (R : MomentumRouting (antiCtCurrentRight f)) j, eikCoord R j = false) ∧
    (∀ (R : MomentumRouting (antiCtQuarkLeft f)) j, eikCoord R j = false) ∧
    (∀ (R : MomentumRouting (antiCtQuarkRight f)) j, eikCoord R j = false) := by
  refine ⟨fun R j => ?_, fun R j => ?_, fun R j => ?_, fun R j => ?_⟩ <;>
  · unfold eikCoord
    generalize R.coord j = h
    fin_cases h <;> simp [FieldKind.dual]

/-- **[R.15a.3.p2m.h70]** Reversing the momentum leaves the counterterm ratio unchanged. -/
theorem selfRatio_neg_momentum (b : Bool) (m : LC) (η : ℝ) :
    selfRatio b (lcNeg m) η = selfRatio b m η := by
  simp [selfRatio, lcNeg, LC.dot]

/-- **[R.15a.3.p2m.h62]** The bare antiquark partners at matched physical cut momentum. -/
theorem termEvalDAt_antiCtQuarkLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (R' : MomentumRouting (antiCtCurrentLeft f))
    (ℓ : LoopMomenta (antiCtQuarkLeft f)) (ℓ' : LoopMomenta (antiCtCurrentLeft f))
    (hcut : lfMom R k.q 2 ℓ = lfMom R' k.q 2 ℓ') (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true (legMom k.q (lfMom R' k.q 2 ℓ')) η) *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨Q1, Q2, Q3, Q4, Q5, Q6⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  obtain ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentLeft f (routingOfDualFields (ctCurrentLeft f) R')
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R) j0)
    change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at Q3
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentLeft f (routingOfDualFields (ctCurrentLeft f) R') j0')
    change (∀ j, R'.loopCoeff 0 j = R'.loopCoeff 2 j) at C3
    rwa [C3] at this
  have mQ := handbag_moms k R 2 0 1 j0 (hj · j0) (cut_data_antiCtQuark f).2.2.1 haQ
    ((eikCoord_antiCtHandbags f).2.2.1 R j0) Q1 Q2 Q3 Q4 ℓ
  have mC := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.1 haC
    ((eikCoord_antiCtHandbags f).1 R' j0') C1 C2 C3 C4 ℓ'
  rw [hcut] at mQ
  have hnegL : ∀ j, R.loopCoeff 3 j = -R.loopCoeff 6 j := by
    intro j
    exact congrFun (R.pair_loop (6 : Fin 8)) j
  have hnegQ : R.qCoeff 3 = -R.qCoeff 6 := R.pair_q (6 : Fin 8)
  have hm : (Term.base k R).propMom 3 (assembleD (Term.base k R) 0 0 ℓ 0) =
      lcNeg (legMom k.q (lfMom R' k.q 2 ℓ')) := by
    rw [legMom, ← mQ.2.1]
    simp only [Term.propMom, Term.vertexMom, Term.base, MomSub.id_apply]
    rw [lineMomentum_of_neg R k.q 3 6 hnegL hnegQ]
    rw [lineMomentum_congr R k.q 6 0 Q5 Q6]
  have hL : (antiCtQuarkLeft f).g.loops = (antiCtCurrentLeft f).g.loops := by
    simp [FGraph.loops]
  have hcf : (lineMomentum R k.q 2 (fullOf ℓ 0)).plus =
      (lineMomentum R' k.q 2 (fullOf ℓ' 0)).plus := congrArg Prod.fst hcut
  have hpre := preIntegrandD_antiCtQuarkLeft_eq f k hk R R'
    ⟨0, assembleD (Term.base k R) 0 0 ℓ 0, 0, true⟩ ⟨0, assembleD (Term.base k R') 0 0 ℓ' 0, 0, true⟩
    rfl rfl (mQ.2.1.trans mC.2.1.symm) (mQ.2.2.trans mC.2.2.symm) (mQ.1.trans mC.1.symm) η
    (4 - 2 * ε)
  rw [termEvalDAt_base_of_oneCut k R 2 j0 (hj · j0) (cut_data_antiCtQuark f).2.2.1 haQ
      ((eikCoord_antiCtHandbags f).2.2.1 R j0) ℓ η ε,
    termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.1 haC
      ((eikCoord_antiCtHandbags f).1 R' j0') ℓ' η ε,
    hpre]
  simp only [hm, selfRatio_neg_momentum, hL, hcf]
  ring

/-- **[R.15a.3.p2m.h64]** The bare antiquark ratio after the affine loop change of variables. -/
theorem integral_termEvalDAt_antiCtQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (R' : MomentumRouting (antiCtCurrentLeft f)) (η : ℝ)
    (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        ∫ ℓ', -selfRatio true (legMom k.q (lfMom R' k.q 2 ℓ')) η *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε ∂pinMeasure (pinPlus (Term.base k R')) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, Q3, -⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentLeft f (routingOfDualFields (ctCurrentLeft f) R')
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R) j0)
    change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at Q3
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentLeft f (routingOfDualFields (ctCurrentLeft f) R') j0')
    change (∀ j, R'.loopCoeff 0 j = R'.loopCoeff 2 j) at C3
    rwa [C3] at this
  have hs : ((R'.loopCoeff 2 j0' * R.loopCoeff 2 j0 : ℤ) : ℝ) = 1 ∨
      ((R'.loopCoeff 2 j0' * R.loopCoeff 2 j0 : ℤ) : ℝ) = -1 := by
    rcases haQ with h | h <;> rcases haC with h' | h' <;> simp [h, h']
  have key : ∀ ℓ, lfMom R k.q 2 ℓ = lfMom R' k.q 2 (fun _ =>
      ((R'.loopCoeff 2 j0' * R.loopCoeff 2 j0 : ℤ) : ℝ) • ℓ j0 +
        ((R'.loopCoeff 2 j0' * (R.qCoeff 2 - R'.qCoeff 2) : ℤ) : ℝ) • (k.q.plus, k.q.perp)) := by
    intro ℓ
    rw [lfMom_eq R k.q 2 j0 (hj · j0), lfMom_eq R' k.q 2 j0' (hj' · j0')]
    rcases haQ with h | h <;> rcases haC with h' | h' <;> simp only [h, h'] <;> push_cast <;>
      module
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk),
    ← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun ℓ =>
    (termEvalDAt_antiCtQuarkLeft_eq f k hk R R' ℓ _ (key ℓ) η ε).trans (mul_assoc _ _ _))).trans ?_
  exact integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' =>
    (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
      (-selfRatio true (legMom k.q (lfMom R' k.q 2 ℓ')) η *
        termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)) _ hs _

/-- **[R.15a.3.p2m.h66]** The bare current-counterterm value is independent of the propagator regulator. -/
theorem termEvalDAt_antiCtCurrentLeft_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentLeft f)) (ℓ : LoopMomenta (antiCtCurrentLeft f)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε = termEvalDAt (Term.base k R) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_antiCtCurrentLeft f k hk R H hH η d,
      preIntegrandD_antiCtCurrentLeft f k hk R H hH η' d])
    false 0 ℓ η 0 ε

/-- **[R.15a.3.p2m.h68]** The bare antiquark ratio tends to the negative labelling ratio under the loop integral. -/
theorem tendsto_integral_antiCtQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (R' : MomentumRouting (antiCtCurrentLeft f)) (ε : ℂ)
    (hi : Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))))
    (hg : Measurable fun ℓ' : LoopMomenta (antiCtCurrentLeft f) =>
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')))
    (h0 : ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base k R')),
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')) ≠ 0) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) (𝓝[>] 0)
      (𝓝 ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        -∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
          ∂pinMeasure (pinPlus (Term.base k R')))) := by
  have L := tendsto_const_mul_integral_neg_selfRatio
    ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)) true
    (fun ℓ' => legMom k.q (lfMom R' k.q 2 ℓ'))
    (fun ℓ' η => termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)
    (fun ℓ' η => termEvalDAt_antiCtCurrentLeft_eta f k hk R' ℓ' η ε) hi hg h0
  exact L.congr' (Eventually.of_forall fun η =>
    (integral_termEvalDAt_antiCtQuarkLeft f k hk R R' η ε).symm)

/-- **[R.15a.3.p2m.h63]** The bare antiquark partners at matched physical cut momentum. -/
theorem termEvalDAt_antiCtQuarkRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (R' : MomentumRouting (antiCtCurrentRight f))
    (ℓ : LoopMomenta (antiCtQuarkRight f)) (ℓ' : LoopMomenta (antiCtCurrentRight f))
    (hcut : lfMom R k.q 2 ℓ = lfMom R' k.q 2 ℓ') (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false (legMom k.q (lfMom R' k.q 2 ℓ')) η) *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨Q1, Q2, Q3, Q4, Q5, Q6⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  obtain ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentRight f (routingOfDualFields (ctCurrentRight f) R')
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R) j0)
    change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at Q3
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentRight f (routingOfDualFields (ctCurrentRight f) R') j0')
    change (∀ j, R'.loopCoeff 0 j = R'.loopCoeff 2 j) at C3
    rwa [C3] at this
  have mQ := handbag_moms k R 2 0 1 j0 (hj · j0) (cut_data_antiCtQuark f).2.2.2 haQ
    ((eikCoord_antiCtHandbags f).2.2.2 R j0) Q1 Q2 Q3 Q4 ℓ
  have mC := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.2 haC
    ((eikCoord_antiCtHandbags f).2.1 R' j0') C1 C2 C3 C4 ℓ'
  rw [hcut] at mQ
  have hnegL : ∀ j, R.loopCoeff 7 j = -R.loopCoeff 4 j := by
    intro j
    exact congrFun (R.pair_loop (4 : Fin 8)) j
  have hnegQ : R.qCoeff 7 = -R.qCoeff 4 := R.pair_q (4 : Fin 8)
  have hm : (Term.base k R).propMom 7 (assembleD (Term.base k R) 0 0 ℓ 0) =
      lcNeg (legMom k.q (lfMom R' k.q 2 ℓ')) := by
    rw [legMom, ← mQ.2.1]
    simp only [Term.propMom, Term.vertexMom, Term.base, MomSub.id_apply]
    rw [lineMomentum_of_neg R k.q 7 4 hnegL hnegQ]
    rw [lineMomentum_congr R k.q 4 0 Q5 Q6]
  have hL : (antiCtQuarkRight f).g.loops = (antiCtCurrentRight f).g.loops := by
    simp [FGraph.loops]
  have hcf : (lineMomentum R k.q 2 (fullOf ℓ 0)).plus =
      (lineMomentum R' k.q 2 (fullOf ℓ' 0)).plus := congrArg Prod.fst hcut
  have hpre := preIntegrandD_antiCtQuarkRight_eq f k hk R R'
    ⟨0, assembleD (Term.base k R) 0 0 ℓ 0, 0, true⟩ ⟨0, assembleD (Term.base k R') 0 0 ℓ' 0, 0, true⟩
    rfl rfl (mQ.2.1.trans mC.2.1.symm) (mQ.2.2.trans mC.2.2.symm) (mQ.1.trans mC.1.symm) η
    (4 - 2 * ε)
  rw [termEvalDAt_base_of_oneCut k R 2 j0 (hj · j0) (cut_data_antiCtQuark f).2.2.2 haQ
      ((eikCoord_antiCtHandbags f).2.2.2 R j0) ℓ η ε,
    termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.2 haC
      ((eikCoord_antiCtHandbags f).2.1 R' j0') ℓ' η ε,
    hpre]
  simp only [hm, selfRatio_neg_momentum, hL, hcf]
  ring

/-- **[R.15a.3.p2m.h65]** The bare antiquark ratio after the affine loop change of variables. -/
theorem integral_termEvalDAt_antiCtQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (R' : MomentumRouting (antiCtCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        ∫ ℓ', -selfRatio false (legMom k.q (lfMom R' k.q 2 ℓ')) η *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε ∂pinMeasure (pinPlus (Term.base k R')) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, Q3, -⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentRight f (routingOfDualFields (ctCurrentRight f) R')
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R) j0)
    change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at Q3
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentRight f (routingOfDualFields (ctCurrentRight f) R') j0')
    change (∀ j, R'.loopCoeff 0 j = R'.loopCoeff 2 j) at C3
    rwa [C3] at this
  have hs : ((R'.loopCoeff 2 j0' * R.loopCoeff 2 j0 : ℤ) : ℝ) = 1 ∨
      ((R'.loopCoeff 2 j0' * R.loopCoeff 2 j0 : ℤ) : ℝ) = -1 := by
    rcases haQ with h | h <;> rcases haC with h' | h' <;> simp [h, h']
  have key : ∀ ℓ, lfMom R k.q 2 ℓ = lfMom R' k.q 2 (fun _ =>
      ((R'.loopCoeff 2 j0' * R.loopCoeff 2 j0 : ℤ) : ℝ) • ℓ j0 +
        ((R'.loopCoeff 2 j0' * (R.qCoeff 2 - R'.qCoeff 2) : ℤ) : ℝ) • (k.q.plus, k.q.perp)) := by
    intro ℓ
    rw [lfMom_eq R k.q 2 j0 (hj · j0), lfMom_eq R' k.q 2 j0' (hj' · j0')]
    rcases haQ with h | h <;> rcases haC with h' | h' <;> simp only [h, h'] <;> push_cast <;>
      module
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk), pinMeasure_of_none _ (pinPlus_dis _ hk),
    ← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun ℓ =>
    (termEvalDAt_antiCtQuarkRight_eq f k hk R R' ℓ _ (key ℓ) η ε).trans (mul_assoc _ _ _))).trans ?_
  exact integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' =>
    (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
      (-selfRatio false (legMom k.q (lfMom R' k.q 2 ℓ')) η *
        termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)) _ hs _

/-- **[R.15a.3.p2m.h67]** The bare current-counterterm value is independent of the propagator regulator. -/
theorem termEvalDAt_antiCtCurrentRight_eta (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtCurrentRight f)) (ℓ : LoopMomenta (antiCtCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε = termEvalDAt (Term.base k R) false 0 0 ℓ 0 ε :=
  termEvalDAt_eta_indep _ 0 (fun H hH η η' d => by
    rw [preIntegrandD_antiCtCurrentRight f k hk R H hH η d,
      preIntegrandD_antiCtCurrentRight f k hk R H hH η' d])
    false 0 ℓ η 0 ε

/-- **[R.15a.3.p2m.h69]** The bare antiquark ratio tends to the negative labelling ratio under the loop integral. -/
theorem tendsto_integral_antiCtQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (R' : MomentumRouting (antiCtCurrentRight f)) (ε : ℂ)
    (hi : Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))))
    (hg : Measurable fun ℓ' : LoopMomenta (antiCtCurrentRight f) =>
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')))
    (h0 : ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base k R')),
      LC.dot (legMom k.q (lfMom R' k.q 2 ℓ')) (legMom k.q (lfMom R' k.q 2 ℓ')) ≠ 0) :
    Tendsto (fun η : ℝ => ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε
        ∂pinMeasure (pinPlus (Term.base k R))) (𝓝[>] 0)
      (𝓝 ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        -∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
          ∂pinMeasure (pinPlus (Term.base k R')))) := by
  have L := tendsto_const_mul_integral_neg_selfRatio
    ((Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8)) false
    (fun ℓ' => legMom k.q (lfMom R' k.q 2 ℓ'))
    (fun ℓ' η => termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)
    (fun ℓ' η => termEvalDAt_antiCtCurrentRight_eta f k hk R' ℓ' η ε) hi hg h0
  exact L.congr' (Eventually.of_forall fun η =>
    (integral_termEvalDAt_antiCtQuarkRight f k hk R R' η ε).symm)

/-- **[R.15a.3.p2m.h95]** The antiquark counterterms carry the same coefficients as their quark-flow counterparts. -/
theorem ctCoeff_antiCtHandbags (f : Fin nf) (ε : ℂ) :
    (∀ t : Term (antiCtCurrentLeft f), ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : Term (antiCtCurrentRight f), ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : Term (antiCtQuarkLeft f), ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : Term (antiCtQuarkRight f), ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact (ctCoeff_single t 1 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (ctCoeff_single t 2 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (ctCoeff_single t 3 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (ctCoeff_single t 3 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1

/-- **[R.15a.3.p2m.h96]** The bare antiquark Born contraction with the cut Jacobian. -/
noncomputable def antiCtCurrentVal (k : Kin nf) (f : Fin nf) (d : ℂ) (p : LF.Momentum) : ℂ :=
  (LF.cutFactor p.1 : ℂ) * ∑ x : Fin 3 × Fin 4 × Fin 4,
    antiHandbagAmp k f (legMom k.q p) (legMom k.q p) x *
      (((k.charge f : ℂ) ^ 2) • handbagMat k d (LF.onShell p)) x.2.1 x.2.2

/-- **[R.15a.3.p2m.h97]** The bare antiquark cut contraction is integrable by [H3]. -/
theorem integrable_antiCtCurrentVal (k : Kin nf) (hT : k.T.CollinearScaling) (f : Fin nf) (d : ℂ)
    (hA : k.q.plus < 0) (hqT : k.q.perp = 0) : Integrable (antiCtCurrentVal k f d) := by
  choose φ hφ using (fun x : Fin 3 × Fin 4 × Fin 4 =>
    exists_handbagMat_entry k f d x.2.1 x.2.2)
  show Integrable fun p => antiCtCurrentVal k f d p
  simp only [antiCtCurrentVal, antiHandbagAmp, hφ]
  exact integrable_target_handbag_cut k hT (.antiquark f) (.quark f)
    (fun x => Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim))
    (fun x => Fin.cons x.1 (Fin.cons x.1 finZeroElim)) φ hA hqT

/-- **[R.15a.3.p2m.h84]** The left antiquark current counterterm has no on-shell insertion. -/
theorem onShellInsertion_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentLeft f)) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut, FieldKind.dual] at H

/-- **[R.15a.3.p2m.h85]** The left antiquark quark counterterm has no on-shell insertion. -/
theorem onShellInsertion_antiCtQuarkLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkLeft f)) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut, FieldKind.dual] at H
  all_goals
    obtain ⟨h', H⟩ := H
    have j0 : Fin (antiCtQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
    have hnz := loopCoeff_ne_zero_of_pm R j0 0 (loopCoeff_pm_antiCtQuarkLeft f R j0)
    have hpm := loopCoeff_pm_antiCtQuarkLeft f R j0 2
    have el := congrFun (R.cons_loop 1) j0
    have eq := R.cons_q 1
    have p2 := congrFun (R.pair_loop 2) j0
    have q2 := R.pair_q 2
    have pu := congrFun (R.pair_loop 3) j0
    have qu := R.pair_q 3
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at el eq p2 q2 pu qu
    try simp at hpm
    fin_cases h' <;> (try simp [Term.base, FieldKind.dual] at H)
    all_goals
      rcases H with ⟨hl, hq⟩ | ⟨hl, hq⟩ <;> have := hl j0 <;> omega

/-- **[R.15a.3.p2m.h88]** Integrability of the bare left antiquark current term. -/
theorem integrable_termEvalDAt_antiCtCurrentLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (hA : k.q.plus < 0) (hqT : k.q.perp = 0)
    (R' : MomentumRouting (antiCtCurrentLeft f)) (ε : ℂ) :
    Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))) := by
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0' : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨C1, C2, C3, C4⟩ := coeff_antiCtCurrentLeft f R'
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_antiCtCurrentLeft f R' j0')
    change (∀ j, R'.loopCoeff 0 j = R'.loopCoeff 2 j) at C3
    rwa [C3] at this
  have hval : ∀ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentLeft f).g.loops))⁻¹ *
        (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) *
        antiCtCurrentVal k f (4 - 2 * ε) (lfMom R' k.q 2 ℓ') := by
    intro ℓ'
    obtain ⟨m1, m2, m3⟩ := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.1 haC
      ((eikCoord_antiCtHandbags f).1 R' j0') C1 C2 C3 C4 ℓ'
    rw [termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.1 haC
      ((eikCoord_antiCtHandbags f).1 R' j0') ℓ' 0 ε, preIntegrandD_antiCtCurrentLeft f k hk R' _ rfl]
    dsimp only
    rw [m1, m2, m3, lcNeg_lcNeg_eq]
    simp only [antiCtCurrentVal, legMom, lfMom]
    ring
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk)]
  simp_rw [hval, lfMom_eq R' k.q 2 j0' (hj' · j0')]
  refine Integrable.const_mul ?_ _
  exact integrable_comp_affine_loop j0' (hj' · j0') _ (integrable_antiCtCurrentVal k hT f _ hA hqT)
    (by rcases haC with h | h <;> simp [h]) _

/-- **[R.15a.3.p2m.h90]** The bare left antiquark cancellation under the integrability and regulator-limit hypotheses. -/
theorem partner_sum_bare_anti_left_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hi : ∀ R' : MomentumRouting (antiCtCurrentLeft f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R'))))
    (hg : ∀ R' : MomentumRouting (antiCtCurrentLeft f), Measurable fun ℓ' =>
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')))
    (h0 : ∀ R' : MomentumRouting (antiCtCurrentLeft f),
      ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')),
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')) ≠ 0) :
    ((labellings (antiCtCurrentLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtCurrentLeft f) i x Q μ) ε +
      ((labellings (antiCtQuarkLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtQuarkLeft f) i x Q μ) ε = 0 := by
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  obtain ⟨R', hR', hS'⟩ := routing_antiCtCurrentLeft f
  obtain ⟨R, hR, hS⟩ := routing_antiCtQuarkLeft f
  have hO' : ∀ t : Term (antiCtCurrentLeft f), t.route = R' → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_antiCtCurrentLeft f t.kin R'
  have hO : ∀ t : Term (antiCtQuarkLeft f), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_antiCtQuarkLeft f t.kin R
  have hu' : uvSubsOf R' = [] := uvSubsOf_eq_nil_of_target R' 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R' j 0 (loopCoeff_pm_antiCtCurrentLeft f R' j))
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtQuarkLeft f R j))
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR' hS' hO' ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, hu, hu', base_with_uvSub_nil,
    base_with_uvSub_nil]
  set C := ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
    ∂pinMeasure (pinPlus (Term.base k R')) with hCdef
  have hC : limUnder (𝓝[>] (0 : ℝ))
      (fun η : ℝ => ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' η ε
      ∂pinMeasure (pinPlus (Term.base k R'))) = C := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_antiCtCurrentLeft_eta f k hk R' ℓ' η ε).symm)
  have hQ := (tendsto_integral_antiCtQuarkLeft f k hk R R' ε (hi R') (hg R') (h0 R')).limUnder_eq
  rw [hC, hQ, (ctCoeff_antiCtHandbags f ε).1, (ctCoeff_antiCtHandbags f ε).2.2.1]
  have hw' : (Term.base k R').kin.ct (.ctCurrent f 1) ε = (Term.base k R).kin.ct (.ctQuark f 1) ε :=
    hw
  have hcf : (antiCtCurrentLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentLeft f) =
      (antiCtQuarkLeft f).g.gPower - 2 * ctOrderSum (Γ := antiCtQuarkLeft f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (antiCtCurrentLeft f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    (card_labellings_antiCt f).1
  have c2 : (labellings (antiCtQuarkLeft f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    (card_labellings_antiCt f).2.2.1
  rw [hw', hcf, c1, c2]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

/-- **[R.15a.3.p2m.h92]** The bare left antiquark cancellation with the slice conditions discharged. -/
theorem partner_sum_bare_anti_left_of_integrable {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hm : (disKin th ct T i x Q μ).q.minus ≠ 0)
    (hi : ∀ R' : MomentumRouting (antiCtCurrentLeft f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')))) :
    ((labellings (antiCtCurrentLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtCurrentLeft f) i x Q μ) ε +
      ((labellings (antiCtQuarkLeft f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtQuarkLeft f) i x Q μ) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hc : ∀ R' : MomentumRouting (antiCtCurrentLeft f), R'.loopCoeff 2 j0 ≠ 0 := by
    intro R'
    have hnz := loopCoeff_ne_zero_of_pm R' j0 0 (loopCoeff_pm_antiCtCurrentLeft f R' j0)
    rcases loopCoeff_pm_antiCtCurrentLeft f R' j0 2 with e | e <;> rw [e]
    · exact hnz
    · exact neg_ne_zero.mpr hnz
  refine partner_sum_bare_anti_left_of D ct T f i x Q μ ε hw hi
    (fun R' => measurable_legMom_sq_lfMom R' _ 2 j0 (hj · j0)) (fun R' => ?_)
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  exact ae_legMom_sq_ne_zero R' _ rfl hm 2 j0 (hj · j0) (hc R')

/-- **[R.15a.3.p2m.h86]** The right antiquark current counterterm has no on-shell insertion. -/
theorem onShellInsertion_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentRight f)) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut, FieldKind.dual] at H

/-- **[R.15a.3.p2m.h87]** The right antiquark quark counterterm has no on-shell insertion. -/
theorem onShellInsertion_antiCtQuarkRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkRight f)) : onShellInsertion (Term.base k R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at H
  obtain ⟨h, H⟩ := H
  fin_cases h <;> simp [Canon.isCut, FieldKind.dual] at H
  all_goals
    obtain ⟨h', H⟩ := H
    have j0 : Fin (antiCtQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
    have hnz := loopCoeff_ne_zero_of_pm R j0 0 (loopCoeff_pm_antiCtQuarkRight f R j0)
    have hpm := loopCoeff_pm_antiCtQuarkRight f R j0 2
    have el := congrFun (R.cons_loop 2) j0
    have eq := R.cons_q 2
    have p2 := congrFun (R.pair_loop 2) j0
    have q2 := R.pair_q 2
    have pu := congrFun (R.pair_loop 4) j0
    have qu := R.pair_q 4
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at el eq p2 q2 pu qu
    try simp at hpm
    fin_cases h' <;> (try simp [Term.base, FieldKind.dual] at H)
    all_goals
      rcases H with ⟨hl, hq⟩ | ⟨hl, hq⟩ <;> have := hl j0 <;> omega

/-- **[R.15a.3.p2m.h89]** Integrability of the bare right antiquark current term. -/
theorem integrable_termEvalDAt_antiCtCurrentRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (hA : k.q.plus < 0) (hqT : k.q.perp = 0)
    (R' : MomentumRouting (antiCtCurrentRight f)) (ε : ℂ) :
    Integrable (fun ℓ' => termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε)
      (pinMeasure (pinPlus (Term.base k R'))) := by
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0' : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨C1, C2, C3, C4⟩ := coeff_antiCtCurrentRight f R'
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_antiCtCurrentRight f R' j0')
    change (∀ j, R'.loopCoeff 0 j = R'.loopCoeff 2 j) at C3
    rwa [C3] at this
  have hval : ∀ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentRight f).g.loops))⁻¹ *
        (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) *
        antiCtCurrentVal k f (4 - 2 * ε) (lfMom R' k.q 2 ℓ') := by
    intro ℓ'
    obtain ⟨m1, m2, m3⟩ := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.2 haC
      ((eikCoord_antiCtHandbags f).2.1 R' j0') C1 C2 C3 C4 ℓ'
    rw [termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cut_data_antiCtCurrent f).2.2.2 haC
      ((eikCoord_antiCtHandbags f).2.1 R' j0') ℓ' 0 ε, preIntegrandD_antiCtCurrentRight f k hk R' _ rfl]
    dsimp only
    rw [m1, m2, m3, lcNeg_lcNeg_eq]
    simp only [antiCtCurrentVal, legMom, lfMom]
    ring
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk)]
  simp_rw [hval, lfMom_eq R' k.q 2 j0' (hj' · j0')]
  refine Integrable.const_mul ?_ _
  exact integrable_comp_affine_loop j0' (hj' · j0') _ (integrable_antiCtCurrentVal k hT f _ hA hqT)
    (by rcases haC with h | h <;> simp [h]) _

/-- **[R.15a.3.p2m.h91]** The bare right antiquark cancellation under the integrability and regulator-limit hypotheses. -/
theorem partner_sum_bare_anti_right_of {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hi : ∀ R' : MomentumRouting (antiCtCurrentRight f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R'))))
    (hg : ∀ R' : MomentumRouting (antiCtCurrentRight f), Measurable fun ℓ' =>
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')))
    (h0 : ∀ R' : MomentumRouting (antiCtCurrentRight f),
      ∀ᵐ ℓ' ∂pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')),
      LC.dot (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ'))
        (legMom (disKin th ct T i x Q μ).q (lfMom R' (disKin th ct T i x Q μ).q 2 ℓ')) ≠ 0) :
    ((labellings (antiCtCurrentRight f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtCurrentRight f) i x Q μ) ε +
      ((labellings (antiCtQuarkRight f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtQuarkRight f) i x Q μ) ε = 0 := by
  set k := disKin th ct T i x Q μ with hkdef
  have hk : k.pdf = none := rfl
  obtain ⟨R', hR', hS'⟩ := routing_antiCtCurrentRight f
  obtain ⟨R, hR, hS⟩ := routing_antiCtQuarkRight f
  have hO' : ∀ t : Term (antiCtCurrentRight f), t.route = R' → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_antiCtCurrentRight f t.kin R'
  have hO : ∀ t : Term (antiCtQuarkRight f), t.route = R → onShellInsertion t = false := by
    intro t ht
    rw [onShellInsertion_eq_base, ht]
    exact onShellInsertion_antiCtQuarkRight f t.kin R
  have hu' : uvSubsOf R' = [] := uvSubsOf_eq_nil_of_target R' 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R' j 0 (loopCoeff_pm_antiCtCurrentRight f R' j))
  have hu : uvSubsOf R = [] := uvSubsOf_eq_nil_of_target R 0 rfl (by simp [Fin.lt_def])
    (fun j => loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtQuarkRight f R j))
  rw [evalD_disExpr_of_tree D ct T i x Q μ hR' hS' hO' ε,
    evalD_disExpr_of_tree D ct T i x Q μ hR hS hO ε, hu, hu', base_with_uvSub_nil,
    base_with_uvSub_nil]
  set C := ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' 0 ε
    ∂pinMeasure (pinPlus (Term.base k R')) with hCdef
  have hC : limUnder (𝓝[>] (0 : ℝ))
      (fun η : ℝ => ∫ ℓ', termEvalDAt (Term.base k R') false 0 0 ℓ' η ε
      ∂pinMeasure (pinPlus (Term.base k R'))) = C := by
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' (Eventually.of_forall fun η => ?_))
    exact integral_congr_ae (ae_of_all _ fun ℓ' =>
      (termEvalDAt_antiCtCurrentRight_eta f k hk R' ℓ' η ε).symm)
  have hQ := (tendsto_integral_antiCtQuarkRight f k hk R R' ε (hi R') (hg R') (h0 R')).limUnder_eq
  rw [hC, hQ, (ctCoeff_antiCtHandbags f ε).2.1, (ctCoeff_antiCtHandbags f ε).2.2.2]
  have hw' : (Term.base k R').kin.ct (.ctCurrent f 1) ε = (Term.base k R).kin.ct (.ctQuark f 1) ε :=
    hw
  have hcf : (antiCtCurrentRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtCurrentRight f) =
      (antiCtQuarkRight f).g.gPower - 2 * ctOrderSum (Γ := antiCtQuarkRight f) := by
    simp [FGraph.gPower, ctOrderSum, Fin.sum_univ_succ, VertexKind.gPower, VertexKind.ctOrder]
  have c1 : (labellings (antiCtCurrentRight f)).card = Nat.factorial 3 * Nat.factorial 6 :=
    (card_labellings_antiCt f).2.1
  have c2 : (labellings (antiCtQuarkRight f)).card = Nat.factorial 4 * Nat.factorial 8 :=
    (card_labellings_antiCt f).2.2.2
  rw [hw', hcf, c1, c2]
  have h1 : (Nat.factorial 4 * Nat.factorial 8 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.factorial_pos 4) (Nat.factorial_pos 8)).ne'
  push_cast
  field_simp
  ring

/-- **[R.15a.3.p2m.h93]** The bare right antiquark cancellation with the slice conditions discharged. -/
theorem partner_sum_bare_anti_right_of_integrable {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hw : ct (.ctCurrent f 1) ε = ct (.ctQuark f 1) ε)
    (hm : (disKin th ct T i x Q μ).q.minus ≠ 0)
    (hi : ∀ R' : MomentumRouting (antiCtCurrentRight f),
      Integrable (fun ℓ' => termEvalDAt (Term.base (disKin th ct T i x Q μ) R') false 0 0 ℓ' 0 ε)
        (pinMeasure (pinPlus (Term.base (disKin th ct T i x Q μ) R')))) :
    ((labellings (antiCtCurrentRight f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtCurrentRight f) i x Q μ) ε +
      ((labellings (antiCtQuarkRight f)).card : ℂ) *
        evalD D (disExpr th ct T (antiCtQuarkRight f) i x Q μ) ε = 0 := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  have hc : ∀ R' : MomentumRouting (antiCtCurrentRight f), R'.loopCoeff 2 j0 ≠ 0 := by
    intro R'
    have hnz := loopCoeff_ne_zero_of_pm R' j0 0 (loopCoeff_pm_antiCtCurrentRight f R' j0)
    rcases loopCoeff_pm_antiCtCurrentRight f R' j0 2 with e | e <;> rw [e]
    · exact hnz
    · exact neg_ne_zero.mpr hnz
  refine partner_sum_bare_anti_right_of D ct T f i x Q μ ε hw hi
    (fun R' => measurable_legMom_sq_lfMom R' _ 2 j0 (hj · j0)) (fun R' => ?_)
  rw [pinMeasure_of_none _ (pinPlus_dis _ rfl)]
  exact ae_legMom_sq_ne_zero R' _ rfl hm 2 j0 (hj · j0) (hc R')

end CtGraphs

end DISFact
