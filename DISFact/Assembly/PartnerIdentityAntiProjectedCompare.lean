import DISFact.Assembly.PartnerIdentityAntiBare
import DISFact.Assembly.PartnerIdentityAntiProjected
import DISFact.Assembly.PartnerIdentityProjectedLimit

/-! # Pointwise comparison of the projected antiquark counterterm partners -/

namespace DISFact

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology
open scoped BigOperators

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h100a]** The single non-eikonal loop of a counterterm
handbag solves its hard cut when the cut line carries that loop. -/
private theorem targetLoop_antiHandbag {Γ : CutGraph nf} (k : Kin nf)
    (R : MomentumRouting Γ) (j : Fin Γ.g.loops) (hn : Γ.g.loops = 1)
    {c : Fin Γ.g.nH} (hc : cutReps (Γ := Γ) = [c]) (ha : R.loopCoeff c j ≠ 0)
    (he : eikCoord R j = false) : targetLoop (Term.base k R) = some j := by
  have hs := solveLoops_eq_of_oneCut (Term.base k R) c j
    (fun i => loop_eq_of_loops_one hn i j) hc ha he
  simp [targetLoop, hc, hs]

/-- **[R.15a.3.p2m.h100]** The target projection selects the single loop for the hard plus coordinate. -/
theorem hardPlus_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentLeft f)) (j : Fin (antiCtCurrentLeft f).g.loops) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).hardPlus = some j := by
  have hcoeff : R.loopCoeff 0 j = R.loopCoeff 2 j := (coeff_antiCtCurrentLeft f R).2.2.1 j
  have ha : R.loopCoeff 2 j ≠ 0 := by
    rw [← hcoeff]
    exact loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtCurrentLeft f R j)
  change targetLoop (Term.base k R) = some j
  exact targetLoop_antiHandbag k R j (by simp [FGraph.loops])
    (cut_data_antiCtCurrent f).2.2.1 ha ((eikCoord_antiCtHandbags f).1 R j)

/-- **[R.15a.3.p2m.h101]** The projected cut plus coefficient of the current counterterm. -/
theorem plusCoeff_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentLeft f)) (j : Fin (antiCtCurrentLeft f).g.loops) :
    plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) j 2 = R.loopCoeff 2 j :=
  plusCoeff_target_ctCurrentLeft f k (routingOfDualFields (ctCurrentLeft f) R) j

/-- **[R.15a.3.p2m.h102]** The hard cut line sees the collinear projection of the current-counterterm loop. -/
theorem propMom_two_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentLeft f))
    (L : FullLoop (antiCtCurrentLeft f)) :
    (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).propMom 2 L =
            lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
  propMom_two_target_ctCurrentLeft f k (routingOfDualFields (ctCurrentLeft f) R) L

/-- **[R.15a.3.p2m.h103]** The projected current-counterterm value at fixed light-front loop variables. -/
theorem termEvalDAt_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentLeft f)) (ℓ : LoopMomenta (antiCtCurrentLeft f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentLeft f).g.loops))⁻¹ *
        (((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) ⟨0, (hardMap (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1, 0,
              true⟩ η (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentLeft f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentLeft f R j0)
    rwa [C3] at this
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_antiCtCurrentLeft]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.1 ha
    ((eikCoord_antiCtHandbags f).1 R j0) (hardPlus_target_antiCtCurrentLeft f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2m.h104]** The extended projection selects the single loop for the hard plus coordinate. -/
theorem hardPlus_antiPairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkLeft f)) (j : Fin (antiCtQuarkLeft f).g.loops) :
    (antiPairTermLeft f k R).hardPlus = some j := by
  have hcoeff : R.loopCoeff 0 j = R.loopCoeff 2 j := (coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)).2.2.1 j
  have ha : R.loopCoeff 2 j ≠ 0 := by
    rw [← hcoeff]
    exact loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtQuarkLeft f R j)
  change targetLoop (Term.base k R) = some j
  exact targetLoop_antiHandbag k R j (by simp [FGraph.loops])
    (cut_data_antiCtQuark f).2.2.1 ha ((eikCoord_antiCtHandbags f).2.2.1 R j)

/-- **[R.15a.3.p2m.h105]** The projected cut plus coefficient of the quark counterterm. -/
theorem plusCoeff_antiPairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkLeft f)) (j : Fin (antiCtQuarkLeft f).g.loops) :
    plusCoeff (antiPairTermLeft f k R) j 2 = R.loopCoeff 2 j :=
  plusCoeff_pairTermLeft f k (routingOfDualFields (ctQuarkLeft f) R) j

/-- **[R.15a.3.p2m.h106]** The hard cut line sees the collinear projection of the quark-counterterm loop. -/
theorem propMom_two_antiPairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkLeft f))
    (L : FullLoop (antiCtQuarkLeft f)) :
    (antiPairTermLeft f k R).propMom 2 L = lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
  propMom_two_pairTermLeft f k (routingOfDualFields (ctQuarkLeft f) R) L

/-- **[R.15a.3.p2m.h107]** The projected quark-counterterm value at fixed light-front loop variables. -/
theorem termEvalDAt_antiPairTermLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkLeft f)) (ℓ : LoopMomenta (antiCtQuarkLeft f)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (antiPairTermLeft f k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtQuarkLeft f).g.loops))⁻¹ *
        (((hardMap (antiPairTermLeft f k R) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (antiPairTermLeft f k R)
            ⟨0, (hardMap (antiPairTermLeft f k R) 0 0 ℓ 0).1, 0, true⟩ η
            (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkLeft f R j0)
    change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
    rwa [C3] at this
  have hα : plusCoeff (antiPairTermLeft f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_antiPairTermLeft]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cut_data_antiCtQuark f).2.2.1 ha
    ((eikCoord_antiCtHandbags f).2.2.1 R j0) (hardPlus_antiPairTermLeft f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2m.h108]** The projected pre-integrands differ by the counterterm ratio and the labelling ratio. -/
theorem preIntegrandD_antiPairTermLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (R' : MomentumRouting (antiCtCurrentLeft f))
    (H : HardSplit (antiCtQuarkLeft f)) (H' : HardSplit (antiCtCurrentLeft f)) (hH : H.dir = 0)
    (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (antiPairTermLeft f k R).factorTerm.propMom 2 H.loops = (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))).factorTerm.propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (antiPairTermLeft f k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true ((antiPairTermLeft f k R).factorTerm.propMom 3 H.loops) η) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R'))))) H' η d := by
  rw [preIntegrandD_antiCtQuarkLeft_pair f k hk R H hH,
    preIntegrandD_antiCtCurrentLeft_target f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

/-- **[R.15a.3.p2m.h109]** The projected one-cut values at signed-equivalent loop variables. -/
theorem termEvalDAt_antiPairTermLeft_eq_sign (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkLeft f)) (R' : MomentumRouting (antiCtCurrentLeft f))
    (j0 : Fin (antiCtQuarkLeft f).g.loops) (j0' : Fin (antiCtCurrentLeft f).g.loops)
    (s : ℤ) (hss : s * s = 1)
    (hca : R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0') (hcq : R.qCoeff 2 = R'.qCoeff 2)
    (ℓ : LoopMomenta (antiCtQuarkLeft f)) (ℓ' : LoopMomenta (antiCtCurrentLeft f))
    (hℓ : ℓ j0 = (s : ℝ) • ℓ' j0')
    (η : ℝ) (ε : ℂ) :
    termEvalDAt (antiPairTermLeft f k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true ((antiPairTermLeft f k R).factorTerm.propMom 3
          (hardMap (antiPairTermLeft f k R) 0 0 ℓ 0).1) η) *
          termEvalDAt (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η
                  ε := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  obtain ⟨C1, Q1, C3, Q3, -, -⟩ := coeff_ctQuarkLeft f (routingOfDualFields (ctQuarkLeft f) R)
  change (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) at C1
  change R.qCoeff 1 = -R.qCoeff 0 at Q1
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  change R.qCoeff 0 = R.qCoeff 2 + -1 at Q3
  obtain ⟨C1', Q1', C3', Q3'⟩ := coeff_antiCtCurrentLeft f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkLeft f R j0)
    rwa [C3] at this
  have hr : (antiPairTermLeft f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hr' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).route = R' := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (antiPairTermLeft f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (antiPairTermLeft f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_antiPairTermLeft]
    rcases ha with h | h <;> simp [h]
  have hαe : plusCoeff (antiPairTermLeft f k R) j0 2 = s * plusCoeff (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) j0' 2 := by
    rw [plusCoeff_antiPairTermLeft, plusCoeff_target_antiCtCurrentLeft, hca]
    exact Int.cast_mul _ _
  have hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 →
      (antiPairTermLeft f k R).propMom 2 L = (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).propMom 2 L' := by
    intro L L' h1 h2
    rw [propMom_two_antiPairTermLeft, propMom_two_target_antiCtCurrentLeft]
    exact lineMomentum_congr_oneLoop_sign R R' k.q 2 2 j0 j0' (hj · j0) (hj' · j0') s hss hca
      hcq _ _
      (by simp [lcZsmul, h1, h2])
  obtain ⟨h2eq, hLeq⟩ := hardMap_congr_of_oneCut_sign (antiPairTermLeft f k R) (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 2 2 j0 j0'
    (hj · j0) (hj' · j0') (cut_data_antiCtQuark f).2.2.1 (cut_data_antiCtCurrent f).2.2.1
    (by rw [hr]; exact ha) (by rw [hr]; exact (eikCoord_antiCtHandbags f).2.2.1 R j0)
    (by rw [hr']; exact (eikCoord_antiCtHandbags f).1 R' j0')
    (hardPlus_antiPairTermLeft f k R j0) (hardPlus_target_antiCtCurrentLeft f k R' j0') s hss hα hαe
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
    (fun j => (⟨((hardMap (antiPairTermLeft f k R) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus,
            0, 0⟩ : LC)) (by simp [hLeq, lcZsmul])
  rw [termEvalDAt_antiPairTermLeft, termEvalDAt_target_antiCtCurrentLeft,
    preIntegrandD_antiPairTermLeft_eq f k hk R R' ⟨0, (hardMap (antiPairTermLeft f k R) 0 0 ℓ 0).1, 0,
      true⟩ ⟨0, (hardMap (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1, 0,
              true⟩ rfl rfl
      (by rw [hvb, hvb]; exact hm0) (by rw [hvb, hvb]; exact hm1)
      (by exact (propMom_two_antiPairTermLeft f (factorKin k) R _).trans (hcut.trans (propMom_two_target_antiCtCurrentLeft f (factorKin k) R' _).symm)),
    h2eq]
  have hpow : ((2 * Real.pi : ℂ) ^ (4 * (antiCtQuarkLeft f).g.loops))⁻¹ =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentLeft f).g.loops))⁻¹ := by
    simp [FGraph.loops]
  rw [hpow]
  ring

/-- **[R.15a.3.p2m.h110]** The target projection selects the single loop for the hard plus coordinate. -/
theorem hardPlus_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentRight f)) (j : Fin (antiCtCurrentRight f).g.loops) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).hardPlus = some j := by
  have hcoeff : R.loopCoeff 0 j = R.loopCoeff 2 j := (coeff_antiCtCurrentRight f R).2.2.1 j
  have ha : R.loopCoeff 2 j ≠ 0 := by
    rw [← hcoeff]
    exact loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtCurrentRight f R j)
  change targetLoop (Term.base k R) = some j
  exact targetLoop_antiHandbag k R j (by simp [FGraph.loops])
    (cut_data_antiCtCurrent f).2.2.2 ha ((eikCoord_antiCtHandbags f).2.1 R j)

/-- **[R.15a.3.p2m.h111]** The projected cut plus coefficient of the current counterterm. -/
theorem plusCoeff_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentRight f)) (j : Fin (antiCtCurrentRight f).g.loops) :
    plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) j 2 = R.loopCoeff 2 j :=
  plusCoeff_target_ctCurrentRight f k (routingOfDualFields (ctCurrentRight f) R) j

/-- **[R.15a.3.p2m.h112]** The hard cut line sees the collinear projection of the current-counterterm loop. -/
theorem propMom_two_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentRight f))
    (L : FullLoop (antiCtCurrentRight f)) :
    (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).propMom 2 L =
            lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
  propMom_two_target_ctCurrentRight f k (routingOfDualFields (ctCurrentRight f) R) L

/-- **[R.15a.3.p2m.h113]** The projected current-counterterm value at fixed light-front loop variables. -/
theorem termEvalDAt_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentRight f)) (ℓ : LoopMomenta (antiCtCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentRight f).g.loops))⁻¹ *
        (((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) ⟨0, (hardMap (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1, 0,
              true⟩ η (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentRight f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentRight f R j0)
    rwa [C3] at this
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_antiCtCurrentRight]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.2 ha
    ((eikCoord_antiCtHandbags f).2.1 R j0) (hardPlus_target_antiCtCurrentRight f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2m.h114]** The extended projection selects the single loop for the hard plus coordinate. -/
theorem hardPlus_antiPairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkRight f)) (j : Fin (antiCtQuarkRight f).g.loops) :
    (antiPairTermRight f k R).hardPlus = some j := by
  have hcoeff : R.loopCoeff 0 j = R.loopCoeff 2 j := (coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)).2.2.1 j
  have ha : R.loopCoeff 2 j ≠ 0 := by
    rw [← hcoeff]
    exact loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_antiCtQuarkRight f R j)
  change targetLoop (Term.base k R) = some j
  exact targetLoop_antiHandbag k R j (by simp [FGraph.loops])
    (cut_data_antiCtQuark f).2.2.2 ha ((eikCoord_antiCtHandbags f).2.2.2 R j)

/-- **[R.15a.3.p2m.h115]** The projected cut plus coefficient of the quark counterterm. -/
theorem plusCoeff_antiPairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkRight f)) (j : Fin (antiCtQuarkRight f).g.loops) :
    plusCoeff (antiPairTermRight f k R) j 2 = R.loopCoeff 2 j :=
  plusCoeff_pairTermRight f k (routingOfDualFields (ctQuarkRight f) R) j

/-- **[R.15a.3.p2m.h116]** The hard cut line sees the collinear projection of the quark-counterterm loop. -/
theorem propMom_two_antiPairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkRight f))
    (L : FullLoop (antiCtQuarkRight f)) :
    (antiPairTermRight f k R).propMom 2 L = lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) :=
  propMom_two_pairTermRight f k (routingOfDualFields (ctQuarkRight f) R) L

/-- **[R.15a.3.p2m.h117]** The projected quark-counterterm value at fixed light-front loop variables. -/
theorem termEvalDAt_antiPairTermRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtQuarkRight f)) (ℓ : LoopMomenta (antiCtQuarkRight f)) (η : ℝ) (ε : ℂ) :
    termEvalDAt (antiPairTermRight f k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtQuarkRight f).g.loops))⁻¹ *
        (((hardMap (antiPairTermRight f k R) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (antiPairTermRight f k R)
            ⟨0, (hardMap (antiPairTermRight f k R) 0 0 ℓ 0).1, 0, true⟩ η
            (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -, -, -⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkRight f R j0)
    change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
    rwa [C3] at this
  have hα : plusCoeff (antiPairTermRight f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_antiPairTermRight]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cut_data_antiCtQuark f).2.2.2 ha
    ((eikCoord_antiCtHandbags f).2.2.2 R j0) (hardPlus_antiPairTermRight f k R j0) hα ℓ η ε

/-- **[R.15a.3.p2m.h118]** The projected pre-integrands differ by the counterterm ratio and the labelling ratio. -/
theorem preIntegrandD_antiPairTermRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (R' : MomentumRouting (antiCtCurrentRight f))
    (H : HardSplit (antiCtQuarkRight f)) (H' : HardSplit (antiCtCurrentRight f)) (hH : H.dir = 0)
    (hH' : H'.dir = 0)
    (hm0 : (Term.base k R).vertexMom 0 H.loops = (Term.base k R').vertexMom 0 H'.loops)
    (hm1 : (Term.base k R).vertexMom 1 H.loops = (Term.base k R').vertexMom 1 H'.loops)
    (hcut : (antiPairTermRight f k R).factorTerm.propMom 2 H.loops = (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R'))))).factorTerm.propMom 2 H'.loops)
    (η : ℝ) (d : ℂ) :
    preIntegrandD (antiPairTermRight f k R) H η d =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false ((antiPairTermRight f k R).factorTerm.propMom 7 H.loops) η) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R'))))) H' η d := by
  rw [preIntegrandD_antiCtQuarkRight_pair f k hk R H hH,
    preIntegrandD_antiCtCurrentRight_target f k hk R' H' hH', hm0, hm1, hcut]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Nat.factorial, Nat.succ_eq_add_one]
  push_cast
  ring

/-- **[R.15a.3.p2m.h119]** The projected one-cut values at signed-equivalent loop variables. -/
theorem termEvalDAt_antiPairTermRight_eq_sign (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiCtQuarkRight f)) (R' : MomentumRouting (antiCtCurrentRight f))
    (j0 : Fin (antiCtQuarkRight f).g.loops) (j0' : Fin (antiCtCurrentRight f).g.loops)
    (s : ℤ) (hss : s * s = 1)
    (hca : R.loopCoeff 2 j0 = s * R'.loopCoeff 2 j0') (hcq : R.qCoeff 2 = R'.qCoeff 2)
    (ℓ : LoopMomenta (antiCtQuarkRight f)) (ℓ' : LoopMomenta (antiCtCurrentRight f))
    (hℓ : ℓ j0 = (s : ℝ) • ℓ' j0')
    (η : ℝ) (ε : ℂ) :
    termEvalDAt (antiPairTermRight f k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false ((antiPairTermRight f k R).factorTerm.propMom 7
          (hardMap (antiPairTermRight f k R) 0 0 ℓ 0).1) η) *
          termEvalDAt (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) false 0 0 ℓ' η
                  ε := by
  have hj := loop_eq_of_loops_one (Γ := antiCtQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  obtain ⟨C1, Q1, C3, Q3, -, -⟩ := coeff_ctQuarkRight f (routingOfDualFields (ctQuarkRight f) R)
  change (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) at C1
  change R.qCoeff 1 = -R.qCoeff 0 at Q1
  change (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) at C3
  change R.qCoeff 0 = R.qCoeff 2 + -1 at Q3
  obtain ⟨C1', Q1', C3', Q3'⟩ := coeff_antiCtCurrentRight f R'
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtQuarkRight f R j0)
    rwa [C3] at this
  have hr : (antiPairTermRight f k R).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hr' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).route = R' := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (antiPairTermRight f k R).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq' : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (antiPairTermRight f k R) j0 2 ≠ 0 := by
    rw [plusCoeff_antiPairTermRight]
    rcases ha with h | h <;> simp [h]
  have hαe : plusCoeff (antiPairTermRight f k R) j0 2 = s * plusCoeff (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) j0' 2 := by
    rw [plusCoeff_antiPairTermRight, plusCoeff_target_antiCtCurrentRight, hca]
    exact Int.cast_mul _ _
  have hp0 : ∀ L L', (L j0).plus = 0 → (L' j0').plus = 0 →
      (antiPairTermRight f k R).propMom 2 L = (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))).propMom 2 L' := by
    intro L L' h1 h2
    rw [propMom_two_antiPairTermRight, propMom_two_target_antiCtCurrentRight]
    exact lineMomentum_congr_oneLoop_sign R R' k.q 2 2 j0 j0' (hj · j0) (hj' · j0') s hss hca
      hcq _ _
      (by simp [lcZsmul, h1, h2])
  obtain ⟨h2eq, hLeq⟩ := hardMap_congr_of_oneCut_sign (antiPairTermRight f k R) (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 2 2 j0 j0'
    (hj · j0) (hj' · j0') (cut_data_antiCtQuark f).2.2.2 (cut_data_antiCtCurrent f).2.2.2
    (by rw [hr]; exact ha) (by rw [hr]; exact (eikCoord_antiCtHandbags f).2.2.2 R j0)
    (by rw [hr']; exact (eikCoord_antiCtHandbags f).2.1 R' j0')
    (hardPlus_antiPairTermRight f k R j0) (hardPlus_target_antiCtCurrentRight f k R' j0') s hss hα hαe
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
    (fun j => (⟨((hardMap (antiPairTermRight f k R) 0 0 ℓ 0).1 j).plus, 0, 0⟩ : LC))
    (fun j => (⟨((hardMap (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1 j).plus,
            0, 0⟩ : LC)) (by simp [hLeq, lcZsmul])
  rw [termEvalDAt_antiPairTermRight, termEvalDAt_target_antiCtCurrentRight,
    preIntegrandD_antiPairTermRight_eq f k hk R R' ⟨0, (hardMap (antiPairTermRight f k R) 0 0 ℓ 0).1, 0,
      true⟩ ⟨0, (hardMap (addPair (.quark 0 1)
          (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R'))))) 0 0 ℓ' 0).1, 0,
              true⟩ rfl rfl
      (by rw [hvb, hvb]; exact hm0) (by rw [hvb, hvb]; exact hm1)
      (by exact (propMom_two_antiPairTermRight f (factorKin k) R _).trans (hcut.trans (propMom_two_target_antiCtCurrentRight f (factorKin k) R' _).symm)),
    h2eq]
  have hpow : ((2 * Real.pi : ℂ) ^ (4 * (antiCtQuarkRight f).g.loops))⁻¹ =
      ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentRight f).g.loops))⁻¹ := by
    simp [FGraph.loops]
  rw [hpow]
  ring

end CtGraphs

end DISFact
