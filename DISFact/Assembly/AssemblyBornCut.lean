import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.PartnerIdentityProjectedHi
import DISFact.Assembly.PartnerIdentityAntiProjectedHi

/-!
# Born handbag cut kinematics ([P4.h7.h21]–)

The canonical projected Born handbag `T_{0}Γ` has the same half-edge layout as the `ctCurrent`
handbags [R.15a.3.c2]; the kinematic lemmas of [R.15a.3.p2j] carry over verbatim.
-/

namespace DISFact

variable {nf : ℕ}

open GE CtGraphs MeasureTheory Filter Topology

/-- **[P4.h7.h21a]** The cut line of the Born handbag is half-edge `2`. -/
theorem cutReps_bornHandbag (f : Fin nf) : cutReps (Γ := handbag f) = [2] := by
  simp (config := {decide := true}) [cutReps, List.finRange_succ, Canon.isCut]

/-- **[P4.h7.h21b]** No loop of the Born handbag is an eikonal-cut loop. -/
theorem eikCoord_bornHandbag (f : Fin nf) (R : MomentumRouting (handbag f)) (j) :
    eikCoord R j = false := by
  unfold eikCoord
  generalize R.coord j = h
  fin_cases h <;> simp

/-- **[P4.h7.h21]** Conservation around the Born handbag loop: every half-edge has loop coefficient `±` that of the target half-edge `0` (as [R.15a.3.p2j.h11]). -/
theorem loopCoeff_pm_bornHandbag (f : Fin nf) (R : MomentumRouting (handbag f))
    (j : Fin (handbag f).g.loops) (h : Fin (handbag f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have p0 := congrFun (R.pair_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have p1 := congrFun (R.pair_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p2 := congrFun (R.pair_loop 2) j
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at *
  fin_cases h <;> simp <;> omega

/-- **[P4.h7.h22]** Conservation in the Born handbag: the target legs carry `ℓ₀` and `−ℓ₀`, the cut line `ℓ₀ + q` (as [R.15a.3.p2j.h74]). -/
theorem coeff_bornHandbag (f : Fin nf) (R : MomentumRouting (handbag f)) :
    (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) ∧ R.qCoeff 1 = -R.qCoeff 0 ∧
      (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ R.qCoeff 0 = R.qCoeff 2 + -1 := by
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
  · have e0 := congrFun (R.cons_loop 0) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e0 := R.cons_q 0
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e1 := congrFun (R.cons_loop 1) j
    have p0 := congrFun (R.pair_loop 0) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e1 := R.cons_q 1
    have p0 := R.pair_q 0
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega

/-- **[P4.h7.h23]** In the routing of the Born handbag the cut line `2` carries `q` once (as [R.15a.3.p2j.h219]). -/
theorem qCoeff_two_bornHandbag (f : Fin nf) (R : MomentumRouting (handbag f))
    (hR : routing (handbag f) = some R) : R.qCoeff 2 = 1 := by
  have hD := handbag_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 (by rw [hD.2]; omega) R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0}, handbag_isRegion f⟩, Finset.mem_singleton_self _⟩)
  have := (coeff_bornHandbag f R).2.2.2
  omega

/-- **[P4.h7.h24]** `T_{0}Γ` of the Born handbag has `hardPlus` the loop (as [R.15a.3.p2j.h196]). -/
theorem hardPlus_target_bornHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (handbag f)) (j : Fin (handbag f).g.loops) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).hardPlus = some j := by
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornHandbag f R j)
  have hl : List.finRange (handbag f).g.loops = [j] :=
    List.ext_get (by rw [List.length_finRange, List.length_singleton]; simp [FGraph.loops])
      fun n _ _ => hj _ _
  have ha : ((List.finRange (handbag f).g.nH).any fun h =>
      (handbag f).g.kind ((handbag f).g.vtx h) == .target &&
        R.loopCoeff h j != 0) = true :=
    List.any_eq_true.mpr ⟨0, List.mem_finRange _, by simp (config := {decide := true}) [h0]⟩
  simp only [addPair, kGluonsExcept, onShellHard, targetLoop, momProj, Term.base, hl,
    List.find?_cons, ha]

/-- **[P4.h7.h25]** In `T_{0}Γ` of the Born handbag the plus coefficient of the cut line `2` is its loop coefficient (as [R.15a.3.p2j.h197]). -/
theorem plusCoeff_target_bornHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (handbag f)) (j : Fin (handbag f).g.loops) :
    plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) j 2 = R.loopCoeff 2 j := by
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp [hardAttach], ?_⟩
    have e := congrFun (R.pair_loop 0) j
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornHandbag f R j)
    change R.loopCoeff 3 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).lsub 2 =
        (hardSub R {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, (MomSub.id (handbag f) a b).plus = 1 := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  simp [plusCoeff, Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hj _ j, hid]
  simp [FGraph.loops, addPair, kGluonsExcept, onShellHard, momProj, Term.base]

/-- **[P4.h7.h26]** Value at fixed light-front variables of `T_{0}Γ` of the Born handbag: `(2π)^{−4}` times the factor of [GE.E14m] and the pre-integrand at its momenta (as [R.15a.3.p2j.h198]). -/
theorem termEvalDAt_target_bornHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (handbag f)) (ℓ : LoopMomenta (handbag f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (handbag f).g.loops))⁻¹ *
        (((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) ⟨0, (hardMap (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1, 0,
              true⟩ η (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  set j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_bornHandbag f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornHandbag f R j0)
    rwa [C3] at this
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_bornHandbag]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cutReps_bornHandbag f) ha
    ((eikCoord_bornHandbag f) R j0) (hardPlus_target_bornHandbag f k R j0) hα ℓ η ε

/-- **[P4.h7.h27]** In `T_{0}Γ` of the Born handbag the cut line `2` carries the collinear projection of the loop momentum (as [R.15a.3.p2j.h213]). -/
theorem propMom_two_target_bornHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (handbag f))
    (L : FullLoop (handbag f)) :
    (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).propMom 2 L =
            lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornHandbag f R j)
    rcases loopCoeff_pm_bornHandbag f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).lsub 2 = (hardSub R
          {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, MomSub.id (handbag f) a b = if a = b then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩ := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  have hr : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  rw [Term.propMom, hls, hr, hkq]
  congr 1
  funext j
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (handbag f).g.loops → M), ∑ x, g x = g
      j :=
    fun _ _ g => Fintype.sum_eq_single j (fun x h => (h (hj x j)).elim)
  simp [MomSub.apply, CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hid, hs]

/-- **[P4.h7.h28]** In `T_{0}Γ` of the Born handbag, at the hard light-front map [GE.E14m] (`q_T = 0`), the target-leg momenta `k₀` and `−k₁` are both the exact leg momentum with plus component `−q⁺` (as [R.15a.3.p2j.h250]). -/
theorem hardMap_target_bornHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (handbag f)) (hR : routing (handbag f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (handbag f)) (j : Fin (handbag f).g.loops) :
    ((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 j).plus =
          -(factorKin k).q.plus * R.loopCoeff 2 j ∧
    (Term.base k R).vertexMom 0 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ ∧
    lcNeg ((Term.base k R).vertexMom 1 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1) =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  set j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain rfl := hj j j0
  obtain ⟨C1, Q1, C3, Q3⟩ := coeff_bornHandbag f R
  have hq2 := qCoeff_two_bornHandbag f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornHandbag f R j0)
    rwa [C3] at this
  have hne : R.loopCoeff 2 j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hr : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_bornHandbag]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_bornHandbag f) j0 hα
  have hvb : ∀ (h : Fin (handbag f).g.nH) (L : FullLoop (handbag f)),
      (Term.base k R).vertexMom h L = lineMomentum R k.q h L := by
    intro h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 2 j0 (hj · j0) (cutReps_bornHandbag f)
    (by rw [hr]; exact hne) (by rw [hr]; exact (eikCoord_bornHandbag f) R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom, hvb]
  rw [← hasm]
  have hP2 : ∀ L, (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom ((cutReps (Γ := handbag f)).get i)
        L = lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
    intro L
    rw [cutReps_get_of_oneCut 2 (cutReps_bornHandbag f) i]
    exact propMom_two_target_bornHandbag f (factorKin k) R L
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := handbag f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_bornHandbag f) i]
    exact plusCoeff_target_bornHandbag f k R j0
  have hqFactor : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_target_bornHandbag f k R j0, hi, hP2, hpc]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (handbag f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hs, Function.update_self, LC.mk.injEq,
    C1 j0, C3 j0, Q1, Q3, hq2, hqFactor]
  rcases ha with h | h <;>
    simp [h]

/-- **[P4.h7.h29]** The Jacobian factor [GE.E14m] of `T_{0}Γ` of the Born handbag: a constant times `|(‖p_T‖²/2)(−p⁺⁻²)|` (as [R.15a.3.p2j.h251]). -/
theorem hardMap_snd_target_bornHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (handbag f)) (hR : routing (handbag f) = some R)
    (ℓ : LoopMomenta (handbag f)) :
    (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 =
      Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
        |‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (-((lfMom R k.q 2 ℓ).1 ^ 2)⁻¹)| := by
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  set j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_bornHandbag f R
  have hq2 := qCoeff_two_bornHandbag f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornHandbag f R j0)
    rwa [C3] at this
  have hne : R.loopCoeff 2 j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hr : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route = R := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hkq : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).kin = k := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_bornHandbag]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_bornHandbag f) j0 hα
  have hne' : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff 2 j0 ≠ 0 := by rw [hr]; exact hne
  have heik : eikCoord (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route j0 = false := by
    rw [hr]; exact (eikCoord_bornHandbag f) R j0
  have hasm := lineMomentum_assembleD_of_oneCut _ 2 j0 (hj · j0) (cutReps_bornHandbag f) hne'
    heik 0 ℓ 0
  rw [hr, hkq] at hasm
  have hsl := solveLoops_eq_of_oneCut _ 2 j0 (hj · j0) (cutReps_bornHandbag f) hne' heik
  have hcl : cutLoop (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))))).idxOf j0 <
        (cutReps (Γ := handbag f)).length := by
    simp [hsl, (cutReps_bornHandbag f)]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (handbag f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  have hP2 : ∀ (L : FullLoop (handbag f)) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom
        ((cutReps (Γ := handbag f)).get i) (Function.update L j0 ⟨0, m, v⟩) =
          ⟨(factorKin k).q.plus, (factorKin k).q.minus, (factorKin k).q.perp⟩ := by
    intro L m v
    rw [cutReps_get_of_oneCut 2 (cutReps_bornHandbag f) i]
    refine (propMom_two_target_bornHandbag f (factorKin k) R _).trans ?_
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq2]
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := handbag f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_bornHandbag f) i]
    exact plusCoeff_target_bornHandbag f k R j0
  have hlc : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff
        ((cutReps (Γ := handbag f)).get i) j0 = R.loopCoeff 2 j0 := by
    rw [hr, cutReps_get_of_oneCut 2 (cutReps_bornHandbag f) i]
  have hsl' : ∀ k', cutSlope (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 0 0 (assembleD (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0) j0 k' =
          -(‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / (2 * (lfMom R k.q 2 ℓ).1) / (lfMom R k.q 2 ℓ).1) := by
    intro k'
    rw [cutSlope_of_oneCut _ 2 j0 (hj · j0) (cutReps_bornHandbag f) hne' heik _ k']
    simp only [cutTarget, hr, hkq, hasm, LF.onShell, LF.onShellMinus, mul_zero, zero_div,
      sub_zero, lfMom]
  have habs : |(R.loopCoeff 2 j0 : ℝ)| = 1 := by rcases ha with h | h <;> simp [h]
  unfold hardMap
  simp only [hardPlus_target_bornHandbag f k R j0, hi, hP2, hpc, hlc, hcl,
    hidx, ↓reduceDIte, hsl', habs, ↓reduceIte]
  have e : ∀ X p : ℝ, -(X / (2 * p) / p) = X / 2 * (-(p ^ 2)⁻¹) := by intro X p; ring
  rw [e]
  ring

/-- **[P4.h7.h30]** At the target vertex the canonical projected Born term sees the momenta of the
base term. -/
theorem vertexMom_target_bornHandbag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (handbag f))
    (L : FullLoop (handbag f)) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).vertexMom
        0 L = (Term.base k R).vertexMom 0 L ∧
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).vertexMom
        1 L = (Term.base k R).vertexMom 1 L := by
  constructor <;> simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base, Term.vertexMom]

set_option maxHeartbeats 800000 in
/-- **[P4.h7.h31]** Value at fixed light-front variables of the canonical projected quark Born
handbag ([P4.h7.h26], [P4.h7.h10], [P4.h7.h20], [P4.h7.h28], [P4.h7.h29]): `(2π)^{−4}` times the
cut Jacobian `|(‖p_T‖²/2)(−p⁺⁻²)|` (`p` the light-front part of the cut line), the labelling
factor, the Born photon trace at the constant projected cut momentum, and the Collins tree
density [H3.d4] at plus component `−q̂⁺` and the on-shell minus component (`q_T = 0`). -/
theorem termEvalDAt_bornHandbag_density (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) (hR : routing (handbag f) = some R) (hq : k.q.perp = 0)
    (ℓ : LoopMomenta (handbag f)) (η : ℝ) (ε : ℂ) :
    let p := lfMom R k.q 2 ℓ
    let d : ℂ := 4 - 2 * ε
    let ab := photonSplit d (factorKin k).projectorP (factorKin k).q (factorKin k).Q (factorKin k).i
    let v := lineMomentum R (factorKin k).q 2
      (fun j => ⟨-(factorKin k).q.plus * R.loopCoeff 2 j, 0, 0⟩)
    let M := (-ab.1) • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .metric) +
      ab.2 • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .momenta)
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
        (((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
            |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| : ℝ) : ℂ) *
          (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
            (Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
              k.T.treeQuarkDensity f
                ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩))) := by
  intro p d ab v M
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  set j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_bornHandbag f k R hR hq ℓ j0
  have hplus := fun j => (hardMap_target_bornHandbag f k R hR hq ℓ j).1
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R)))) with ht
  set Lh := (hardMap t 0 0 ℓ 0).1 with hLh
  obtain ⟨hw0, hw1⟩ := vertexMom_target_bornHandbag f k R Lh
  have ht1 : lcNeg (t.vertexMom 1 Lh) = t.vertexMom 0 Lh := by
    rw [hw0, hw1, hv0, hv1]
  let S : MomentumRouting (antiHandbagB f) := { R with }
  let u := addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k S))))
  have h10 := (bornHandbag_preIntegrandD f k hk R S ⟨0, Lh, 0, true⟩ ⟨0, Lh, 0, true⟩ η d).1
  have hD := (bornHandbag_preIntegrandPPT_density f t u rfl rfl rfl rfl rfl rfl
    ⟨0, Lh, 0, true⟩ ⟨0, Lh, 0, true⟩ rfl rfl η d ht1 ht1).1
  dsimp only at h10 hD
  rw [termEvalDAt_target_bornHandbag, h10, hD, hardMap_snd_target_bornHandbag f k R hR,
    show t.factorTerm = addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_bornHandbag, hw0, hv0]
  simp only [hplus]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  have hl : (2 * Real.pi : ℂ) ^ (4 * (handbag f).g.loops) = (2 * Real.pi : ℂ) ^ 4 := by
    rw [handbag_loops]
  rw [hmn, hpp, hl]
  simp only [p, M, ab, v, d, mul_neg, neg_mul]
  rfl

/-- **[P4.h7.h32]** Loop integral of the canonical projected quark Born handbag ([P4.h7.h31],
[R.15a.3.p2j.h67], [P4.h7.h14]): for an integrable cut-slice integrand, the integral of [GE.E29]
over the light-front loop variables is `(2π)^{−4}` times the constant Jacobian prefactor, the
labelling factor and the Born photon trace, times the `k_T`, `k⁻` integral of the Collins tree
density [H3.d4] at plus component `−q̂⁺` (the Collins correlator form [GE.E33u]). -/
theorem integral_termEvalDAt_bornHandbag (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) (hR : routing (handbag f) = some R) (hq : k.q.perp = 0)
    (η : ℝ) (ε : ℂ)
    (hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| • k.T.treeQuarkDensity f
        ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩)) :
    let d : ℂ := 4 - 2 * ε
    let ab := photonSplit d (factorKin k).projectorP (factorKin k).q (factorKin k).Q (factorKin k).i
    let v := lineMomentum R (factorKin k).q 2
      (fun j => ⟨-(factorKin k).q.plus * R.loopCoeff 2 j, 0, 0⟩)
    let M := (-ab.1) • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .metric) +
      ab.2 • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .momenta)
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
        (((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| : ℝ) :
            ℂ) *
          (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
            Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) *
        ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
          k.T.treeQuarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩ := by
  intro d ab v M
  have hj := loop_eq_of_loops_one (Γ := handbag f) (by simp [FGraph.loops])
  set j0 : Fin (handbag f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_bornHandbag f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornHandbag f R j0)
    rwa [C3] at this
  have hs : ((R.loopCoeff 2 j0 : ℤ) : ℝ) = 1 ∨ ((R.loopCoeff 2 j0 : ℤ) : ℝ) = -1 := by
    rcases ha with h | h <;> simp [h]
  set K : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
    (((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| : ℝ) :
        ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) with hK
  let g : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m kT =>
    k.T.treeQuarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩
  let F : LF.Momentum → ℂ := fun p =>
    K * (|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| • g (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus) p.2)
  have hpt : ∀ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε = F (lfMom R k.q 2 ℓ) := by
    intro ℓ
    rw [termEvalDAt_bornHandbag_density f k hk R hR hq ℓ η ε]
    simp only [F, g, hK, Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt)]
  simp only [lfMom_eq R k.q 2 j0 (hj · j0)]
  rw [integral_comp_affine_loop (ι' := Unit) j0 (hj · j0) () (fun _ => rfl)
    (fun ℓ' => F (ℓ' ())) _ hs]
  rw [show (∫ ℓ' : Unit → LF.Momentum, F (ℓ' ())) = ∫ x : LF.Momentum, F x from
    (volume_preserving_funUnique Unit LF.Momentum).integral_comp' F]
  simp only [F, integral_const_mul]
  rw [integral_bornCut_slices (-k.q.minus) g hint]

/-- **[P4.h7.h33]** Integrability of the cut-slice integrand of a finite sum of weighted
continuous amplitudes with the [H3] decay bound at `N = 2` ([R.15a.3.p2j.h247]). -/
theorem integrable_slope_slice_of_sum {A M : ℝ} (hA : 0 < A) (hM : M ≠ 0)
    (a : Fin 3 × Fin 4 × Fin 4 → ℝ × EuclideanSpace ℝ (Fin 2) → ℂ)
    (w : Fin 3 × Fin 4 × Fin 4 → ℂ) (ha : ∀ x, Continuous (a x))
    (hb : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ‖a x (m, v)‖ ≤ C * ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / M ^ 2) ^ (-(2 : ℝ))) ^ 2)
    (c : ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| • ∑ x, w x * a x (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c, p.2)) := by
  choose C hC0 hCb using hb
  let G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m v => ∑ x, w x * a x (m, v)
  have hGm : Measurable (Function.uncurry G) :=
    (continuous_finsetSum _ fun x _ => continuous_const.mul (ha x)).measurable
  have hGb : ∀ m v, ‖G m v‖ ≤ (∑ x, ‖w x‖ * C x) *
      ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / M ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    intro m v
    calc ‖G m v‖ ≤ ∑ x, ‖w x * a x (m, v)‖ := norm_sum_le _ _
      _ ≤ ∑ x, ‖w x‖ * (C x * ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / M ^ 2) ^
            (-(2 : ℝ))) ^ 2) :=
          Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hCb x m v) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have h := integrable_slope_slice_of_decay hGm hA hM
    (Finset.sum_nonneg fun x _ => mul_nonneg (norm_nonneg _) (hC0 x)) hGb c
  simp only [Complex.real_smul]
  exact h

/-- **[P4.h7.h34]** The Collins tree quark density [H3.d4] on a fixed-plus slice `⟨A, m, v⟩` as a
weighted sum of projected handbag amplitudes [R.15a.3.p2j.h36]. -/
theorem treeQuarkDensity_eq_sum_handbagAmp (k : Kin nf) (f : Fin nf) (A m : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    k.T.treeQuarkDensity f ⟨A, m, v⟩ = ∑ x : Fin 3 × Fin 4 × Fin 4,
      ((1 / 2 : ℂ) • gammaPlus) x.2.2 x.2.1 * handbagAmp k f ⟨A, m, v⟩ ⟨A, m, v⟩ x := by
  simp only [TargetSubgraph.treeQuarkDensity, handbagAmp, Fintype.sum_prod_type]

/-- **[P4.h7.h35]** The Collins tree antiquark density [GE.E33u] on a fixed-plus slice as a
weighted sum of projected antiquark handbag amplitudes [R.15a.3.p2m.h45]. -/
theorem treeAntiquarkDensity_eq_sum_antiHandbagAmp (k : Kin nf) (f : Fin nf) (A m : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    k.T.treeAntiquarkDensity f ⟨A, m, v⟩ = ∑ x : Fin 3 × Fin 4 × Fin 4,
      ((1 / 2 : ℂ) • gammaPlus) x.2.1 x.2.2 * antiHandbagAmp k f ⟨A, m, v⟩ ⟨A, m, v⟩ x := by
  simp only [TargetSubgraph.treeAntiquarkDensity, antiHandbagAmp, Fintype.sum_prod_type]

/-- **[P4.h7.h36]** Integrability of the Born cut-slice integrand of the tree quark density from
[H3] (`0 < A < P⁺`; [P4.h7.h33], [P4.h7.h34], [R.15a.3.p2j.h248], [R.15a.3.p2j.h249]). -/
theorem integrable_treeQuarkDensity_slice (k : Kin nf) (hT : k.T.CollinearScaling) (f : Fin nf)
    {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus) (c : ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| •
        k.T.treeQuarkDensity f ⟨A, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c, p.2⟩) := by
  simp only [treeQuarkDensity_eq_sum_handbagAmp]
  exact integrable_slope_slice_of_sum hA k.T.m_pos.ne'
    (fun x z => handbagAmp k f ⟨A, z.1, z.2⟩ ⟨A, z.1, z.2⟩ x)
    (fun x => ((1 / 2 : ℂ) • gammaPlus) x.2.2 x.2.1)
    (fun x => continuous_handbagAmp_proj k hT f hA hAP x)
    (fun x => exists_handbagAmp_proj_bound k hT f hA x) c

/-- **[P4.h7.h37]** Integrability of the Born cut-slice integrand of the tree antiquark density
from [H3] (`0 < A < P⁺`; [P4.h7.h33], [P4.h7.h35], [R.15a.3.p2m.h136]). -/
theorem integrable_treeAntiquarkDensity_slice (k : Kin nf) (hT : k.T.CollinearScaling)
    (f : Fin nf) {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus) (c : ℝ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| •
        k.T.treeAntiquarkDensity f ⟨A, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c, p.2⟩) := by
  simp only [treeAntiquarkDensity_eq_sum_antiHandbagAmp]
  exact integrable_slope_slice_of_sum hA k.T.m_pos.ne'
    (fun x z => antiHandbagAmp k f ⟨A, z.1, z.2⟩ ⟨A, z.1, z.2⟩ x)
    (fun x => ((1 / 2 : ℂ) • gammaPlus) x.2.1 x.2.2)
    (fun x => continuous_antiHandbagAmp_proj k hT f hA hAP x)
    (fun x => exists_antiHandbagAmp_proj_bound k hT f hA x) c

/-- **[P4.h7.h38]** [P4.h7.h32] with the integrability premise discharged from [H3]
([P4.h7.h36]; `q_T = 0`, `0 < −q̂⁺ < P⁺`). -/
theorem integral_termEvalDAt_bornHandbag_of_H3 (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (R : MomentumRouting (handbag f))
    (hR : routing (handbag f) = some R) (hq : k.q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus) (hAP : -(factorKin k).q.plus < k.T.Pplus) (η : ℝ) (ε : ℂ) :
    let d : ℂ := 4 - 2 * ε
    let ab := photonSplit d (factorKin k).projectorP (factorKin k).q (factorKin k).Q (factorKin k).i
    let v := lineMomentum R (factorKin k).q 2
      (fun j => ⟨-(factorKin k).q.plus * R.loopCoeff 2 j, 0, 0⟩)
    let M := (-ab.1) • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .metric) +
      ab.2 • (((factorKin k).charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec (factorKin k).projectorP) (cvec v) .momenta)
    ∫ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
        (((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| : ℝ) :
            ℂ) *
          (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
            Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) *
        ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ,
          k.T.treeQuarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩ :=
  integral_termEvalDAt_bornHandbag f k hk R hR hq η ε
    (integrable_treeQuarkDensity_slice k hT f hA hAP (-k.q.minus))

end DISFact
