import DISFact.Assembly.AssemblyBornCut
import DISFact.Graphs.BornCheck

/-!
# Born antiquark handbag cut kinematics ([P4.h7.h41]–)

The antiquark handbag `antiHandbagB` [R.15c.1.h144] is the Born handbag [G.43] with the fermion
flow reversed; the cut kinematics of [P4.h7.h21]–[P4.h7.h30] carry over verbatim.
-/

namespace DISFact

variable {nf : ℕ}

open GE CtGraphs MeasureTheory Filter Topology

/-- **[P4.h7.h41a]** The cut line of the Born antiquark handbag is half-edge `2`. -/
theorem cutReps_bornAntiHandbag (f : Fin nf) : cutReps (Γ := antiHandbagB f) = [2] := by
  simp (config := {decide := true}) [cutReps, List.finRange_succ, Canon.isCut, FieldKind.dual]

/-- **[P4.h7.h41b]** No loop of the Born antiquark handbag is an eikonal-cut loop. -/
theorem eikCoord_bornAntiHandbag (f : Fin nf) (R : MomentumRouting (antiHandbagB f)) (j) :
    eikCoord R j = false := by
  unfold eikCoord
  generalize R.coord j = h
  fin_cases h <;> simp [FieldKind.dual]

/-- **[P4.h7.h41]** Conservation around the Born antiquark handbag loop: every half-edge has loop coefficient `±` that of the target half-edge `0` (as [R.15a.3.p2j.h11]). -/
theorem loopCoeff_pm_bornAntiHandbag (f : Fin nf) (R : MomentumRouting (antiHandbagB f))
    (j : Fin (antiHandbagB f).g.loops) (h : Fin (antiHandbagB f).g.nH) :
    R.loopCoeff h j = R.loopCoeff 0 j ∨ R.loopCoeff h j = -R.loopCoeff 0 j := by
  have e0 := congrFun (R.cons_loop 0) j
  have p0 := congrFun (R.pair_loop 0) j
  have e1 := congrFun (R.cons_loop 1) j
  have p1 := congrFun (R.pair_loop 1) j
  have e2 := congrFun (R.cons_loop 2) j
  have p2 := congrFun (R.pair_loop 2) j
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at *
  fin_cases h <;> simp <;> omega

/-- **[P4.h7.h42]** Conservation in the Born antiquark handbag: the target legs carry `ℓ₀` and `−ℓ₀`, the cut line `ℓ₀ + q` (as [R.15a.3.p2j.h74]). -/
theorem coeff_bornAntiHandbag (f : Fin nf) (R : MomentumRouting (antiHandbagB f)) :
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

/-- **[P4.h7.h43]** In the routing of the Born antiquark handbag the cut line `2` carries `q` once (as [R.15a.3.p2j.h219]). -/
theorem qCoeff_two_bornAntiHandbag (f : Fin nf) (R : MomentumRouting (antiHandbagB f))
    (hR : routing (antiHandbagB f) = some R) : R.qCoeff 2 = 1 := by
  have hD : antiHandbagB f ∈ disGraphs nf 0 := BornCheck.antiHandbag_mem_disGraphs f
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hD
  have hA := routing_qAvoids_regionUnion hD.1 (by rw [hD.2]; omega) R hR
  have h0 : R.qCoeff 0 = 0 := hA 0 ((CutGraph.mem_regionUnion _).mpr
    ⟨⟨{0}, (CutGraph.isRegion_dual_fields (handbag f) {0}).2 (handbag_isRegion f)⟩,
      Finset.mem_singleton_self _⟩)
  have := (coeff_bornAntiHandbag f R).2.2.2
  omega

/-- **[P4.h7.h44]** `T_{0}Γ` of the Born antiquark handbag has `hardPlus` the loop (as [R.15a.3.p2j.h196]). -/
theorem hardPlus_target_bornAntiHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiHandbagB f)) (j : Fin (antiHandbagB f).g.loops) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))).hardPlus = some j := by
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
  have hl : List.finRange (antiHandbagB f).g.loops = [j] :=
    List.ext_get (by rw [List.length_finRange, List.length_singleton]; simp [FGraph.loops])
      fun n _ _ => hj _ _
  have ha : ((List.finRange (antiHandbagB f).g.nH).any fun h =>
      (antiHandbagB f).g.kind ((antiHandbagB f).g.vtx h) == .target &&
        R.loopCoeff h j != 0) = true :=
    List.any_eq_true.mpr ⟨0, List.mem_finRange _, by simp (config := {decide := true}) [h0]⟩
  simp only [addPair, kGluonsExcept, onShellHard, targetLoop, momProj, Term.base, hl,
    List.find?_cons, ha]

/-- **[P4.h7.h45]** In `T_{0}Γ` of the Born antiquark handbag the plus coefficient of the cut line `2` is its loop coefficient (as [R.15a.3.p2j.h197]). -/
theorem plusCoeff_target_bornAntiHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiHandbagB f)) (j : Fin (antiHandbagB f).g.loops) :
    plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) j 2 = R.loopCoeff 2 j := by
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp [hardAttach], ?_⟩
    have e := congrFun (R.pair_loop 0) j
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
    change R.loopCoeff 3 j = -R.loopCoeff 0 j at e
    rw [e]
    exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).lsub 2 =
        (hardSub R {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, (MomSub.id (antiHandbagB f) a b).plus = 1 := by
    intro a b
    rw [hj a b]
    simp [MomSub.id]
  simp [plusCoeff, Term.propMom, hls, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hj _ j, hid]
  simp [FGraph.loops, addPair, kGluonsExcept, onShellHard, momProj, Term.base]

/-- **[P4.h7.h46]** Value at fixed light-front variables of `T_{0}Γ` of the Born antiquark handbag: `(2π)^{−4}` times the factor of [GE.E14m] and the pre-integrand at its momenta (as [R.15a.3.p2j.h198]). -/
theorem termEvalDAt_target_bornAntiHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiHandbagB f)) (ℓ : LoopMomenta (antiHandbagB f)) (η : ℝ)
    (ε : ℂ) :
    termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * (antiHandbagB f).g.loops))⁻¹ *
        (((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 : ℂ) *
          preIntegrandD (addPair (.quark 0 1) (kGluonsExcept {0} ∅
            (onShellHard (momProj {0} (Term.base k R))))) ⟨0, (hardMap (addPair (.quark 0 1)
              (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1, 0,
              true⟩ η (4 - 2 * ε)) := by
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  set j0 : Fin (antiHandbagB f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_bornAntiHandbag f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornAntiHandbag f R j0)
    rwa [C3] at this
  have hα : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 2 ≠ 0 := by
    rw [plusCoeff_target_bornAntiHandbag]
    rcases ha with h | h <;> simp [h]
  exact termEvalDAt_of_oneCut_hardPlus _ 2 j0 (hj · j0) (cutReps_bornAntiHandbag f) ha
    ((eikCoord_bornAntiHandbag f) R j0) (hardPlus_target_bornAntiHandbag f k R j0) hα ℓ η ε

/-- **[P4.h7.h47]** In `T_{0}Γ` of the Born antiquark handbag the cut line `2` carries the collinear projection of the loop momentum (as [R.15a.3.p2j.h213]). -/
theorem propMom_two_target_bornAntiHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiHandbagB f))
    (L : FullLoop (antiHandbagB f)) :
    (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).propMom 2 L =
            lineMomentum R k.q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  have hin : ∀ j, j ∈ inflowLoops R {0} := by
    intro j
    simp only [inflowLoops, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨3, by simp (config := {decide := true}) [hardAttach], ?_⟩
    have h0 := loopCoeff_ne_zero_of_pm R j 0 (loopCoeff_pm_bornAntiHandbag f R j)
    rcases loopCoeff_pm_bornAntiHandbag f R j 3 with e | e <;> rw [e]
    · exact h0
    · exact neg_ne_zero.mpr h0
  have hls : (addPair (.quark 0 1)
      (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).lsub 2 = (hardSub R
          {0}).comp (MomSub.id _) := by
    simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  have hid : ∀ a b, MomSub.id (antiHandbagB f) a b = if a = b then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩ := by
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
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiHandbagB f).g.loops → M), ∑ x, g x = g
      j :=
    fun _ _ g => Fintype.sum_eq_single j (fun x h => (h (hj x j)).elim)
  simp [MomSub.apply, CompScale.apply, MomSub.comp, hardSub, hin, CompScale.collinear, hid, hs]

/-- **[P4.h7.h48]** In `T_{0}Γ` of the Born antiquark handbag, at the hard light-front map [GE.E14m] (`q_T = 0`), the target-leg momenta `k₀` and `−k₁` are both the exact leg momentum with plus component `−q⁺` (as [R.15a.3.p2j.h250]). -/
theorem hardMap_target_bornAntiHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiHandbagB f)) (hR : routing (antiHandbagB f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (antiHandbagB f)) (j : Fin (antiHandbagB f).g.loops) :
    ((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 j).plus =
          -(factorKin k).q.plus * R.loopCoeff 2 j ∧
    (Term.base k R).vertexMom 0 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ ∧
    lcNeg ((Term.base k R).vertexMom 1 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1) =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  set j0 : Fin (antiHandbagB f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain rfl := hj j j0
  obtain ⟨C1, Q1, C3, Q3⟩ := coeff_bornAntiHandbag f R
  have hq2 := qCoeff_two_bornAntiHandbag f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornAntiHandbag f R j0)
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
    rw [plusCoeff_target_bornAntiHandbag]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_bornAntiHandbag f) j0 hα
  have hvb : ∀ (h : Fin (antiHandbagB f).g.nH) (L : FullLoop (antiHandbagB f)),
      (Term.base k R).vertexMom h L = lineMomentum R k.q h L := by
    intro h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 2 j0 (hj · j0) (cutReps_bornAntiHandbag f)
    (by rw [hr]; exact hne) (by rw [hr]; exact (eikCoord_bornAntiHandbag f) R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom, hvb]
  rw [← hasm]
  have hP2 : ∀ L, (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom ((cutReps (Γ := antiHandbagB f)).get i)
        L = lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
    intro L
    rw [cutReps_get_of_oneCut 2 (cutReps_bornAntiHandbag f) i]
    exact propMom_two_target_bornAntiHandbag f (factorKin k) R L
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := antiHandbagB f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_bornAntiHandbag f) i]
    exact plusCoeff_target_bornAntiHandbag f k R j0
  have hqFactor : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_target_bornAntiHandbag f k R j0, hi, hP2, hpc]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiHandbagB f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hs, Function.update_self, LC.mk.injEq,
    C1 j0, C3 j0, Q1, Q3, hq2, hqFactor]
  rcases ha with h | h <;>
    simp [h]

/-- **[P4.h7.h49]** The Jacobian factor [GE.E14m] of `T_{0}Γ` of the Born antiquark handbag: a constant times `|(‖p_T‖²/2)(−p⁺⁻²)|` (as [R.15a.3.p2j.h251]). -/
theorem hardMap_snd_target_bornAntiHandbag (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiHandbagB f)) (hR : routing (antiHandbagB f) = some R)
    (ℓ : LoopMomenta (antiHandbagB f)) :
    (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 =
      Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
        |‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (-((lfMom R k.q 2 ℓ).1 ^ 2)⁻¹)| := by
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  set j0 : Fin (antiHandbagB f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_bornAntiHandbag f R
  have hq2 := qCoeff_two_bornAntiHandbag f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornAntiHandbag f R j0)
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
    rw [plusCoeff_target_bornAntiHandbag]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_bornAntiHandbag f) j0 hα
  have hne' : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff 2 j0 ≠ 0 := by rw [hr]; exact hne
  have heik : eikCoord (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route j0 = false := by
    rw [hr]; exact (eikCoord_bornAntiHandbag f) R j0
  have hasm := lineMomentum_assembleD_of_oneCut _ 2 j0 (hj · j0) (cutReps_bornAntiHandbag f) hne'
    heik 0 ℓ 0
  rw [hr, hkq] at hasm
  have hsl := solveLoops_eq_of_oneCut _ 2 j0 (hj · j0) (cutReps_bornAntiHandbag f) hne' heik
  have hcl : cutLoop (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))))).idxOf j0 <
        (cutReps (Γ := antiHandbagB f)).length := by
    simp [hsl, (cutReps_bornAntiHandbag f)]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiHandbagB f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  have hP2 : ∀ (L : FullLoop (antiHandbagB f)) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom
        ((cutReps (Γ := antiHandbagB f)).get i) (Function.update L j0 ⟨0, m, v⟩) =
          ⟨(factorKin k).q.plus, (factorKin k).q.minus, (factorKin k).q.perp⟩ := by
    intro L m v
    rw [cutReps_get_of_oneCut 2 (cutReps_bornAntiHandbag f) i]
    refine (propMom_two_target_bornAntiHandbag f (factorKin k) R _).trans ?_
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq2]
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := antiHandbagB f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_bornAntiHandbag f) i]
    exact plusCoeff_target_bornAntiHandbag f k R j0
  have hlc : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff
        ((cutReps (Γ := antiHandbagB f)).get i) j0 = R.loopCoeff 2 j0 := by
    rw [hr, cutReps_get_of_oneCut 2 (cutReps_bornAntiHandbag f) i]
  have hsl' : ∀ k', cutSlope (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 0 0 (assembleD (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0) j0 k' =
          -(‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / (2 * (lfMom R k.q 2 ℓ).1) / (lfMom R k.q 2 ℓ).1) := by
    intro k'
    rw [cutSlope_of_oneCut _ 2 j0 (hj · j0) (cutReps_bornAntiHandbag f) hne' heik _ k']
    simp only [cutTarget, hr, hkq, hasm, LF.onShell, LF.onShellMinus, mul_zero, zero_div,
      sub_zero, lfMom]
  have habs : |(R.loopCoeff 2 j0 : ℝ)| = 1 := by rcases ha with h | h <;> simp [h]
  unfold hardMap
  simp only [hardPlus_target_bornAntiHandbag f k R j0, hi, hP2, hpc, hlc, hcl,
    hidx, ↓reduceDIte, hsl', habs, ↓reduceIte]
  have e : ∀ X p : ℝ, -(X / (2 * p) / p) = X / 2 * (-(p ^ 2)⁻¹) := by intro X p; ring
  rw [e]
  ring

/-- **[P4.h7.h50]** At the target vertex the canonical projected Born term sees the momenta of the
base term. -/
theorem vertexMom_target_bornAntiHandbag (f : Fin nf) (k : Kin nf) (R : MomentumRouting (antiHandbagB f))
    (L : FullLoop (antiHandbagB f)) :
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).vertexMom
        0 L = (Term.base k R).vertexMom 0 L ∧
    (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).vertexMom
        1 L = (Term.base k R).vertexMom 1 L := by
  constructor <;> simp [addPair, kGluonsExcept, onShellHard, momProj, Term.base, Term.vertexMom]

set_option maxHeartbeats 800000 in
/-- **[P4.h7.h51]** Value at fixed light-front variables of the canonical projected Born antiquark
handbag ([P4.h7.h46], [P4.h7.h10], [P4.h7.h20], [P4.h7.h48], [P4.h7.h49]): `(2π)^{−4}` times the
cut Jacobian `|(‖p_T‖²/2)(−p⁺⁻²)|` (`p` the light-front part of the cut line), the labelling
factor, the Born photon trace at the constant projected cut momentum, and the Collins tree
density [H3.d4] at plus component `−q̂⁺` and the on-shell minus component (`q_T = 0`). -/
theorem termEvalDAt_bornAntiHandbag_density (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiHandbagB f)) (hR : routing (antiHandbagB f) = some R) (hq : k.q.perp = 0)
    (ℓ : LoopMomenta (antiHandbagB f)) (η : ℝ) (ε : ℂ) :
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
              k.T.treeAntiquarkDensity f
                ⟨-(factorKin k).q.plus, ‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus, p.2⟩))) := by
  intro p d ab v M
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  set j0 : Fin (antiHandbagB f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_bornAntiHandbag f k R hR hq ℓ j0
  have hplus := fun j => (hardMap_target_bornAntiHandbag f k R hR hq ℓ j).1
  set t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
    (onShellHard (momProj {0} (Term.base k R)))) with ht
  set Lh := (hardMap t 0 0 ℓ 0).1 with hLh
  obtain ⟨hw0, hw1⟩ := vertexMom_target_bornAntiHandbag f k R Lh
  have ht1 : lcNeg (t.vertexMom 1 Lh) = t.vertexMom 0 Lh := by
    rw [hw0, hw1, hv0, hv1]
  let S : MomentumRouting (handbag f) := { R with }
  let u := addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k S))))
  have h10 := (bornHandbag_preIntegrandD f k hk S R ⟨0, Lh, 0, true⟩ ⟨0, Lh, 0, true⟩ η d).2
  have hD := (bornHandbag_preIntegrandPPT_density f u t rfl rfl rfl rfl rfl rfl
    ⟨0, Lh, 0, true⟩ ⟨0, Lh, 0, true⟩ rfl rfl η d ht1 ht1).2
  dsimp only at h10 hD
  rw [termEvalDAt_target_bornAntiHandbag, h10, hD, hardMap_snd_target_bornAntiHandbag f k R hR,
    show t.factorTerm = addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_bornAntiHandbag, hw0, hv0]
  simp only [hplus]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  have hl : (2 * Real.pi : ℂ) ^ (4 * (antiHandbagB f).g.loops) = (2 * Real.pi : ℂ) ^ 4 := by
    simp [FGraph.loops]
  rw [hmn, hpp, hl]
  simp only [p, M, ab, v, d, mul_neg, neg_mul]
  rfl

/-- **[P4.h7.h52]** Loop integral of the canonical projected quark Born handbag ([P4.h7.h51],
[R.15a.3.p2j.h67], [P4.h7.h14]): for an integrable cut-slice integrand, the integral of [GE.E29]
over the light-front loop variables is `(2π)^{−4}` times the constant Jacobian prefactor, the
labelling factor and the Born photon trace, times the `k_T`, `k⁻` integral of the Collins tree
density [H3.d4] at plus component `−q̂⁺` (the Collins correlator form [GE.E33u]). -/
theorem integral_termEvalDAt_bornAntiHandbag (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (antiHandbagB f)) (hR : routing (antiHandbagB f) = some R) (hq : k.q.perp = 0)
    (η : ℝ) (ε : ℂ)
    (hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| • k.T.treeAntiquarkDensity f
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
          k.T.treeAntiquarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩ := by
  intro d ab v M
  have hj := loop_eq_of_loops_one (Γ := antiHandbagB f) (by simp [FGraph.loops])
  set j0 : Fin (antiHandbagB f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_bornAntiHandbag f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_bornAntiHandbag f R j0)
    rwa [C3] at this
  have hs : ((R.loopCoeff 2 j0 : ℤ) : ℝ) = 1 ∨ ((R.loopCoeff 2 j0 : ℤ) : ℝ) = -1 := by
    rcases ha with h | h <;> simp [h]
  set K : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
    (((Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| : ℝ) :
        ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))))) with hK
  let g : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m kT =>
    k.T.treeAntiquarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩
  let F : LF.Momentum → ℂ := fun p =>
    K * (|‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| • g (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + -k.q.minus) p.2)
  have hpt : ∀ ℓ, termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ η ε = F (lfMom R k.q 2 ℓ) := by
    intro ℓ
    rw [termEvalDAt_bornAntiHandbag_density f k hk R hR hq ℓ η ε]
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

/-- **[P4.h7.h53]** [P4.h7.h52] with the integrability premise discharged from [H3]
([P4.h7.h37]; `q_T = 0`, `0 < −q̂⁺ < P⁺`). -/
theorem integral_termEvalDAt_bornAntiHandbag_of_H3 (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (hT : k.T.CollinearScaling) (R : MomentumRouting (antiHandbagB f))
    (hR : routing (antiHandbagB f) = some R) (hq : k.q.perp = 0)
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
          k.T.treeAntiquarkDensity f ⟨-(factorKin k).q.plus, m, kT⟩ :=
  integral_termEvalDAt_bornAntiHandbag f k hk R hR hq η ε
    (integrable_treeAntiquarkDensity_slice k hT f hA hAP (-k.q.minus))

end DISFact
