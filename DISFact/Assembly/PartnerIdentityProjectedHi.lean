import DISFact.Assembly.PartnerIdentityProjectedLimit
import DISFact.Assembly.PartnerIdentityAntiChain
import DISFact.Assembly.PartnerIdentityProjectedDecay

/-!
# Integrability of `T_{0}Γ` of the `ctCurrent` handbags ([R.15a.3.p2j], B61 step 3 (c'))

The value [R.15a.3.p2j.h198] of `T_{0}Γ_cur` at the light-front variables `ℓ` is, with
`p = lfMom R q 2 ℓ` the light-front part of the cut line, a constant times
`|(‖p_T‖²/2)(−p⁺⁻²)|` (the Jacobian factor of [GE.E14m], [R.15a.3.p2j.h210]) times the handbag
amplitude at `k̂ = ⟨−q⁺, ‖p_T‖²/(2p⁺) − q⁻, p_T⟩` contracted with a constant matrix
([R.15a.3.p2j.h193], [R.15a.3.p2j.h213]). [R.15a.3.p2j.h247] and the affine loop map
[R.15a.3.p2j.h121] give the integrability.
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology

/-- **[R.15a.3.p2j.h250]** In `T_{0}Γ` of the right `ctCurrent` handbag, at the hard light-front
map [GE.E14m] (`q_T = 0`): the hard loop's plus component is `−a q⁺` (`a = ±1` the cut line's loop
coefficient), and the target-leg momenta `k₀` and `−k₁` are both the exact leg momentum
[R.15a.3.p2j.h77] with plus component `−q⁺` (as [R.15a.3.p2j.h237]). -/
theorem hardMap_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f)) (hR : routing (ctCurrentRight f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (ctCurrentRight f)) (j : Fin (ctCurrentRight f).g.loops) :
    ((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 j).plus =
          -(factorKin k).q.plus * R.loopCoeff 2 j ∧
    (Term.base k R).vertexMom 0 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ ∧
    lcNeg ((Term.base k R).vertexMom 1 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1) =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain rfl := hj j j0
  obtain ⟨C1, Q1, C3, Q3⟩ := coeff_ctCurrentRight f R
  have hq2 := qCoeff_two_ctCurrentRight f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentRight f R j0)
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
    rw [plusCoeff_target_ctCurrentRight]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_ctHandbags f).2.1 j0 hα
  have hvb : ∀ (h : Fin (ctCurrentRight f).g.nH) (L : FullLoop (ctCurrentRight f)),
      (Term.base k R).vertexMom h L = lineMomentum R k.q h L := by
    intro h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 2 j0 (hj · j0) (cutReps_ctHandbags f).2.1
    (by rw [hr]; exact hne) (by rw [hr]; exact (eikCoord_ctHandbags f).2.1 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom, hvb]
  rw [← hasm]
  have hP2 : ∀ L, (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom ((cutReps (Γ := ctCurrentRight f)).get i)
        L = lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
    intro L
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).2.1 i]
    exact propMom_two_target_ctCurrentRight f (factorKin k) R L
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := ctCurrentRight f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).2.1 i]
    exact plusCoeff_target_ctCurrentRight f k R j0
  have hqFactor : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_target_ctCurrentRight f k R j0, hi, hP2, hpc]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctCurrentRight f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hs, Function.update_self, LC.mk.injEq,
    C1 j0, C3 j0, Q1, Q3, hq2, hqFactor]
  rcases ha with h | h <;>
    simp [h]

/-- **[R.15a.3.p2j.h251]** The Jacobian factor [GE.E14m] of `T_{0}Γ` of the right `ctCurrent`
handbag at the light-front variables `ℓ` (`q_T = 0`): a constant times `|(‖p_T‖²/2)(−p⁺⁻²)|`,
`p = lfMom R q 2 ℓ` the light-front part of the cut line (slope [R.15a.3.p2j.h210]; the hard cut
momentum at `k̂⁺ = 0` is `q`). -/
theorem hardMap_snd_target_ctCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentRight f)) (hR : routing (ctCurrentRight f) = some R)
    (ℓ : LoopMomenta (ctCurrentRight f)) :
    (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 =
      Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
        |‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (-((lfMom R k.q 2 ℓ).1 ^ 2)⁻¹)| := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentRight f R
  have hq2 := qCoeff_two_ctCurrentRight f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentRight f R j0)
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
    rw [plusCoeff_target_ctCurrentRight]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_ctHandbags f).2.1 j0 hα
  have hne' : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff 2 j0 ≠ 0 := by rw [hr]; exact hne
  have heik : eikCoord (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route j0 = false := by
    rw [hr]; exact (eikCoord_ctHandbags f).2.1 R j0
  have hasm := lineMomentum_assembleD_of_oneCut _ 2 j0 (hj · j0) (cutReps_ctHandbags f).2.1 hne'
    heik 0 ℓ 0
  rw [hr, hkq] at hasm
  have hsl := solveLoops_eq_of_oneCut _ 2 j0 (hj · j0) (cutReps_ctHandbags f).2.1 hne' heik
  have hcl : cutLoop (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))))).idxOf j0 <
        (cutReps (Γ := ctCurrentRight f)).length := by
    simp [hsl, (cutReps_ctHandbags f).2.1]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctCurrentRight f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  have hP2 : ∀ (L : FullLoop (ctCurrentRight f)) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom
        ((cutReps (Γ := ctCurrentRight f)).get i) (Function.update L j0 ⟨0, m, v⟩) =
          ⟨(factorKin k).q.plus, (factorKin k).q.minus, (factorKin k).q.perp⟩ := by
    intro L m v
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).2.1 i, propMom_two_target_ctCurrentRight f (factorKin k) R]
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq2]
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := ctCurrentRight f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).2.1 i]
    exact plusCoeff_target_ctCurrentRight f k R j0
  have hlc : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff
        ((cutReps (Γ := ctCurrentRight f)).get i) j0 = R.loopCoeff 2 j0 := by
    rw [hr, cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).2.1 i]
  have hsl' : ∀ k', cutSlope (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 0 0 (assembleD (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0) j0 k' =
          -(‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / (2 * (lfMom R k.q 2 ℓ).1) / (lfMom R k.q 2 ℓ).1) := by
    intro k'
    rw [cutSlope_of_oneCut _ 2 j0 (hj · j0) (cutReps_ctHandbags f).2.1 hne' heik _ k']
    simp only [cutTarget, hr, hkq, hasm, LF.onShell, LF.onShellMinus, mul_zero, zero_div,
      sub_zero, lfMom]
  have habs : |(R.loopCoeff 2 j0 : ℝ)| = 1 := by rcases ha with h | h <;> simp [h]
  unfold hardMap
  simp only [hardPlus_target_ctCurrentRight f k R j0, hi, hP2, hpc, hlc, hcl,
    hidx, ↓reduceDIte, hsl', habs, ↓reduceIte]
  have e : ∀ X p : ℝ, -(X / (2 * p) / p) = X / 2 * (-(p ^ 2)⁻¹) := by intro X p; ring
  rw [e]
  ring

/-- **[R.15a.3.p2j.h253]** In `T_{0}Γ` of the left `ctCurrent` handbag, at the hard light-front
map [GE.E14m] (`q_T = 0`): the hard loop's plus component is `−a q⁺` (`a = ±1` the cut line's loop
coefficient), and the target-leg momenta `k₀` and `−k₁` are both the exact leg momentum
[R.15a.3.p2j.h77] with plus component `−q⁺` (as [R.15a.3.p2j.h250]). -/
theorem hardMap_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f)) (hR : routing (ctCurrentLeft f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (ctCurrentLeft f)) (j : Fin (ctCurrentLeft f).g.loops) :
    ((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 j).plus =
          -(factorKin k).q.plus * R.loopCoeff 2 j ∧
    (Term.base k R).vertexMom 0 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ ∧
    lcNeg ((Term.base k R).vertexMom 1 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1) =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain rfl := hj j j0
  obtain ⟨C1, Q1, C3, Q3⟩ := coeff_ctCurrentLeft f R
  have hq2 := qCoeff_two_ctCurrentLeft f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentLeft f R j0)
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
    rw [plusCoeff_target_ctCurrentLeft]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_ctHandbags f).1 j0 hα
  have hvb : ∀ (h : Fin (ctCurrentLeft f).g.nH) (L : FullLoop (ctCurrentLeft f)),
      (Term.base k R).vertexMom h L = lineMomentum R k.q h L := by
    intro h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 2 j0 (hj · j0) (cutReps_ctHandbags f).1
    (by rw [hr]; exact hne) (by rw [hr]; exact (eikCoord_ctHandbags f).1 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom, hvb]
  rw [← hasm]
  have hP2 : ∀ L, (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom ((cutReps (Γ := ctCurrentLeft f)).get i)
        L = lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
    intro L
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).1 i]
    exact propMom_two_target_ctCurrentLeft f (factorKin k) R L
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := ctCurrentLeft f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).1 i]
    exact plusCoeff_target_ctCurrentLeft f k R j0
  have hqFactor : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_target_ctCurrentLeft f k R j0, hi, hP2, hpc]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctCurrentLeft f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hs, Function.update_self, LC.mk.injEq,
    C1 j0, C3 j0, Q1, Q3, hq2, hqFactor]
  rcases ha with h | h <;>
    simp [h]

/-- **[R.15a.3.p2j.h254]** The Jacobian factor [GE.E14m] of `T_{0}Γ` of the left `ctCurrent`
handbag at the light-front variables `ℓ` (`q_T = 0`): a constant times `|(‖p_T‖²/2)(−p⁺⁻²)|`,
`p = lfMom R q 2 ℓ` the light-front part of the cut line (slope [R.15a.3.p2j.h210]; the hard cut
momentum at `k̂⁺ = 0` is `q`). -/
theorem hardMap_snd_target_ctCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (ctCurrentLeft f)) (hR : routing (ctCurrentLeft f) = some R)
    (ℓ : LoopMomenta (ctCurrentLeft f)) :
    (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 =
      Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
        |‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (-((lfMom R k.q 2 ℓ).1 ^ 2)⁻¹)| := by
  have hj := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentLeft f R
  have hq2 := qCoeff_two_ctCurrentLeft f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctCurrentLeft f R j0)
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
    rw [plusCoeff_target_ctCurrentLeft]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cutReps_ctHandbags f).1 j0 hα
  have hne' : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff 2 j0 ≠ 0 := by rw [hr]; exact hne
  have heik : eikCoord (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route j0 = false := by
    rw [hr]; exact (eikCoord_ctHandbags f).1 R j0
  have hasm := lineMomentum_assembleD_of_oneCut _ 2 j0 (hj · j0) (cutReps_ctHandbags f).1 hne'
    heik 0 ℓ 0
  rw [hr, hkq] at hasm
  have hsl := solveLoops_eq_of_oneCut _ 2 j0 (hj · j0) (cutReps_ctHandbags f).1 hne' heik
  have hcl : cutLoop (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))))).idxOf j0 <
        (cutReps (Γ := ctCurrentLeft f)).length := by
    simp [hsl, (cutReps_ctHandbags f).1]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (ctCurrentLeft f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  have hP2 : ∀ (L : FullLoop (ctCurrentLeft f)) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom
        ((cutReps (Γ := ctCurrentLeft f)).get i) (Function.update L j0 ⟨0, m, v⟩) =
          ⟨(factorKin k).q.plus, (factorKin k).q.minus, (factorKin k).q.perp⟩ := by
    intro L m v
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).1 i, propMom_two_target_ctCurrentLeft f (factorKin k) R]
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq2]
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := ctCurrentLeft f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).1 i]
    exact plusCoeff_target_ctCurrentLeft f k R j0
  have hlc : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff
        ((cutReps (Γ := ctCurrentLeft f)).get i) j0 = R.loopCoeff 2 j0 := by
    rw [hr, cutReps_get_of_oneCut 2 (cutReps_ctHandbags f).1 i]
  have hsl' : ∀ k', cutSlope (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 0 0 (assembleD (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0) j0 k' =
          -(‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / (2 * (lfMom R k.q 2 ℓ).1) / (lfMom R k.q 2 ℓ).1) := by
    intro k'
    rw [cutSlope_of_oneCut _ 2 j0 (hj · j0) (cutReps_ctHandbags f).1 hne' heik _ k']
    simp only [cutTarget, hr, hkq, hasm, LF.onShell, LF.onShellMinus, mul_zero, zero_div,
      sub_zero, lfMom]
  have habs : |(R.loopCoeff 2 j0 : ℝ)| = 1 := by rcases ha with h | h <;> simp [h]
  unfold hardMap
  simp only [hardPlus_target_ctCurrentLeft f k R j0, hi, hP2, hpc, hlc, hcl,
    hidx, ↓reduceDIte, hsl', habs, ↓reduceIte]
  have e : ∀ X p : ℝ, -(X / (2 * p) / p) = X / 2 * (-(p ^ 2)⁻¹) := by intro X p; ring
  rw [e]
  ring

/-- **[R.15a.3.p2j.h256]** In the DIS frame [GE.3a], `−q⁺ = x_N P⁺ < P⁺` for `0 < x < 1`
(`x_N ≤ x`). -/
theorem disKin_neg_q_plus_lt {th : QCDTheory} (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) {x : ℝ} (Q μ : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    -(disKin th ct T i x Q μ).q.plus < T.Pplus := by
  have h0 : 0 ≤ 4 * x ^ 2 * T.m ^ 2 / Q ^ 2 := by positivity
  have hs : 1 ≤ Real.sqrt (1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith)
  have hxN : xNachtmann T.m x Q < 1 := by
    unfold xNachtmann
    rw [div_lt_one (by positivity)]
    linarith
  have hP := T.Pplus_pos
  show -(-(xNachtmann T.m x Q * T.Pplus)) < T.Pplus
  rw [neg_neg]
  nlinarith

/-- **[R.15a.3.p2j.h256.h1]** The leading-power photon samples the Bjorken fraction,
which is strictly inside the target support for `0 < x < 1`. -/
theorem factorKin_neg_q_plus_mem {nf : ℕ} (k : Kin nf) (hx : 0 < k.x) (hx1 : k.x < 1) :
    -(factorKin k).q.plus ∈ Set.Ioo 0 k.T.Pplus := by
  have hzero : xNachtmann 0 k.x k.Q = k.x := by norm_num [xNachtmann]
  have hplus : -(factorKin k).q.plus = k.x * k.T.Pplus := by
    simp [Kin.q, photonMom, hzero]
  rw [hplus]
  exact ⟨mul_pos hx k.T.Pplus_pos, mul_lt_of_lt_one_left k.T.Pplus_pos hx1⟩

end CtGraphs

end DISFact
