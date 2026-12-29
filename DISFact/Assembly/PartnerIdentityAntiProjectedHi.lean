import DISFact.Assembly.PartnerIdentityAntiProjectedLimit
import DISFact.Assembly.PartnerIdentityProjectedHi

/-! # H3 integrability of the projected antiquark current counterterms -/

namespace DISFact

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology
open scoped BigOperators

variable {nf : ℕ}

/-- **[R.15a.3.p2m.h144]** The two antiquark target-leg momenta coincide at the hard map. -/
theorem antiHandbag_ks_apply (f : Fin nf) (m : LC)
    (j : Fin ([(.antiquark f, true), (.quark f, false)] : List (FieldKind nf × Bool)).length) :
    (![m, m] : Fin 2 → LC) j = m := by
  fin_cases j <;> rfl

/-- **[R.15a.3.p2m.h136]** H3 Hölder continuity at a fixed positive antiquark plus component. -/
theorem continuous_antiHandbagAmp_proj {nf : ℕ} (k : Kin nf) (hT : k.T.CollinearScaling)
    (f : Fin nf) {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus) (x : Fin 3 × Fin 4 × Fin 4) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      antiHandbagAmp k f ⟨A, z.1, z.2⟩ ⟨A, z.1, z.2⟩ x) := by
  have hP := k.T.Pplus_pos
  have ht0 : 0 < A / k.T.Pplus := div_pos hA hP
  have ht1 : A / k.T.Pplus < 1 := (div_lt_one hP).2 hAP
  set t0 := A / k.T.Pplus with ht0def
  set δ := min t0 (1 - t0) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min ht0 (by linarith))
  have hδ1 : δ ≤ t0 := by have := min_le_left t0 (1 - t0); rw [hδdef]; linarith
  have hδ2 : t0 ≤ 1 - δ := by have := min_le_right t0 (1 - t0); rw [hδdef]; linarith
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  simp only [antiHandbagAmp]
  refine continuousAt_amp_of_holder hT [(.antiquark f, true), (.quark f, false)] _ _
    (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩]) z0 ?_ hδ
    (Eventually.of_forall fun z => interiorConserving_two_leg_handbag k.T (.antiquark f) (.quark f) _ hδ1 hδ2 hA)
  have hd : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      k.T.collinearDist (legs := [(.antiquark f, true), (.quark f, false)])
        ![(⟨A, z.1, z.2⟩ : LC), ⟨A, z.1, z.2⟩] ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩]) := by
    simp only [TargetSubgraph.collinearDist, antiHandbag_ks_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, List.length_cons, List.length_nil]
    fun_prop
  have h0 : k.T.collinearDist (legs := [(.antiquark f, true), (.quark f, false)])
      ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩]
        ![(⟨A, z0.1, z0.2⟩ : LC), ⟨A, z0.1, z0.2⟩] = 0 := by
    simp [TargetSubgraph.collinearDist]
  have := hd.tendsto z0
  rwa [h0] at this

/-- **[R.15a.3.p2m.h137]** H3 decay at a fixed positive antiquark plus component. -/
theorem exists_antiHandbagAmp_proj_bound {nf : ℕ} (k : Kin nf) (hT : k.T.CollinearScaling)
    (f : Fin nf) {A : ℝ} (hA : 0 < A) (hAP : A < k.T.Pplus) (x : Fin 3 × Fin 4 × Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ‖antiHandbagAmp k f ⟨A, m, v⟩ ⟨A, m, v⟩ x‖ ≤
        C * ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
  obtain ⟨η, -, -, hdec⟩ := hT.decayMargin.margin
  obtain ⟨C, -, hC⟩ := hdec [(.antiquark f, true), (.quark f, false)]
    (Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (Fin.cons x.1 (Fin.cons x.1 finZeroElim))
    _ (k.T.margin_pos hAP) 2
  have hP := k.T.Pplus_pos
  have hc0p : 0 < (|A / k.T.Pplus| ^ (1 - η)) ^ 2 :=
    pow_pos (Real.rpow_pos_of_pos (abs_pos.2 (div_pos hA hP).ne') _) 2
  refine ⟨max C 0 / (|A / k.T.Pplus| ^ (1 - η)) ^ 2, by positivity, fun m v => ?_⟩
  have h := hC ![⟨A, m, v⟩, ⟨A, m, v⟩] (k.T.two_leg_margin _ _ _ le_rfl)
  simp only [TargetSubgraph.decayWeight, antiHandbag_ks_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, List.length_cons, List.length_nil] at h
  have hdot : LC.dot ⟨A, m, v⟩ ⟨A, m, v⟩ = 2 * A * m - ‖v‖ ^ 2 := by
    simp only [LC.dot, real_inner_self_eq_norm_sq]; ring
  rw [hdot] at h
  have hW : 0 ≤ ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 :=
    sq_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0p, mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW)

/-- **[R.15a.3.p2m.h138]** The projected antiquark current-counterterm target-leg momenta at the hard map. -/
theorem hardMap_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentLeft f)) (hR : routing (antiCtCurrentLeft f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (antiCtCurrentLeft f)) (j : Fin (antiCtCurrentLeft f).g.loops) :
    ((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 j).plus =
          -(factorKin k).q.plus * R.loopCoeff 2 j ∧
    (Term.base k R).vertexMom 0 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ ∧
    lcNeg ((Term.base k R).vertexMom 1 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1) =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain rfl := hj j j0
  obtain ⟨C1, Q1, C3, Q3⟩ := coeff_antiCtCurrentLeft f R
  have hq2 := qCoeff_two_antiCtCurrentLeft f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentLeft f R j0)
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
    rw [plusCoeff_target_antiCtCurrentLeft]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cut_data_antiCtCurrent f).2.2.1 j0 hα
  have hvb : ∀ (h : Fin (antiCtCurrentLeft f).g.nH) (L : FullLoop (antiCtCurrentLeft f)),
      (Term.base k R).vertexMom h L = lineMomentum R k.q h L := by
    intro h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.1
    (by rw [hr]; exact hne) (by rw [hr]; exact (eikCoord_antiCtHandbags f).1 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom, hvb]
  rw [← hasm]
  have hP2 : ∀ L, (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom ((cutReps (Γ := antiCtCurrentLeft f)).get i)
        L = lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
    intro L
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.1 i]
    exact propMom_two_target_antiCtCurrentLeft f (factorKin k) R L
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := antiCtCurrentLeft f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.1 i]
    exact plusCoeff_target_antiCtCurrentLeft f k R j0
  have hqFactor : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_target_antiCtCurrentLeft f k R j0, hi, hP2, hpc]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiCtCurrentLeft f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hs, Function.update_self, LC.mk.injEq,
    C1 j0, C3 j0, Q1, Q3, hq2, hqFactor]
  rcases ha with h | h <;>
    simp [h]

/-- **[R.15a.3.p2m.h139]** The hard-map Jacobian for the projected antiquark current counterterm. -/
theorem hardMap_snd_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentLeft f)) (hR : routing (antiCtCurrentLeft f) = some R)
    (ℓ : LoopMomenta (antiCtCurrentLeft f)) :
    (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 =
      Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
        |‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (-((lfMom R k.q 2 ℓ).1 ^ 2)⁻¹)| := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentLeft f R
  have hq2 := qCoeff_two_antiCtCurrentLeft f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentLeft f R j0)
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
    rw [plusCoeff_target_antiCtCurrentLeft]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cut_data_antiCtCurrent f).2.2.1 j0 hα
  have hne' : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff 2 j0 ≠ 0 := by rw [hr]; exact hne
  have heik : eikCoord (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route j0 = false := by
    rw [hr]; exact (eikCoord_antiCtHandbags f).1 R j0
  have hasm := lineMomentum_assembleD_of_oneCut _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.1 hne'
    heik 0 ℓ 0
  rw [hr, hkq] at hasm
  have hsl := solveLoops_eq_of_oneCut _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.1 hne' heik
  have hcl : cutLoop (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))))).idxOf j0 <
        (cutReps (Γ := antiCtCurrentLeft f)).length := by
    simp [hsl, (cut_data_antiCtCurrent f).2.2.1]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiCtCurrentLeft f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  have hP2 : ∀ (L : FullLoop (antiCtCurrentLeft f)) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom
        ((cutReps (Γ := antiCtCurrentLeft f)).get i) (Function.update L j0 ⟨0, m, v⟩) =
          ⟨(factorKin k).q.plus, (factorKin k).q.minus, (factorKin k).q.perp⟩ := by
    intro L m v
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.1 i]
    refine (propMom_two_target_antiCtCurrentLeft f (factorKin k) R _).trans ?_
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq2]
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := antiCtCurrentLeft f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.1 i]
    exact plusCoeff_target_antiCtCurrentLeft f k R j0
  have hlc : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff
        ((cutReps (Γ := antiCtCurrentLeft f)).get i) j0 = R.loopCoeff 2 j0 := by
    rw [hr, cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.1 i]
  have hsl' : ∀ k', cutSlope (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 0 0 (assembleD (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0) j0 k' =
          -(‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / (2 * (lfMom R k.q 2 ℓ).1) / (lfMom R k.q 2 ℓ).1) := by
    intro k'
    rw [cutSlope_of_oneCut _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.1 hne' heik _ k']
    simp only [cutTarget, hr, hkq, hasm, LF.onShell, LF.onShellMinus, mul_zero, zero_div,
      sub_zero, lfMom]
  have habs : |(R.loopCoeff 2 j0 : ℝ)| = 1 := by rcases ha with h | h <;> simp [h]
  unfold hardMap
  simp only [hardPlus_target_antiCtCurrentLeft f k R j0, hi, hP2, hpc, hlc, hcl,
    hidx, ↓reduceDIte, hsl', habs, ↓reduceIte]
  have e : ∀ X p : ℝ, -(X / (2 * p) / p) = X / 2 * (-(p ^ 2)⁻¹) := by intro X p; ring
  rw [e]
  ring

/-- **[R.15a.3.p2m.h141]** The projected antiquark current-counterterm target-leg momenta at the hard map. -/
theorem hardMap_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentRight f)) (hR : routing (antiCtCurrentRight f) = some R)
    (hq : k.q.perp = 0) (ℓ : LoopMomenta (antiCtCurrentRight f)) (j : Fin (antiCtCurrentRight f).g.loops) :
    ((hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 j).plus =
          -(factorKin k).q.plus * R.loopCoeff 2 j ∧
    (Term.base k R).vertexMom 0 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1 =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ ∧
    lcNeg ((Term.base k R).vertexMom 1 (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).1) =
      ⟨-(factorKin k).q.plus, (legMom k.q (lfMom R k.q 2 ℓ)).minus, (legMom k.q (lfMom R k.q 2 ℓ)).perp⟩ := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain rfl := hj j j0
  obtain ⟨C1, Q1, C3, Q3⟩ := coeff_antiCtCurrentRight f R
  have hq2 := qCoeff_two_antiCtCurrentRight f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentRight f R j0)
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
    rw [plusCoeff_target_antiCtCurrentRight]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cut_data_antiCtCurrent f).2.2.2 j0 hα
  have hvb : ∀ (h : Fin (antiCtCurrentRight f).g.nH) (L : FullLoop (antiCtCurrentRight f)),
      (Term.base k R).vertexMom h L = lineMomentum R k.q h L := by
    intro h L
    simp [Term.vertexMom, Term.base, MomSub.id_apply]
  have hasm := lineMomentum_assembleD_of_oneCut (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.2
    (by rw [hr]; exact hne) (by rw [hr]; exact (eikCoord_antiCtHandbags f).2.1 R j0) 0 ℓ 0
  rw [hr, hkq] at hasm
  simp only [legMom, lfMom, hvb]
  rw [← hasm]
  have hP2 : ∀ L, (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom ((cutReps (Γ := antiCtCurrentRight f)).get i)
        L = lineMomentum R (factorKin k).q 2 (fun j => ⟨(L j).plus, 0, 0⟩) := by
    intro L
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.2 i]
    exact propMom_two_target_antiCtCurrentRight f (factorKin k) R L
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := antiCtCurrentRight f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.2 i]
    exact plusCoeff_target_antiCtCurrentRight f k R j0
  have hqFactor : (factorKin k).q.perp = 0 := rfl
  unfold hardMap
  simp only [hardPlus_target_antiCtCurrentRight f k R j0, hi, hP2, hpc]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiCtCurrentRight f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hs, Function.update_self, LC.mk.injEq,
    C1 j0, C3 j0, Q1, Q3, hq2, hqFactor]
  rcases ha with h | h <;>
    simp [h]

/-- **[R.15a.3.p2m.h142]** The hard-map Jacobian for the projected antiquark current counterterm. -/
theorem hardMap_snd_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiCtCurrentRight f)) (hR : routing (antiCtCurrentRight f) = some R)
    (ℓ : LoopMomenta (antiCtCurrentRight f)) :
    (hardMap (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0).2 =
      Real.pi * (if 0 < (factorKin k).q.minus then 1 else 0) / |(factorKin k).q.minus| *
        |‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (-((lfMom R k.q 2 ℓ).1 ^ 2)⁻¹)| := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentRight f R
  have hq2 := qCoeff_two_antiCtCurrentRight f R hR
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentRight f R j0)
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
    rw [plusCoeff_target_antiCtCurrentRight]; exact_mod_cast hne
  obtain ⟨i, hi⟩ := hardCut_isSome_of_oneCut _ 2 (cut_data_antiCtCurrent f).2.2.2 j0 hα
  have hne' : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff 2 j0 ≠ 0 := by rw [hr]; exact hne
  have heik : eikCoord (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route j0 = false := by
    rw [hr]; exact (eikCoord_antiCtHandbags f).2.1 R j0
  have hasm := lineMomentum_assembleD_of_oneCut _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.2 hne'
    heik 0 ℓ 0
  rw [hr, hkq] at hasm
  have hsl := solveLoops_eq_of_oneCut _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.2 hne' heik
  have hcl : cutLoop (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 = true := by simp [cutLoop, hsl]
  have hidx : (solveLoops (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R)))))).idxOf j0 <
        (cutReps (Γ := antiCtCurrentRight f)).length := by
    simp [hsl, (cut_data_antiCtCurrent f).2.2.2]
  have hs : ∀ (M : Type) [AddCommMonoid M] (g : Fin (antiCtCurrentRight f).g.loops → M),
      ∑ x, g x = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun x h => (h (hj x j0)).elim)
  have hP2 : ∀ (L : FullLoop (antiCtCurrentRight f)) (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm.propMom
        ((cutReps (Γ := antiCtCurrentRight f)).get i) (Function.update L j0 ⟨0, m, v⟩) =
          ⟨(factorKin k).q.plus, (factorKin k).q.minus, (factorKin k).q.perp⟩ := by
    intro L m v
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.2 i]
    refine (propMom_two_target_antiCtCurrentRight f (factorKin k) R _).trans ?_
    simp [lineMomentum, lcAdd, zlin, lcZsmul, hs, hq2]
  have hpc : plusCoeff (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) j0 ((cutReps (Γ := antiCtCurrentRight f)).get i) =
        R.loopCoeff 2 j0 := by
    rw [cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.2 i]
    exact plusCoeff_target_antiCtCurrentRight f k R j0
  have hlc : (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))).route.loopCoeff
        ((cutReps (Γ := antiCtCurrentRight f)).get i) j0 = R.loopCoeff 2 j0 := by
    rw [hr, cutReps_get_of_oneCut 2 (cut_data_antiCtCurrent f).2.2.2 i]
  have hsl' : ∀ k', cutSlope (addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))) 0 0 (assembleD (addPair (.quark 0 1)
        (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))) 0 0 ℓ 0) j0 k' =
          -(‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / (2 * (lfMom R k.q 2 ℓ).1) / (lfMom R k.q 2 ℓ).1) := by
    intro k'
    rw [cutSlope_of_oneCut _ 2 j0 (hj · j0) (cut_data_antiCtCurrent f).2.2.2 hne' heik _ k']
    simp only [cutTarget, hr, hkq, hasm, LF.onShell, LF.onShellMinus, mul_zero, zero_div,
      sub_zero, lfMom]
  have habs : |(R.loopCoeff 2 j0 : ℝ)| = 1 := by rcases ha with h | h <;> simp [h]
  unfold hardMap
  simp only [hardPlus_target_antiCtCurrentRight f k R j0, hi, hP2, hpc, hlc, hcl,
    hidx, ↓reduceDIte, hsl', habs, ↓reduceIte]
  have e : ∀ X p : ℝ, -(X / (2 * p) / p) = X / 2 * (-(p ^ 2)⁻¹) := by intro X p; ring
  rw [e]
  ring

section B69

open DISFact.GE MeasureTheory Filter Topology
open scoped BigOperators

/-- **[R.15a.3.p2m.h140]** H3 integrability for the projected antiquark current counterterm. -/
theorem integrable_termEvalDAt_target_antiCtCurrentLeft (f : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (hT : k.T.CollinearScaling) (R : MomentumRouting (antiCtCurrentLeft f))
    (hR : routing (antiCtCurrentLeft f) = some R) (hq : k.q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus)
    (hAP : -(factorKin k).q.plus < k.T.Pplus) (ε : ℂ) :
    Integrable (fun ℓ => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentLeft f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentLeft f R j0)
    rwa [C3] at this
  have hs : (R.loopCoeff 2 j0 : ℝ) ≠ 0 := by rcases ha with h | h <;> simp [h]
  let qHard := (factorKin k).q
  let P := (factorKin k).projectorP
  let v := lineMomentum R qHard 2 (fun j => ⟨-(qHard.plus * R.loopCoeff 2 j), 0, 0⟩)
  let d := 4 - 2 * ε
  let ab := photonSplit d P qHard k.Q k.i
  let M := (-ab.1) • photonChainMat d (cvec P) (cvec v) .metric +
    ab.2 • photonChainMat d (cvec P) (cvec v) .momenta
  set c : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => (projTr (((k.charge f : ℂ) ^ 2) • M)
      • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 with hc
  set G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m v =>
    ∑ x, antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x with hG
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentLeft f).g.loops))⁻¹ *
    ((Real.pi * (if 0 < qHard.minus then 1 else 0) / |qHard.minus| : ℝ) : ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) with hK
  have hGm : Measurable (Function.uncurry G) := by
    have : Continuous (Function.uncurry G) :=
      continuous_finsetSum _ fun x _ =>
        (continuous_antiHandbagAmp_proj k hT f hA hAP x).mul continuous_const
    exact this.measurable
  choose C hC0 hCb using fun x => exists_antiHandbagAmp_proj_bound k hT f hA hAP x
  have hGb : ∀ m v, ‖G m v‖ ≤ (∑ x, C x * ‖c x‖) *
      ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    intro m v
    calc ‖G m v‖ ≤ ∑ x, ‖antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x, C x * ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^
            (-(2 : ℝ))) ^ 2 * ‖c x‖ :=
          Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCb x m v) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have hF := (integrable_slope_slice_of_decay hGm hA k.T.m_pos.ne'
    (Finset.sum_nonneg fun x _ => mul_nonneg (hC0 x) (norm_nonneg _)) hGb (-k.q.minus)).const_mul K
  refine (integrable_comp_affine_loop j0 (hj · j0) _ hF hs
    ((R.qCoeff 2 : ℝ) • (k.q.plus, k.q.perp))).congr (Eventually.of_forall fun ℓ => ?_)
  simp only
  rw [← lfMom_eq R k.q 2 j0 (hj · j0) ℓ]
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_antiCtCurrentLeft f k R hR hq ℓ j0
  rw [termEvalDAt_target_antiCtCurrentLeft, preIntegrandD_antiCtCurrentLeft_target f k hk R _ rfl]
  dsimp only
  rw [hv0, hv1, show (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm =
      addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_antiCtCurrentLeft, hardMap_snd_target_antiCtCurrentLeft f k R hR]
  simp only [fun j => (hardMap_target_antiCtCurrentLeft f k R hR hq ℓ j).1]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  rw [hmn, hpp, hK, hG, hc, Complex.ofReal_mul]
  simp only [M, ab, P, v, d, qHard, handbagMat]
  ring

/-- **[R.15a.3.p2m.h143]** H3 integrability for the projected antiquark current counterterm. -/
theorem integrable_termEvalDAt_target_antiCtCurrentRight (f : Fin nf) (k : Kin nf)
    (hk : k.pdf = none) (hT : k.T.CollinearScaling) (R : MomentumRouting (antiCtCurrentRight f))
    (hR : routing (antiCtCurrentRight f) = some R) (hq : k.q.perp = 0)
    (hA : 0 < -(factorKin k).q.plus)
    (hAP : -(factorKin k).q.plus < k.T.Pplus) (ε : ℂ) :
    Integrable (fun ℓ => termEvalDAt (addPair (.quark 0 1) (kGluonsExcept {0} ∅
        (onShellHard (momProj {0} (Term.base k R))))) false 0 0 ℓ 0 ε) := by
  have hj := loop_eq_of_loops_one (Γ := antiCtCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (antiCtCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, C3, -⟩ := coeff_antiCtCurrentRight f R
  have ha : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_antiCtCurrentRight f R j0)
    rwa [C3] at this
  have hs : (R.loopCoeff 2 j0 : ℝ) ≠ 0 := by rcases ha with h | h <;> simp [h]
  let qHard := (factorKin k).q
  let P := (factorKin k).projectorP
  let v := lineMomentum R qHard 2 (fun j => ⟨-(qHard.plus * R.loopCoeff 2 j), 0, 0⟩)
  let d := 4 - 2 * ε
  let ab := photonSplit d P qHard k.Q k.i
  let M := (-ab.1) • photonChainMat d (cvec P) (cvec v) .metric +
    ab.2 • photonChainMat d (cvec P) (cvec v) .momenta
  set c : Fin 3 × Fin 4 × Fin 4 → ℂ := fun x => (projTr (((k.charge f : ℂ) ^ 2) • M)
      • ((2⁻¹ : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) x.2.1 x.2.2 with hc
  set G : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun m v =>
    ∑ x, antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x with hG
  set K : ℂ := ((2 * Real.pi : ℂ) ^ (4 * (antiCtCurrentRight f).g.loops))⁻¹ *
    ((Real.pi * (if 0 < qHard.minus then 1 else 0) / |qHard.minus| : ℝ) : ℂ) *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))) with hK
  have hGm : Measurable (Function.uncurry G) := by
    have : Continuous (Function.uncurry G) :=
      continuous_finsetSum _ fun x _ =>
        (continuous_antiHandbagAmp_proj k hT f hA hAP x).mul continuous_const
    exact this.measurable
  choose C hC0 hCb using fun x => exists_antiHandbagAmp_proj_bound k hT f hA hAP x
  have hGb : ∀ m v, ‖G m v‖ ≤ (∑ x, C x * ‖c x‖) *
      ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^ (-(2 : ℝ))) ^ 2 := by
    intro m v
    calc ‖G m v‖ ≤ ∑ x, ‖antiHandbagAmp k f ⟨-(factorKin k).q.plus, m, v⟩ ⟨-(factorKin k).q.plus, m, v⟩ x * c x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x, C x * ((1 + (|2 * -(factorKin k).q.plus * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / k.T.m ^ 2) ^
            (-(2 : ℝ))) ^ 2 * ‖c x‖ :=
          Finset.sum_le_sum fun x _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCb x m v) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  have hF := (integrable_slope_slice_of_decay hGm hA k.T.m_pos.ne'
    (Finset.sum_nonneg fun x _ => mul_nonneg (hC0 x) (norm_nonneg _)) hGb (-k.q.minus)).const_mul K
  refine (integrable_comp_affine_loop j0 (hj · j0) _ hF hs
    ((R.qCoeff 2 : ℝ) • (k.q.plus, k.q.perp))).congr (Eventually.of_forall fun ℓ => ?_)
  simp only
  rw [← lfMom_eq R k.q 2 j0 (hj · j0) ℓ]
  obtain ⟨-, hv0, hv1⟩ := hardMap_target_antiCtCurrentRight f k R hR hq ℓ j0
  rw [termEvalDAt_target_antiCtCurrentRight, preIntegrandD_antiCtCurrentRight_target f k hk R _ rfl]
  dsimp only
  rw [hv0, hv1, show (addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base k R))))).factorTerm =
      addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} (Term.base (factorKin k) R)))) from rfl,
    propMom_two_target_antiCtCurrentRight, hardMap_snd_target_antiCtCurrentRight f k R hR]
  simp only [fun j => (hardMap_target_antiCtCurrentRight f k R hR hq ℓ j).1]
  have hmn : (legMom k.q (lfMom R k.q 2 ℓ)).minus =
      ‖(lfMom R k.q 2 ℓ).2‖ ^ 2 / 2 * (lfMom R k.q 2 ℓ).1⁻¹ + -k.q.minus := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, LF.onShellMinus]; ring
  have hpp : (legMom k.q (lfMom R k.q 2 ℓ)).perp = (lfMom R k.q 2 ℓ).2 := by
    simp [legMom, lcAdd, lcZsmul, LF.onShell, hq]
  rw [hmn, hpp, hK, hG, hc, Complex.ofReal_mul]
  simp only [M, ab, P, v, d, qHard, handbagMat]
  ring

end B69

end CtGraphs

end DISFact
