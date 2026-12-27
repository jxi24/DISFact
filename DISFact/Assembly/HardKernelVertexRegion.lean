import DISFact.Assembly.TwoCutValue
import DISFact.Assembly.OrderTwoLadderPdf

/-!
# [P4.h13.reg.e9] The value of a region term with one cut line and one virtual loop

Loop `k` enters the hard cut line `hq`, loop `j` is virtual and not on the cut line. The cut condition fixes
`k⁺ = −q̂⁺/a`, the cut Jacobian [GE.E14a] is `1`, and the minus component of loop `j` is integrated with the
value [LF.27a]. For an integrable pre-integrand it is the Lebesgue integral.
-/

namespace DISFact.GE

open MeasureTheory CtGraphs

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.e9.h1]** With one cut line `c` that depends on loop `k` only, `k` is the solve loop
[GE.E14g]. -/
theorem solveLoops_eq_of_free (t : Term Γ) {c : Fin Γ.g.nH} (hc : cutReps (Γ := Γ) = [c])
    {k : Fin Γ.g.loops} (hk : t.route.loopCoeff c k ≠ 0) (ek : eikCoord t.route k = false)
    (hj : ∀ i, i ≠ k → t.route.loopCoeff c i = 0) : solveLoops t = [k] := by
  rw [solveLoops_of_oneCut t hc, solveStep]
  cases h : coordLoop t c with
  | some i =>
    have h2 := List.find?_some h
    simp only [Bool.and_eq_true, bne_iff_ne] at h2
    have : i = k := by by_contra hi; exact h2.1.1 (hj i hi)
    simp [this]
  | none =>
    dsimp only
    cases h' : (List.finRange Γ.g.loops).find? (fun j' => t.route.loopCoeff c j' != 0 &&
        !([] : List (Fin Γ.g.loops)).contains j' &&
          !([c].filterMap (coordLoop t)).contains j' && !eikCoord t.route j') with
    | none =>
      rw [List.find?_eq_none] at h'
      exact absurd (by simp [hk, ek, h]) (h' k (List.mem_finRange _))
    | some i =>
      have h2 := List.find?_some h'
      simp only [Bool.and_eq_true, bne_iff_ne] at h2
      have : i = k := by by_contra hi; exact h2.1.1.1 (hj i hi)
      simp [this]

/-- **[P4.h13.reg.e9.d1]** Two loops and one cut line `hq`, which carries `a = ±1` times loop `k` and not
loop `j`. The factors of `hq` see `k⁺` and `q̂` only. -/
structure OneCutLoop (t : Term Γ) (k j : Fin Γ.g.loops) (hq : Fin Γ.g.nH) (a : ℤ) : Prop where
  ne : k ≠ j
  all : ∀ i, i = k ∨ i = j
  reps : cutReps (Γ := Γ) = [hq]
  ha : a = 1 ∨ a = -1
  qk : t.route.loopCoeff hq k = a
  qj : t.route.loopCoeff hq j = 0
  ek : eikCoord t.route k = false
  hard : t.hardPlus = some k
  pq : plusCoeff t k hq = a
  lq : ltCoeff t (Pi.single j 1) hq = 0
  mom : ∀ L : FullLoop Γ, t.factorTerm.propMom hq L =
    ⟨a * (L k).plus + t.factorTerm.kin.q.plus, t.factorTerm.kin.q.minus, 0⟩

/-- **[P4.h13.reg.e9.d2]** The momenta of [GE.E29k] for one cut line: loop `k` at the blob's `(k⁻, k_T)` with
`k⁺ = −q̂⁺/a`, loop `j` at `(l⁺, l_T)` with free minus component `m`. -/
noncomputable def oneCutMom (k j : Fin Γ.g.loops) (a : ℤ) (qp : ℝ) (ℓ : LoopMomenta Γ) (m : ℝ) :
    FullLoop Γ := fun i =>
  if i = k then ⟨-qp / a, (ℓ k).1, (ℓ k).2⟩ else ⟨(ℓ j).1, m, (ℓ j).2⟩

namespace OneCutLoop

variable {t : Term Γ} {k j : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {a : ℤ}

/-- **[P4.h13.reg.e9.h2]** The solve loop is the hard one. -/
theorem solve (H : OneCutLoop t k j hq a) : solveLoops t = [k] :=
  solveLoops_eq_of_free t H.reps (by rw [H.qk]; rcases H.ha with h | h <;> rw [h] <;> decide) H.ek
    fun i hi => by rw [(H.all i).resolve_left hi, H.qj]

/-- **[P4.h13.reg.e9.h3]** Loop `k` is on the cut. -/
theorem cut_k (H : OneCutLoop t k j hq a) : cutLoop t k = true := by simp [cutLoop, H.solve]

/-- **[P4.h13.reg.e9.h3]** Loop `j` is free. -/
theorem cut_j (H : OneCutLoop t k j hq a) : cutLoop t j = false := by
  simp [cutLoop, H.solve, H.ne.symm]

/-- **[P4.h13.reg.e9.h4]** The hard cut line [GE.E14n]. -/
theorem hardCut_eq (H : OneCutLoop t k j hq a) : ∃ i, hardCut t k = some i :=
  hardCut_isSome_of_oneCut t hq H.reps k (by
    rw [H.pq]; rcases H.ha with h | h <;> rw [h] <;> norm_num)

/-- **[P4.h13.reg.e9.h5]** The cut Jacobian [GE.E14a] is `1`: the factor of the only cut line is in
[GE.E29k]. -/
theorem cutJac_eq (H : OneCutLoop t k j hq a) (ℓ : LoopMomenta Γ) : cutJac t ℓ = 1 := by
  let _ : Unique (Fin (cutReps (Γ := Γ)).length) :=
    { default := ⟨0, by simp [H.reps]⟩
      uniq := fun i => Fin.ext (cutIdx_val_eq_zero hq H.reps i) }
  obtain ⟨i, hi⟩ := H.hardCut_eq
  have hc : hardCutOf t = some i := by
    unfold hardCutOf
    rw [H.hard]
    exact hi
  have hmat : ∀ i i', cutMat t i i' = (a : ℝ) := by
    intro i i'
    have h0 := cutIdx_val_eq_zero hq H.reps i'
    simp only [cutMat, H.solve, h0, cutReps_get_of_oneCut hq H.reps i]
    exact congrArg (Int.cast : ℤ → ℝ) H.qk
  rw [cutJac, Matrix.det_unique, hmat, Fintype.prod_subsingleton _ i, ite_eq_left hc]
  rcases H.ha with h | h <;> simp [h]

/-- **[P4.h13.reg.e9.h5a]** The hard cut line does not contain `l_T` [GE.E14v]. -/
theorem not_hasLT (H : OneCutLoop t k j hq a) : ¬ hardCutHasLT t (Pi.single j 1) :=
  not_hardCutHasLT t _ fun i _ => by rw [cutReps_get_of_oneCut hq H.reps i, H.lq]

/-- **[P4.h13.reg.e9.h6] On-shell hard kinematics [GE.E29k] with one cut line and a virtual loop.** -/
theorem hardMapBlob_eq (H : OneCutLoop t k j hq a) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : hardMapBlob t (Pi.single j 1) lsq ℓ m =
      (oneCutMom k j a t.factorTerm.kin.q.plus ℓ (m ⟨j, H.cut_j⟩),
        Real.pi * (if 0 < t.factorTerm.kin.q.minus then 1 else 0) / |t.factorTerm.kin.q.minus|) := by
  obtain ⟨i, hi⟩ := H.hardCut_eq
  have habs : |(a : ℝ)| = 1 := by rcases H.ha with h | h <;> rw [h] <;> norm_num
  unfold hardMapBlob
  rw [H.hard]
  dsimp only
  rw [hi]
  dsimp only
  rw [cutReps_get_of_oneCut hq H.reps i, H.mom, H.pq, H.lq, H.qk, ite_eq_left H.cut_k,
    Function.update_self, habs]
  refine Prod.ext ?_ (by simp)
  funext i
  dsimp only
  unfold oneCutMom
  rcases H.all i with rfl | rfl
  · rw [Function.update_self, ite_eq_left rfl]
    congr 1
    simp
  · rw [Function.update_of_ne H.ne.symm, ite_eq_right H.ne.symm]
    unfold assembleD
    rw [dite_eq_right (by rw [H.cut_j]; exact Bool.false_ne_true)]

/-- **[P4.h13.reg.e9.a] The value [GE.E29l] with one cut line and a virtual loop**, with the value [LF.27a]
of the minus integral. -/
theorem termEvalDBlobAt_eq_minusValue (H : OneCutLoop t k j hq a) (lsq η : ℝ) (ℓ : LoopMomenta Γ)
    (ε : ℂ) :
    termEvalDBlobAt t true (Pi.single j 1) lsq ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
        LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
          ((Real.pi * (if 0 < t.factorTerm.kin.q.minus then 1 else 0) /
            |t.factorTerm.kin.q.minus| : ℝ) : ℂ) *
          preIntegrandD t ⟨Pi.single j 1, oneCutMom k j a t.factorTerm.kin.q.plus ℓ
            (m ⟨j, H.cut_j⟩), lsq, true⟩ η (4 - 2 * ε) := by
  unfold termEvalDBlobAt
  simp only [H.hardMapBlob_eq, H.cutJac_eq, ite_true, Complex.ofReal_one, mul_one]

/-- **[P4.h13.reg.e9] The value [GE.E29l] with one cut line and a virtual loop**, for a pre-integrand that is
integrable in the minus component of the loop. -/
theorem termEvalDBlobAt_eq (H : OneCutLoop t k j hq a) (lsq η : ℝ) (ℓ : LoopMomenta Γ) (ε : ℂ)
    (hF : Integrable fun m : ℝ => preIntegrandD t ⟨Pi.single j 1,
      oneCutMom k j a t.factorTerm.kin.q.plus ℓ m, lsq, true⟩ η (4 - 2 * ε)) :
    termEvalDBlobAt t true (Pi.single j 1) lsq ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
        (((Real.pi * (if 0 < t.factorTerm.kin.q.minus then 1 else 0) /
            |t.factorTerm.kin.q.minus| : ℝ) : ℂ) *
          ∫ m : ℝ, preIntegrandD t ⟨Pi.single j 1,
            oneCutMom k j a t.factorTerm.kin.q.plus ℓ m, lsq, true⟩ η (4 - 2 * ε)) := by
  let _ : Unique (FreeLoop t) :=
    { default := ⟨j, H.cut_j⟩
      uniq := fun i => Subtype.ext ((H.all i.1).resolve_left fun h => by
        have := i.2; rw [h, H.cut_k] at this; exact Bool.noConfusion this) }
  have hv := (volume_preserving_funUnique (FreeLoop t) ℝ).integrable_comp_of_integrable hF
  rw [H.termEvalDBlobAt_eq_minusValue, LF.minusValue_eq_integral]
  · rw [integral_const_mul]
    refine congrArg _ (congrArg _ ?_)
    exact integral_fun_unique_real (ι := FreeLoop t) fun m => preIntegrandD t ⟨Pi.single j 1,
      oneCutMom k j a t.factorTerm.kin.q.plus ℓ m, lsq, true⟩ η (4 - 2 * ε)
  · refine Integrable.const_mul ?_ _
    have h2 : ∀ iF : Fintype (FreeLoop t), iF = Unique.fintype := fun _ => Subsingleton.elim _ _
    rw [h2 (Subtype.fintype _)]
    exact hv

end OneCutLoop

end DISFact.GE
