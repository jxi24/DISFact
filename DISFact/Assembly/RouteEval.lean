import DISFact.Assembly.RoutePreint
import DISFact.Assembly.RelabelTermEval

/-!
# [R.15a.3.p2.v76]–[R.15a.3.p2.v77] Minus solve, hard map and cut Jacobian along a loop relabelling

The solve of the cut lines [GE.E14c], the hard map [GE.E14m] and the cut Jacobian [GE.E14a], in the
form [R.15a.3.p2.v56a]–[v56f], transport along a `LoopFlip`. The virtual-loop value [LF.27a] damps the
free minus components on one side of the real axis, so its transport needs the sign `+1` on the damped
loops (see B100).
-/

namespace DISFact

open MeasureTheory

namespace LF

/-- **[R.15a.3.p2.v76]** The virtual-loop value [LF.27a] under a relabelling of the variables with
signs that are `+1` on the damped ones. -/
theorem minusValue_flip {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (s : ι → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (S : ι → Bool) (S' : κ → Bool) (hS : ∀ i, S' (e i) = S i)
    (hd : ∀ i, S i = true → s i = 1) (F : (ι → ℝ) → ℂ) :
    minusValue S' (fun m => F fun i => s i * m (e i)) = minusValue S F := by
  have hmp : MeasurePreserving (fun (m : κ → ℝ) (i : ι) => s i * m (e i)) volume volume := by
    have h1 : MeasurePreserving (fun (m : κ → ℝ) (i : ι) => m (e i)) volume volume :=
      (volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e).symm
    have h2 : MeasurePreserving (fun (m : ι → ℝ) (i : ι) => s i * m i) volume volume := by
      refine volume_preserving_pi fun i => ?_
      rcases hs i with h | h
      · rw [show (HMul.hMul (s i) : ℝ → ℝ) = id from funext fun x => by simp [h]]
        exact MeasurePreserving.id _
      · rw [show (HMul.hMul (s i) : ℝ → ℝ) = Neg.neg from funext fun x => by simp [h]]
        exact Measure.measurePreserving_neg _
    exact h2.comp h1
  have hemb : MeasurableEmbedding (fun (m : κ → ℝ) (i : ι) => s i * m (e i)) := by
    refine Continuous.measurableEmbedding (by fun_prop) fun a b h => ?_
    funext k
    have hk := congrFun h (e.symm k)
    simp only [Equiv.apply_symm_apply] at hk
    rcases hs (e.symm k) with h' | h' <;> rw [h'] at hk <;> linarith
  unfold minusValue
  refine congrArg _ (funext fun ε => ?_)
  rw [← hmp.integral_comp hemb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  refine congrArg (· * _) ?_
  unfold lfDamp
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hS]
  by_cases h : S i = true
  · simp [h, hd i h]
  · simp [h]

end LF

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

namespace LoopFlip

variable {R R' : MomentumRouting Γ} (L : LoopFlip R R')

/-- **[R.15a.3.p2.v77a]** Loop momenta without minus components, of `R` from those of `R'`. -/
noncomputable def mom3 (ℓ : LoopMomenta Γ) : LoopMomenta Γ :=
  fun j => ((L.s j : ℝ) * (ℓ (L.e j)).1, (L.s j : ℝ) • (ℓ (L.e j)).2)

/-- **[R.15a.3.p2.v77b]** The signs are `±1`. -/
theorem s_cases (j : Fin Γ.g.loops) : L.s j = 1 ∨ L.s j = -1 :=
  mul_self_eq_one_iff.mp (L.sq j)

/-- **[R.15a.3.p2.v77c]** The plus coefficient [GE.E29a] as a sum. -/
theorem plusCoeff_eq_sum (t : Term Γ) (k : Fin Γ.g.loops) (h : Fin Γ.g.nH) :
    plusCoeff t k h = ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j k).plus := by
  simp only [plusCoeff, Term.propMom, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply]
  simp [apply_ite]

/-- **[R.15a.3.p2.v77d]** The plus coefficient of the transported term. -/
theorem plusCoeff_term {t : Term Γ} (ht : t.route = R) (k : Fin Γ.g.loops) (h : Fin Γ.g.nH) :
    plusCoeff (L.term t) (L.e k) h = L.s k * plusCoeff t k h := by
  subst ht
  rw [plusCoeff_eq_sum, plusCoeff_eq_sum, Finset.mul_sum, ← Equiv.sum_comp L.e]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := L.sq_real j
  simp only [term, sub, L.loop, Equiv.symm_apply_apply]
  push_cast
  linear_combination (t.route.loopCoeff h j * L.s k * (t.lsub h j k).plus : ℝ) * hj

variable {t : Term Γ} (ht : t.route = R)
include ht

/-- **[R.15a.3.p2.v77e]** The on-shell plus target [GE.E15m2] of a cut line transports. -/
theorem cutTargetPlus_term (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : FullLoop Γ) (h : Fin Γ.g.nH) :
    cutTargetPlus (L.term t) dir lsq ℓ h = cutTargetPlus t (L.dirOf dir) lsq (L.mom ℓ) h := by
  have h1 : lineMomentum (L.term t).route (L.term t).kin.q h ℓ =
      lineMomentum t.route t.kin.q h (L.mom ℓ) := by
    subst ht; exact L.lineMomentum_eq _ _ _
  simp only [cutTargetPlus, h1, L.ltCoeff_term ht]

variable {n : ℕ} (g : Fin n → Fin Γ.g.nH)

/-- **[R.15a.3.p2.v77f]** The hard cut line [R.15a.3.p2.v56c] transports. -/
theorem coreHardCut_term (k : Fin Γ.g.loops) :
    coreHardCut (L.term t) g (L.e k) = coreHardCut t g k := by
  have hk : (L.s k : ℝ) ≠ 0 := by exact_mod_cast L.s_ne_zero k
  have h1 : ∀ i, (plusCoeff (L.term t) (L.e k) (g i) ≠ 0) = (plusCoeff t k (g i) ≠ 0) := fun i => by
    rw [L.plusCoeff_term ht]; simp [hk]
  have h2 : ∀ i, ((L.term t).route.loopCoeff (g i) (L.e k) == 0) =
      (t.route.loopCoeff (g i) k == 0) := fun i => by
    subst ht
    rw [show (L.term t).route = R' from rfl, L.loop]
    simp [L.s_ne_zero k]
  unfold coreHardCut
  simp only [h1, h2]

/-- **[R.15a.3.p2.v77g]** The orientation of the solve loop in column `i` (`1` if there is none). -/
def colSign (_ht : t.route = R) (S : List (Fin Γ.g.loops)) (i : Fin n) : ℝ :=
  (S[(i : ℕ)]?).elim 1 fun j => (L.s j : ℝ)

/-- **[R.15a.3.p2.v77h]** The cut matrix [R.15a.3.p2.v56a] changes by the signs of its columns. -/
theorem coreMat_term (S : List (Fin Γ.g.loops)) :
    coreMat (L.term t) g (S.map L.e) =
      coreMat t g S * Matrix.diagonal (L.colSign (n := n) ht S) := by
  subst ht
  ext i i'
  rw [Matrix.mul_diagonal]
  simp only [coreMat, colSign, List.getElem?_map]
  cases S[(i' : ℕ)]? with
  | none => simp
  | some j =>
    simp only [Option.map_some, Option.elim_some, show (L.term t).route = R' from rfl, L.loop]
    push_cast
    ring

/-- **[R.15a.3.p2.v77i]** The column signs square to `1`. -/
theorem colSign_sq (S : List (Fin Γ.g.loops)) (i : Fin n) :
    L.colSign ht S i * L.colSign ht S i = 1 := by
  unfold colSign
  cases S[(i : ℕ)]? with
  | none => simp
  | some j => exact L.sq_real j

/-- **[R.15a.3.p2.v77j]** The inverse cut matrix changes by the signs of its rows. -/
theorem coreMat_inv_term (S : List (Fin Γ.g.loops)) (v : Fin n → ℝ) (i : Fin n) :
    Matrix.mulVec (coreMat (L.term t) g (S.map L.e))⁻¹ v i =
      L.colSign ht S i * Matrix.mulVec (coreMat t g S)⁻¹ v i := by
  have hD : (Matrix.diagonal (L.colSign (n := n) ht S))⁻¹ =
      Matrix.diagonal (L.colSign (n := n) ht S) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    simp only [L.colSign_sq ht S, Matrix.diagonal_one]
  rw [L.coreMat_term ht g S, Matrix.mul_inv_rev, hD, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]

/-- **[R.15a.3.p2.v77k]** The determinant of the cut matrix changes by a sign. -/
theorem abs_det_coreMat_term (S : List (Fin Γ.g.loops)) :
    |(coreMat (L.term t) g (S.map L.e)).det| = |(coreMat t g S).det| := by
  have h : |∏ i : Fin n, L.colSign ht S i| = 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases mul_self_eq_one_iff.mp (L.colSign_sq ht S i) with h | h <;> simp [h]
  rw [L.coreMat_term ht g S, Matrix.det_mul, Matrix.det_diagonal, abs_mul, h, mul_one]

/-- **[R.15a.3.p2.v77l0]** The hard cut line of the term transports. -/
theorem bind_coreHardCut_term : (L.term t).hardPlus.bind (coreHardCut (L.term t) g) =
    t.hardPlus.bind (coreHardCut t g) := by
  rw [show (L.term t).hardPlus = t.hardPlus.map L.e from rfl]
  cases t.hardPlus with
  | none => rfl
  | some k => exact L.coreHardCut_term ht g k

/-- **[R.15a.3.p2.v77l1]** The term read by a cut line [R.15a.3.p2.v56c1] transports. -/
theorem coreCutTerm_term (i : Fin n) :
    coreCutTerm (L.term t) g i = L.term (coreCutTerm t g i) := by
  unfold coreCutTerm
  rw [L.bind_coreHardCut_term ht g]
  cases t.hardPlus.bind (coreHardCut t g) with
  | none => rfl
  | some i' => first | rfl | (dsimp only; split_ifs <;> rfl)

/-- **[R.15a.3.p2.v77l]** The cut Jacobian [R.15a.3.p2.v56d] transports. -/
theorem coreJac_term (S : List (Fin Γ.g.loops)) (ℓ : LoopMomenta Γ) :
    coreJac (L.term t) g (S.map L.e) ℓ = coreJac t g S (L.mom3 ℓ) := by
  have h2 : ∀ q h, lineMomentum (L.term t).route q h
        (fun j => (⟨0, (ℓ j).1, (ℓ j).2⟩ : LC)) =
      lineMomentum t.route q h
        (fun j => (⟨0, (L.mom3 ℓ j).1, (L.mom3 ℓ j).2⟩ : LC)) := fun q h => by
    have h3 : L.mom (fun j => (⟨0, (ℓ j).1, (ℓ j).2⟩ : LC)) =
        fun j => (⟨0, (L.mom3 ℓ j).1, (L.mom3 ℓ j).2⟩ : LC) := by
      funext j
      simp [mom, mom3, lcZsmul]
    subst ht
    rw [← h3]
    exact L.lineMomentum_eq _ _ _
  have hk : ∀ t' : Term Γ, (L.term t').kin = t'.kin := fun _ => rfl
  unfold coreJac
  simp only [L.bind_coreHardCut_term ht g, L.coreCutTerm_term ht g, hk, h2, L.abs_det_coreMat_term ht g S]

omit ht in
/-- **[R.15a.3.p2.v77m]** Membership in the mapped solve loops. -/
theorem contains_map (S : List (Fin Γ.g.loops)) (j : Fin Γ.g.loops) :
    (S.map L.e).contains (L.e j) = S.contains j := by
  simp [List.contains_eq_mem]

omit ht in
/-- **[R.15a.3.p2.v77n]** Positions in the mapped solve loops. -/
theorem idxOf_map (S : List (Fin Γ.g.loops)) (j : Fin Γ.g.loops) :
    (S.map L.e).idxOf (L.e j) = S.idxOf j := by
  induction S with
  | nil => rfl
  | cons a l ih => simp [List.idxOf_cons, ih]

/-- **[R.15a.3.p2.v77o]** The column sign at the position of a solve loop is that loop's sign. -/
theorem colSign_idxOf {S : List (Fin Γ.g.loops)} {j : Fin Γ.g.loops} (hj : S.contains j = true)
    (hi : S.idxOf j < n) : L.colSign (n := n) ht S ⟨S.idxOf j, hi⟩ = L.s j := by
  have hm : j ∈ S := by simpa [List.contains_eq_mem] using hj
  simp [colSign, List.getElem?_idxOf hm]

omit ht in
/-- **[R.15a.3.p2.v77p]** The free plus components of `R` from those of `R'`. -/
def freeOf (S : List (Fin Γ.g.loops))
    (m : {j : Fin Γ.g.loops // (S.map L.e).contains j = false} → ℝ) :
    {j : Fin Γ.g.loops // S.contains j = false} → ℝ :=
  fun j => (L.s j.1 : ℝ) * m ⟨L.e j.1, (L.contains_map S j.1).trans j.2⟩

/-- **[R.15a.3.p2.v77q] The solved momenta** [R.15a.3.p2.v56b] transport. -/
theorem coreAssemble_term (S : List (Fin Γ.g.loops)) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : {j : Fin Γ.g.loops // (S.map L.e).contains j = false} → ℝ) :
    L.mom (coreAssemble (L.term t) g (S.map L.e) dir lsq ℓ m) =
      coreAssemble t g S (L.dirOf dir) lsq (L.mom3 ℓ) (L.freeOf S m) := by
  have hL0 : L.mom (fun j => (⟨if h : (S.map L.e).contains j = true then 0
      else m ⟨j, by simpa using h⟩, (ℓ j).1, (ℓ j).2⟩ : LC)) =
      fun j => ⟨if h : S.contains j = true then 0
        else L.freeOf S m ⟨j, by simpa using h⟩, (L.mom3 ℓ j).1, (L.mom3 ℓ j).2⟩ := by
    funext j
    by_cases h : S.contains j = true
    · have h' := (L.contains_map S j).trans h
      simp only [mom, lcZsmul, mom3, h, h', dite_true, mul_zero]
    · have h' : ¬ (S.map L.e).contains (L.e j) = true := by rwa [L.contains_map S j]
      simp only [mom, lcZsmul, mom3, freeOf, h, h', Bool.false_eq_true, dite_false]
  have hlin : ∀ (q : LC) (h : Fin Γ.g.nH) (ℓ' : FullLoop Γ),
      lineMomentum (L.term t).route q h ℓ' = lineMomentum t.route q h (L.mom ℓ') := fun q h ℓ' => by
    subst ht; exact L.lineMomentum_eq _ _ _
  have hk : ∀ t' : Term Γ, (L.term t').kin = t'.kin := fun _ => rfl
  have hct : ∀ (i : Fin n) (ℓ' : FullLoop Γ) (h : Fin Γ.g.nH),
      cutTargetPlus (L.term (coreCutTerm t g i)) dir lsq ℓ' h =
        cutTargetPlus (coreCutTerm t g i) (L.dirOf dir) lsq (L.mom ℓ') h := fun i ℓ' h =>
    L.cutTargetPlus_term (t := coreCutTerm t g i) ht dir lsq ℓ' h
  funext j
  have hj := L.sq_real j
  by_cases h : S.contains j = true
  · have h' := (L.contains_map S j).trans h
    simp only [mom, coreAssemble, lcZsmul, h, h', dite_true, L.idxOf_map S j]
    congr 1
    by_cases hi : S.idxOf j < n
    · simp only [hi, dite_true]
      rw [L.coreMat_inv_term ht g S, L.colSign_idxOf ht h hi, ← mul_assoc, hj, one_mul]
      simp only [L.bind_coreHardCut_term ht g, L.coreCutTerm_term ht g, hct, hk, hlin, hL0]
    · simp only [hi, dite_false, mul_zero]
  · have h' : ¬ (S.map L.e).contains (L.e j) = true := by rwa [L.contains_map S j]
    simp only [mom, coreAssemble, lcZsmul, h, h', Bool.false_eq_true, dite_false]
    rfl

omit ht in
/-- **[R.15a.3.p2.v77r]** The loop change of an updated family of momenta. -/
theorem mom_update (ℓ : FullLoop Γ) (k : Fin Γ.g.loops) (v : LC) :
    L.mom (Function.update ℓ (L.e k) v) = Function.update (L.mom ℓ) k (lcZsmul (L.s k) v) := by
  funext j
  by_cases h : j = k
  · subst h; simp [mom]
  · simp [mom, h]

/-- **[R.15a.3.p2.v77s] The hard map** [R.15a.3.p2.v56e] transports: its momenta by the loop change,
its Jacobian unchanged. -/
theorem coreHardMap_term (S : List (Fin Γ.g.loops)) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : {j : Fin Γ.g.loops // (S.map L.e).contains j = false} → ℝ) :
    L.mom (coreHardMap (L.term t) g (S.map L.e) dir lsq ℓ m).1 =
        (coreHardMap t g S (L.dirOf dir) lsq (L.mom3 ℓ) (L.freeOf S m)).1 ∧
      (coreHardMap (L.term t) g (S.map L.e) dir lsq ℓ m).2 =
        (coreHardMap t g S (L.dirOf dir) lsq (L.mom3 ℓ) (L.freeOf S m)).2 := by
  have hA := L.coreAssemble_term ht g S dir lsq ℓ m
  unfold coreHardMap
  dsimp only
  rw [show (L.term t).hardPlus = t.hardPlus.map L.e from rfl]
  generalize coreAssemble (L.term t) g (S.map L.e) dir lsq ℓ m = A' at hA ⊢
  generalize coreAssemble t g S (L.dirOf dir) lsq (L.mom3 ℓ) (L.freeOf S m) = A at hA ⊢
  subst hA
  cases t.hardPlus with
  | none => exact ⟨rfl, rfl⟩
  | some k =>
    simp only [Option.map_some, L.coreHardCut_term ht g k]
    cases coreHardCut t g k with
    | none => exact ⟨rfl, rfl⟩
    | some i =>
      have ht' : t.factorTerm.route = R := ht
      have hs := L.sq_real k
      have hs1 : |(L.s k : ℝ)| = 1 := by rcases L.s_cases k with h | h <;> simp [h]
      have hp0 : (L.term t).factorTerm.propMom (g i)
          (Function.update A' (L.e k) ⟨0, (A' (L.e k)).minus, (A' (L.e k)).perp⟩) =
          t.factorTerm.propMom (g i)
            (Function.update (L.mom A') k ⟨0, (L.mom A' k).minus, (L.mom A' k).perp⟩) := by
        rw [show (L.term t).factorTerm = L.term t.factorTerm from rfl, L.propMom_term ht',
          L.mom_update]
        simp only [mom, lcZsmul, mul_zero]
      have hlin : ∀ (h : Fin Γ.g.nH) (ℓ' : FullLoop Γ),
          lineMomentum (L.term t).route (L.term t).kin.q h ℓ' =
            lineMomentum t.route t.kin.q h (L.mom ℓ') := fun h ℓ' => by
        subst ht; exact L.lineMomentum_eq _ _ _
      have hlc : ∀ h, ((L.term t).route.loopCoeff h (L.e k) : ℝ) =
          L.s k * t.route.loopCoeff h k := fun h => by
        subst ht; exact_mod_cast L.loop h k
      constructor
      · rw [L.mom_update, hp0, L.plusCoeff_term ht, L.ltCoeff_term ht]
        refine congrArg _ ?_
        simp only [lcZsmul, mom]
        refine congrArg (fun z => (⟨z, _, _⟩ : LC)) ?_
        rw [div_mul_eq_div_div_swap, mul_div_assoc', ← mul_div_assoc', ]
        rcases L.s_cases k with h | h <;> simp [h, div_neg]
      · dsimp only
        rw [hp0, L.plusCoeff_term ht, L.contains_map S k, hlc, abs_mul, hs1, one_mul, abs_mul, hs1,
          one_mul]

/-- **[R.15a.3.p2.v77t] Cut Jacobian times virtual-loop value** [R.15a.3.p2.v56f] transports if the
damped free loops keep their orientation. -/
theorem coreValue_term (S : List (Fin Γ.g.loops)) (V V' : Fin Γ.g.loops → Bool)
    (hV : ∀ j, V' (L.e j) = V j) (hd : ∀ j, V j = true → S.contains j = false → L.s j = 1)
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (F : FullLoop Γ → ℂ) :
    coreValue (L.term t) g (S.map L.e) V' dir lsq ℓ (fun x => F (L.mom x)) =
      coreValue t g S V (L.dirOf dir) lsq (L.mom3 ℓ) F := by
  let e : {j : Fin Γ.g.loops // S.contains j = false} ≃
      {j : Fin Γ.g.loops // (S.map L.e).contains j = false} :=
    L.e.subtypeEquiv fun j => by rw [L.contains_map S j]
  have h := LF.minusValue_flip e (fun j => (L.s j.1 : ℝ))
    (fun j => by rcases L.s_cases j.1 with h | h <;> simp [h]) (fun j => V j.1)
    (fun j => V' j.1) (fun j => hV j.1) (fun j hj => by simp [hd j.1 hj j.2])
    (fun m => ((coreHardMap t g S (L.dirOf dir) lsq (L.mom3 ℓ) m).2 : ℂ) *
      F (coreHardMap t g S (L.dirOf dir) lsq (L.mom3 ℓ) m).1)
  unfold coreValue
  rw [L.coreJac_term ht g S ℓ, ← h]
  refine congrArg _ (congrArg (LF.minusValue _) (funext fun m => ?_))
  obtain ⟨h1, h2⟩ := L.coreHardMap_term ht g S dir lsq ℓ m
  exact congrArg₂ (fun (a : ℝ) x => (a : ℂ) * F x) h2 h1

end LoopFlip

end GE

end DISFact
