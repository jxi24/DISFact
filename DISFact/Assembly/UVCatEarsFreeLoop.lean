import DISFact.Assembly.UVCatEarsRelabel
import DISFact.Assembly.UVCancelCatEars

/-!
# [R.15a.3.E.h2o8]–[R.15a.3.E.h2o13] One cut line and free (uncut) loops

Step S3(b) of the E.h2 h2n plan (`NOTES/blockers/B67.md`, "E.h2 S3"): the counterterm cat's-ears
graphs have one cut line on one loop and a free loop (the ear). Here, generically in the number of
free loops:
* with one cut line `c` that depends only on loop `j0`, the solve loops are `[j0]`
  ([R.15a.3.E.h2o8]);
* the free loops are the loops `≠ j0` ([R.15a.3.E.h2o9]), so the free-loop integral can be taken
  over a fixed type ([R.15a.3.E.h2o10]);
* [GE.E29] of such a base term without virtual free loops is the cut factor times the integral of
  the pre-integrand over the free minus components ([R.15a.3.E.h2o11]);
* the solved loop momenta are explicit ([R.15a.3.E.h2o12]), and [GE.E29] transports along a
  relabelling once the pre-integrand does ([R.15a.3.E.h2o13]).
-/

namespace DISFact.GE

open MeasureTheory

variable {nf : ℕ}

section FreeLoop

variable {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2o8] Solve loops with one cut line on one loop** (any number of loops;
[R.15a.3.p2j.h55] is the one-loop case): if the only cut line `c` depends on loop `j0` only, and
`j0` is not eikonal, the solve loops are `[j0]`. -/
theorem solveLoops_eq_of_oneCut' (t : Term Γ) (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops)
    (hc : cutReps (Γ := Γ) = [c]) (hne : t.route.loopCoeff c j0 ≠ 0)
    (hz : ∀ j, j ≠ j0 → t.route.loopCoeff c j = 0)
    (heik : eikCoord t.route j0 = false) : solveLoops t = [j0] := by
  have hj : ∀ j, t.route.loopCoeff c j ≠ 0 → j = j0 := fun j h =>
    by_contra fun h' => h (hz j h')
  rw [solveLoops_of_oneCut t hc]
  unfold solveStep
  cases hco : coordLoop t c with
  | some j =>
    have h1 : t.route.loopCoeff c j ≠ 0 := by
      intro h0
      have := List.find?_some hco
      simp [h0] at this
    simp [hj j h1]
  | none =>
    simp only [List.filterMap_cons, hco, List.filterMap_nil]
    split
    · rename_i j hj'
      have h1 : t.route.loopCoeff c j ≠ 0 := by
        intro h0
        have := List.find?_some hj'
        simp [h0] at this
      rw [hj j h1]
      rfl
    · rename_i hnone
      exfalso
      rw [List.find?_eq_none] at hnone
      exact hnone j0 (List.mem_finRange _) (by simp [hne, heik])

/-- **[R.15a.3.E.h2o9] The free loops of a term with solve loops `[j0]`** are the loops `≠ j0`. -/
def freeLoopEquivNe (t : Term Γ) {j0 : Fin Γ.g.loops} (hs : solveLoops t = [j0]) :
    FreeLoop t ≃ {j : Fin Γ.g.loops // j ≠ j0} :=
  Equiv.subtypeEquivRight fun j => by simp [cutLoop, hs]

/-- **[R.15a.3.E.h2o10]** The integral over the free minus components of a term with solve loops
`[j0]` is the integral over the minus components of the loops `≠ j0`. -/
theorem integral_freeLoop_eq (t : Term Γ) {j0 : Fin Γ.g.loops} (hs : solveLoops t = [j0])
    (F : (FreeLoop t → ℝ) → ℂ) :
    ∫ m, F m = ∫ m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ, F fun x => m (freeLoopEquivNe t hs x) := by
  have hmp := volume_preserving_arrowCongr' (freeLoopEquivNe t hs) (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  refine (integral_congr_ae (ae_of_all _ fun m => ?_)).trans
    (hmp.integral_comp' (fun m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ =>
      F fun x => m (freeLoopEquivNe t hs x)))
  congr 1

/-- **[R.15a.3.E.h2o11] Value at fixed light-front variables of a one-cut base term with free
loops** [GE.E29] (free-loop form of [R.15a.3.p2j.h63]): the cut Jacobian is the cut factor of the
cut line, and without virtual free loops the free minus components are integrated by Lebesgue. -/
theorem termEvalDAt_base_of_oneCut_free (k : Kin nf) (R : MomentumRouting Γ) (c : Fin Γ.g.nH)
    (j0 : Fin Γ.g.loops) (hs : solveLoops (Term.base k R) = [j0]) (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j0 = 1 ∨ R.loopCoeff c j0 = -1)
    (hv : ∀ j, virtFree (Term.base k R) j = false) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (LF.cutFactor (lineMomentum R k.q c (fullOf ℓ 0)).plus : ℂ) *
        ∫ m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ,
          preIntegrandD (Term.base k R)
            ⟨0, assembleD (Term.base k R) 0 0 ℓ (fun x => m (freeLoopEquivNe _ hs x)), 0, true⟩ η
            (4 - 2 * ε) := by
  letI : Unique (Fin (cutReps (Γ := Γ)).length) :=
    { default := ⟨0, by simp [hc]⟩
      uniq := fun i => Fin.ext (cutIdx_val_eq_zero c hc i) }
  have hmat : ∀ i i', cutMat (Term.base k R) i i' = (R.loopCoeff c j0 : ℝ) := by
    intro i i'
    have h0 := cutIdx_val_eq_zero c hc i'
    simp only [cutMat, hs, h0, cutReps_get_of_oneCut c hc i]
    rfl
  have hJ : cutJac (Term.base k R) ℓ = LF.cutFactor (lineMomentum R k.q c (fullOf ℓ 0)).plus := by
    have hh : hardCutOf (Term.base k R) = none := rfl
    rw [cutJac, hh, Matrix.det_unique, hmat, Fintype.prod_subsingleton _ default, cutTerm_of_subsingleton]
    simp only [reduceCtorEq, ite_false, cutReps_get_of_oneCut c hc]
    rcases ha with h | h <;> simp [h, Term.base]
  rw [termEvalDAt_of_virtFree _ _ _ _ _ _ _ hv, hJ]
  simp only [hardMap_of_none (Term.base k R) rfl, Bool.false_eq_true, ite_false, mul_one,
    Complex.ofReal_one, one_mul]
  rw [integral_freeLoop_eq _ hs]

/-- **[R.15a.3.E.h2o12a] Free part at fixed free minus components:** the light-front variables, `0`
for the minus component of loop `j0`, `m j` for the other loops. -/
noncomputable def freeFull (ℓ : LoopMomenta Γ) (j0 : Fin Γ.g.loops)
    (m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ) : FullLoop Γ :=
  fun j => ⟨(ℓ j).1, if h : j = j0 then 0 else m ⟨j, h⟩, (ℓ j).2⟩

/-- **[R.15a.3.E.h2o12b]** With solve loops `[j0]`, the free part [GE.E14i] at the pulled-back
free minus components is [R.15a.3.E.h2o12a]. -/
theorem freePart_freeLoopEquivNe (t : Term Γ) {j0 : Fin Γ.g.loops} (hs : solveLoops t = [j0])
    (ℓ : LoopMomenta Γ) (m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ) :
    freePart t ℓ (fun x => m (freeLoopEquivNe t hs x)) = freeFull ℓ j0 m := by
  funext j
  by_cases hj : j = j0
  · subst hj
    have hcl : cutLoop t j = true := by simp [cutLoop, hs]
    simp only [freePart, freeFull, hcl, dite_true]
  · have hcl : cutLoop t j = false := by simp [cutLoop, hs, hj]
    simp only [freePart, freeFull, hcl, hj, dite_false, Bool.false_eq_true]
    rfl

/-- **[R.15a.3.E.h2o12] Solved loop momenta with one cut line** (four dimensions, `lsq = 0`, any
number of loops): the solve loop `j0` gets the on-shell minus component of the cut line, the other
loops keep the free part [R.15a.3.E.h2o12a]. -/
theorem assembleD_freeLoopEquivNe (t : Term Γ) (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops)
    (hs : solveLoops t = [j0]) (hc : cutReps (Γ := Γ) = [c]) (hne : t.route.loopCoeff c j0 ≠ 0)
    (ℓ : LoopMomenta Γ) (m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ) :
    assembleD t 0 0 ℓ (fun x => m (freeLoopEquivNe t hs x)) = fun j => if j = j0 then
      ⟨(ℓ j).1, (LF.onShellMinus (lineMomentum t.route t.kin.q c (freeFull ℓ j0 m)).plus
          (lineMomentum t.route t.kin.q c (freeFull ℓ j0 m)).perp -
        (lineMomentum t.route t.kin.q c (freeFull ℓ j0 m)).minus) / (t.route.loopCoeff c j0 : ℝ),
        (ℓ j).2⟩
      else freeFull ℓ j0 m j := by
  have : Subsingleton (Fin (cutReps (Γ := Γ)).length) :=
    ⟨fun a b => Fin.ext ((cutIdx_val_eq_zero c hc a).trans (cutIdx_val_eq_zero c hc b).symm)⟩
  have hi : (solveLoops t).idxOf j0 < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have hmat : ∀ i i', cutMat t i i' = (t.route.loopCoeff c j0 : ℝ) := by
    intro i i'
    have h0 := cutIdx_val_eq_zero c hc i'
    simp only [cutMat, hs, h0, cutReps_get_of_oneCut c hc i]
    rfl
  have hfp := freePart_freeLoopEquivNe t hs ℓ m
  funext j
  by_cases hj : j = j0
  · subst hj
    have hcl : cutLoop t j = true := by simp [cutLoop, hs]
    simp only [assembleD, hcl, cutSolve, cutTerm_of_subsingleton, dite_true, dif_pos hi, ite_true]
    rw [inv_mulVec_of_subsingleton _ _ (by rw [hmat]; exact_mod_cast hne), hmat,
      cutReps_get_of_oneCut c hc, hfp]
    simp [cutTarget]
  · have hcl : cutLoop t j = false := by simp [cutLoop, hs, hj]
    rw [← hfp]
    simp [assembleD, freePart, hcl, hj]

/-- **[R.15a.3.E.h2o14] Routing independence of the integral of [GE.E29] with free loops**
([R.15a.3.E.h2o7] after [R.15a.3.E.h2o11]): for two routings with solve loops `[j0]`, the cut line
`c = cl i0 = cl' i0` among lines `cl`, `cl'` with unimodular coefficient matrices, and free-loop
integrals of the pre-integrand that agree at matching light-front momenta of those lines, the
integrals over the light-front loop variables agree. -/
theorem integral_termEvalDAt_eq_oneCut_free (k : Kin nf) (R R' : MomentumRouting Γ)
    (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hs : solveLoops (Term.base k R) = [j0])
    (hs' : solveLoops (Term.base k R') = [j0]) (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j0 = 1 ∨ R.loopCoeff c j0 = -1)
    (ha' : R'.loopCoeff c j0 = 1 ∨ R'.loopCoeff c j0 = -1)
    (hv : ∀ j, virtFree (Term.base k R) j = false) (hv' : ∀ j, virtFree (Term.base k R') j = false)
    (cl cl' : Fin Γ.g.loops → Fin Γ.g.nH) (i0 : Fin Γ.g.loops) (hi0 : cl i0 = c) (hi0' : cl' i0 = c)
    (hC : |(Matrix.of fun i j => (R.loopCoeff (cl i) j : ℝ)).det| = 1)
    (hC' : |(Matrix.of fun i j => (R'.loopCoeff (cl' i) j : ℝ)).det| = 1) (η : ℝ) (ε : ℂ)
    (hG : ∀ ℓ ℓ' : LoopMomenta Γ, (∀ i, lfMom R k.q (cl i) ℓ = lfMom R' k.q (cl' i) ℓ') →
      ∫ m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ, preIntegrandD (Term.base k R)
          ⟨0, assembleD (Term.base k R) 0 0 ℓ (fun x => m (freeLoopEquivNe _ hs x)), 0, true⟩ η
          (4 - 2 * ε) =
      ∫ m : {j : Fin Γ.g.loops // j ≠ j0} → ℝ, preIntegrandD (Term.base k R')
          ⟨0, assembleD (Term.base k R') 0 0 ℓ' (fun x => m (freeLoopEquivNe _ hs' x)), 0, true⟩ η
          (4 - 2 * ε)) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_eq_of_lfMom_eq_unimodular R R' k.q cl cl' hC hC' _ _ fun ℓ ℓ' h => by
    have hcut : lfMom R k.q c ℓ = lfMom R' k.q c ℓ' := by
      have := h i0
      rwa [hi0, hi0'] at this
    have hcf : (lineMomentum R k.q c (fullOf ℓ 0)).plus =
        (lineMomentum R' k.q c (fullOf ℓ' 0)).plus := congrArg Prod.fst hcut
    rw [termEvalDAt_base_of_oneCut_free k R c j0 hs hc ha hv,
      termEvalDAt_base_of_oneCut_free k R' c j0 hs' hc ha' hv', hcf, hG ℓ ℓ' h]

/-! ### No cut line (the target legs carry the cut): all loops free -/

/-- **[R.15a.3.E.h2o15a] Loop momenta with all minus components free.** -/
noncomputable def freeAll (ℓ : LoopMomenta Γ) (m : Fin Γ.g.loops → ℝ) : FullLoop Γ :=
  fun j => ⟨(ℓ j).1, m j, (ℓ j).2⟩

/-- **[R.15a.3.E.h2o15] Value at fixed light-front variables of a base term without cut lines**
[GE.E29] (the counterterm cat's ears `catEars…FG`, whose cut runs through the target legs only):
the cut Jacobian is `1`, every loop is free, and without virtual free loops the minus components
are integrated by Lebesgue. -/
theorem termEvalDAt_base_of_noCut (k : Kin nf) (R : MomentumRouting Γ)
    (hc : cutReps (Γ := Γ) = []) (hv : ∀ j, virtFree (Term.base k R) j = false)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        ∫ m : Fin Γ.g.loops → ℝ,
          preIntegrandD (Term.base k R) ⟨0, freeAll ℓ m, 0, true⟩ η (4 - 2 * ε) := by
  haveI : IsEmpty (Fin (cutReps (Γ := Γ)).length) := by rw [hc, List.length_nil]; infer_instance
  have hs : solveLoops (Term.base k R) = [] := solveLoops_of_noCut _ hc
  have hcl : ∀ j, cutLoop (Term.base k R) j = false := fun j => by simp [cutLoop, hs]
  have hJ : cutJac (Term.base k R) ℓ = 1 := by
    simp [cutJac, Matrix.det_isEmpty]
  rw [termEvalDAt_of_virtFree _ _ _ _ _ _ _ hv, hJ]
  simp only [hardMap_of_none (Term.base k R) rfl, Bool.false_eq_true, ite_false, mul_one,
    Complex.ofReal_one, one_mul]
  congr 1
  let e : FreeLoop (Term.base k R) ≃ Fin Γ.g.loops := Equiv.subtypeUnivEquiv hcl
  have hmp := volume_preserving_arrowCongr' e (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  refine (integral_congr_ae (ae_of_all _ fun m => ?_)).trans
    (hmp.integral_comp' (fun m : Fin Γ.g.loops → ℝ =>
      preIntegrandD (Term.base k R) ⟨0, freeAll ℓ m, 0, true⟩ η (4 - 2 * ε)))
  congr 2
  funext j
  simp only [assembleD, freeAll, hcl j, Bool.false_eq_true, dite_false]
  rfl

/-- **[R.15a.3.E.h2o16] Routing independence of the integral of [GE.E29] without cut lines**
([R.15a.3.E.h2o7] after [R.15a.3.E.h2o15]). -/
theorem integral_termEvalDAt_eq_noCut (k : Kin nf) (R R' : MomentumRouting Γ)
    (hc : cutReps (Γ := Γ) = [])
    (hv : ∀ j, virtFree (Term.base k R) j = false) (hv' : ∀ j, virtFree (Term.base k R') j = false)
    (cl cl' : Fin Γ.g.loops → Fin Γ.g.nH)
    (hC : |(Matrix.of fun i j => (R.loopCoeff (cl i) j : ℝ)).det| = 1)
    (hC' : |(Matrix.of fun i j => (R'.loopCoeff (cl' i) j : ℝ)).det| = 1) (η : ℝ) (ε : ℂ)
    (hG : ∀ ℓ ℓ' : LoopMomenta Γ, (∀ i, lfMom R k.q (cl i) ℓ = lfMom R' k.q (cl' i) ℓ') →
      ∫ m : Fin Γ.g.loops → ℝ, preIntegrandD (Term.base k R) ⟨0, freeAll ℓ m, 0, true⟩ η
          (4 - 2 * ε) =
      ∫ m : Fin Γ.g.loops → ℝ, preIntegrandD (Term.base k R') ⟨0, freeAll ℓ' m, 0, true⟩ η
          (4 - 2 * ε)) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_eq_of_lfMom_eq_unimodular R R' k.q cl cl' hC hC' _ _ fun ℓ ℓ' h => by
    rw [termEvalDAt_base_of_noCut k R hc hv, termEvalDAt_base_of_noCut k R' hc hv', hG ℓ ℓ' h]

end FreeLoop

section Relabel

variable {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.E.h2o13] Relabel transport of [GE.E29] with free loops** (free-loop form of
[R.15a.3.p2i.h20]): for one cut line depending on loop `j0` only and no virtual free loops, once
the pre-integrand transports at fixed loop momenta, [GE.E29] of the relabelled base term equals
that of the pulled-back routing. -/
theorem termEvalDAt_unrelabel_oneCut_free (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops) (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff (σH c) j0 = 1 ∨ R.loopCoeff (σH c) j0 = -1)
    (hz : ∀ j, j ≠ j0 → R.loopCoeff (σH c) j = 0) (heik : eikCoord R j0 = false)
    (hv : ∀ j, virtFree (Term.base k R) j = false)
    (hv' : ∀ j, virtFree (Term.base k R.unrelabel) j = false)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ)
    (hpre : ∀ L : FullLoop Γ,
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε)) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k R.unrelabel) false 0 0 ℓ η ε := by
  have hne : R.loopCoeff (σH c) j0 ≠ 0 := by rcases ha with h | h <;> simp [h]
  have hc' := cutReps_relabel_singleton (σV := σV) (σH := σH) hc
  have hs := solveLoops_eq_of_oneCut' (Term.base k R) (σH c) j0 hc' hne hz heik
  have hs' := solveLoops_eq_of_oneCut' (Term.base k R.unrelabel) c j0 hc hne hz
    ((eikCoord_unrelabel R j0).symm.trans heik)
  rw [termEvalDAt_base_of_oneCut_free k R (σH c) j0 hs hc' ha hv ℓ η ε,
    termEvalDAt_base_of_oneCut_free k R.unrelabel c j0 hs' hc ha hv' ℓ η ε]
  refine congrArg₂ (· * ·) ?_ (integral_congr_ae (ae_of_all _ fun m => ?_))
  · rfl
  have hA := assembleD_freeLoopEquivNe (Term.base k R) (σH c) j0 hs hc' hne ℓ m
  have hA' := assembleD_freeLoopEquivNe (Term.base k R.unrelabel) c j0 hs' hc hne ℓ m
  dsimp only
  rw [hA]
  refine (hpre _).trans ?_
  rw [hA']
  rfl

/-- **[R.15a.3.E.h2o17] Relabel transport of [GE.E29] without cut lines**: once the pre-integrand
transports at fixed loop momenta, [GE.E29] of the relabelled base term equals that of the
pulled-back routing. -/
theorem termEvalDAt_unrelabel_noCut (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (hc : cutReps (Γ := Γ) = [])
    (hv : ∀ j, virtFree (Term.base k R) j = false)
    (hv' : ∀ j, virtFree (Term.base k R.unrelabel) j = false)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ)
    (hpre : ∀ L : FullLoop Γ,
      preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      preIntegrandD (Term.base k R.unrelabel) ⟨0, L, 0, true⟩ η (4 - 2 * ε)) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      termEvalDAt (Term.base k R.unrelabel) false 0 0 ℓ η ε := by
  have hc' : cutReps (Γ := Γ.relabel σV σH) = [] := by
    have e := cutReps_relabel_perm (Γ := Γ) (σV := σV) (σH := σH)
    rw [hc] at e
    exact List.Perm.eq_nil e
  rw [termEvalDAt_base_of_noCut k R hc' hv ℓ η ε, termEvalDAt_base_of_noCut k R.unrelabel hc hv' ℓ η ε]
  refine congrArg₂ (· * ·) ?_ (integral_congr_ae (ae_of_all _ fun m => ?_))
  · rfl
  exact hpre _

end Relabel

end DISFact.GE

namespace DISFact

/-- **[R.15a.3.E.h2o18] The counterterm cat's ears with the cut through the target legs have no
cut lines** [GE.E14f], so [R.15a.3.E.h2o15]–[R.15a.3.E.h2o17] apply to them. -/
theorem cutReps_catEarsCtFG {nf : ℕ} (f g : Fin nf) :
    GE.cutReps (Γ := catEarsCtCurrentLeftFG f g) = [] ∧
      GE.cutReps (Γ := catEarsCtCurrentRightFG f g) = [] ∧
      GE.cutReps (Γ := catEarsCtQuarkLeftFG f g) = [] ∧
      GE.cutReps (Γ := catEarsCtQuarkLeft'FG f g) = [] ∧
      GE.cutReps (Γ := catEarsCtQuarkRightFG f g) = [] ∧
      GE.cutReps (Γ := catEarsCtQuarkRight'FG f g) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [GE.cutReps, GE.Canon.isCut, List.filter_eq_nil_iff, Fin.forall_fin_succ]

end DISFact
