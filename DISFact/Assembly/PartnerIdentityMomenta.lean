import DISFact.Assembly.PartnerIdentityLift

/-!
# Momenta of the counterterm handbags ([R.15a.3.p2j], B61 step 2 (c), (d))

The four counterterm handbags have one loop and one cut line (half-edge `2`). For any routing the
cut `δ⁺` puts the cut line on shell, and by conservation the target legs carry `p − q` and
`−(p − q)`, `p` the on-shell cut momentum. So the value at fixed light-front variables [GE.E29]
depends on the loop variables only through the light-front part of the cut momentum, an affine
function `ℓ ↦ ±ℓ + c q` of the loop variables. The partner identity at fixed `η` then follows from
[R.15a.3.p2j.h53]/[h54] by an affine, measure-preserving change of variables.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

open MeasureTheory

section OneCut

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p2j.h55] Solve loops with one loop and one cut line:** the only loop is the solve
loop [GE.E14g] of the only cut line, if the line depends on it. -/
theorem solveLoops_eq_of_oneCut (t : Term Γ) (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops)
    (hj : ∀ j, j = j0) (hc : cutReps (Γ := Γ) = [c]) (hne : t.route.loopCoeff c j0 ≠ 0)
    (heik : eikCoord t.route j0 = false) : solveLoops t = [j0] := by
  unfold solveLoops
  rw [hc]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold solveStep
  cases hco : coordLoop t c with
  | some j => simp [hj j]
  | none =>
    simp only [List.filterMap_cons, hco, List.filterMap_nil]
    split
    · rename_i j _
      rw [hj j]
      rfl
    · rename_i hnone
      exfalso
      rw [List.find?_eq_none] at hnone
      exact hnone j0 (List.mem_finRange _) (by simp [hne, heik])

/-- **[R.15a.3.p2j.h56]** With one cut line, the cut-line index type is a singleton. -/
theorem cutIdx_val_eq_zero (c : Fin Γ.g.nH) (hc : cutReps (Γ := Γ) = [c])
    (i : Fin (cutReps (Γ := Γ)).length) : (i : ℕ) = 0 := by
  have := i.2
  simp only [hc, List.length_singleton] at this
  omega

/-- **[R.15a.3.p2j.h57]** With one cut line `c`, every cut-line index names `c`. -/
theorem cutReps_get_of_oneCut (c : Fin Γ.g.nH) (hc : cutReps (Γ := Γ) = [c])
    (i : Fin (cutReps (Γ := Γ)).length) : (cutReps (Γ := Γ)).get i = c := by
  have h0 := cutIdx_val_eq_zero c hc i
  rw [List.get_eq_getElem]
  simp only [hc, h0, List.getElem_singleton]

/-- **[R.15a.3.p2j.h58]** Inverse of a matrix on a one-point index type applied to a vector. -/
theorem inv_mulVec_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι] [Subsingleton ι]
    (A : Matrix ι ι ℝ) (i : ι) (hA : A i i ≠ 0) (v : ι → ℝ) :
    (A⁻¹.mulVec v) i = v i / A i i := by
  have hinv : A⁻¹ = Matrix.of fun x y => (A x y)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    ext x z
    rw [Matrix.mul_apply, Finset.sum_eq_single x (fun b _ hb => absurd (Subsingleton.elim b x) hb)
      (by simp), Subsingleton.elim z x, Matrix.one_apply_eq, Matrix.of_apply, Subsingleton.elim x i,
      inv_mul_cancel₀ hA]
  rw [hinv]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun b _ hb => absurd (Subsingleton.elim b i) hb) (by simp),
    div_eq_inv_mul]

/-- **[R.15a.3.p2j.h59] The cut line is on shell** at the solved momenta [GE.E14c] (four
dimensions, `lsq = 0`): one loop, one cut line `c` with nonzero coefficient. -/
theorem lineMomentum_assembleD_of_oneCut (t : Term Γ) (c : Fin Γ.g.nH) (j0 : Fin Γ.g.loops)
    (hj : ∀ j, j = j0) (hc : cutReps (Γ := Γ) = [c]) (hne : t.route.loopCoeff c j0 ≠ 0)
    (heik : eikCoord t.route j0 = false) (dir : Fin Γ.g.loops → ℤ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) :
    lineMomentum t.route t.kin.q c (assembleD t dir 0 ℓ m) =
      LF.onShell ((lineMomentum t.route t.kin.q c (fullOf ℓ 0)).plus,
        (lineMomentum t.route t.kin.q c (fullOf ℓ 0)).perp) := by
  have hs := solveLoops_eq_of_oneCut t c j0 hj hc hne heik
  have hsum : ∀ g : Fin Γ.g.loops → ℝ, ∑ j, g j = g j0 := fun g =>
    Fintype.sum_eq_single j0 (fun j h => (h (hj j)).elim)
  have hcl : cutLoop t j0 = true := by simp [cutLoop, hs]
  have : Subsingleton (Fin (cutReps (Γ := Γ)).length) :=
    ⟨fun a b => Fin.ext ((cutIdx_val_eq_zero c hc a).trans (cutIdx_val_eq_zero c hc b).symm)⟩
  have hi : (solveLoops t).idxOf j0 < (cutReps (Γ := Γ)).length := by simp [hs, hc]
  have hmat : ∀ i i', cutMat t i i' = (t.route.loopCoeff c j0 : ℝ) := by
    intro i i'
    have h0 := cutIdx_val_eq_zero c hc i'
    simp only [cutMat, hs, h0, cutReps_get_of_oneCut c hc i]
    rfl
  have hA : ∀ j, (assembleD t dir 0 ℓ m j).minus =
      (cutTarget t dir 0 (freePart t ℓ m) c -
        (lineMomentum t.route t.kin.q c (freePart t ℓ m)).minus) / (t.route.loopCoeff c j0 : ℝ) := by
    intro j
    rw [hj j]
    simp only [assembleD, hcl, cutSolve, dite_true, dif_pos hi]
    rw [inv_mulVec_of_subsingleton _ _ (by rw [hmat]; exact_mod_cast hne), hmat,
      cutReps_get_of_oneCut c hc]
  have ha : (t.route.loopCoeff c j0 : ℝ) ≠ 0 := by exact_mod_cast hne
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, LF.onShell, hsum]
  congr 1
  · rw [hA]
    simp only [cutTarget, lineMomentum, lcAdd, zlin, lcZsmul, hsum, freePart, fullOf, hcl,
      dite_true, mul_zero, zero_div, sub_zero, zero_add]
    rw [mul_div_cancel₀ _ ha, sub_add_cancel]

/-- **[R.15a.3.p2j.h61]** Line momenta of two half-edges with opposite coefficients are opposite. -/
theorem lineMomentum_of_neg (R : MomentumRouting Γ) (q : LC) (h h' : Fin Γ.g.nH)
    (hl : ∀ j, R.loopCoeff h j = -R.loopCoeff h' j) (hq : R.qCoeff h = -R.qCoeff h')
    (L : FullLoop Γ) : lineMomentum R q h L = lcNeg (lineMomentum R q h' L) := by
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, hl, hq, Int.cast_neg, neg_mul, neg_smul,
    Finset.sum_neg_distrib, neg_add]

/-- **[R.15a.3.p2j.h62]** Line momenta of two half-edges with equal loop coefficients differ by a
multiple of `q`. -/
theorem lineMomentum_of_shift (R : MomentumRouting Γ) (q : LC) (h h' : Fin Γ.g.nH) (n : ℤ)
    (hl : ∀ j, R.loopCoeff h j = R.loopCoeff h' j) (hq : R.qCoeff h = R.qCoeff h' + n)
    (L : FullLoop Γ) : lineMomentum R q h L = lcAdd (lineMomentum R q h' L) (lcZsmul n q) := by
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, hl, hq, Int.cast_add, add_mul, add_smul,
    add_assoc]

/-- **[R.15a.3.p2j.h63] Value at fixed light-front variables of a one-cut base term** [GE.E29]:
the free-loop integral is over a point, the cut Jacobian is the cut factor of the cut line. -/
theorem termEvalDAt_base_of_oneCut (k : Kin nf) (R : MomentumRouting Γ) (c : Fin Γ.g.nH)
    (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j0 = 1 ∨ R.loopCoeff c j0 = -1) (heik : eikCoord R j0 = false)
    (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (LF.cutFactor (lineMomentum R k.q c (fullOf ℓ 0)).plus : ℂ) *
        preIntegrandD (Term.base k R) ⟨0, assembleD (Term.base k R) 0 0 ℓ 0, 0, true⟩ η
          (4 - 2 * ε) := by
  have hne : (Term.base k R).route.loopCoeff c j0 ≠ 0 := by
    rcases ha with h | h <;> simp [Term.base, h]
  have hs := solveLoops_eq_of_oneCut (Term.base k R) c j0 hj hc hne heik
  have hcl : cutLoop (Term.base k R) j0 = true := by simp [cutLoop, hs]
  have : IsEmpty (FreeLoop (Term.base k R)) :=
    ⟨fun x => by have := x.2; rw [hj x.1, hcl] at this; exact absurd this (by simp)⟩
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
    rw [cutJac, hh, Matrix.det_unique, hmat, Fintype.prod_subsingleton _ default]
    simp only [reduceCtorEq, if_false, cutReps_get_of_oneCut c hc]
    rcases ha with h | h <;> simp [h, Term.base]
  rw [termEvalDAt, hJ]
  simp only [hardMap_of_none (Term.base k R) rfl, Bool.false_eq_true, if_false, mul_one,
    Complex.ofReal_one, one_mul]
  rw [volume_pi, Measure.pi_of_empty _ 0, integral_dirac]

end OneCut

end GE

end DISFact
