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

/-- **[R.15a.3.p2j.h64]** If every half-edge has loop-`j` coefficient `±` that of `h₀`, the
coefficient of `h₀` is `±1` (the coordinate half-edge has coefficient `1`). -/
theorem loopCoeff_eq_pm_one (R : MomentumRouting Γ) (j : Fin Γ.g.loops) (h₀ : Fin Γ.g.nH)
    (hall : ∀ h, R.loopCoeff h j = R.loopCoeff h₀ j ∨ R.loopCoeff h j = -R.loopCoeff h₀ j) :
    R.loopCoeff h₀ j = 1 ∨ R.loopCoeff h₀ j = -1 := by
  have hc := congrFun (R.coord_loop j) j
  simp only [Pi.single_eq_same] at hc
  rcases hall (R.coord j) with h | h <;> omega

/-- **[R.15a.3.p2j.h65]** Half-edges with equal coefficients carry equal momenta. -/
theorem lineMomentum_congr (R : MomentumRouting Γ) (q : LC) (h h' : Fin Γ.g.nH)
    (hl : ∀ j, R.loopCoeff h j = R.loopCoeff h' j) (hq : R.qCoeff h = R.qCoeff h')
    (L : FullLoop Γ) : lineMomentum R q h L = lineMomentum R q h' L := by
  have e : R.loopCoeff h = R.loopCoeff h' := funext hl
  simp only [lineMomentum, e, hq]

/-- **[R.15a.3.p2j.h66] Light-front part of a line momentum** at the light-front loop variables
(it does not depend on the minus components). -/
noncomputable def lfMom (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) (ℓ : LoopMomenta Γ) :
    LF.Momentum :=
  ((lineMomentum R q h (fullOf ℓ 0)).plus, (lineMomentum R q h (fullOf ℓ 0)).perp)

/-- **[R.15a.3.p2j.h67]** With one loop, [R.15a.3.p2j.h66] is affine in the loop variables. -/
theorem lfMom_eq (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) (j0 : Fin Γ.g.loops)
    (hj : ∀ j, j = j0) (ℓ : LoopMomenta Γ) :
    lfMom R q h ℓ = (R.loopCoeff h j0 : ℝ) • ℓ j0 + (R.qCoeff h : ℝ) • (q.plus, q.perp) := by
  have hsum : ∀ (M : Type) [AddCommMonoid M] (g : Fin Γ.g.loops → M), ∑ j, g j = g j0 :=
    fun _ _ g => Fintype.sum_eq_single j0 (fun j h => (h (hj j)).elim)
  refine Prod.ext ?_ ?_ <;>
    simp [lfMom, lineMomentum, lcAdd, zlin, lcZsmul, fullOf, hsum, smul_eq_mul]

/-- **[R.15a.3.p2j.h68] Momenta of a handbag at the solved momenta:** the cut line (`c`) is on
shell at the light-front part `p` of its momentum; the target legs `h0`, `h1` carry `p − q` and
`−(p − q)` (conservation). -/
theorem handbag_moms (k : Kin nf) (R : MomentumRouting Γ) (c h0 h1 : Fin Γ.g.nH)
    (j0 : Fin Γ.g.loops) (hj : ∀ j, j = j0) (hc : cutReps (Γ := Γ) = [c])
    (ha : R.loopCoeff c j0 = 1 ∨ R.loopCoeff c j0 = -1) (heik : eikCoord R j0 = false)
    (hl1 : ∀ j, R.loopCoeff h1 j = -R.loopCoeff h0 j) (hq1 : R.qCoeff h1 = -R.qCoeff h0)
    (hl0 : ∀ j, R.loopCoeff h0 j = R.loopCoeff c j) (hq0 : R.qCoeff h0 = R.qCoeff c + -1)
    (ℓ : LoopMomenta Γ) :
    (Term.base k R).propMom c (assembleD (Term.base k R) 0 0 ℓ 0) = LF.onShell (lfMom R k.q c ℓ) ∧
    (Term.base k R).vertexMom h0 (assembleD (Term.base k R) 0 0 ℓ 0) =
      lcAdd (LF.onShell (lfMom R k.q c ℓ)) (lcZsmul (-1) k.q) ∧
    (Term.base k R).vertexMom h1 (assembleD (Term.base k R) 0 0 ℓ 0) =
      lcNeg (lcAdd (LF.onShell (lfMom R k.q c ℓ)) (lcZsmul (-1) k.q)) := by
  have hne : (Term.base k R).route.loopCoeff c j0 ≠ 0 := by
    rcases ha with h | h <;> simp [Term.base, h]
  have hp : lineMomentum R k.q c (assembleD (Term.base k R) 0 0 ℓ 0) =
      LF.onShell (lfMom R k.q c ℓ) :=
    lineMomentum_assembleD_of_oneCut (Term.base k R) c j0 hj hc hne heik 0 ℓ 0
  have h0e : lineMomentum R k.q h0 (assembleD (Term.base k R) 0 0 ℓ 0) =
      lcAdd (LF.onShell (lfMom R k.q c ℓ)) (lcZsmul (-1) k.q) := by
    rw [lineMomentum_of_shift R k.q h0 c (-1) hl0 hq0, hp]
  refine ⟨?_, ?_, ?_⟩
  · simpa [Term.propMom, Term.base, MomSub.id_apply] using hp
  · simpa [Term.vertexMom, Term.base, MomSub.id_apply] using h0e
  · simp only [Term.vertexMom, Term.base, MomSub.id_apply]
    rw [lineMomentum_of_neg R k.q h1 h0 hl1 hq1]
    exact congrArg lcNeg h0e

/-- **[R.15a.3.p2j.h69] Affine change of variables** on one-point loop spaces: `ℓ ↦ ±ℓ + w`
preserves Lebesgue measure. -/
theorem integral_comp_affine_loop {ι ι' : Type*} [Fintype ι] [Fintype ι'] (i0 : ι)
    (hi : ∀ i, i = i0) (i0' : ι') (hi' : ∀ i, i = i0') (G : (ι' → LF.Momentum) → ℂ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (w : LF.Momentum) :
    ∫ ℓ : ι → LF.Momentum, G (fun _ => s • ℓ i0 + w) = ∫ ℓ' : ι' → LF.Momentum, G ℓ' := by
  letI : Unique ι := ⟨⟨i0⟩, hi⟩
  letI : Unique ι' := ⟨⟨i0'⟩, hi'⟩
  have e : (inferInstance : Fintype ι) = Unique.fintype := Subsingleton.elim _ _
  have e' : (inferInstance : Fintype ι') = Unique.fintype := Subsingleton.elim _ _
  subst e e'
  have h1 : ∫ ℓ : ι → LF.Momentum, G (fun _ => s • ℓ i0 + w) =
      ∫ x : LF.Momentum, G (fun _ => s • x + w) :=
    (volume_preserving_funUnique ι LF.Momentum).integral_comp' (fun x => G (fun _ => s • x + w))
  have h2 : ∫ ℓ' : ι' → LF.Momentum, G ℓ' = ∫ x : LF.Momentum, G (fun _ => x) := by
    rw [← (volume_preserving_funUnique ι' LF.Momentum).integral_comp' (fun x => G (fun _ => x))]
    congr 1
    funext ℓ'
    congr 1
    funext i
    rw [hi' i]
    rfl
  rw [h1, h2, Measure.volume_eq_prod]
  rcases hs with rfl | rfl
  · simp only [one_smul]
    simp_rw [add_comm _ w]
    exact integral_add_left_eq_self (fun y => G (fun _ => y)) w
  · have hn := Measure.integral_comp_smul ((volume : Measure ℝ).prod
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (fun y => G (fun _ => y + w)) (-1)
    simp only [abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at hn
    rw [hn]
    simp_rw [add_comm _ w]
    exact integral_add_left_eq_self (fun y => G (fun _ => y)) w

end OneCut

end GE

namespace CtGraphs

open DISFact.GE MeasureTheory Filter Topology

/-- **[R.15a.3.p2j.h70]** Any two loop indices of a one-loop graph agree. -/
theorem loop_eq_of_loops_one {Γ : CutGraph nf} (hL : Γ.g.loops = 1) (j j' : Fin Γ.g.loops) :
    j = j' := Fin.ext (by have := j.2; have := j'.2; omega)

/-- **[R.15a.3.p2j.h71]** The cut line of each counterterm handbag is half-edge `2`. -/
theorem cutReps_ctHandbags (f : Fin nf) :
    cutReps (Γ := ctCurrentLeft f) = [2] ∧ cutReps (Γ := ctCurrentRight f) = [2] ∧
      cutReps (Γ := ctQuarkLeft f) = [2] ∧ cutReps (Γ := ctQuarkRight f) = [2] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [cutReps, List.finRange_succ, Canon.isCut]

/-- **[R.15a.3.p2j.h72]** No loop of a counterterm handbag is an eikonal-cut loop. -/
theorem eikCoord_ctHandbags (f : Fin nf) :
    (∀ (R : MomentumRouting (ctCurrentLeft f)) j, eikCoord R j = false) ∧
    (∀ (R : MomentumRouting (ctCurrentRight f)) j, eikCoord R j = false) ∧
    (∀ (R : MomentumRouting (ctQuarkLeft f)) j, eikCoord R j = false) ∧
    (∀ (R : MomentumRouting (ctQuarkRight f)) j, eikCoord R j = false) := by
  refine ⟨fun R j => ?_, fun R j => ?_, fun R j => ?_, fun R j => ?_⟩ <;>
  · unfold eikCoord
    generalize R.coord j = h
    fin_cases h <;> simp

/-- **[R.15a.3.p2j.h73] Conservation in the left `ctCurrent` handbag:** the target legs carry
`ℓ₀` and `−ℓ₀`, the cut line `ℓ₀ + q`. -/
theorem coeff_ctCurrentLeft (f : Fin nf) (R : MomentumRouting (ctCurrentLeft f)) :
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

/-- **[R.15a.3.p2j.h74] Conservation in the right `ctCurrent` handbag** (as [h73]). -/
theorem coeff_ctCurrentRight (f : Fin nf) (R : MomentumRouting (ctCurrentRight f)) :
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

/-- **[R.15a.3.p2j.h75] Conservation in the left `ctQuark` handbag:** as [h73], and the line
`ctQuark → photon` (half-edge `6`) carries the target-leg momentum. -/
theorem coeff_ctQuarkLeft (f : Fin nf) (R : MomentumRouting (ctQuarkLeft f)) :
    (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) ∧ R.qCoeff 1 = -R.qCoeff 0 ∧
      (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ R.qCoeff 0 = R.qCoeff 2 + -1 ∧
      (∀ j, R.loopCoeff 6 j = R.loopCoeff 0 j) ∧ R.qCoeff 6 = R.qCoeff 0 := by
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_, fun j => ?_, ?_⟩
  · have e0 := congrFun (R.cons_loop 0) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e0 := R.cons_q 0
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e1 := congrFun (R.cons_loop 1) j
    have e3 := congrFun (R.cons_loop 3) j
    have p0 := congrFun (R.pair_loop 0) j
    have p3 := congrFun (R.pair_loop 3) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e1 := R.cons_q 1
    have e3 := R.cons_q 3
    have p0 := R.pair_q 0
    have p3 := R.pair_q 3
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e3 := congrFun (R.cons_loop 3) j
    have p0 := congrFun (R.pair_loop 0) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e3 := R.cons_q 3
    have p0 := R.pair_q 0
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega

/-- **[R.15a.3.p2j.h76] Conservation in the right `ctQuark` handbag:** as [h73], and the line
`photon → ctQuark` (half-edge `4`) carries the target-leg momentum. -/
theorem coeff_ctQuarkRight (f : Fin nf) (R : MomentumRouting (ctQuarkRight f)) :
    (∀ j, R.loopCoeff 1 j = -R.loopCoeff 0 j) ∧ R.qCoeff 1 = -R.qCoeff 0 ∧
      (∀ j, R.loopCoeff 0 j = R.loopCoeff 2 j) ∧ R.qCoeff 0 = R.qCoeff 2 + -1 ∧
      (∀ j, R.loopCoeff 4 j = R.loopCoeff 0 j) ∧ R.qCoeff 4 = R.qCoeff 0 := by
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_, fun j => ?_, ?_⟩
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
  · have e0 := congrFun (R.cons_loop 0) j
    have e3 := congrFun (R.cons_loop 3) j
    have p1 := congrFun (R.pair_loop 1) j
    have p7 := congrFun (R.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega
  · have e0 := R.cons_q 0
    have e3 := R.cons_q 3
    have p1 := R.pair_q 1
    have p7 := R.pair_q 7
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, qSource] at *
    omega

/-- **[R.15a.3.p2j.h77] Target-leg momentum of a handbag** at the light-front part `p` of the
cut momentum: `p` put on shell, minus `q`. -/
noncomputable def legMom (q : LC) (p : LF.Momentum) : LC := lcAdd (LF.onShell p) (lcZsmul (-1) q)

/-- **[R.15a.3.p2j.h78] The partner identity at fixed light-front variables, left side**
([GE.E29], B61 step 2 (c)): if the cut momenta of the two left handbags have the same light-front
part `p`, the value of the `ctQuark` handbag is `−k²/(k² + iη)` (`k` the target-leg momentum)
times that of its `ctCurrent` partner, up to the ratio of the labelling factors. -/
theorem termEvalDAt_ctQuarkLeft_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (R' : MomentumRouting (ctCurrentLeft f))
    (ℓ : LoopMomenta (ctQuarkLeft f)) (ℓ' : LoopMomenta (ctCurrentLeft f))
    (hcut : lfMom R k.q 2 ℓ = lfMom R' k.q 2 ℓ') (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio true (legMom k.q (lfMom R' k.q 2 ℓ')) η) *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨Q1, Q2, Q3, Q4, Q5, Q6⟩ := coeff_ctQuarkLeft f R
  obtain ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentLeft f R'
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentLeft f R' j0')
    rwa [C3] at this
  have mQ := handbag_moms k R 2 0 1 j0 (hj · j0) (cutReps_ctHandbags f).2.2.1 haQ
    ((eikCoord_ctHandbags f).2.2.1 R j0) Q1 Q2 Q3 Q4 ℓ
  have mC := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cutReps_ctHandbags f).1 haC
    ((eikCoord_ctHandbags f).1 R' j0') C1 C2 C3 C4 ℓ'
  rw [hcut] at mQ
  have h6 : (Term.base k R).propMom 6 (assembleD (Term.base k R) 0 0 ℓ 0) =
      legMom k.q (lfMom R' k.q 2 ℓ') := by
    rw [legMom, ← mQ.2.1]
    simp only [Term.propMom, Term.vertexMom, Term.base, MomSub.id_apply]
    exact lineMomentum_congr R k.q 6 0 Q5 Q6 _
  have hL : (ctQuarkLeft f).g.loops = (ctCurrentLeft f).g.loops := by
    simp [FGraph.loops]
  have hcf : (lineMomentum R k.q 2 (fullOf ℓ 0)).plus =
      (lineMomentum R' k.q 2 (fullOf ℓ' 0)).plus := congrArg Prod.fst hcut
  have hpre := preIntegrandD_ctQuarkLeft_eq f k hk R R'
    ⟨0, assembleD (Term.base k R) 0 0 ℓ 0, 0, true⟩ ⟨0, assembleD (Term.base k R') 0 0 ℓ' 0, 0, true⟩
    rfl rfl (mQ.2.1.trans mC.2.1.symm) (mQ.2.2.trans mC.2.2.symm) (mQ.1.trans mC.1.symm) η
    (4 - 2 * ε)
  rw [termEvalDAt_base_of_oneCut k R 2 j0 (hj · j0) (cutReps_ctHandbags f).2.2.1 haQ
      ((eikCoord_ctHandbags f).2.2.1 R j0) ℓ η ε,
    termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cutReps_ctHandbags f).1 haC
      ((eikCoord_ctHandbags f).1 R' j0') ℓ' η ε,
    hpre]
  simp only [h6, hL, hcf]
  ring

/-- **[R.15a.3.p2j.h79] The partner identity at fixed light-front variables, right side** (as
[h78], with `−k²/(k² − iη)`). -/
theorem termEvalDAt_ctQuarkRight_eq (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (R' : MomentumRouting (ctCurrentRight f))
    (ℓ : LoopMomenta (ctQuarkRight f)) (ℓ' : LoopMomenta (ctCurrentRight f))
    (hcut : lfMom R k.q 2 ℓ = lfMom R' k.q 2 ℓ') (η : ℝ) (ε : ℂ) :
    termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        (-selfRatio false (legMom k.q (lfMom R' k.q 2 ℓ')) η) *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨Q1, Q2, Q3, Q4, Q5, Q6⟩ := coeff_ctQuarkRight f R
  obtain ⟨C1, C2, C3, C4⟩ := coeff_ctCurrentRight f R'
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentRight f R' j0')
    rwa [C3] at this
  have mQ := handbag_moms k R 2 0 1 j0 (hj · j0) (cutReps_ctHandbags f).2.2.2 haQ
    ((eikCoord_ctHandbags f).2.2.2 R j0) Q1 Q2 Q3 Q4 ℓ
  have mC := handbag_moms k R' 2 0 1 j0' (hj' · j0') (cutReps_ctHandbags f).2.1 haC
    ((eikCoord_ctHandbags f).2.1 R' j0') C1 C2 C3 C4 ℓ'
  rw [hcut] at mQ
  have h4 : (Term.base k R).propMom 4 (assembleD (Term.base k R) 0 0 ℓ 0) =
      legMom k.q (lfMom R' k.q 2 ℓ') := by
    rw [legMom, ← mQ.2.1]
    simp only [Term.propMom, Term.vertexMom, Term.base, MomSub.id_apply]
    exact lineMomentum_congr R k.q 4 0 Q5 Q6 _
  have hL : (ctQuarkRight f).g.loops = (ctCurrentRight f).g.loops := by
    simp [FGraph.loops]
  have hcf : (lineMomentum R k.q 2 (fullOf ℓ 0)).plus =
      (lineMomentum R' k.q 2 (fullOf ℓ' 0)).plus := congrArg Prod.fst hcut
  have hpre := preIntegrandD_ctQuarkRight_eq f k hk R R'
    ⟨0, assembleD (Term.base k R) 0 0 ℓ 0, 0, true⟩ ⟨0, assembleD (Term.base k R') 0 0 ℓ' 0, 0, true⟩
    rfl rfl (mQ.2.1.trans mC.2.1.symm) (mQ.2.2.trans mC.2.2.symm) (mQ.1.trans mC.1.symm) η
    (4 - 2 * ε)
  rw [termEvalDAt_base_of_oneCut k R 2 j0 (hj · j0) (cutReps_ctHandbags f).2.2.2 haQ
      ((eikCoord_ctHandbags f).2.2.2 R j0) ℓ η ε,
    termEvalDAt_base_of_oneCut k R' 2 j0' (hj' · j0') (cutReps_ctHandbags f).2.1 haC
      ((eikCoord_ctHandbags f).2.1 R' j0') ℓ' η ε,
    hpre]
  simp only [h4, hL, hcf]
  ring

/-- **[R.15a.3.p2j.h80] The partner identity under the loop integral, left side** ([GE.E29],
[GE.E31a], B61 step 2 (c)) at fixed `η`: by the affine change of variables
[R.15a.3.p2j.h69] matching the light-front parts of the two cut momenta. -/
theorem integral_termEvalDAt_ctQuarkLeft (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkLeft f)) (R' : MomentumRouting (ctCurrentLeft f)) (η : ℝ)
    (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        ∫ ℓ', -selfRatio true (legMom k.q (lfMom R' k.q 2 ℓ')) η *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε ∂pinMeasure (pinPlus (Term.base k R')) := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkLeft f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentLeft f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (ctCurrentLeft f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, Q3, -⟩ := coeff_ctQuarkLeft f R
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentLeft f R'
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkLeft f R j0)
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentLeft f R' j0')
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
    (termEvalDAt_ctQuarkLeft_eq f k hk R R' ℓ _ (key ℓ) η ε).trans (mul_assoc _ _ _))).trans ?_
  exact integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' =>
    (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
      (-selfRatio true (legMom k.q (lfMom R' k.q 2 ℓ')) η *
        termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)) _ hs _

/-- **[R.15a.3.p2j.h81] The partner identity under the loop integral, right side** (as [h80]). -/
theorem integral_termEvalDAt_ctQuarkRight (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (ctQuarkRight f)) (R' : MomentumRouting (ctCurrentRight f)) (η : ℝ)
    (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε ∂pinMeasure (pinPlus (Term.base k R)) =
      (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
        ∫ ℓ', -selfRatio false (legMom k.q (lfMom R' k.q 2 ℓ')) η *
          termEvalDAt (Term.base k R') false 0 0 ℓ' η ε ∂pinMeasure (pinPlus (Term.base k R')) := by
  have hj := loop_eq_of_loops_one (Γ := ctQuarkRight f) (by simp [FGraph.loops])
  have hj' := loop_eq_of_loops_one (Γ := ctCurrentRight f) (by simp [FGraph.loops])
  set j0 : Fin (ctQuarkRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  set j0' : Fin (ctCurrentRight f).g.loops := ⟨0, by simp [FGraph.loops]⟩
  obtain ⟨-, -, Q3, -⟩ := coeff_ctQuarkRight f R
  obtain ⟨-, -, C3, -⟩ := coeff_ctCurrentRight f R'
  have haQ : R.loopCoeff 2 j0 = 1 ∨ R.loopCoeff 2 j0 = -1 := by
    have := loopCoeff_eq_pm_one R j0 0 (loopCoeff_pm_ctQuarkRight f R j0)
    rwa [Q3] at this
  have haC : R'.loopCoeff 2 j0' = 1 ∨ R'.loopCoeff 2 j0' = -1 := by
    have := loopCoeff_eq_pm_one R' j0' 0 (loopCoeff_pm_ctCurrentRight f R' j0')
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
    (termEvalDAt_ctQuarkRight_eq f k hk R R' ℓ _ (key ℓ) η ε).trans (mul_assoc _ _ _))).trans ?_
  exact integral_comp_affine_loop j0 (hj · j0) j0' (hj' · j0') (fun ℓ' =>
    (Nat.factorial 3 * Nat.factorial 6 : ℂ) / (Nat.factorial 4 * Nat.factorial 8) *
      (-selfRatio false (legMom k.q (lfMom R' k.q 2 ℓ')) η *
        termEvalDAt (Term.base k R') false 0 0 ℓ' η ε)) _ hs _

/-- **[R.15a.3.p2j.h82] Counterterm coefficients of the handbags** ([GE.15l], B61 step 2 (d)):
`δ₁` for the `ctCurrent` handbags, `δ₂` for the `ctQuark` ones; each has total counterterm
order `1`. -/
theorem ctCoeff_ctHandbags (f : Fin nf) (ε : ℂ) :
    (∀ t : Term (ctCurrentLeft f), ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : Term (ctCurrentRight f), ctCoeff t ε = t.kin.ct (.ctCurrent f 1) ε) ∧
    (∀ t : Term (ctQuarkLeft f), ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) ∧
    (∀ t : Term (ctQuarkRight f), ctCoeff t ε = t.kin.ct (.ctQuark f 1) ε) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · exact (ctCoeff_single t 1 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (ctCoeff_single t 2 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (ctCoeff_single t 3 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1
  · exact (ctCoeff_single t 3 rfl (fun v hv => by fin_cases v <;> simp_all [VertexKind.ctOrder]) ε).1

/-- **[R.15a.3.p2j.h83]** With the Ward identity `δ₁ = δ₂` ([H2.w]) the partners have equal
counterterm coefficients. -/
theorem ctCoeff_ctQuark_eq_ctCurrent (f : Fin nf) (ε : ℂ) (k : Kin nf)
    (hw : k.ct (.ctCurrent f 1) ε = k.ct (.ctQuark f 1) ε)
    (R₁ : MomentumRouting (ctQuarkLeft f)) (R₁' : MomentumRouting (ctCurrentLeft f))
    (R₂ : MomentumRouting (ctQuarkRight f)) (R₂' : MomentumRouting (ctCurrentRight f))
    (u : List (UVSub (ctQuarkLeft f))) (u' : List (UVSub (ctCurrentLeft f)))
    (v : List (UVSub (ctQuarkRight f))) (v' : List (UVSub (ctCurrentRight f))) :
    ctCoeff { Term.base k R₁ with uvSub := u } ε = ctCoeff { Term.base k R₁' with uvSub := u' } ε ∧
    ctCoeff { Term.base k R₂ with uvSub := v } ε =
      ctCoeff { Term.base k R₂' with uvSub := v' } ε := by
  obtain ⟨h1, h2, h3, h4⟩ := ctCoeff_ctHandbags f ε
  exact ⟨by rw [h3, h1]; exact hw.symm, by rw [h4, h2]; exact hw.symm⟩

/-- **[R.15a.3.p2j.h84]** A pre-integrand that does not depend on `η` (at regulated direction
`dir`) gives a value at fixed light-front variables [GE.E29] that does not depend on `η`. -/
theorem termEvalDAt_eta_indep {Γ : CutGraph nf} (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (h : ∀ H : HardSplit Γ, H.dir = dir → ∀ (η η' : ℝ) (d : ℂ),
      preIntegrandD t H η d = preIntegrandD t H η' d)
    (hard : Bool) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η η' : ℝ) (ε : ℂ) :
    termEvalDAt t hard dir lsq ℓ η ε = termEvalDAt t hard dir lsq ℓ η' ε := by
  unfold termEvalDAt
  refine congrArg (fun z => _ * z) (integral_congr_ae (ae_of_all _ fun m => ?_))
  rw [h ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ rfl η η']

/-- **[R.15a.3.p2j.h85] The `±iη` factor drops out under the integral** ([R.15a.3.p2g] with the
sign `s` of the `iη`): for an integrable `f` and a real `g` nonzero almost everywhere,
`∫ f · g/(g + i s η) → ∫ f` as `η → 0⁺`. -/
theorem tendsto_integral_mul_div_add_sI {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {g : α → ℝ} (s : ℝ) (hf : Integrable f μ) (hg : Measurable g)
    (h0 : ∀ᵐ a ∂μ, g a ≠ 0) :
    Tendsto (fun η : ℝ => ∫ a, f a * ((g a : ℂ) / ((g a : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ a, f a ∂μ)) := by
  have hle : ∀ (η : ℝ) (a : α), ‖(g a : ℂ) / ((g a : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
    intro η a
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    have := Complex.abs_re_le_norm ((g a : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)
    simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖f a‖) ?_ ?_ hf.norm ?_
  · refine Eventually.of_forall fun η => hf.aestronglyMeasurable.mul ?_
    exact (by fun_prop : Measurable fun a =>
      (g a : ℂ) / ((g a : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable
  · refine Eventually.of_forall fun η => Eventually.of_forall fun a => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hle η a)
  · filter_upwards [h0] with a ha
    have hga : (g a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hden : Tendsto (fun η : ℝ => (g a : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I) (𝓝 0)
        (𝓝 (g a : ℂ)) := by
      have hc : Continuous fun η : ℝ => (g a : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I := by fun_prop
      simpa using hc.tendsto 0
    have hlim := ((tendsto_const_nhds (x := (g a : ℂ))).div hden hga).const_mul (f a)
    rw [div_self hga, mul_one] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

end CtGraphs

end DISFact
