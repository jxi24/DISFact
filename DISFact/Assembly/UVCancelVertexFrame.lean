import DISFact.Assembly.RouteUVValue
import DISFact.Assembly.RouteGluonChord

/-!
# [R.15a.3.p2.v91] The pointwise UV input in the variables `(l⁻, l_T)`, for one cut line

[GE.E30b] `uvBarPoint` of a two-loop term whose single cut line carries only the outer loop `o`: the
solve loop is `o`, the plus component of the UV loop `u` is free, and the frame ([GE.E15m4]–[GE.E15m6])
is explicit. Two cases: the exact cut line (`hardPlus = none`, the term `b`), and the on-shell hard
kinematics [RG.11.d13] (the region terms). Stated for a frame [R.15a.3.p2.v69], so both vertex
skeletons use it. Numerical check: `scripts/b62_v91_closed_forms.py`.
-/

namespace DISFact

open MeasureTheory Filter Topology

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v91a]** The value [LF.27a] for one virtual loop as a one-dimensional integral. -/
theorem minusValue_unique {ι : Type*} [iU : Unique ι] [iF : Fintype ι] (F : (ι → ℝ) → ℂ) :
    LF.minusValue (fun _ => true) F = limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ =>
      ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * F fun _ => y := by
  obtain rfl : iF = Unique.fintype := Subsingleton.elim _ _
  unfold LF.minusValue
  congr 1
  funext δ
  have h := (volume_preserving_funUnique ι ℝ).integral_comp'
    (g := fun y : ℝ => (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * F fun _ => y)
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun m => ?_)
  have hm : (fun _ : ι => m default) = m := funext fun i => by rw [Subsingleton.elim i default]
  simp only [LF.lfDamp, ↓reduceIte, Fintype.prod_unique, MeasurableEquiv.funUnique_apply, hm]

/-- **[R.15a.3.p2.v91b] One cut line `c` that carries only the outer loop `o`**, with coefficient
`±1`; the second loop `u` is virtual and there is no eikonal coordinate. -/
structure OneCut (t : Term Γ) (c : Fin Γ.g.nH) (o u : Fin Γ.g.loops) : Prop where
  reps : cutReps (Γ := Γ) = [c]
  ne : o ≠ u
  all : ∀ j, j = o ∨ j = u
  co : t.route.loopCoeff c o = 1 ∨ t.route.loopCoeff c o = -1
  cu : t.route.loopCoeff c u = 0
  eik : ∀ j, eikCoord t.route j = false
  tgt : tgtLoop t u = false

/-- **[R.15a.3.p2.v91c] The momenta of the frame:** loop `o` at `(P, ℓ_o⁻, ℓ_{o,T})`, loop `u` at
`(y, ℓ_u⁻, v)`. -/
def frameLoops (o u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P y : ℝ) :
    FullLoop Γ :=
  fun j => if j = o then ⟨P, (ℓ o).1, (ℓ o).2⟩ else ⟨y, (ℓ u).1, v⟩

namespace OneCut

variable {t : Term Γ} {c : Fin Γ.g.nH} {o u : Fin Γ.g.loops}

/-- **[R.15a.3.p2.v91b]** From a shell centre [R.15a.3.p2.v69e]. -/
theorem of_centre (F : TwoLoopFrame Γ) {κ : ℤ} (hreps : cutReps (Γ := Γ) = [F.c])
    (hW : Canon.hasCutWilson Γ = false) (hC : Centre F t.route κ o u)
    (hT : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target → F.β h = 0) : OneCut t F.c o u where
  reps := hreps
  ne := hC.ne
  all := hC.all
  co := hC.co
  cu := hC.cu
  eik j := by
    unfold Canon.hasCutWilson at hW
    rw [List.any_eq_false] at hW
    have := hW (t.route.coord j) (List.mem_finRange _)
    simpa [Canon.cutWilson, eikCoord] using this
  tgt := by
    unfold tgtLoop
    rw [List.any_eq_false]
    intro h _
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, not_not]
    intro hh
    have := F.eq _ (t.route.conserved u) h
    simpa [hC.cu, hT h hh] using this

/-- **[R.15a.3.p2.v91d]** The coefficient of the cut line squares to one. -/
theorem sq (h : OneCut t c o u) :
    (t.route.loopCoeff c o : ℝ) * (t.route.loopCoeff c o : ℝ) = 1 := by
  rcases h.co with e | e <;> rw [e] <;> norm_num

/-- **[R.15a.3.p2.v91d]** The coefficient of the cut line is not zero. -/
theorem ne_zero (h : OneCut t c o u) : t.route.loopCoeff c o ≠ 0 := by
  rcases h.co with e | e <;> rw [e] <;> norm_num

/-- **[R.15a.3.p2.v91d]** The coefficient of the cut line has absolute value one. -/
theorem abs_eq (h : OneCut t c o u) : |(t.route.loopCoeff c o : ℝ)| = 1 := by
  rcases h.co with e | e <;> rw [e] <;> norm_num

/-- **[R.15a.3.p2.v91d]** The solve loop is `o`. -/
theorem solve (h : OneCut t c o u) : solveLoops t = [o] :=
  solveLoops_eq_of_carries h.reps h.ne_zero
    (fun j hj => by rw [(h.all j).resolve_left hj]; exact h.cu) h.eik

/-- **[R.15a.3.p2.v91d]** The cut loop is `o`. -/
theorem cutLoop_eq (h : OneCut t c o u) (j : Fin Γ.g.loops) : cutLoop t j = decide (j = o) := by
  simp only [cutLoop, h.solve]
  by_cases hj : j = o <;> simp [hj]

/-- **[R.15a.3.p2.v91d]** The free loop is `u`. -/
theorem free (h : OneCut t c o u) : cutLoop t u = false := by
  rw [h.cutLoop_eq]; simp [h.ne.symm]

/-- **[R.15a.3.p2.v91d]** One cut line. -/
theorem length (h : OneCut t c o u) : (cutReps (Γ := Γ)).length = 1 := by rw [h.reps]; rfl

/-- **[R.15a.3.p2.v91d]** The cut line is `c`. -/
theorem get (h : OneCut t c o u) (i : Fin (cutReps (Γ := Γ)).length) :
    (cutReps (Γ := Γ)).get i = c := by
  have key : ∀ (l : List (Fin Γ.g.nH)) (_ : l = [c]) (i : Fin l.length), l.get i = c := by
    rintro _ rfl i
    fin_cases i
    rfl
  exact key _ h.reps i

/-- **[R.15a.3.p2.v91d]** The momentum of the cut line reads only the outer loop. -/
theorem line (h : OneCut t c o u) (q : LC) (L : FullLoop Γ) :
    lineMomentum t.route q c L =
      ⟨t.route.loopCoeff c o * (L o).plus + t.route.qCoeff c * q.plus,
        t.route.loopCoeff c o * (L o).minus + t.route.qCoeff c * q.minus,
        (t.route.loopCoeff c o : ℝ) • (L o).perp + (t.route.qCoeff c : ℝ) • q.perp⟩ := by
  have hz : ∀ j, j ≠ o → t.route.loopCoeff c j = 0 := fun j hj => by
    rw [(h.all j).resolve_left hj]; exact h.cu
  simp only [lineMomentum, lcAdd, zlin, lcZsmul]
  rw [Finset.sum_eq_single o (fun j _ hj => by rw [hz j hj]; simp) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by rw [hz j hj]; simp) (by simp),
    Finset.sum_eq_single o (fun j _ hj => by rw [hz j hj]; simp) (by simp)]

/-- **[R.15a.3.p2.v91d]** The cut matrix [GE.E14h] is the coefficient of the cut line. -/
theorem mat (h : OneCut t c o u) (i i' : Fin (cutReps (Γ := Γ)).length) :
    cutMat t i i' = (t.route.loopCoeff c o : ℝ) := by
  have hi : (i' : ℕ) = 0 := by have := i'.2; have := h.length; omega
  simp only [cutMat, h.get i, h.solve, hi, List.getElem?_cons_zero]

/-- **[R.15a.3.p2.v91d]** The Jacobian of the cut matrix is one. -/
theorem det (h : OneCut t c o u) : |(cutMat t).det|⁻¹ = 1 := by
  haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := by rw [h.length]; infer_instance
  rw [Matrix.det_eq_elem_of_subsingleton _ (⟨0, by rw [h.length]; exact one_pos⟩ :
    Fin (cutReps (Γ := Γ)).length), h.mat, h.abs_eq, inv_one]

/-- **[R.15a.3.p2.v91d]** The solve step [GE.E15m3] with the cut matrix `±1`. -/
theorem solvePlus (h : OneCut t c o u) (w : Fin (cutReps (Γ := Γ)).length → ℝ)
    (i : Fin (cutReps (Γ := Γ)).length) :
    ((cutMat t)⁻¹).mulVec w i = (t.route.loopCoeff c o : ℝ) * w i := by
  haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := by rw [h.length]; infer_instance
  rw [Matrix.inv_subsingleton, Matrix.mulVec_diagonal, h.mat, Ring.inverse_eq_inv',
    inv_eq_of_mul_eq_one_left h.sq]

/-- **[R.15a.3.p2.v91e]** The assembled momenta [GE.E15m4]: only the plus component of `o` is
solved. -/
theorem assemble (h : OneCut t c o u) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (v : EuclideanSpace ℝ (Fin 2)) (m : FreeLoop t → ℝ)
    (i : Fin (cutReps (Γ := Γ)).length) :
    assembleMinusD t dir lsq (Function.update ℓ u ((ℓ u).1, v)) m =
      frameLoops o u ℓ v (cutSolvePlus t dir lsq (Function.update ℓ u ((ℓ u).1, v)) m i)
        (m ⟨u, h.free⟩) := by
  funext j
  rcases h.all j with rfl | rfl
  · have hc : cutLoop t j = true := by rw [h.cutLoop_eq]; simp
    have hi : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length := by
      rw [h.solve, h.length]; simp
    have he : (⟨_, hi⟩ : Fin (cutReps (Γ := Γ)).length) = i := by
      apply Fin.ext
      have := i.2
      have := h.length
      simp only
      omega
    simp only [assembleMinusD, frameLoops, dite_eq_left hc, dite_eq_left hi, he, if_true,
      Function.update_of_ne h.ne]
  · have hc := h.free
    simp [assembleMinusD, frameLoops, hc, h.ne.symm]

/-- **[R.15a.3.p2.v91f]** The one-dimensional form of [LF.27a] in [GE.E30b]. -/
theorem minusValue (h : OneCut t c o u) (G : ℝ → ℂ) :
    LF.minusValue (virtFree t) (fun m => G (m ⟨u, h.free⟩)) =
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ =>
        ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * G y := by
  have hu : ∀ j : FreeLoop t, j = ⟨u, h.free⟩ := fun j => Subtype.ext
    ((h.all j.1).resolve_left fun e => by
      have := j.2
      rw [h.cutLoop_eq, e] at this
      simp at this)
  letI : Unique (FreeLoop t) := ⟨⟨⟨u, h.free⟩⟩, hu⟩
  have hv : virtFree t = fun _ => true := funext fun j => by
    rw [hu j]; simp [virtFree, h.tgt, h.eik]
  rw [hv, minusValue_unique]

end OneCut

/-- **[R.15a.3.p2.v91g]** The photon momentum has no transverse component. -/
theorem Kin.q_perp (k : Kin nf) : k.q.perp = 0 := rfl

/-- **[R.15a.3.p2.v91] [GE.E30b] of a term with the exact cut line** (`hardPlus = none`, no
substitution on the cut line; the term `b`): with `s = ±1`, `r` the coefficients of `ℓ_o`, `q` on the
cut line and `p⁻ = s ℓ_o⁻ + r q⁻`, the cut line fixes `ℓ_o⁺ = s (ℓ_{o,T}²/(2p⁻) − r q⁺)` with the
Jacobian `π θ(p⁻)/p⁻`, and `y = ℓ_u⁺` is free. -/
theorem uvBarPoint_exact {t : Term Γ} {c : Fin Γ.g.nH} {o u : Fin Γ.g.loops} (h : OneCut t c o u)
    (hp : t.hardPlus = none) (hl : t.lsub c = MomSub.id Γ) (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint t u ℓ ε lsq v η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      (LF.cutFactor (t.route.loopCoeff c o * (ℓ o).1 + t.route.qCoeff c * t.kin.q.minus) : ℂ) *
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ *
        preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v (t.route.loopCoeff c o *
          (LF.onShellMinus (t.route.loopCoeff c o * (ℓ o).1 + t.route.qCoeff c * t.kin.q.minus)
            ((t.route.loopCoeff c o : ℝ) • (ℓ o).2) - t.route.qCoeff c * t.kin.q.plus)) y, lsq, true⟩
          η (4 - 2 * ε) := by
  have hH : hardCutOf t = none := by simp [hardCutOf, hp]
  have hlt : ltCoeff t (Pi.single u 1) c = 0 := by
    rw [ltCoeff_eq_sum t _ c hl, Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (by simp),
      h.cu]
    simp
  have hco : cutLoop t o = true := by rw [h.cutLoop_eq]; simp
  let i : Fin (cutReps (Γ := Γ)).length := ⟨0, by rw [h.length]; exact one_pos⟩
  have hJ : cutJacMinus t (Function.update ℓ u ((ℓ u).1, v)) =
      LF.cutFactor (t.route.loopCoeff c o * (ℓ o).1 + t.route.qCoeff c * t.kin.q.minus) := by
    haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := by rw [h.length]; infer_instance
    rw [cutJacMinus, h.det, mul_one, Fintype.prod_subsingleton _ i]
    simp only [cutTerm_of_none t hH, hH, h.get, h.line, freePartMinus, Function.update_of_ne h.ne,
      reduceCtorEq, if_false]
  have hS : ∀ m, cutSolvePlus t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m i =
      t.route.loopCoeff c o * (LF.onShellMinus (t.route.loopCoeff c o * (ℓ o).1 +
        t.route.qCoeff c * t.kin.q.minus) ((t.route.loopCoeff c o : ℝ) • (ℓ o).2) -
          t.route.qCoeff c * t.kin.q.plus) := by
    intro m
    simp only [cutSolvePlus]
    rw [h.solvePlus]
    simp only [cutTerm_of_none t hH, hH, cutTargetPlus, h.get, h.line, hlt, freePartMinus,
      Function.update_of_ne h.ne, hco, dite_true, Kin.q_perp, smul_zero, add_zero, reduceCtorEq, if_false]
    simp
  rw [uvBarPoint]
  simp only [hardMapMinus_of_none t hp, hJ, h.assemble _ _ _ _ _ i, hS, Complex.ofReal_one, one_mul]
  exact congrArg _ (h.minusValue fun y => preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v
    (t.route.loopCoeff c o * (LF.onShellMinus (t.route.loopCoeff c o * (ℓ o).1 +
      t.route.qCoeff c * t.kin.q.minus) ((t.route.loopCoeff c o : ℝ) • (ℓ o).2) -
        t.route.qCoeff c * t.kin.q.plus)) y, lsq, true⟩ η (4 - 2 * ε))

/-- **[R.15a.3.p2.v91h]** The hard cut line [GE.E14n] of a term whose cut line sees `ℓ_o` through its
plus component. -/
theorem OneCut.hardCut_eq {t : Term Γ} {c : Fin Γ.g.nH} {o u : Fin Γ.g.loops} (h : OneCut t c o u)
    (ha : plusCoeff t o c ≠ 0) (i : Fin (cutReps (Γ := Γ)).length) : hardCut t o = some i := by
  have key : ∀ (n : ℕ) (_ : n = 1) (i : Fin n), List.finRange n = [i] := by
    rintro _ rfl i
    rw [Subsingleton.elim i 0]
    rfl
  simp only [hardCut, key _ h.length i, h.get]
  simp [ha]

/-- **[R.15a.3.p2.v91i] [GE.E30b] of a term with the on-shell hard kinematics** [RG.11.d13]
(`hardPlus = o`, the cut line sees only `ℓ_o⁺`; the region terms): with `s = ±1`, `r` the
coefficients of `ℓ_o`, `q` on the cut line and `q̂` the massless-frame photon momentum, the blob sits at
`ℓ_o⁺ = −s r q̂⁺`, the factor is `π θ(r q̂⁻)/(r q̂⁻)`, and `y = ℓ_u⁺` is free. The factor stays under the limit
[LF.27a], which is not assumed to exist. -/
theorem uvBarPoint_hard {t : Term Γ} {c : Fin Γ.g.nH} {o u : Fin Γ.g.loops} (h : OneCut t c o u)
    (hp : t.hardPlus = some o) (hl : ∀ L, (t.lsub c).apply L o = ⟨(L o).plus, 0, 0⟩)
    (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    uvBarPoint t u ℓ ε lsq v η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ *
        ((LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) *
          preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v
            (-(t.route.loopCoeff c o * (t.route.qCoeff c * t.factorTerm.kin.q.plus))) y, lsq, true⟩
            η (4 - 2 * ε)) := by
  have hcut : cutLoop t o = true := by rw [h.cutLoop_eq]; simp
  have hlt : ltCoeff t (Pi.single u 1) c = 0 := by
    simp only [ltCoeff, Term.propMom, h.line, hl]
    simp
  have hpc : plusCoeff t o c = t.route.loopCoeff c o := by
    simp only [plusCoeff, Term.propMom, h.line, hl]
    simp
  let i : Fin (cutReps (Γ := Γ)).length := ⟨0, by rw [h.length]; exact one_pos⟩
  have hC : hardCut t o = some i := h.hardCut_eq (by rw [hpc]; exact_mod_cast h.ne_zero) i
  have hH : hardCutOf t = some i := by simp [hardCutOf, hp, hC]
  have hJ : cutJacMinus t (Function.update ℓ u ((ℓ u).1, v)) = 1 := by
    haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := by rw [h.length]; infer_instance
    rw [cutJacMinus, h.det, mul_one, Fintype.prod_subsingleton _ i, if_pos hH]
  have hP : ∀ L : FullLoop Γ, (L o).plus = 0 → t.factorTerm.propMom c L =
      ⟨t.route.qCoeff c * t.factorTerm.kin.q.plus, t.route.qCoeff c * t.factorTerm.kin.q.minus, 0⟩ := by
    intro L hL
    change lineMomentum t.route t.factorTerm.kin.q c ((t.lsub c).apply L) = _
    rw [h.line, hl, hL, Kin.q_perp]
    simp
  have hU : ∀ P P' y, Function.update (frameLoops o u ℓ v P y) o
      ⟨P', (frameLoops o u ℓ v P y o).minus, (frameLoops o u ℓ v P y o).perp⟩ =
        frameLoops o u ℓ v P' y := by
    intro P P' y
    funext j
    by_cases hj : j = o
    · subst hj; simp [frameLoops]
    · simp [frameLoops, hj]
  have hM : ∀ m, hardMapMinus t (Pi.single u 1) lsq (Function.update ℓ u ((ℓ u).1, v)) m =
      (frameLoops o u ℓ v (-(t.route.loopCoeff c o * (t.route.qCoeff c * t.factorTerm.kin.q.plus)))
        (m ⟨u, h.free⟩), LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus)) := by
    intro m
    simp only [hardMapMinus, hp, hC, h.get, h.assemble _ _ _ _ _ i, hU, hlt, hpc, hcut, if_true]
    rw [hP _ (by simp [frameLoops])]
    refine Prod.ext ?_ ?_
    · simp only [norm_zero, Complex.zero_re]
      congr 1
      rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_left h.sq]
      ring
    · simp only [h.abs_eq, one_mul, LF.cutFactor]
      split_ifs with h0
      · rw [abs_of_pos h0, mul_one]
      · simp
  rw [uvBarPoint, hJ]
  simp only [hM]
  rw [Complex.ofReal_one, mul_one]
  exact congrArg _ (h.minusValue fun y => (LF.cutFactor (t.route.qCoeff c * t.factorTerm.kin.q.minus) : ℂ) *
    preIntegrandD t ⟨Pi.single u 1, frameLoops o u ℓ v
      (-(t.route.loopCoeff c o * (t.route.qCoeff c * t.factorTerm.kin.q.plus))) y, lsq, true⟩
      η (4 - 2 * ε))

end GE

end DISFact
