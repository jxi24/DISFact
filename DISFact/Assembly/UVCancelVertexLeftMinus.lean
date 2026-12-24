import DISFact.Assembly.UVCancelVertexLeftS2

/-!
# [R.15a.3.p3] The solved momenta are a minus shift (B62, assembly step A5 prep)

The cut step [GE.E14j] solves the cut loops' minus components linearly: the on-shell targets
[GE.E14] read only the plus and transverse components, which do not depend on the free minus
components. So the full loop momenta [GE.E14c] at free minus components `m` are those at `m = 0`
with the minus components shifted by a linear function of `m`, and [R.15a.3.p3.h5zz28] applies.
-/

namespace DISFact

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz29] Plus and transverse parts of the cut step's input** [GE.E14i] do not
depend on the free minus components. -/
theorem freePart_plus_perp (t : Term Γ) (ℓ : LoopMomenta Γ) (m m' : FreeLoop t → ℝ)
    (j : Fin Γ.g.loops) :
    (freePart t ℓ m j).plus = (freePart t ℓ m' j).plus ∧
      (freePart t ℓ m j).perp = (freePart t ℓ m' j).perp := by
  simp only [freePart, and_self]

/-- **[R.15a.3.p3.h5zz29] The on-shell targets of the cut step** [GE.E14] do not depend on the free
minus components. -/
theorem cutTarget_freePart (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m m' : FreeLoop t → ℝ) (h : Fin Γ.g.nH) :
    cutTarget t dir lsq (freePart t ℓ m) h = cutTarget t dir lsq (freePart t ℓ m') h := by
  simp only [cutTarget, lineMomentum, zlin, lcAdd, lcZsmul, freePart]

/-- **[R.15a.3.p3.h5zz29]** The same with the photon momentum of another term `u` (for [GE.E14u], B126 (B)). -/
theorem cutTarget_freePart_of (u t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m m' : FreeLoop t → ℝ) (h : Fin Γ.g.nH) :
    cutTarget u dir lsq (freePart t ℓ m) h = cutTarget u dir lsq (freePart t ℓ m') h := by
  simp only [cutTarget, lineMomentum, zlin, lcAdd, lcZsmul, freePart]

/-- **[R.15a.3.p3.h5zz29] The solved minus components are affine in the free ones** [GE.E14j]:
`cutSolve m = cutSolve 0 − A⁻¹ v(m)`, `v(m)ᵢ = Σⱼ cᵢⱼ (freePart m)ⱼ⁻` linear in `m`. -/
theorem cutSolve_eq_sub (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) :
    cutSolve t dir lsq ℓ m = cutSolve t dir lsq ℓ 0 - Matrix.mulVec (cutMat t)⁻¹ fun i =>
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) * (freePart t ℓ m j).minus := by
  have h0 : ∀ j, (freePart t ℓ 0 j).minus = 0 := fun j => by
    simp only [freePart]; split_ifs <;> rfl
  simp only [cutSolve]
  rw [← Matrix.mulVec_sub]
  congr 1
  funext i
  rw [cutTarget_freePart_of (cutTerm t i) t dir lsq ℓ m 0]
  simp only [Pi.sub_apply, lineMomentum, zlin, lcAdd, lcZsmul, h0, mul_zero,
    Finset.sum_const_zero]
  ring

/-- **[R.15a.3.p3.h5zz29] The full loop momenta are a minus shift** of those at `m = 0` [GE.E14c]:
plus and transverse components unchanged, minus components shifted by `δ(m)` (the free components
themselves, the solved ones by [R.15a.3.p3.h5zz29] `cutSolve_eq_sub`). -/
theorem assembleD_eq_shift (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) :
    assembleD t dir lsq ℓ m = fun j => ⟨(assembleD t dir lsq ℓ 0 j).plus,
      (assembleD t dir lsq ℓ 0 j).minus +
        (if h : cutLoop t j = true then
          (if hi : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length then
            -(Matrix.mulVec (cutMat t)⁻¹ fun i =>
              ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
                (freePart t ℓ m j).minus) ⟨_, hi⟩ else 0)
        else m ⟨j, by simpa using h⟩),
      (assembleD t dir lsq ℓ 0 j).perp⟩ := by
  funext j
  simp only [assembleD]
  split_ifs with h hi
  · rw [cutSolve_eq_sub t dir lsq ℓ m]
    simp only [Pi.sub_apply, sub_eq_add_neg]
  · simp
  · simp

end GE

/-- **[R.15a.3.p3.h5zz30] Terms on `vertexLeftQ a f` have a target loop** (both flavours) [RG.11.d13], for any routing:
if no loop ran through the target line `0`–`3`, every half-edge's loop coefficients would be a fixed
multiple (`0`, `±1`) of the gluon's, so the two loops could not both have coordinate half-edges
[GE.8a]. Hence the approximated terms of [R.15a.3.p3.h5k] (`hardPlus = targetLoop b`,
[RG.11.1]) have `hardPlus = some k`, and [GE.E14m] uses the hard-cut branch, not `(assembleD, 1)`. -/
theorem vertexLeftQ_targetLoop_isSome {th : QCDTheory} (a : Bool) (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeftQ a f)) : (targetLoop t).isSome = true := by
  have hcr : GE.cutReps (Γ := CtGraphs.vertexLeftQ a f) = [7] := by
    cases a <;>
      simp (config := {decide := true}) [GE.cutReps, GE.Canon.isCut, List.finRange_succ, FieldKind.dual]
  by_contra hn
  rw [Option.not_isSome_iff_eq_none, targetLoop, hcr] at hn
  simp only [List.length_singleton, ↓reduceIte] at hn
  have h0 : ∀ j, t.route.loopCoeff 7 j = 0 := by
    intro j
    by_contra hj
    have hfe : (CtGraphs.vertexLeftQ a f).g.field (t.route.coord j) ≠ .eikonal := by
      generalize t.route.coord j = x
      cases a <;> fin_cases x <;> simp [FieldKind.dual]
    have heik : GE.eikCoord t.route j = false := by
      simp only [GE.eikCoord, beq_eq_false_iff_ne.mpr hfe, Bool.and_false]
    rw [GE.solveLoops_of_oneCut t hcr] at hn
    cases hco : GE.coordLoop t 7 with
    | some j' => simp [GE.solveStep, hco] at hn
    | none =>
      simp only [List.foldl_cons, List.foldl_nil, GE.solveStep, hco, List.filterMap_cons,
        List.filterMap_nil] at hn
      split at hn
      · simp at hn
      · rename_i hnone
        rw [List.find?_eq_none] at hnone
        exact hnone j (List.mem_finRange _) (by simp [hj, heik])
  set R := t.route with hR
  have hs : ∀ h j, R.loopCoeff h j =
      (![0, 0, -1, 0, 1, -1, 1, 0, 1, -1, 0, 0] : Fin 12 → ℤ) h * R.loopCoeff 4 j := by
    intro h j
    have z := h0 j
    have e0 := congrFun (R.cons_loop 0) j
    have e1 := congrFun (R.cons_loop 1) j
    have e2 := congrFun (R.cons_loop 2) j
    have e3 := congrFun (R.cons_loop 3) j
    have p0 := congrFun (R.pair_loop 0) j
    have p1 := congrFun (R.pair_loop 1) j
    have p2 := congrFun (R.pair_loop 2) j
    have p4 := congrFun (R.pair_loop 4) j
    have p5 := congrFun (R.pair_loop 5) j
    have p7 := congrFun (R.pair_loop 7) j
    simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e0 e1 e2 e3 p0 p1 p2 p4 p5 p7
    fin_cases h <;> simp <;> omega
  have hj : (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeftQ a f).g.loops) ≠
      ⟨0, by simp [FGraph.loops]⟩ := fun h => by simpa using congrArg Fin.val h
  have a0 := congrFun (R.coord_loop ⟨0, by simp [FGraph.loops]⟩) ⟨0, by simp [FGraph.loops]⟩
  have a1 := congrFun (R.coord_loop ⟨0, by simp [FGraph.loops]⟩) ⟨1, by simp [FGraph.loops]⟩
  have b1 := congrFun (R.coord_loop ⟨1, by simp [FGraph.loops]⟩) ⟨1, by simp [FGraph.loops]⟩
  rw [Pi.single_eq_same] at a0 b1
  rw [Pi.single_eq_of_ne hj] at a1
  rw [hs] at a0 a1 b1
  generalize R.coord ⟨0, by simp [FGraph.loops]⟩ = x at a0 a1
  generalize R.coord ⟨1, by simp [FGraph.loops]⟩ = y at b1
  fin_cases x <;> fin_cases y <;> simp at a0 a1 b1 <;> omega

/-- **[R.15a.3.p3.h5zz30]** [R.15a.3.p3.h5zz30] at `a = false` (wrapper until the consumers use
`vertexLeftQ`). -/
theorem vertexLeft_targetLoop_isSome {th : QCDTheory} (f : Fin th.nf)
    (t : GE.Term (CtGraphs.vertexLeft f)) : (targetLoop t).isSome = true :=
  vertexLeftQ_targetLoop_isSome false f t

end DISFact
