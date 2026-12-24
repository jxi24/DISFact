import DISFact.Assembly.UVCancelVertexLeftMinus

/-!
# [R.15a.3.p3] The hard-cut kinematics as a minus shift and the [LF.27j] form (B62, step A5)

Lead decision (b) (2026-12-15, B62): the routing facts that `canonicalRoutingAvoiding` should give
on `vertexLeft` (the cut lines carry no free loop; the hard cut line's substitution does not mix a
free loop's minus component in) are hypotheses of these helper lemmas, to be discharged before p3
closes. Under them the hard-cut branch of [GE.E14m] is the exact solve at `m = 0` with the minus
components shifted by the free ones, its Jacobian factor does not depend on `m`, every `sqD` is
affine in `m`, and the Feynman denominators have the [LF.27j] shape `2x(m + r) − E + iη`.
-/

namespace DISFact

open Polynomial

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p3.h5zz31] The shift of the free minus components:** `m` on the free loops, `0` on
the solve loops. -/
noncomputable def freeShift (t : Term Γ) (m : FreeLoop t → ℝ) : Fin Γ.g.loops → ℝ :=
  fun j => if h : cutLoop t j = true then 0 else m ⟨j, by simpa using h⟩

/-- **[R.15a.3.p3.h5zz31]** The derivative of the exact solve in a plus component [GE.E14l] reads
only plus and transverse components, so a minus shift does not change it. -/
theorem cutSlope_shift_minus (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (L : FullLoop Γ)
    (δ : Fin Γ.g.loops → ℝ) (k : Fin Γ.g.loops) :
    cutSlope t dir lsq (fun j => ⟨(L j).plus, (L j).minus + δ j, (L j).perp⟩) k =
      cutSlope t dir lsq L k := by
  simp only [cutSlope, cutTarget, lineMomentum, zlin, lcAdd, lcZsmul]

/-- **[R.15a.3.p3.h5zz31] Exact solve as a free shift** [GE.E14c]: if no cut line carries a free
loop (hypothesis (b) of B62), the solved minus components do not move with `m`, and the full loop
momenta are those at `m = 0` shifted by [R.15a.3.p3.h5zz31] `freeShift`. -/
theorem assembleD_eq_freeShift (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (m : FreeLoop t → ℝ) :
    assembleD t dir lsq ℓ m = fun j => ⟨(assembleD t dir lsq ℓ 0 j).plus,
      (assembleD t dir lsq ℓ 0 j).minus + freeShift t m j, (assembleD t dir lsq ℓ 0 j).perp⟩ := by
  have hv : (fun i : Fin (cutReps (Γ := Γ)).length =>
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) * (freePart t ℓ m j).minus) = 0 := by
    funext i
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : cutLoop t j = true
    · simp [freePart, hj]
    · simp only [mul_eq_zero, Int.cast_eq_zero]
      exact Or.inl (hfree i j (by simpa using hj))
  rw [assembleD_eq_shift t dir lsq ℓ m, hv]
  funext j
  simp only [freeShift, Matrix.mulVec_zero, Pi.zero_apply, neg_zero]
  split_ifs <;> rfl

/-- **[R.15a.3.p3.h5zz31] The hard-cut kinematics as a free shift** [GE.E14m]: for a term with
`hardPlus = some k` and hard cut line `h` [GE.E14n], if no cut line carries a free loop and the
substitution on `h` does not feed a free loop's minus component into `h` (hypotheses (b) of B62),
then the hard momenta at `m` are those at `m = 0` shifted by `freeShift t m`, and the Jacobian
factor does not depend on `m`. -/
theorem hardMap_eq_freeShift (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    (m : FreeLoop t → ℝ) :
    hardMap t dir lsq ℓ m = (fun j => ⟨((hardMap t dir lsq ℓ 0).1 j).plus,
      ((hardMap t dir lsq ℓ 0).1 j).minus + freeShift t m j, ((hardMap t dir lsq ℓ 0).1 j).perp⟩,
      (hardMap t dir lsq ℓ 0).2) := by
  set h := (cutReps (Γ := Γ)).get i with hh
  set L0 := assembleD t dir lsq ℓ 0 with hL0
  have hL : assembleD t dir lsq ℓ m = fun j => ⟨(L0 j).plus, (L0 j).minus + freeShift t m j,
      (L0 j).perp⟩ := assembleD_eq_freeShift t dir lsq ℓ hfree m
  -- the hard cut line's momentum at `k⁺ = 0` does not move
  have hupd : Function.update (assembleD t dir lsq ℓ m) k
        ⟨0, (assembleD t dir lsq ℓ m k).minus, (assembleD t dir lsq ℓ m k).perp⟩ =
      fun j => ⟨(Function.update L0 k ⟨0, (L0 k).minus, (L0 k).perp⟩ j).plus,
        (Function.update L0 k ⟨0, (L0 k).minus, (L0 k).perp⟩ j).minus + freeShift t m j,
        (Function.update L0 k ⟨0, (L0 k).minus, (L0 k).perp⟩ j).perp⟩ := by
    rw [hL]
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have hzero : ∑ j, (t.route.loopCoeff h j : ℝ) * ∑ j', (t.lsub h j j').minus * freeShift t m j' =
      0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j' _ => ?_
    by_cases hj : cutLoop t j' = true
    · simp [freeShift, hj]
    · have := hlsub j' (by simpa using hj)
      calc _ = (∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j j').minus) * freeShift t m j' := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, zero_mul]
  have hp0 : t.factorTerm.propMom h (Function.update (assembleD t dir lsq ℓ m) k
        ⟨0, (assembleD t dir lsq ℓ m k).minus, (assembleD t dir lsq ℓ m k).perp⟩) =
      t.factorTerm.propMom h (Function.update L0 k ⟨0, (L0 k).minus, (L0 k).perp⟩) := by
    rw [hupd, Term.propMom_shift_minus]
    simp only [Term.factorTerm, hzero, add_zero]
  have hslope : cutSlope t dir lsq (assembleD t dir lsq ℓ m) k = cutSlope t dir lsq L0 k := by
    rw [hL, cutSlope_shift_minus]
  simp only [hardMap, hk, hi]
  rw [← hh, ← hL0, hp0, hslope, hL]
  refine Prod.ext ?_ rfl
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- **[R.15a.3.p3.h5zz32]** The `d`-dimensional squared momentum [GE.E21c] is real. -/
theorem sqD_im (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) : (sqD t H h).im = 0 := by
  simp [sqD, ltCoeff, pow_two]

/-- **[R.15a.3.p3.h5zz32] `sqD` under a minus shift** [R.15a.3.p3.h5zz28]: affine in the shift,
with slope `2p⁺`. -/
theorem sqD_shift_minus (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (L : FullLoop Γ) (lsq : ℝ)
    (e : Bool) (δ : Fin Γ.g.loops → ℝ) (h : Fin Γ.g.nH) :
    sqD t ⟨dir, fun j => ⟨(L j).plus, (L j).minus + δ j, (L j).perp⟩, lsq, e⟩ h =
      sqD t ⟨dir, L, lsq, e⟩ h + ((2 * (t.propMom h L).plus *
        ∑ j, (t.route.loopCoeff h j : ℝ) * ∑ k, (t.lsub h j k).minus * δ k : ℝ) : ℂ) := by
  simp only [sqD]
  rw [Term.dot_propMom_shift_minus]
  push_cast
  ring

/-- **[R.15a.3.p3.h5zz32] Slope of line `h` in the free loop `u`:** `Σⱼ cₕⱼ (lsub h j u)⁻`. -/
noncomputable def freeSlope (t : Term Γ) (h : Fin Γ.g.nH) (u : Fin Γ.g.loops) : ℝ :=
  ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).minus

/-- **[R.15a.3.p3.h5zz32] The Feynman denominator in [LF.27j] form:** with a single free loop `u`
(`FreeLoop t` `Unique`), the left denominator of line `h` at the shifted momenta is
`2x(m + 0) − E + iη` with `x = p⁺ · freeSlope`, `E = −sqD(m = 0)`. -/
theorem feynmanDenom_freeShift (t : Term Γ) [Unique (FreeLoop t)] (dir : Fin Γ.g.loops → ℤ)
    (L : FullLoop Γ) (lsq : ℝ) (e : Bool) (h : Fin Γ.g.nH) (η : ℝ) (m : FreeLoop t → ℝ) :
    Model.SM.feynmanDenom true
        (sqD t ⟨dir, fun j => ⟨(L j).plus, (L j).minus + freeShift t m j, (L j).perp⟩, lsq, e⟩ h) η =
      2 * (((t.propMom h L).plus * freeSlope t h (default : FreeLoop t).1 : ℝ) : ℂ) *
          (((m default : ℝ) : ℂ) + ((0 : ℝ) : ℂ)) - (((-(sqD t ⟨dir, L, lsq, e⟩ h).re) : ℝ) : ℂ) +
        η * Complex.I := by
  have hsum : ∀ j, ∑ k, (t.lsub h j k).minus * freeShift t m k =
      (t.lsub h j (default : FreeLoop t).1).minus * m default := by
    intro j
    rw [Finset.sum_eq_single (default : FreeLoop t).1]
    · simp [freeShift, (default : FreeLoop t).2]
    · intro k _ hk
      by_cases hc : cutLoop t k = true
      · simp [freeShift, hc]
      · exact absurd (congrArg Subtype.val (Unique.eq_default (⟨k, by simpa using hc⟩ :
          FreeLoop t))) hk
    · simp
  rw [Model.SM.feynmanDenom, sqD_shift_minus]
  simp only [hsum, freeSlope, Chain.i0Sign, ite_true, one_mul]
  have hre : (sqD t ⟨dir, L, lsq, e⟩ h) = (((sqD t ⟨dir, L, lsq, e⟩ h).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [sqD_im])
  rw [hre]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [Complex.ofReal_re]
  ring_nf
  rw [add_right_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **[R.15a.3.p3.h5zz33] A5: the hard-cut `l⁻` value by residues** ([LF.27j] on [GE.E14m]): for a
term with `hardPlus = some k`, hard cut line `i`, one free loop (virtual, `virtFree = true`), and the
routing hypotheses (b) of B62 (`hfree`, `hlsub`), if the integrand `G` at the hard momenta is
`P(l⁻)/∏ⱼ (p_{hs j}² + iη)` (left Feynman denominators of the lines `hs j`), then its minus value
(times the Jacobian factor of [GE.E14m]) is the [LF.20] residue sum with `x = p⁺ · freeSlope`,
`r = 0`, `E = −p²` at `m = 0`. -/
theorem minusValue_hardMap_lfLoop (t : Term Γ) [Unique (FreeLoop t)]
    (hv : virtFree t = fun _ => true) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (e : Bool) (η : ℝ) (hη : 0 < η)
    {k : Fin Γ.g.loops} {i : Fin (cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : hardCut t k = some i)
    (hfree : ∀ (i : Fin (cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), cutLoop t j = false →
      t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((cutReps (Γ := Γ)).get i) j j').minus = 0)
    {n : ℕ} (hs : Fin n → Fin Γ.g.nH) (G : HardSplit Γ → ℂ) (P : ℂ[X])
    (hG : ∀ m : FreeLoop t → ℝ, G ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, e⟩ =
      P.eval ((m default : ℝ) : ℂ) / ∏ j, Model.SM.feynmanDenom true
        (sqD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, e⟩ (hs j)) η)
    (hx : ∀ j, (t.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
      freeSlope t (hs j) (default : FreeLoop t).1 ≠ 0)
    (hinj : Function.Injective fun j => LF.lfPole
      ((t.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus * freeSlope t (hs j) (default : FreeLoop t).1)
      0 (-(sqD t ⟨dir, (hardMap t dir lsq ℓ 0).1, lsq, e⟩ (hs j)).re) η)
    (hdeg : P.natDegree + 1 ≤ n) :
    LF.minusValue (virtFree t) (fun m : FreeLoop t → ℝ =>
        ((hardMap t dir lsq ℓ m).2 : ℂ) * G ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, e⟩) =
      (∏ j, (2 * (((t.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
          freeSlope t (hs j) (default : FreeLoop t).1 : ℝ) : ℂ)))⁻¹ *
        (2 * Real.pi * Complex.I * ∑ j ∈ Finset.univ.filter (fun j =>
            (t.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
              freeSlope t (hs j) (default : FreeLoop t).1 < 0),
          LF.residue (fun j => LF.lfPole
            ((t.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
              freeSlope t (hs j) (default : FreeLoop t).1)
            0 (-(sqD t ⟨dir, (hardMap t dir lsq ℓ 0).1, lsq, e⟩ (hs j)).re) η)
            (Polynomial.C (((hardMap t dir lsq ℓ 0).2 : ℝ) : ℂ) * P) j) := by
  set x : Fin n → ℝ := fun j => (t.propMom (hs j) (hardMap t dir lsq ℓ 0).1).plus *
    freeSlope t (hs j) (default : FreeLoop t).1 with hxdef
  set E : Fin n → ℝ := fun j => -(sqD t ⟨dir, (hardMap t dir lsq ℓ 0).1, lsq, e⟩ (hs j)).re
    with hEdef
  have key := LF.minusValue_lfLoop (ι := FreeLoop t) x (fun _ => 0) E η hη hx hinj
    (Polynomial.C (((hardMap t dir lsq ℓ 0).2 : ℝ) : ℂ) * P)
    (by have := Polynomial.natDegree_C_mul_le (((hardMap t dir lsq ℓ 0).2 : ℝ) : ℂ) P; omega)
  rw [hv, ← key]
  congr 1
  funext m
  rw [hG m, hardMap_eq_freeShift t dir lsq ℓ hk hi hfree hlsub m, Polynomial.eval_mul,
    Polynomial.eval_C, mul_div_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j _ => feynmanDenom_freeShift t dir _ lsq e (hs j) η m

end GE

/-- **[R.15a.3.p3.h5zz34] Routing hypothesis (b) from the coordinates** ([GE.7], B62): on
`vertexLeft`, a routing whose loop `0` has its coordinate on the target line `0`–`2` (half-edge `1`)
carries no loop `1` on the target lines `0`–`3`, `0`–`2`
and on the cut line `4`–`2` (half-edges `0, 3, 1, 10, 7, 11`): by momentum conservation these lines
are in series. (By hand, the canonical tree [GE.7b''] from the root `1` is `3–1, 1–4, 4–2, 0–3`,
so its chords [GE.7d] are the half-edges `1` and `4`; not yet checked in Lean.) -/
theorem vertexLeft_loopCoeff_one_eq_zero {th : QCDTheory} (f : Fin th.nf)
    (R : GE.MomentumRouting (CtGraphs.vertexLeft f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (h : Fin 12) (hh : h ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12))) :
    R.loopCoeff h ⟨1, by simp [FGraph.loops]⟩ = 0 := by
  have hj : (⟨1, by simp [FGraph.loops]⟩ : Fin (CtGraphs.vertexLeft f).g.loops) ≠
      ⟨0, by simp [FGraph.loops]⟩ := fun h => by simpa using congrArg Fin.val h
  have a1 := congrFun (R.coord_loop ⟨0, by simp [FGraph.loops]⟩) ⟨1, by simp [FGraph.loops]⟩
  rw [Pi.single_eq_of_ne hj] at a1
  rw [hc0] at a1
  have e0 := congrFun (R.cons_loop 0) ⟨1, by simp [FGraph.loops]⟩
  have e2 := congrFun (R.cons_loop 2) ⟨1, by simp [FGraph.loops]⟩
  have e4 := congrFun (R.cons_loop 4) ⟨1, by simp [FGraph.loops]⟩
  have p0 := congrFun (R.pair_loop 0) ⟨1, by simp [FGraph.loops]⟩
  have p1 := congrFun (R.pair_loop 1) ⟨1, by simp [FGraph.loops]⟩
  have p7 := congrFun (R.pair_loop 7) ⟨1, by simp [FGraph.loops]⟩
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at e0 e2 e4 p0 p1 p7
  fin_cases h <;> simp at hh ⊢ <;> omega


/-- **[R.15a.3.p3.q2]** [R.15a.3.p3.h5zz34] for both flavours: the loop-`1` coefficient vanishes on
the lines `0, 3, 1, 10, 7, 11` of `vertexLeftQ a f` (transport by `routingOfFieldMap`). -/
theorem vertexLeftQ_loopCoeff_one_eq_zero {th : QCDTheory} (a : Bool) (f : Fin th.nf)
    (R : GE.MomentumRouting (CtGraphs.vertexLeftQ a f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (h : Fin 12) (hh : h ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12))) :
    R.loopCoeff h ⟨1, by simp [FGraph.loops]⟩ = 0 :=
  vertexLeft_loopCoeff_one_eq_zero f
    (CtGraphs.routingOfFieldMap (CtGraphs.vertexLeft f) _ R) hc0 h hh

end DISFact
