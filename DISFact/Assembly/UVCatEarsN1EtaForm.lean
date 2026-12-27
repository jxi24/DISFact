import DISFact.Assembly.UVCatEarsN1EtaChain
import DISFact.Assembly.UVCatEarsN1EtaPoint

/-!
# [R.15a.3.E.h2y24] N1c-η: the vertex chain in the loop form [R.15a.3.E.h2y19a]

At the light-front point `plusLoops ℓ u v m` every line momentum is affine in the plus component `m_u`,
with `m_u`-free minus and transverse components. Hence the three denominators of [R.15a.3.E.h2y23h] are
linear in `m_u`, its numerator has degree `≤ 2`, and the chain matrix is a constant times `loopFun`.
Right of the cut the `i0` sign is absorbed in the signs of `x` and `E`.
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2y24a]** Plus component of the line of `h` without the loop `u`. -/
noncomputable def restPlus (R : MomentumRouting Γ) (q : LC) (u : Fin Γ.g.loops) (m : Fin Γ.g.loops → ℝ)
    (h : Fin Γ.g.nH) : ℝ :=
  ∑ j ∈ Finset.univ.erase u, (R.loopCoeff h j : ℝ) * m j + R.qCoeff h * q.plus

/-- **[R.15a.3.E.h2y24a]** Minus component of the line of `h`. -/
noncomputable def lineMinus (R : MomentumRouting Γ) (q : LC) (ℓ : LoopMomenta Γ)
    (h : Fin Γ.g.nH) : ℝ :=
  ∑ j, (R.loopCoeff h j : ℝ) * (ℓ j).1 + R.qCoeff h * q.minus

/-- **[R.15a.3.E.h2y24a]** Transverse component of the line of `h`, loop `u` at `v`. -/
noncomputable def linePerp (R : MomentumRouting Γ) (q : LC) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops)
    (v : EuclideanSpace ℝ (Fin 2)) (h : Fin Γ.g.nH) : EuclideanSpace ℝ (Fin 2) :=
  (R.loopCoeff h u : ℝ) • v + ∑ j ∈ Finset.univ.erase u, (R.loopCoeff h j : ℝ) • (ℓ j).2 +
    (R.qCoeff h : ℝ) • q.perp

/-- **[R.15a.3.E.h2y24a] Line momenta at the light-front point:** affine in `m_u`. -/
theorem propMom_plusLoops (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) (h : Fin Γ.g.nH) :
    (Term.base k R).propMom h (plusLoops ℓ u v m) =
      ⟨R.loopCoeff h u * m u + restPlus R k.q u m h, lineMinus R k.q ℓ h,
        linePerp R k.q ℓ u v h⟩ := by
  have hb : (Term.base k R).propMom h (plusLoops ℓ u v m) =
      lineMomentum R k.q h (plusLoops ℓ u v m) := by
    simp [Term.propMom, Term.base, MomSub.id_apply]
  have h1 : ∑ j, (R.loopCoeff h j : ℝ) * m j = R.loopCoeff h u * m u +
      ∑ j ∈ Finset.univ.erase u, (R.loopCoeff h j : ℝ) * m j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have h2 : ∀ j, (Function.update ℓ u ((ℓ u).1, v) j).1 = (ℓ j).1 := fun j => by
    by_cases hj : j = u
    · subst hj; simp
    · simp [hj]
  have h3 : ∑ j, (R.loopCoeff h j : ℝ) • (Function.update ℓ u ((ℓ u).1, v) j).2 =
      (R.loopCoeff h u : ℝ) • v + ∑ j ∈ Finset.univ.erase u, (R.loopCoeff h j : ℝ) • (ℓ j).2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hb]
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, plusLoops, h1, h2, h3, restPlus, lineMinus, linePerp]
  rw [add_assoc]

/-- **[R.15a.3.E.h2y24b] A line denominator in loop form** at `l_reg² = 0`: with `s = ±1` the coefficient
of the loop `u`, `ς` the `i0` sign of the side, `x = ς s p⁻`, `r = s · rest`, `E = ς p_T²`. -/
theorem lineDen_plusLoops (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) (h : Fin Γ.g.nH)
    (H : HardSplit Γ) (hL : H.loops = plusLoops ℓ u v m) (hl : H.lsq = 0) (η : ℝ)
    (hs : (R.loopCoeff h u : ℝ) * R.loopCoeff h u = 1) :
    lineDen k R H η h = (i0Sign (Γ.side (Γ.g.vtx h)) : ℂ) *
      (2 * ((i0Sign (Γ.side (Γ.g.vtx h)) * (R.loopCoeff h u * lineMinus R k.q ℓ h) : ℝ) : ℂ) *
          ((m u : ℂ) + (R.loopCoeff h u * restPlus R k.q u m h : ℝ)) -
        (i0Sign (Γ.side (Γ.g.vtx h)) * ‖linePerp R k.q ℓ u v h‖ ^ 2 : ℝ) + η * Complex.I) := by
  have hd : LC.dot ((Term.base k R).propMom h H.loops) ((Term.base k R).propMom h H.loops) =
      2 * (R.loopCoeff h u * lineMinus R k.q ℓ h) * (m u + R.loopCoeff h u * restPlus R k.q u m h) -
        ‖linePerp R k.q ℓ u v h‖ ^ 2 := by
    rw [hL, propMom_plusLoops]
    simp only [LC.dot, real_inner_self_eq_norm_sq]
    linear_combination (-2 * lineMinus R k.q ℓ h * restPlus R k.q u m h) * hs
  simp only [lineDen, Model.SM.feynmanDenom, sqD, hd, hl]
  cases Γ.side (Γ.g.vtx h) <;> simp [i0Sign] <;> ring

/-- **[R.15a.3.E.h2y24c] A slashed line momentum** is affine in `m_u`. -/
theorem slash_plusLoops (s a pm x : ℝ) (pT : EuclideanSpace ℝ (Fin 2)) :
    DiracModel4.γ (cvec ⟨s * x + a, pm, pT⟩) =
      (x : ℂ) • ((s : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) + DiracModel4.γ (cvec ⟨a, pm, pT⟩) := by
  have h : cvec ⟨s * x + a, pm, pT⟩ = (x : ℂ) • ((s : ℂ) • cvec ⟨1, 0, 0⟩) + cvec ⟨a, pm, pT⟩ := by
    funext μ
    fin_cases μ <;> simp [cvec, LC.toMink] <;> ring
  rw [h, map_add, map_smul, map_smul]

/-- **[R.15a.3.E.h2y24d]** The vertex numerator of [R.15a.3.E.h2y23h] (`= −2 A̸ V̸ B̸`). -/
noncomputable def vertexNum (A V B : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℂ) • (A * B * V) - (2 : ℂ) • (V * B * A) + (2 - 4 : ℂ) • (B * V * A)

/-- **[R.15a.3.E.h2y24d]** Its coefficients in the loop variable. -/
noncomputable def vertexCoeff (A₀ A₁ V B₀ B₁ : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) : Fin 3 → ℂ :=
  ![vertexNum A₀ V B₀ i j, (vertexNum A₁ V B₀ + vertexNum A₀ V B₁) i j, vertexNum A₁ V B₁ i j]

/-- **[R.15a.3.E.h2y24d]** The vertex numerator is a polynomial of degree `≤ 2`. -/
theorem vertexNum_eq_eval (A₀ A₁ V B₀ B₁ : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (z : ℂ) :
    vertexNum (z • A₁ + A₀) V (z • B₁ + B₀) i j =
      (LF.numPoly (vertexCoeff A₀ A₁ V B₀ B₁ i j)).eval z := by
  have h : vertexNum (z • A₁ + A₀) V (z • B₁ + B₀) = vertexNum A₀ V B₀ +
      z • (vertexNum A₁ V B₀ + vertexNum A₀ V B₁) + z ^ 2 • vertexNum A₁ V B₁ := by
    simp only [vertexNum, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    module
  rw [h, LF.eval_numPoly, Fin.sum_univ_three]
  simp [vertexCoeff]
  ring

/-- **[R.15a.3.E.h2y24e]** The sign `ς = ±1` of the side of the vertex. -/
theorem i0Sign_cube (z K p q r : ℂ) (l : Bool) :
    K / ((i0Sign l : ℂ) * p * ((i0Sign l : ℂ) * q) * ((i0Sign l : ℂ) * r)) * z =
      K * (i0Sign l : ℂ) * (z / (p * q * r)) := by
  cases l <;> simp [i0Sign, div_eq_mul_inv, inv_neg] <;> ring

/-- **[R.15a.3.E.h2y24f] The vertex matrix in loop form:** for three lines `a, b, g` on one side of the
cut whose coefficients of the loop `u` are `±1`, the value [R.15a.3.E.h2y23h] at the light-front point
and `l_reg² = 0` is a constant times `loopFun` [R.15a.3.E.h2y19a] in `m_u`; `x`, `r`, `E` and the
coefficients do not depend on `m_u` or `η`. -/
theorem vertex_eq_loopFun (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ)
    (H : HardSplit Γ) (hL : H.loops = plusLoops ℓ u v m) (hl : H.lsq = 0) (η : ℝ)
    (a b g : Fin Γ.g.nH) (S : Bool) (sa : Γ.side (Γ.g.vtx a) = S) (sb : Γ.side (Γ.g.vtx b) = S)
    (sg : Γ.side (Γ.g.vtx g) = S) (ha : (R.loopCoeff a u : ℝ) * R.loopCoeff a u = 1)
    (hb : (R.loopCoeff b u : ℝ) * R.loopCoeff b u = 1)
    (hg : (R.loopCoeff g u : ℝ) * R.loopCoeff g u = 1) (K : ℂ) (V : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 4) :
    ((K / (lineDen k R H η a * lineDen k R H η b * lineDen k R H η g)) •
        vertexNum (DiracModel4.γ (cvec ((Term.base k R).propMom a H.loops))) V
          (DiracModel4.γ (cvec ((Term.base k R).propMom b H.loops)))) i j =
      K * (i0Sign S : ℂ) * LF.loopFun
        (fun n => i0Sign S * (R.loopCoeff (![a, b, g] n) u * lineMinus R k.q ℓ (![a, b, g] n)))
        (fun n => R.loopCoeff (![a, b, g] n) u * restPlus R k.q u m (![a, b, g] n))
        (fun n => i0Sign S * ‖linePerp R k.q ℓ u v (![a, b, g] n)‖ ^ 2)
        (vertexCoeff
          (DiracModel4.γ (cvec ⟨restPlus R k.q u m a, lineMinus R k.q ℓ a, linePerp R k.q ℓ u v a⟩))
          (((R.loopCoeff a u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) V
          (DiracModel4.γ (cvec ⟨restPlus R k.q u m b, lineMinus R k.q ℓ b, linePerp R k.q ℓ u v b⟩))
          (((R.loopCoeff b u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) i j) η (m u) := by
  rw [lineDen_plusLoops k R ℓ u v m a H hL hl η ha, lineDen_plusLoops k R ℓ u v m b H hL hl η hb,
    lineDen_plusLoops k R ℓ u v m g H hL hl η hg, sa, sb, sg, hL, propMom_plusLoops,
    propMom_plusLoops, slash_plusLoops, slash_plusLoops, Matrix.smul_apply, vertexNum_eq_eval,
    smul_eq_mul, i0Sign_cube, LF.loopFun, Fin.prod_univ_three]
  rfl

end DISFact.GE
