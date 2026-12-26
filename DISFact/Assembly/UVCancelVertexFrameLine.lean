import DISFact.Assembly.UVCancelVertexFrameFour
import DISFact.Assembly.UVCancelVertexLeftFourPre
import DISFact.Assembly.LinePolesShell
import DISFact.Assembly.UVCancelVertexLeftPoly

/-!
# [R.15a.3.p2] Lines and numerators in the frame, as functions of the free `y = ℓ_u⁺` (B62
V9.1–V9.2)

At the momenta of [R.15a.3.p2.v91], [R.15a.3.p2.v91i] every line momentum is affine in `y` through
its plus
component, so every denominator is linear in `y` and the numerator matrix of `b`, `T_{0} b` has
degree at most two. Graph-independent, except the last section (`vertexLeft`).
-/

namespace DISFact

open Chain Polynomial MeasureTheory Filter
open scoped Topology

variable {nf : ℕ} {th : QCDTheory}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v96a]** The slope of the plus momentum of line `h` in `ℓ_u⁺`. -/
noncomputable def plusSlope (t : Term Γ) (u : Fin Γ.g.loops) (h : Fin Γ.g.nH) : ℝ :=
  ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).plus

/-- **[R.15a.3.p2.v96b]** Line momenta are affine in the loop plus components. -/
theorem Term.propMom_shift_plus (t : Term Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ)
    (δ : Fin Γ.g.loops → ℝ) :
    t.propMom h (fun j => ⟨(L j).plus + δ j, (L j).minus, (L j).perp⟩) =
      ⟨(t.propMom h L).plus + ∑ j, (t.route.loopCoeff h j : ℝ) * ∑ k, (t.lsub h j k).plus * δ k,
        (t.propMom h L).minus, (t.propMom h L).perp⟩ := by
  simp only [Term.propMom, lineMomentum, MomSub.apply, CompScale.apply, zlin,
    lcAdd, lcZsmul, mul_add, Finset.sum_add_distrib]
  ring_nf

/-- **[R.15a.3.p2.v96c]** Line momenta in the frame [R.15a.3.p2.v91c]. -/
theorem propMom_frameLoops (t : Term Γ) (h : Fin Γ.g.nH) {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P y : ℝ) :
    t.propMom h (frameLoops o u ℓ v P y) =
      ⟨(t.propMom h (frameLoops o u ℓ v P 0)).plus + plusSlope t u h * y,
        (t.propMom h (frameLoops o u ℓ v P 0)).minus, (t.propMom h (frameLoops o u ℓ v P 0)).perp⟩ ∨
      ∃ j, j ≠ o ∧ j ≠ u := by
  by_cases hall : ∃ j, j ≠ o ∧ j ≠ u
  · exact Or.inr hall
  refine Or.inl ?_
  have e : frameLoops o u ℓ v P y = fun j => ⟨(frameLoops o u ℓ v P 0 j).plus + (Pi.single u y : _
    → ℝ) j,
      (frameLoops o u ℓ v P 0 j).minus, (frameLoops o u ℓ v P 0 j).perp⟩ := by
    funext j
    by_cases hj : j = o
    · subst hj; simp [frameLoops, hne]
    · have hu : j = u := by
        by_contra hu
        exact hall ⟨j, hj, hu⟩
      subst hu; simp [frameLoops, hj]
  rw [e, Term.propMom_shift_plus]
  congr 1
  simp only [plusSlope, Finset.sum_mul, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [mul_assoc]

/-- **[R.15a.3.p2.v101a]** The coefficient of `v = ℓ_{u,T}` in the transverse momentum of line `h`. -/
noncomputable def perpSlope (t : Term Γ) (u : Fin Γ.g.loops) (h : Fin Γ.g.nH) : ℝ :=
  ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).perp

/-- **[R.15a.3.p2.v101b]** Line momenta in the frame are affine in `v`, only in the transverse part. -/
theorem propMom_frameLoops_perp (t : Term Γ) (h : Fin Γ.g.nH) {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P y : ℝ) :
    t.propMom h (frameLoops o u ℓ v P y) =
      ⟨(t.propMom h (frameLoops o u ℓ 0 P y)).plus, (t.propMom h (frameLoops o u ℓ 0 P y)).minus,
        (t.propMom h (frameLoops o u ℓ 0 P y)).perp + perpSlope t u h • v⟩ := by
  have e : frameLoops o u ℓ v P y = fun k => ⟨(frameLoops o u ℓ 0 P y k).plus,
      (frameLoops o u ℓ 0 P y k).minus,
      (frameLoops o u ℓ 0 P y k).perp + (if k = u then (1 : ℝ) else 0) • v⟩ := by
    funext k
    by_cases hk : k = o
    · subst hk; simp [frameLoops, hne]
    · have hu : k = u := (hall k).resolve_left hk
      subst hu; simp [frameLoops, hk]
  have hs : ∀ j, ∑ k, (t.lsub h j k).perp • ((if k = u then (1 : ℝ) else 0) • v) =
      (t.lsub h j u).perp • v := fun j => by
    rw [Finset.sum_eq_single u (fun k _ hk => by simp [hk]) (by simp)]
    simp
  rw [e]
  simp only [Term.propMom, lineMomentum, MomSub.apply, CompScale.apply, zlin, lcAdd, lcZsmul,
    smul_add, Finset.sum_add_distrib, hs, perpSlope, Finset.sum_smul, mul_smul]
  congr 1
  abel

/-- **[R.15a.3.p2.v101c]** The slashed vector is continuous in the transverse momentum. -/
theorem continuous_gamma_perp {Ω : Type*} [TopologicalSpace Ω] (a b : ℝ)
    {V : Ω → EuclideanSpace ℝ (Fin 2)} (hV : Continuous V) :
    Continuous fun x => DiracModel4.γ (cvec ⟨a, b, V x⟩) := by
  refine (LinearMap.continuous_of_finiteDimensional DiracModel4.γ).comp (continuous_pi fun μ => ?_)
  have h0 : Continuous fun x => V x 0 := by fun_prop
  have h1 : Continuous fun x => V x 1 := by fun_prop
  unfold cvec
  refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
  unfold LC.toMink
  fin_cases μ
  exacts [continuous_const, h0, h1, continuous_const]

/-- **[R.15a.3.p2.v101c]** The slot vectors of the lines are continuous in `v`. -/
theorem continuous_gamma_propMom (t : Term Γ) (h : Fin Γ.g.nH) {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ℓ : LoopMomenta Γ) (P y : ℝ) :
    Continuous fun v => DiracModel4.γ (cvec (t.propMom h (frameLoops o u ℓ v P y))) := by
  exact (continuous_gamma_perp (t.propMom h (frameLoops o u ℓ 0 P y)).plus
    (t.propMom h (frameLoops o u ℓ 0 P y)).minus
    (continuous_const.add (continuous_const_smul (perpSlope t u h)))).congr fun v =>
      congrArg (fun k => DiracModel4.γ (cvec k)) (propMom_frameLoops_perp t h hne hall ℓ v P y).symm

/-- **[R.15a.3.p2.v96d] A denominator in the frame is linear in `y`:** slope `2 s p⁻`, `s`
[R.15a.3.p2.v96a], and constant `p² + c² l_reg²` at `y = 0`. -/
theorem sqD_frameLoops (t : Term Γ) (h : Fin Γ.g.nH) {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P y lsq : ℝ)
    (dir : Fin Γ.g.loops → ℤ) (x : Bool) :
    sqD t ⟨dir, frameLoops o u ℓ v P y, lsq, x⟩ h =
      ((2 * plusSlope t u h * (t.propMom h (frameLoops o u ℓ v P 0)).minus : ℝ) : ℂ) * y +
        sqD t ⟨dir, frameLoops o u ℓ v P 0, lsq, x⟩ h := by
  have e := (propMom_frameLoops t h hne ℓ v P y).resolve_right
    (fun ⟨j, h1, h2⟩ => (hall j).elim h1 h2)
  simp only [sqD]
  rw [e]
  simp only [LC.dot]
  push_cast
  ring

/-- **[R.15a.3.p2.v96e]** Slot vectors are affine in the plus component. -/
theorem cvec_add_plus (p m a : ℝ) (T : EuclideanSpace ℝ (Fin 2)) :
    cvec ⟨p + a, m, T⟩ = cvec ⟨p, m, T⟩ + (a : ℂ) • cvec ⟨1, 0, 0⟩ := by
  funext i
  fin_cases i <;> simp [cvec, LC.toMink] <;> ring

/-- **[R.15a.3.p2.v96k]** The target factor [GE.E11] at `vT` reads the loop momenta only through the
vertex momenta at `vT`. -/
theorem targetFactor_congr_vertexMom (t : Term Γ) (σ : Assign Γ) {L L' : FullLoop Γ}
    (vT : Fin Γ.g.nV) (h : ∀ x, Γ.g.vtx x = vT → t.vertexMom x L = t.vertexMom x L') :
    targetFactor t σ L vT = targetFactor t σ L' vT := by
  have key : ∀ hs : List (Fin Γ.g.nH), (∀ x ∈ hs, t.vertexMom x L = t.vertexMom x L') →
      targetFactorOn t σ L hs = targetFactorOn t σ L' hs := by
    intro hs h
    unfold targetFactorOn
    dsimp only
    congr 1
    funext j
    rw [h _ (List.get_mem _ _)]
  refine congrArg (fun z : ℂ => _ * z) (key _ fun x hx => h x ?_)
  simpa [hList] using (mem_targetFactorEdges t vT x).1 hx

/-- **[R.15a.3.p2.v96l]** The coefficients of the linear denominator [R.15a.3.p2.v96d]: `a = 2 s
p⁻`. -/
noncomputable def lineA (t : Term Γ) (o u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ)
    (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) (h : Fin Γ.g.nH) : ℝ :=
  2 * plusSlope t u h * (t.propMom h (frameLoops o u ℓ v P 0)).minus

/-- **[R.15a.3.p2.v96l]** The constant `b` of the linear denominator [R.15a.3.p2.v96d]. -/
noncomputable def lineB (t : Term Γ) (o u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ)
    (v : EuclideanSpace ℝ (Fin 2)) (P lsq : ℝ) (h : Fin Γ.g.nH) : ℝ :=
  (sqD t ⟨Pi.single u 1, frameLoops o u ℓ v P 0, lsq, true⟩ h).re

/-- **[R.15a.3.p2.v101d]** The slope of a denominator does not depend on `v`. -/
theorem lineA_frame (t : Term Γ) {o u : Fin Γ.g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) (h : Fin Γ.g.nH) :
    lineA t o u ℓ v P h = lineA t o u ℓ 0 P h := by
  rw [lineA, lineA, propMom_frameLoops_perp t h hne hall ℓ v]

/-- **[R.15a.3.p2.v101d]** The constant of a denominator is quadratic in `v`, in the form of
[R.15a.3.p2.v100g]. -/
theorem lineB_frame (t : Term Γ) {o u : Fin Γ.g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P lsq : ℝ) (h : Fin Γ.g.nH) :
    lineB t o u ℓ v P lsq h = lineB t o u ℓ 0 P lsq h +
      inner ℝ (-(2 * perpSlope t u h) • (t.propMom h (frameLoops o u ℓ 0 P 0)).perp) v -
        perpSlope t u h ^ 2 * ‖v‖ ^ 2 := by
  simp only [lineB, sqD, Complex.add_re, Complex.ofReal_re]
  rw [propMom_frameLoops_perp t h hne hall ℓ v]
  simp only [LC.dot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **[R.15a.3.p2.v96m]** The Feynman denominators in the frame, in the form of [R.15a.3.p2.v93d].
-/
theorem feynmanDenom_frameLoops (t : Term Γ) (h : Fin Γ.g.nH) {o u : Fin Γ.g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ℓ : LoopMomenta Γ) (v : EuclideanSpace ℝ (Fin 2)) (P y lsq η : ℝ) :
    Model.SM.feynmanDenom true
        (sqD t ⟨Pi.single u 1, frameLoops o u ℓ v P y, lsq, true⟩ h) η =
      (lineA t o u ℓ v P h : ℂ) * y + lineB t o u ℓ v P lsq h + ((1 : ℝ) * η : ℝ) * Complex.I := by
  have hr : ((lineB t o u ℓ v P lsq h : ℝ) : ℂ) =
      sqD t ⟨Pi.single u 1, frameLoops o u ℓ v P 0, lsq, true⟩ h :=
    Complex.ext (by simp [lineB]) (by rw [sqD_im]; simp)
  rw [Model.SM.feynmanDenom, sqD_frameLoops t h hne hall, hr, lineA]
  simp [Chain.i0Sign]

end GE

/-! ### The numerator matrices are quadratic -/

/-- **[R.15a.3.p2.v96f]** [R.15a.3.p2.v94c] is bilinear in `(b, a)` up to its `l_reg²` part. -/
theorem crossMat_affine (d s y : ℂ) (c b a b' a' : Fin 4 → ℂ) :
    crossMat d s c (b + y • b') (a + y • a') = crossMat d s c b a +
      y • (crossMat d 0 c b' a + crossMat d 0 c b a') + y ^ 2 • crossMat d 0 c b' a' := by
  simp only [crossMat, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- **[R.15a.3.p2.v96g]** [R.15a.3.p2.v94d] is bilinear in `(b, a)` up to its `l_reg²` part. -/
theorem crossMatP_affine (d s y : ℂ) (P c b a b' a' : Fin 4 → ℂ) :
    crossMatP d s P c (b + y • b') (a + y • a') = crossMatP d s P c b a +
      y • (crossMatP d 0 P c b' a + crossMatP d 0 P c b a') + y ^ 2 • crossMatP d 0 P c b' a' := by
  simp only [crossMatP, map_add, map_smul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

/-- **[R.15a.3.p2.v96h]** A matrix function `M₀ + y M₁ + y² M₂` read by a linear functional is a
polynomial
of degree at most two in `y`. -/
theorem exists_quadratic_of_matrix {M : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {M₀ M₁ M₂ : Matrix (Fin 4)
(Fin 4) ℂ}
    (h : ∀ y, M y = M₀ + y • M₁ + y ^ 2 • M₂) (φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) :
    ∃ N : ℂ[X], N.natDegree ≤ 2 ∧ ∀ y, N.eval y = φ (M y) := by
  refine ⟨C (φ M₂) * X ^ 2 + C (φ M₁) * X + C (φ M₀), natDegree_quadratic_le, fun y => ?_⟩
  simp only [h, map_add, map_smul, eval_add, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
  ring

/-! ### `vertexLeft` -/

/-- **[R.15a.3.p2.v96i] Degree of the numerator of `b` and `T_{0} b`** (V9.2, item 1): at the
frame momenta, any linear
functional of the numerator matrix [R.15a.3.p2.v95g] is a polynomial of degree at most two in
`y = ℓ_u⁺`, if the cut line `7` does not carry `ℓ_u⁺`. -/
theorem vertexLeftNumMat_quadratic (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (h7 : GE.plusSlope t u 7 = 0) (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
    (v : EuclideanSpace ℝ (Fin 2)) (P lsq : ℝ) (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (d
      : ℂ)
    (φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) :
    ∃ N : ℂ[X], N.natDegree ≤ 2 ∧ ∀ y : ℝ, N.eval (y : ℂ) =
      φ (vertexLeftNumMat f t ⟨dir, GE.frameLoops o u ℓ v P y, lsq, true⟩ d) := by
  have e := fun h y => (GE.propMom_frameLoops t h hne ℓ v P y).resolve_right
    (fun ⟨j, h1, h2⟩ => (hall j).elim h1 h2)
  have hc : ∀ h y, GE.cvec (t.propMom h (GE.frameLoops o u ℓ v P y)) =
      GE.cvec (t.propMom h (GE.frameLoops o u ℓ v P 0)) +
        (y : ℂ) • ((GE.plusSlope t u h : ℂ) • GE.cvec ⟨1, 0, 0⟩) := by
    intro h y
    rw [e h y, GE.cvec_add_plus, smul_smul]
    push_cast
    rw [mul_comm]
  have hc7 : ∀ y, GE.cvec (t.propMom 7 (GE.frameLoops o u ℓ v P y)) =
      GE.cvec (t.propMom 7 (GE.frameLoops o u ℓ v P 0)) := by
    intro y
    rw [hc 7 y, h7]
    simp
  let ab := GE.photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
  let s : ℂ := lsq * (GE.ltCoeff t dir 5 * GE.ltCoeff t dir 2)
  let p := fun h => GE.cvec (t.propMom h (GE.frameLoops o u ℓ v P 0))
  let n := fun h => (GE.plusSlope t u h : ℂ) • GE.cvec ⟨1, 0, 0⟩
  let R := GE.cvec t.kin.projectorP
  obtain ⟨N, hN, hE⟩ := exists_quadratic_of_matrix
    (M := fun y => (-ab.1) • crossMat d s (p 7) (p 5 + y • n 5) (p 2 + y • n 2) +
      ab.2 • crossMatP d s R (p 7) (p 5 + y • n 5) (p 2 + y • n 2))
    (M₀ := (-ab.1) • crossMat d s (p 7) (p 5) (p 2) + ab.2 • crossMatP d s R (p 7) (p 5) (p 2))
    (M₁ := (-ab.1) • (crossMat d 0 (p 7) (n 5) (p 2) + crossMat d 0 (p 7) (p 5) (n 2)) +
      ab.2 • (crossMatP d 0 R (p 7) (n 5) (p 2) + crossMatP d 0 R (p 7) (p 5) (n 2)))
    (M₂ := (-ab.1) • crossMat d 0 (p 7) (n 5) (n 2) + ab.2 • crossMatP d 0 R (p 7) (n 5) (n 2))
    (fun y => by rw [crossMat_affine, crossMatP_affine]; module) φ
  refine ⟨N, hN, fun y => ?_⟩
  rw [hE]
  simp only [vertexLeftNumMat, hc7, hc 5 y, hc 2 y]
  rfl

/-- **[R.15a.3.p2.v101e]** The crossed matrices are continuous in the slashed vectors. -/
theorem continuous_crossMat {Ω : Type*} [TopologicalSpace Ω] (d s s' x x' : ℂ) (P : Fin 4 → ℂ)
    {c b a : Ω → Fin 4 → ℂ} (hc : Continuous fun v => DiracModel4.γ (c v))
    (hb : Continuous fun v => DiracModel4.γ (b v)) (ha : Continuous fun v => DiracModel4.γ (a v)) :
    Continuous fun v => x • crossMat d s (c v) (b v) (a v) + x' • crossMatP d s' P (c v) (b v) (a v) := by
  unfold crossMat crossMatP
  have p1 := ((hb.mul hc).mul ha).const_smul (8 - 2 * d)
  have p2 := ((ha.mul hc).mul hb).const_smul (4 : ℂ)
  have p3 := ((hc.mul hb).mul ha).const_smul ((d - 2) * (d - 4))
  have p4 := ((hc.mul ha).mul hb).const_smul (4 - 2 * d)
  have p5 := hc.const_smul (s * ((d - 2) * (4 - d)))
  have hP : Continuous fun _ : Ω => DiracModel4.γ P := continuous_const
  have q1 := ((ha.mul hb).mul hP).const_smul (2 : ℂ)
  have q2 := ((hP.mul hb).mul ha).const_smul (2 : ℂ)
  have q3 := ((hb.mul hP).mul ha).const_smul (2 - d)
  have q4 := ((hP.mul hc).mul hP).const_smul (s' * (d - 2))
  exact (((((p1.sub p2).sub p3).add p4).add p5).const_smul x).add
    ((((hP.mul hc).mul ((q1.sub q2).add q3)).add q4).const_smul x')

/-- **[R.15a.3.p2.v101e]** The numerator matrix [R.15a.3.p2.v95g] in the frame is continuous in `v`. -/
theorem continuous_vertexLeftNumMat (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P lsq y : ℝ)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (d : ℂ) :
    Continuous fun v => vertexLeftNumMat f t ⟨dir, GE.frameLoops o u ℓ v P y, lsq, true⟩ d := by
  have g7 := GE.continuous_gamma_propMom t 7 hne hall ℓ P y
  have g5 := GE.continuous_gamma_propMom t 5 hne hall ℓ P y
  have g2 := GE.continuous_gamma_propMom t 2 hne hall ℓ P y
  unfold vertexLeftNumMat
  dsimp only
  exact continuous_crossMat d _ _ _ _ _ g7 g5 g2

/-- **[R.15a.3.p2.v101e] The numerator of `b` and `T_{0} b` as a family in `v`,** continuous in `v`. -/
theorem vertexLeftNumMat_family (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (h7 : GE.plusSlope t u 7 = 0) (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (P lsq : ℝ)
    (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (d : ℂ)
    (φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) :
    ∃ N : EuclideanSpace ℝ (Fin 2) → ℂ[X], (∀ v, (N v).natDegree ≤ 2) ∧
      (∀ y : ℝ, Continuous fun v => (N v).eval (y : ℂ)) ∧ ∀ v (y : ℝ), (N v).eval (y : ℂ) =
        φ (vertexLeftNumMat f t ⟨dir, GE.frameLoops o u ℓ v P y, lsq, true⟩ d) := by
  have hq := fun v => vertexLeftNumMat_quadratic f t hne hall h7 ℓ v P lsq dir d φ
  have hcm := fun y => continuous_vertexLeftNumMat f t hne hall ℓ P lsq y dir d
  revert hq hcm
  generalize vertexLeftNumMat f t = M
  intro hq hcm
  choose N hN hE using hq
  refine ⟨N, hN, fun y => ?_, hE⟩
  exact ((LinearMap.continuous_of_finiteDimensional φ).comp (hcm y)).congr fun v => (hE v y).symm

/-- **[R.15a.3.p2.v96j] The scalar of `T_{0,3} b`, `T_{0} T_{0,3} b` in closed form:** with `p₇ =
(0, Q, 0)`,
`p₅ = (−y, Q, 0)`, gluon `k = (y, l⁻, w)`, `P̂ = (p, 0, 0)` and the coefficient `c = r/y`, the
factor
`1/y` cancels for `y ≠ 0` and the momenta photon term vanishes. `D₅`, `D₂` are the Feynman
denominators. -/
theorem vertexLeft_pair_traces (d : ℂ) (Q y l p : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    2 * lcTr4 ⟨-y, Q, 0⟩ ⟨0, Q, 0⟩ ⟨y, l, w⟩ ⟨1, 0, 0⟩ -
        2 * lcTr4 ⟨y, l, w⟩ ⟨0, Q, 0⟩ ⟨-y, Q, 0⟩ ⟨1, 0, 0⟩ +
        (2 - d) * lcTr4 ⟨0, Q, 0⟩ ⟨y, l, w⟩ ⟨-y, Q, 0⟩ ⟨1, 0, 0⟩ = 8 * (2 - d) * Q ^ 2 * y ∧
      lcTr6 ⟨p, 0, 0⟩ ⟨0, Q, 0⟩ ⟨y, l, w⟩ ⟨-y, Q, 0⟩ ⟨p, 0, 0⟩ ⟨1, 0, 0⟩ = 0 := by
  constructor <;> simp [lcTr6, lcTr4, LC.dot] <;> ring

/-- **[R.15a.3.p2.v97a] Items 2 and 3 of V9.2, abstract:** an integrand equal a.e. to `N(y)/∏ (aⱼ
y + bⱼ + iη)` has the
residue sum [R.15a.3.p2.v93b] as its value [LF.27a] for `η > 0`, and its limit for `η → 0⁺`. -/
theorem limUnder_of_line {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ j, a j ≠ 0)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) {N : ℂ[X]} (hN : N.natDegree + 1 ≤ n)
    {G : ℝ → ℝ → ℂ} (hG : ∀ η, 0 < η → ∀ᵐ y : ℝ, G η y =
      N.eval (y : ℂ) / ∏ j, ((a j : ℂ) * y + b j + ((1 : ℝ) * η : ℝ) * Complex.I)) :
    (∀ η, 0 < η → limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ =>
        ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * G η y) = LF.lineSum 1 a b N η) ∧
      Tendsto (fun η : ℝ => limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ =>
        ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * G η y) (𝓝[>] 0)
          (𝓝 (LF.lineSum 1 a b N 0)) := by
  have h1 : ∀ η, 0 < η → limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ =>
      ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * G η y) = LF.lineSum 1 a b N η := by
    intro η hη
    refine Tendsto.limUnder_eq ((LF.tendsto_line_damped (Or.inl rfl) ha hab N hN hη).congr fun δ
      => ?_)
    refine integral_congr_ae ?_
    filter_upwards [hG η hη] with y hy
    rw [hy]
  refine ⟨h1, (LF.tendsto_lineSum ha hab N).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (h1 η hη).symm

/-- **[R.15a.3.p2.v97b]** The gluon `4` and the quark lines `5`, `2` of `vertexLeft`. -/
def vertexLeftLines : Fin 3 → Fin 12 := ![4, 5, 2]

/-- **[R.15a.3.p2.v98e]** The constant of [R.15a.3.p2.v95c] with the Feynman-gauge gluon, without the denominators. -/
noncomputable def vertexLeftKappa (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f)) : ℂ :=
  -Complex.I * (Complex.I * (t.kin.charge f : ℂ)) * (-Complex.I * (t.kin.charge f : ℂ)) *
    ((Complex.I * ((4 * Real.pi : ℝ) : ℂ)) ^ 2 * Complex.I * Complex.I)

/-- **[R.15a.3.p2.v97c] Numerator over denominators for `b` and `T_{0} b`:** if the pre-integrand
is a linear
functional `φ` of `K · M` ([R.15a.3.p2.v95c], [R.15a.3.p2.v95g]) with the Feynman-gauge gluon
coefficient, it is a polynomial of
degree at most two in `y` over the three linear denominators. -/
theorem vertexLeft_cross_line (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    {o u : Fin (CtGraphs.vertexLeft f).g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (h7 : GE.plusSlope t u 7 = 0) (ℓ : LoopMomenta (CtGraphs.vertexLeft f))
    (P lsq : ℝ) (d : ℂ) (φ : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ) :
    ∃ N : EuclideanSpace ℝ (Fin 2) → ℂ[X], (∀ v, (N v).natDegree ≤ 2) ∧
      (∀ y : ℝ, Continuous fun v => (N v).eval (y : ℂ)) ∧
      (∀ v (y : ℝ), (N v).eval (y : ℂ) = vertexLeftKappa f t *
        φ (vertexLeftNumMat f t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ d)) ∧ ∀ v (η y : ℝ),
      φ (vertexLeftK f t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ η
          (-Complex.I / Model.SM.feynmanDenom true
            (GE.sqD t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ 4) η) •
        vertexLeftNumMat f t ⟨Pi.single u 1, GE.frameLoops o u ℓ v P y, lsq, true⟩ d) =
      (N v).eval (y : ℂ) / ∏ j, ((GE.lineA t o u ℓ v P (vertexLeftLines j) : ℂ) * y +
        GE.lineB t o u ℓ v P lsq (vertexLeftLines j) + ((1 : ℝ) * η : ℝ) * Complex.I) := by
  obtain ⟨N, hN, hc, hE⟩ := vertexLeftNumMat_family f t hne hall h7 ℓ P lsq (Pi.single u 1) d (vertexLeftKappa f t • φ)
  refine ⟨N, hN, hc, fun v y => by rw [hE, LinearMap.smul_apply, smul_eq_mul], fun v η y => ?_⟩
  rw [hE, map_smul, vertexLeftK, Fin.prod_univ_three]
  simp only [vertexLeftLines, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, LinearMap.smul_apply, smul_eq_mul, vertexLeftKappa]
  rw [← GE.feynmanDenom_frameLoops t _ hne hall, ← GE.feynmanDenom_frameLoops t _ hne hall,
    ← GE.feynmanDenom_frameLoops t _ hne hall]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p2.v97d] Numerator over denominators for `T_{0,3} b`, `T_{0} T_{0,3} b`:** at the
hard momenta
`p₇ = (0, Q, 0)`, `p₅ = (−y, Q, 0)`, `p₄ = (y, l⁻, w)` (`p₇⁺ = p₄⁺ + p₅⁺` at vertex `4`), `P̂ = (p, 0,
0)`, `p₂⁺ = k⁺ − y`, the
scalar [R.15a.3.p3.h5zz17] with the K-gluon coefficient is a polynomial of degree one over the three
denominators, for `y ≠ 0`: `1/y` cancels. The momenta photon term does not contribute. -/
theorem vertexLeftS1_line (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) (ab : ℂ × ℂ) {Q y l p kp : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) (h7 : t.propMom 7 H.loops = ⟨0, Q, 0⟩)
    (h5 : t.propMom 5 H.loops = ⟨-y, Q, 0⟩) (h4 : t.propMom 4 H.loops = ⟨y, l, w⟩)
    (h2 : (t.propMom 2 H.loops).plus = kp - y) (hP : t.kin.projectorP = ⟨p, 0, 0⟩) :
    vertexLeftS1 f t H η d (Chain.sideConj true (-Complex.I) /
          Model.SM.feynmanDenom true (GE.sqD t H 4) η *
          (1 / (LC.dot wilsonDir (GE.lcNeg (t.propMom 4 H.loops)) : ℂ)))
        (t.propMom 4 H.loops) ab =
      64 * Real.pi ^ 2 * (t.kin.charge f : ℂ) ^ 2 * Complex.I * (ab.1 * (2 - d)) * Q ^ 2 *
          ((kp : ℂ) - y) /
        (Model.SM.feynmanDenom true (GE.sqD t H 4) η * Model.SM.feynmanDenom true (GE.sqD t H 5) η *
          Model.SM.feynmanDenom true (GE.sqD t H 2) η) := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  obtain ⟨e1, e2⟩ := vertexLeft_pair_traces d Q y l p w
  have hn : LC.dot wilsonDir (GE.lcNeg (t.propMom 4 H.loops)) = -y := by
    rw [h4, LC.dot_wilsonDir_left]; simp [GE.lcNeg]
  rw [vertexLeftS1_eq, hn, LC.dot_wilsonDir_left, h2, h7, h5, h4, hP, e1, e2]
  simp only [Chain.sideConj, ite_true, div_eq_mul_inv, mul_inv, one_mul]
  push_cast
  field_simp
  have hI : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]
  ring_nf
  simp only [hI]
  ring

/-- **[R.15a.3.p2.v97d] Numerator over denominators for `T_{0,3} b`, `T_{0} T_{0,3} b`:** at the
hard momenta
`p₇ = (0, Q, 0)`, `p₅ = (−y, Q, 0)`, `p₄ = (y, l⁻, w)` (`p₇⁺ = p₄⁺ + p₅⁺` at vertex `4`), `P̂ = (p, 0,
0)`, `p₂⁺ = k⁺ − y`, the
scalar [R.15a.3.p3.h5zz17] with the K-gluon coefficient is a polynomial of degree one over the three
denominators, for `y ≠ 0`: `1/y` cancels. The momenta photon term does not contribute. For the slash of any
momentum with plus component `y` (B133 (A)). -/
theorem vertexLeftS1_line_vtx (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d : ℂ) (ab : ℂ × ℂ) {Q y l p kp : ℝ}
    {w : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) (h7 : t.propMom 7 H.loops = ⟨0, Q, 0⟩)
    (h5 : t.propMom 5 H.loops = ⟨-y, Q, 0⟩)
    (h2 : (t.propMom 2 H.loops).plus = kp - y) (hP : t.kin.projectorP = ⟨p, 0, 0⟩) :
    vertexLeftS1 f t H η d (Chain.sideConj true (-Complex.I) /
          Model.SM.feynmanDenom true (GE.sqD t H 4) η *
          (1 / (LC.dot wilsonDir (GE.lcNeg ⟨y, l, w⟩) : ℂ)))
        ⟨y, l, w⟩ ab =
      64 * Real.pi ^ 2 * (t.kin.charge f : ℂ) ^ 2 * Complex.I * (ab.1 * (2 - d)) * Q ^ 2 *
          ((kp : ℂ) - y) /
        (Model.SM.feynmanDenom true (GE.sqD t H 4) η * Model.SM.feynmanDenom true (GE.sqD t H 5) η *
          Model.SM.feynmanDenom true (GE.sqD t H 2) η) := by
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  obtain ⟨e1, e2⟩ := vertexLeft_pair_traces d Q y l p w
  have hn : LC.dot wilsonDir (GE.lcNeg ⟨y, l, w⟩) = -y := by
    rw [LC.dot_wilsonDir_left]; simp [GE.lcNeg]
  rw [vertexLeftS1_eq, hn, LC.dot_wilsonDir_left, h2, h7, h5, hP, e1, e2]
  simp only [Chain.sideConj, ite_true, div_eq_mul_inv, mul_inv, one_mul]
  push_cast
  field_simp
  have hI : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]
  ring_nf
  simp only [hI]
  ring

end DISFact
