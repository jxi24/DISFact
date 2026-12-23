import DISFact.Assembly.Archive.UVPlusValues
import DISFact.Assembly.Archive.UVCancelVertexLeftHG

/-!
# [R.15a.3.p3.A6.1] The gluon momentum `k` in `S₁`, `S₂` moves with the free minus component

The single K-gluon term of the line `3`–`4` ([R.15a.3.p3.h5z9] `vertexLeft_gluonTermsD_line34`) carries
`−k̸` with `k = p₄` the propagator momentum of line `4` at the hard-cut kinematics. Line `4` is one of
the two pole lines of the residue sum ([R.15a.3.p3.h5zz50]), so its free slope is nonzero and `k`
depends on the free minus component `m`: `k(m) = k(0).minusShift (m · s₄)`.
[R.15a.3.p3.h5zz44] / [R.15a.3.p3.h5zz45] (`vertexLeftS1_hardMap`, `vertexLeftS2_hardMap`) treat `k`
as a constant. Here `N₁`, `N₂` get a slope `s_k` for `k`; at the call site `k = p₄(m)` and `s_k = s₄`.
With the slopes of lines `5`, `7` zero, `N₁` with a moving `k` has degree at most one in `m`
(it was constant before), which is the `C α + C β X` numerator of
[R.15a.3.p3.A6.1] `tendsto_residue_sum_twoPoleG`.

**Archived 2026-12-23** (B99 A-4d): only about the old values in `(l⁺, l_T)` (`uvBarInputPlus` [R.15a.3.p2.v88b]), no longer the evaluator's.
-/

namespace DISFact

open Polynomial

/-- **[R.15a.3.p3.A6.1] `N₁` with a moving `k`** ([R.15a.3.p3.h5zz44] `vertexLeftN1` with the slope
`sk` of `k` in every trace slot of `k`). -/
noncomputable def vertexLeftN1k (q d : ℂ) (k P p2 p5 p7 : LC) (sk s5 s7 : ℝ) (ab : ℂ × ℂ) : ℂ[X] :=
  (C (-ab.1) * (C (Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I *
      (Complex.I * q)))) * (C (1 / 2 : ℂ) * (C 2 * lcTr4Poly p5 p7 k ⟨1, 0, 0⟩ s5 s7 sk 0 -
      C 2 * lcTr4Poly k p7 p5 ⟨1, 0, 0⟩ sk s7 s5 0 + C (2 - d) * lcTr4Poly p7 k p5 ⟨1, 0, 0⟩ s7 sk s5 0))) +
    C ab.2 * (C (Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I *
      (Complex.I * q)))) * (C (1 / 2 : ℂ) * lcTr6Poly P p7 k p5 P ⟨1, 0, 0⟩ 0 s7 sk s5 0 0))) *
    C (Complex.I * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * (p2.plus : ℂ))

/-- **[R.15a.3.p3.A6.1]** `vertexLeftN1k` with `sk = 0` is `vertexLeftN1`. -/
theorem vertexLeftN1k_zero (q d : ℂ) (k P p2 p5 p7 : LC) (s5 s7 : ℝ) (ab : ℂ × ℂ) :
    vertexLeftN1k q d k P p2 p5 p7 0 s5 s7 ab = vertexLeftN1 q d k P p2 p5 p7 s5 s7 ab := rfl

/-- **[R.15a.3.p3.A6.1] `S₁` at the hard-cut kinematics with `k = p₄`** ([R.15a.3.p3.h5zz44]
`vertexLeftS1_hardMap` with the gluon momentum moving along the free minus direction):
`S₁ = c · N₁ₖ(m) / (den p₅ · den p₂)`, `N₁ₖ` at the momenta and slopes of `m = 0`. -/
theorem vertexLeftS1_hardMap_k {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (m : GE.FreeLoop t → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeft f))
    (hH : H.loops = (GE.hardMap t dir lsq ℓ m).1) (η : ℝ) (d c : ℂ) (ab : ℂ × ℂ) :
    vertexLeftS1 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1)
          t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 5 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 5) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 2) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [vertexLeftS1_eq, hH, e 2, e 4, e 5, e 7, LC.dot_wilsonDir_left]
  simp only [vertexLeftN1k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    LC.minusShift_mul_zero]
  simp only [LC.minusShift]
  ring

/-- **[R.15a.3.p3.A6.1] `hdeg` for `S₁` with a moving `k`**: with the slopes of lines `5`, `7` zero
only `k` is shifted, so `N₁ₖ` has degree at most one. -/
theorem vertexLeftN1k_natDegree_le_one (q d : ℂ) (k P p2 p5 p7 : LC) (sk : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN1k q d k P p2 p5 p7 sk 0 0 ab).natDegree ≤ 1 := by
  have hA : ∀ p r : ℂ[X], p.natDegree ≤ 1 → r.natDegree ≤ 1 → (p + r).natDegree ≤ 1 :=
    fun _ _ h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have hS : ∀ p r : ℂ[X], p.natDegree ≤ 1 → r.natDegree ≤ 1 → (p - r).natDegree ≤ 1 :=
    fun _ _ h1 h2 => natDegree_sub_le_of_le h1 h2
  have hC : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 1 → (C a * p).natDegree ≤ 1 :=
    fun _ _ h => (natDegree_C_mul_le _ _).trans h
  have hCr : ∀ (p : ℂ[X]) (a : ℂ), p.natDegree ≤ 1 → (p * C a).natDegree ≤ 1 :=
    fun _ _ h => natDegree_mul_le.trans (by rw [natDegree_C]; omega)
  unfold vertexLeftN1k
  refine hCr _ _ (hA _ _ (hC _ _ (hC _ _ (hC _ _ (hA _ _ (hS _ _
    (hC _ _ ((lcTr4Poly_natDegree_wt ..).trans ?_)) (hC _ _ ((lcTr4Poly_natDegree_wt ..).trans ?_)))
    (hC _ _ ((lcTr4Poly_natDegree_wt ..).trans ?_))))))
    (hC _ _ (hC _ _ (hC _ _ ((lcTr6Poly_natDegree_wt ..).trans ?_))))) <;> simp

/-- **[R.15a.3.p3.A6.1]** The `S₁` numerator with the line-`5` coefficient in front
(`C a · N₁ₖ(sk, 0, 0)`) has degree at most one: `hdeg` of [R.15a.3.p3.h5zz33] with `n = 2`. -/
theorem vertexLeftS1k_hdeg (a q d : ℂ) (k P p2 p5 p7 : LC) (sk : ℝ) (ab : ℂ × ℂ) :
    (C a * vertexLeftN1k q d k P p2 p5 p7 sk 0 0 ab).natDegree + 1 ≤ 2 := by
  have := (natDegree_C_mul_le a _).trans (vertexLeftN1k_natDegree_le_one q d k P p2 p5 p7 sk ab)
  omega

/-- **[R.15a.3.p3.A6.1] `N₂` with a moving `k`** ([R.15a.3.p3.h5zz45] `vertexLeftN2` with the slope
`sk` of `k` in every trace slot of `k`; the `λ` terms do not contain `k`). -/
noncomputable def vertexLeftN2k (q d lam : ℂ) (k P p2 p5 p7 : LC) (sk s2 s5 s7 : ℝ) (ab : ℂ × ℂ) :
    ℂ[X] :=
  let K : ℂ := Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * Complex.I *
    (Complex.I * q) * Complex.I * (Complex.I * ((4 * Real.pi : ℝ) : ℂ))
  let nb : LC := ⟨1, 0, 0⟩
  let nP : LC := ⟨0, √2, 0⟩
  let nM : LC := ⟨(√2)⁻¹, 0, 0⟩
  C (-ab.1) * (C (1 / 2 : ℂ) * (C K * (C 2 * lcTr6Poly p5 p7 k p2 wilsonDir nb s5 s7 sk s2 0 0 -
      C 2 * lcTr6Poly k p7 p5 p2 wilsonDir nb sk s7 s5 s2 0 0 +
      C (2 - d) * lcTr6Poly p7 k p5 p2 wilsonDir nb s7 sk s5 s2 0 0) +
    C (lam * K) * (C (2 * (d - 2)) * lcTr4Poly p5 p7 wilsonDir nb s5 s7 0 0 +
      C ((d - 2) * (d - 4)) * lcTr4Poly p7 p5 wilsonDir nb s7 s5 0 0 -
      C 2 * lcTr6Poly p5 p7 nP nM wilsonDir nb s5 s7 0 0 0 0 +
      C 2 * lcTr6Poly nP p7 p5 nM wilsonDir nb 0 s7 s5 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nP p5 nM wilsonDir nb s7 0 s5 0 0 0 -
      C 2 * lcTr6Poly p5 p7 nM nP wilsonDir nb s5 s7 0 0 0 0 +
      C 2 * lcTr6Poly nM p7 p5 nP wilsonDir nb 0 s7 s5 0 0 0 +
      C (d - 2) * lcTr6Poly p7 nM p5 nP wilsonDir nb s7 0 s5 0 0 0))) +
  C ab.2 * (C (1 / 2 : ℂ) * (C K * lcTr8Poly P p7 k p5 P p2 wilsonDir nb 0 s7 sk s5 0 s2 0 0 +
    C (lam * K) * (C 2 * lcTr6Poly P p7 P p5 wilsonDir nb 0 s7 0 s5 0 0 +
      C (d - 2) * lcTr6Poly P p7 p5 P wilsonDir nb 0 s7 s5 0 0 0 -
      lcTr8Poly P p7 nP p5 P nM wilsonDir nb 0 s7 0 s5 0 0 0 0 -
      lcTr8Poly P p7 nM p5 P nP wilsonDir nb 0 s7 0 s5 0 0 0 0)))

/-- **[R.15a.3.p3.A6.1]** `vertexLeftN2k` with `sk = 0` is `vertexLeftN2`. -/
theorem vertexLeftN2k_zero (q d lam : ℂ) (k P p2 p5 p7 : LC) (s2 s5 s7 : ℝ) (ab : ℂ × ℂ) :
    vertexLeftN2k q d lam k P p2 p5 p7 0 s2 s5 s7 ab = vertexLeftN2 q d lam k P p2 p5 p7 s2 s5 s7 ab :=
  rfl

/-- **[R.15a.3.p3.A6.1] `S₂` at the hard-cut kinematics with `k = p̂₄`** ([R.15a.3.p3.h5zz45]
`vertexLeftS2_hardMap` with the gluon momentum moving along the free minus direction). -/
theorem vertexLeftS2_hardMap_k {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (m : GE.FreeLoop t → ℝ) (H : GE.HardSplit (CtGraphs.vertexLeft f))
    (hH : H.loops = (GE.hardMap t dir lsq ℓ m).1) (hx : H.extra = false) (η : ℝ) (d c : ℂ)
    (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none) (h5 : GE.ltCoeff t H.dir 5 = 0)
    (h7 : GE.ltCoeff t H.dir 7 = 0) :
    vertexLeftS2 f t H η d c (t.propMom 4 H.loops) ab =
      c * (vertexLeftN2k (t.kin.charge f) d
          ((H.lsq : ℂ) * (GE.ltCoeff t H.dir 4 * GE.ltCoeff t H.dir 2 / (d - 2)))
          (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1) t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 2 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 5 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 7 (default : GE.FreeLoop t).1) ab).eval ((m default : ℝ) : ℂ) *
        ((Model.SM.feynmanDenom true (GE.sqD t H 5) η)⁻¹ *
          (Model.SM.feynmanDenom true (GE.sqD t H 2) η)⁻¹) := by
  have e := fun h => GE.propMom_hardMap_minusShift t dir lsq ℓ hk hi hfree hlsub m h
  rw [vertexLeftS2_eq f t H hx η d c _ ab hins hres h5 h7, hH, e 2, e 4, e 5, e 7, vertexLeftC2]
  simp only [vertexLeftN2k, eval_mul, eval_add, eval_sub, eval_C, lcTr4Poly_eval, lcTr6Poly_eval,
    lcTr8Poly_eval, LC.minusShift_mul_zero]
  ring

/-- **[R.15a.3.p3.A6.1] Adjacent Wilson direction kills a minus shift (six gammas):** the minus
shift of a vector is along `n = wilsonDir`, so shifting the slot next to `n̸` gives `n̸ n̸ = n² = 0`. -/
theorem lcTr6Poly_shift_wilson (a b c e g : LC) (sa sb sc se sg : ℝ) :
    lcTr6Poly a b c e wilsonDir g sa sb sc se 0 sg = lcTr6Poly a b c e wilsonDir g sa sb sc 0 0 sg := by
  simp only [lcTr6Poly, lcTr4Poly, lcDotPoly, LC.dot, wilsonDir, inner_zero_left, inner_zero_right]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_zero,
    Complex.ofReal_one, map_add, map_mul, map_sub, map_zero, map_one]
  ring

/-- **[R.15a.3.p3.A6.1] Adjacent Wilson direction kills a minus shift (eight gammas).** -/
theorem lcTr8Poly_shift_wilson (a b c e f g i : LC) (sa sb sc se sf sg si : ℝ) :
    lcTr8Poly a b c e f g wilsonDir i sa sb sc se sf sg 0 si =
      lcTr8Poly a b c e f g wilsonDir i sa sb sc se sf 0 0 si := by
  simp only [lcTr8Poly, lcTr6Poly, lcTr4Poly, lcDotPoly, LC.dot, wilsonDir, inner_zero_left,
    inner_zero_right]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_zero,
    Complex.ofReal_one, map_add, map_mul, map_sub, map_zero, map_one]
  ring

/-- **[R.15a.3.p3.A6.1] `hdeg` for `S₂` with a moving `k`**: with the slopes of lines `5`, `7` zero,
the shift of `p₂` sits next to `n̸` in every word (so it drops out, `lcTr6Poly_shift_wilson`,
`lcTr8Poly_shift_wilson`) and only `k` is shifted: `N₂ₖ` has degree at most one. -/
theorem vertexLeftN2k_natDegree_le_one (q d lam : ℂ) (k P p2 p5 p7 : LC) (sk s2 : ℝ) (ab : ℂ × ℂ) :
    (vertexLeftN2k q d lam k P p2 p5 p7 sk s2 0 0 ab).natDegree ≤ 1 := by
  have hA : ∀ p r : ℂ[X], p.natDegree ≤ 1 → r.natDegree ≤ 1 → (p + r).natDegree ≤ 1 :=
    fun _ _ h1 h2 => natDegree_add_le_of_degree_le h1 h2
  have hS : ∀ p r : ℂ[X], p.natDegree ≤ 1 → r.natDegree ≤ 1 → (p - r).natDegree ≤ 1 :=
    fun _ _ h1 h2 => natDegree_sub_le_of_le h1 h2
  have hC : ∀ (a : ℂ) (p : ℂ[X]), p.natDegree ≤ 1 → (C a * p).natDegree ≤ 1 :=
    fun _ _ h => (natDegree_C_mul_le _ _).trans h
  have h4 : ∀ {a b c e : LC} {sa sb sc se : ℝ},
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se ≤ 1 →
      (lcTr4Poly a b c e sa sb sc se).natDegree ≤ 1 :=
    fun h => (lcTr4Poly_natDegree_wt ..).trans h
  have h6 : ∀ {a b c e f g : LC} {sa sb sc se sf sg : ℝ},
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se + slopeWt sf + slopeWt sg ≤ 1 →
      (lcTr6Poly a b c e f g sa sb sc se sf sg).natDegree ≤ 1 :=
    fun h => (lcTr6Poly_natDegree_wt ..).trans h
  have h8 : ∀ {a b c e f g h i : LC} {sa sb sc se sf sg sh si : ℝ},
      slopeWt sa + slopeWt sb + slopeWt sc + slopeWt se + slopeWt sf + slopeWt sg + slopeWt sh +
        slopeWt si ≤ 1 →
      (lcTr8Poly a b c e f g h i sa sb sc se sf sg sh si).natDegree ≤ 1 :=
    fun h => (lcTr8Poly_natDegree_wt ..).trans h
  have w := slopeWt_le_one sk
  unfold vertexLeftN2k
  simp only [lcTr6Poly_shift_wilson p5 p7 k p2 _ 0 0 sk s2 0,
    lcTr6Poly_shift_wilson k p7 p5 p2 _ sk 0 0 s2 0, lcTr6Poly_shift_wilson p7 k p5 p2 _ 0 sk 0 s2 0,
    lcTr8Poly_shift_wilson P p7 k p5 P p2 _ 0 0 sk 0 0 s2 0]
  exact hA _ _ (hC _ _ (hC _ _ (hA _ _ (hC _ _ (hA _ _ (hS _ _ (hC _ _ (h6 (by simpa using w)))
      (hC _ _ (h6 (by simpa using w)))) (hC _ _ (h6 (by simpa using w)))))
    (hC _ _ (hA _ _ (hA _ _ (hS _ _ (hA _ _ (hA _ _ (hS _ _ (hA _ _ (hC _ _ (h4 (by simp)))
      (hC _ _ (h4 (by simp)))) (hC _ _ (h6 (by simp)))) (hC _ _ (h6 (by simp))))
      (hC _ _ (h6 (by simp)))) (hC _ _ (h6 (by simp)))) (hC _ _ (h6 (by simp))))
      (hC _ _ (h6 (by simp))))))))
    (hC _ _ (hC _ _ (hA _ _ (hC _ _ (h8 (by simpa using w))) (hC _ _ (hS _ _ (hS _ _
      (hA _ _ (hC _ _ (h6 (by simp))) (hC _ _ (h6 (by simp)))) (h8 (by simp))) (h8 (by simp)))))))

/-- **[R.15a.3.p3.A6.1]** The `S₂` numerator with the line-`5` coefficient in front has degree at
most one: `hdeg` of [R.15a.3.p3.h5zz33] with `n = 2`. -/
theorem vertexLeftS2k_hdeg (a q d lam : ℂ) (k P p2 p5 p7 : LC) (sk s2 : ℝ) (ab : ℂ × ℂ) :
    (C a * vertexLeftN2k q d lam k P p2 p5 p7 sk s2 0 0 ab).natDegree + 1 ≤ 2 := by
  have := (natDegree_C_mul_le a _).trans
    (vertexLeftN2k_natDegree_le_one q d lam k P p2 p5 p7 sk s2 ab)
  omega


/-! ### [R.15a.3.p3.h5zz48] `hG` with a moving `k` -/

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₁` with `k = p₄`** ([R.15a.3.p3.h5zz47] `vertexLeftS1_hG` with
the gluon momentum `k = p₄(m)` moving; `c = c₀ / den p₄`): numerator `C (c₀ / den p₅) · N₁ₖ`. -/
theorem vertexLeftS1_hG_k {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (e : Bool) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (hs5 : GE.freeSlope t 5 (default : GE.FreeLoop t).1 = 0)
    (hs7 : GE.freeSlope t 7 (default : GE.FreeLoop t).1 = 0)
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (m : GE.FreeLoop t → ℝ) :
    vertexLeftS1 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹)
        (t.propMom 4 (GE.hardMap t dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, e⟩ 5) η)⁻¹) *
        vertexLeftN1k (t.kin.charge f) d (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1)
          t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ (vertexLeftDenLines f j)) η := by
  rw [vertexLeftS1_hardMap_k f t dir lsq ℓ hk hi hfree hlsub m
      ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, e⟩ rfl, hs5, hs7,
    sqD_hardMap_of_freeSlope_zero t dir lsq ℓ e hk hi hfree hlsub 5 hs5 m]
  simp only [Fin.prod_univ_two, vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₂` with `k = p₄`** ([R.15a.3.p3.h5zz47] `vertexLeftS2_hG` with
the gluon momentum `k = p₄(m)` moving; `c = c₀ / den p₄`): numerator `C (c₀ / den p₅) · N₂ₖ`. -/
theorem vertexLeftS2_hG_k {th : QCDTheory} (f : Fin th.nf) (t : GE.Term (CtGraphs.vertexLeft f))
    [Unique (GE.FreeLoop t)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : t.hardPlus = some k₀)
    (hi : GE.hardCut t k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (hs5 : GE.freeSlope t 5 (default : GE.FreeLoop t).1 = 0)
    (hs7 : GE.freeSlope t 7 (default : GE.FreeLoop t).1 = 0)
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, t.ins h = 1) (hres : ∀ e, t.res e = none)
    (h5 : GE.ltCoeff t dir 5 = 0) (h7 : GE.ltCoeff t dir 7 = 0) (m : GE.FreeLoop t → ℝ) :
    vertexLeftS2 f t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹)
        (t.propMom 4 (GE.hardMap t dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ 0).1, lsq, false⟩ 5) η)⁻¹) *
        vertexLeftN2k (t.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff t dir 4 * GE.ltCoeff t dir 2 / (d - 2)))
          (t.propMom 4 (GE.hardMap t dir lsq ℓ 0).1) t.kin.projectorP
          (t.propMom 2 (GE.hardMap t dir lsq ℓ 0).1) (t.propMom 5 (GE.hardMap t dir lsq ℓ 0).1)
          (t.propMom 7 (GE.hardMap t dir lsq ℓ 0).1)
          (GE.freeSlope t 4 (default : GE.FreeLoop t).1)
          (GE.freeSlope t 2 (default : GE.FreeLoop t).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ (vertexLeftDenLines f j)) η := by
  rw [vertexLeftS2_hardMap_k f t dir lsq ℓ hk hi hfree hlsub m
      ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ rfl rfl η d
      (c₀ * (Model.SM.feynmanDenom true
        (GE.sqD t ⟨dir, (GE.hardMap t dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹) ab hins hres h5 h7, hs5, hs7,
    sqD_hardMap_of_freeSlope_zero t dir lsq ℓ false hk hi hfree hlsub 5 hs5 m]
  simp only [Fin.prod_univ_two, vertexLeftDenLines, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_mul, eval_C, div_eq_mul_inv, mul_inv]
  ring

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₁` with `k = p₄` on an approximated term** (`vertexLeftS1_hG_k`
with `hs5`, `hs7` discharged by `vertexLeft_approxTerm_freeSlope`). -/
theorem vertexLeftS1_hG_approx_k {th : QCDTheory} (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (u : GE.Term (CtGraphs.vertexLeft f)) (hu : u ∈ (approxTerm {0, 3} t₀).support)
    [Unique (GE.FreeLoop u.factorTerm)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) (e : Bool) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : u.factorTerm.hardPlus = some k₀)
    (hi : GE.hardCut u.factorTerm k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop u.factorTerm j = false →
      u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u.factorTerm j' = false →
      ∑ j, (u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (u.factorTerm.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (m : GE.FreeLoop u.factorTerm → ℝ) :
    vertexLeftS1 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ 4) η)⁻¹)
        (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, e⟩ 5) η)⁻¹) *
        vertexLeftN1k (u.factorTerm.kin.charge f) d (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          u.factorTerm.kin.projectorP
          (u.factorTerm.propMom 2 (GE.hardMap u.factorTerm dir lsq ℓ 0).1) (u.factorTerm.propMom 5 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (GE.freeSlope u.factorTerm 4 (default : GE.FreeLoop u.factorTerm).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, e⟩ (vertexLeftDenLines f j)) η :=
  vertexLeftS1_hG_k f u.factorTerm dir lsq ℓ e hk hi hfree hlsub
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 5 (by decide) _)
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 7 (by decide) _) η d c₀ ab m

/-- **[R.15a.3.p3.h5zz48] `hG` for `S₂` with `k = p₄` on an approximated term** (`vertexLeftS2_hG_k`
with `hs5`, `hs7` discharged by `vertexLeft_approxTerm_freeSlope`). -/
theorem vertexLeftS2_hG_approx_k {th : QCDTheory} (f : Fin th.nf) (t₀ : GE.Term (CtGraphs.vertexLeft f))
    (hc0 : t₀.route.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (hc1 : t₀.route.coord ⟨1, by simp [FGraph.loops]⟩ = 4)
    (u : GE.Term (CtGraphs.vertexLeft f)) (hu : u ∈ (approxTerm {0, 3} t₀).support)
    [Unique (GE.FreeLoop u.factorTerm)] (dir : Fin (CtGraphs.vertexLeft f).g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta (CtGraphs.vertexLeft f)) {k₀ : Fin (CtGraphs.vertexLeft f).g.loops}
    {i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length} (hk : u.factorTerm.hardPlus = some k₀)
    (hi : GE.hardCut u.factorTerm k₀ = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := CtGraphs.vertexLeft f)).length)
      (j : Fin (CtGraphs.vertexLeft f).g.loops), GE.cutLoop u.factorTerm j = false →
      u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop u.factorTerm j' = false →
      ∑ j, (u.factorTerm.route.loopCoeff ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j : ℝ) *
        (u.factorTerm.lsub ((GE.cutReps (Γ := CtGraphs.vertexLeft f)).get i) j j').minus = 0)
    (η : ℝ) (d c₀ : ℂ) (ab : ℂ × ℂ) (hins : ∀ h, u.factorTerm.ins h = 1) (hres : ∀ e, u.factorTerm.res e = none)
    (h5 : GE.ltCoeff u.factorTerm dir 5 = 0) (h7 : GE.ltCoeff u.factorTerm dir 7 = 0)
    (m : GE.FreeLoop u.factorTerm → ℝ) :
    vertexLeftS2 f u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ η d
        (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ 4) η)⁻¹)
        (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ m).1) ab =
      (C (c₀ * (Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ 0).1, lsq, false⟩ 5) η)⁻¹) *
        vertexLeftN2k (u.factorTerm.kin.charge f) d
          ((lsq : ℂ) * (GE.ltCoeff u.factorTerm dir 4 * GE.ltCoeff u.factorTerm dir 2 / (d - 2)))
          (u.factorTerm.propMom 4 (GE.hardMap u.factorTerm dir lsq ℓ 0).1) u.factorTerm.kin.projectorP
          (u.factorTerm.propMom 2 (GE.hardMap u.factorTerm dir lsq ℓ 0).1) (u.factorTerm.propMom 5 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (u.factorTerm.propMom 7 (GE.hardMap u.factorTerm dir lsq ℓ 0).1)
          (GE.freeSlope u.factorTerm 4 (default : GE.FreeLoop u.factorTerm).1)
          (GE.freeSlope u.factorTerm 2 (default : GE.FreeLoop u.factorTerm).1) 0 0 ab).eval ((m default : ℝ) : ℂ) /
        ∏ j, Model.SM.feynmanDenom true
          (GE.sqD u.factorTerm ⟨dir, (GE.hardMap u.factorTerm dir lsq ℓ m).1, lsq, false⟩ (vertexLeftDenLines f j)) η :=
  vertexLeftS2_hG_k f u.factorTerm dir lsq ℓ hk hi hfree hlsub
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 5 (by decide) _)
    (vertexLeft_approxTerm_freeSlope f t₀ hc0 hc1 u hu 7 (by decide) _) η d c₀ ab hins hres h5 h7 m


/-! ### [R.15a.3.p3.A6.2] The σ sum as a common factor of `S₁` and `S₂` -/

/-- **[R.15a.3.p3.A6.2] `T₁V` pre-integrand, `S₁` factored out of the σ sum**
([R.15a.3.p3.h5zz14], [R.15a.3.p3.h5zz17]): `S₁` does not depend on the assignment, so
`preIntegrandD t₁ = K · (∑σ colour · target · γ⁺[σ 1, σ 0]) · S₁`. -/
theorem vertexLeft_preIntegrandD_T1V_S1 {th : QCDTheory} (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (η : ℝ) (d c : ℂ) (k : LC)
    (hins : ∀ h, t₁.ins h = 1) (hres : ∀ e, t₁.res e = none) (h5 : GE.ltCoeff t₁.factorTerm H.dir 5 = 0)
    (h7 : GE.ltCoeff t₁.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₁.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₁.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₁ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) *
        vertexLeftS1 f t₁.factorTerm H η d c k (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) := by
  rw [vertexLeft_preIntegrandD_T1V_scalar f hb hpdf h₀ h₁ h₂ H η d c k hins hres h5 h7 hg,
    mul_assoc _ _ (vertexLeftS1 f t₁.factorTerm H η d c k (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i)), Finset.sum_mul,
    ← sub_eq_zero, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
  rw [sub_eq_zero]
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  simp only [vertexLeftS1, Matrix.smul_apply, smul_eq_mul, hD]
  ring

/-- **[R.15a.3.p3.A6.2] `T₀T₁V` pre-integrand, `S₂ / 2` factored out of the σ sum**
([R.15a.3.p3.h5zz16], [R.15a.3.p3.h5zz18]), with the same σ sum as `vertexLeft_preIntegrandD_T1V_S1`. -/
theorem vertexLeft_preIntegrandD_T0T1V_S2 {th : QCDTheory} (f : Fin th.nf)
    {b t₀ t₁ t₂ : GE.Term (CtGraphs.vertexLeft f)}
    (hb : b.pairProj = []) (hpdf : b.kin.pdf = none) (h₀ : t₀ ∈ (approxTerm {0} b).support)
    (h₁ : t₁ ∈ (approxTerm {0, 3} b).support) (h₂ : t₂ ∈ (approxTerm {0, 3} t₀).support)
    (H : GE.HardSplit (CtGraphs.vertexLeft f)) (hx : H.extra = false) (η : ℝ) (d c : ℂ) (k : LC)
    (hins₁ : ∀ h, t₁.ins h = 1) (hres₁ : ∀ e, t₁.res e = none) (hins₂ : ∀ h, t₂.ins h = 1) (hres₂ : ∀ e, t₂.res e = none)
    (h5 : GE.ltCoeff t₂.factorTerm H.dir 5 = 0) (h7 : GE.ltCoeff t₂.factorTerm H.dir 7 = 0)
    (hg : GE.gluonTermsD t₂.factorTerm H η 4 = [(c, .lin [(1, [Chain.Atom.vec (GE.cvec wilsonDir)])],
          .lin (GE.fsmul (-1) (GE.momLine t₂.factorTerm H 4 k)))]) :
    GE.preIntegrandD t₂ H η d =
      1 / ((Nat.factorial (CtGraphs.vertexLeft f).g.nV : ℂ) *
          (Nat.factorial (CtGraphs.vertexLeft f).g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ GE.closedFermionLoops (Γ := CtGraphs.vertexLeft f) *
        (∑ σ ∈ Finset.univ.filter (fun σ : GE.Assign (CtGraphs.vertexLeft f) => GE.tgtSpinOnly σ),
          GE.colorFactorD t₁ σ * GE.targetFactor t₁ σ H.loops 0 *
            DiracModel4.γ (GE.cvec ⟨0, 1, 0⟩)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 1) (σ 1).1)
              (GE.spin4 ((CtGraphs.vertexLeft f).g.field 0) (σ 0).1)) *
        (vertexLeftS2 f t₂.factorTerm H η d c k (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) / 2) := by
  rw [vertexLeft_preIntegrandD_T0T1V_scalar f hb hpdf h₀ h₁ h₂ H hx η d c k hins₁ hres₁ hins₂ hres₂ h5 h7 hg,
    mul_assoc _ _ (vertexLeftS2 f t₂.factorTerm H η d c k (GE.photonSplit d t₁.factorTerm.kin.projectorP t₁.factorTerm.kin.q t₁.kin.Q t₁.kin.i) / 2), Finset.sum_mul,
    ← sub_eq_zero, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
  rw [sub_eq_zero]
  have hD : GE.D4.γ = DiracModel4.γ := rfl
  simp only [vertexLeftS2, Matrix.smul_apply, smul_eq_mul, hD]
  ring


/-! ### [R.15a.3.p3.A6.2] The factor term's momenta at the hard map of the term -/

/-- **[R.15a.3.p3.A6.2] Factor-term line momenta at the term's hard map are minus shifts**
([R.15a.3.p3.h5zz43] `propMom_hardMap_minusShift` read with `t.factorTerm.propMom`): `factorTerm`
changes only the kinematics, so the loop part (routing, substitutions) and hence the shift by
`m · freeSlope` are those of `t`. (`hardMap t` itself is not `hardMap t.factorTerm`: the exact cut solve
reads `t.kin`.) -/
theorem GE.propMom_factorTerm_hardMap_minusShift {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    [Unique (GE.FreeLoop t)] (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    {k : Fin Γ.g.loops} {i : Fin (GE.cutReps (Γ := Γ)).length} (hk : t.hardPlus = some k)
    (hi : GE.hardCut t k = some i)
    (hfree : ∀ (i : Fin (GE.cutReps (Γ := Γ)).length) (j : Fin Γ.g.loops), GE.cutLoop t j = false →
      t.route.loopCoeff ((GE.cutReps (Γ := Γ)).get i) j = 0)
    (hlsub : ∀ j', GE.cutLoop t j' = false →
      ∑ j, (t.route.loopCoeff ((GE.cutReps (Γ := Γ)).get i) j : ℝ) *
        (t.lsub ((GE.cutReps (Γ := Γ)).get i) j j').minus = 0)
    (m : GE.FreeLoop t → ℝ) (h : Fin Γ.g.nH) :
    t.factorTerm.propMom h (GE.hardMap t dir lsq ℓ m).1 =
      (t.factorTerm.propMom h (GE.hardMap t dir lsq ℓ 0).1).minusShift
        (m default * GE.freeSlope t h (default : GE.FreeLoop t).1) := by
  rw [GE.hardMap_eq_freeShift t dir lsq ℓ hk hi hfree hlsub m, GE.Term.propMom_shift_minus,
    ← GE.sum_lsub_freeShift t h m]
  rfl

end DISFact
