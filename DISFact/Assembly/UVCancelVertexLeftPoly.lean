import DISFact.Assembly.UVCancelVertexLeftS2

/-!
# [R.15a.3.p3] Trace polynomials of minus-shifted momenta (B62, step A5, numerator `P`)

On the hard-cut branch every line momentum of `vertexLeft` is its value at `m = 0` with the minus
component shifted by `m · s` (h5zz31, h5zz28). A dot product of two such vectors is affine in `m`
(the `m²` term is `s u (n·n) = 0`), so the light-cone trace polynomials [R.15a.3.p3.h5zz22] of
shifted vectors are evaluations of explicit polynomials in `m` of degree at most half the number
of vectors. These are the building blocks of the numerator `P` of h5zz33.
-/

namespace DISFact

open Polynomial

/-- **[R.15a.3.p3.h5zz40] Minus shift of a light-cone vector** by `a`: `(p⁺, p⁻ + a, p_T)`. -/
def LC.minusShift (p : LC) (a : ℝ) : LC := ⟨p.plus, p.minus + a, p.perp⟩

/-- **[R.15a.3.p3.h5zz40]** The dot product of two minus-shifted vectors is affine in the shift
parameter: `(p + m s n)·(q + m u n) = p·q + m (s q⁺ + u p⁺)`. -/
theorem LC.dot_minusShift (p q : LC) (s u m : ℝ) :
    LC.dot (p.minusShift (m * s)) (q.minusShift (m * u)) =
      LC.dot p q + m * (s * q.plus + u * p.plus) := by
  simp only [LC.minusShift, LC.dot]
  ring

/-- **[R.15a.3.p3.h5zz40] The dot-product polynomial** of two minus-shifted vectors with slopes
`s`, `u`. -/
noncomputable def lcDotPoly (p q : LC) (s u : ℝ) : ℂ[X] :=
  C (LC.dot p q : ℂ) + C ((s * q.plus + u * p.plus : ℝ) : ℂ) * X

/-- **[R.15a.3.p3.h5zz40]** Evaluation of [R.15a.3.p3.h5zz40] `lcDotPoly`. -/
theorem lcDotPoly_eval (p q : LC) (s u m : ℝ) :
    (lcDotPoly p q s u).eval (m : ℂ) =
      (LC.dot (p.minusShift (m * s)) (q.minusShift (m * u)) : ℂ) := by
  rw [LC.dot_minusShift]
  simp only [lcDotPoly, eval_add, eval_C, eval_mul, eval_X]
  push_cast
  ring

/-- **[R.15a.3.p3.h5zz40]** `lcDotPoly` has degree at most one. -/
theorem lcDotPoly_natDegree (p q : LC) (s u : ℝ) : (lcDotPoly p q s u).natDegree ≤ 1 := by
  unfold lcDotPoly
  refine natDegree_add_le_of_degree_le ?_ ?_
  · rw [natDegree_C]; exact zero_le_one
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- **[R.15a.3.p3.h5zz40] The four-gamma trace polynomial** [R.15a.3.p3.h5zz22] of minus-shifted
vectors `a, b, c, e` with slopes `sa, sb, sc, se`. -/
noncomputable def lcTr4Poly (a b c e : LC) (sa sb sc se : ℝ) : ℂ[X] :=
  C 4 * (lcDotPoly a b sa sb * lcDotPoly c e sc se - lcDotPoly a c sa sc * lcDotPoly b e sb se +
    lcDotPoly a e sa se * lcDotPoly b c sb sc)

/-- **[R.15a.3.p3.h5zz40]** Evaluation of `lcTr4Poly`: the trace of the shifted vectors. -/
theorem lcTr4Poly_eval (a b c e : LC) (sa sb sc se m : ℝ) :
    (lcTr4Poly a b c e sa sb sc se).eval (m : ℂ) =
      lcTr4 (a.minusShift (m * sa)) (b.minusShift (m * sb)) (c.minusShift (m * sc))
        (e.minusShift (m * se)) := by
  simp only [lcTr4Poly, lcTr4, eval_mul, eval_C, eval_add, eval_sub, lcDotPoly_eval]

/-- **[R.15a.3.p3.h5zz40]** `lcTr4Poly` has degree at most two. -/
theorem lcTr4Poly_natDegree (a b c e : LC) (sa sb sc se : ℝ) :
    (lcTr4Poly a b c e sa sb sc se).natDegree ≤ 2 := by
  have hm : ∀ p q r w : LC, ∀ s₁ s₂ s₃ s₄ : ℝ,
      (lcDotPoly p q s₁ s₂ * lcDotPoly r w s₃ s₄).natDegree ≤ 2 := fun _ _ _ _ _ _ _ _ =>
    natDegree_mul_le_of_le (lcDotPoly_natDegree _ _ _ _) (lcDotPoly_natDegree _ _ _ _)
  unfold lcTr4Poly
  refine (natDegree_C_mul_le _ _).trans ?_
  exact natDegree_add_le_of_degree_le (natDegree_sub_le_of_le (hm _ _ _ _ _ _ _ _)
    (hm _ _ _ _ _ _ _ _)) (hm _ _ _ _ _ _ _ _)

/-- **[R.15a.3.p3.h5zz40] The six-gamma trace polynomial** [R.15a.3.p3.h5zz22] of minus-shifted
vectors (expansion along `a`). -/
noncomputable def lcTr6Poly (a b c e f g : LC) (sa sb sc se sf sg : ℝ) : ℂ[X] :=
  lcDotPoly a b sa sb * lcTr4Poly c e f g sc se sf sg -
    lcDotPoly a c sa sc * lcTr4Poly b e f g sb se sf sg +
    lcDotPoly a e sa se * lcTr4Poly b c f g sb sc sf sg -
    lcDotPoly a f sa sf * lcTr4Poly b c e g sb sc se sg +
    lcDotPoly a g sa sg * lcTr4Poly b c e f sb sc se sf

/-- **[R.15a.3.p3.h5zz40]** Evaluation of `lcTr6Poly`: the trace of the shifted vectors. -/
theorem lcTr6Poly_eval (a b c e f g : LC) (sa sb sc se sf sg m : ℝ) :
    (lcTr6Poly a b c e f g sa sb sc se sf sg).eval (m : ℂ) =
      lcTr6 (a.minusShift (m * sa)) (b.minusShift (m * sb)) (c.minusShift (m * sc))
        (e.minusShift (m * se)) (f.minusShift (m * sf)) (g.minusShift (m * sg)) := by
  simp only [lcTr6Poly, lcTr6, eval_mul, eval_add, eval_sub, lcDotPoly_eval, lcTr4Poly_eval]

/-- **[R.15a.3.p3.h5zz40]** `lcTr6Poly` has degree at most three. -/
theorem lcTr6Poly_natDegree (a b c e f g : LC) (sa sb sc se sf sg : ℝ) :
    (lcTr6Poly a b c e f g sa sb sc se sf sg).natDegree ≤ 3 := by
  have hm : ∀ p q r w x y : LC, ∀ s₁ s₂ s₃ s₄ s₅ s₆ : ℝ,
      (lcDotPoly p q s₁ s₂ * lcTr4Poly r w x y s₃ s₄ s₅ s₆).natDegree ≤ 3 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ =>
      natDegree_mul_le_of_le (lcDotPoly_natDegree _ _ _ _) (lcTr4Poly_natDegree _ _ _ _ _ _ _ _)
  unfold lcTr6Poly
  refine natDegree_add_le_of_degree_le (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le
    (natDegree_sub_le_of_le (hm ..) (hm ..)) (hm ..)) (hm ..)) (hm ..)

/-- **[R.15a.3.p3.h5zz41]** The linear coefficient of `lcDotPoly`: `s q⁺ + u p⁺`. -/
theorem lcDotPoly_coeff_one (p q : LC) (s u : ℝ) :
    (lcDotPoly p q s u).coeff 1 = ((s * q.plus + u * p.plus : ℝ) : ℂ) := by
  simp [lcDotPoly, coeff_C]

/-- **[R.15a.3.p3.h5zz41]** The quadratic coefficient of `lcTr4Poly`: the trace polynomial of the
pair slopes. -/
theorem lcTr4Poly_coeff_two (a b c e : LC) (sa sb sc se : ℝ) :
    (lcTr4Poly a b c e sa sb sc se).coeff 2 =
      4 * ((lcDotPoly a b sa sb).coeff 1 * (lcDotPoly c e sc se).coeff 1 -
        (lcDotPoly a c sa sc).coeff 1 * (lcDotPoly b e sb se).coeff 1 +
        (lcDotPoly a e sa se).coeff 1 * (lcDotPoly b c sb sc).coeff 1) := by
  have hm : ∀ p q r w : LC, ∀ s₁ s₂ s₃ s₄ : ℝ,
      (lcDotPoly p q s₁ s₂ * lcDotPoly r w s₃ s₄).coeff 2 =
        (lcDotPoly p q s₁ s₂).coeff 1 * (lcDotPoly r w s₃ s₄).coeff 1 :=
    fun _ _ _ _ _ _ _ _ =>
      coeff_mul_add_eq_of_natDegree_le (df := 1) (dg := 1) (lcDotPoly_natDegree _ _ _ _)
        (lcDotPoly_natDegree _ _ _ _)
  simp only [lcTr4Poly, coeff_C_mul, coeff_add, coeff_sub, hm]

/-- **[R.15a.3.p3.h5zz41]** The cubic coefficient of `lcTr6Poly`. -/
theorem lcTr6Poly_coeff_three (a b c e f g : LC) (sa sb sc se sf sg : ℝ) :
    (lcTr6Poly a b c e f g sa sb sc se sf sg).coeff 3 =
      (lcDotPoly a b sa sb).coeff 1 * (lcTr4Poly c e f g sc se sf sg).coeff 2 -
      (lcDotPoly a c sa sc).coeff 1 * (lcTr4Poly b e f g sb se sf sg).coeff 2 +
      (lcDotPoly a e sa se).coeff 1 * (lcTr4Poly b c f g sb sc sf sg).coeff 2 -
      (lcDotPoly a f sa sf).coeff 1 * (lcTr4Poly b c e g sb sc se sg).coeff 2 +
      (lcDotPoly a g sa sg).coeff 1 * (lcTr4Poly b c e f sb sc se sf).coeff 2 := by
  have hm : ∀ p q r w x y : LC, ∀ s₁ s₂ s₃ s₄ s₅ s₆ : ℝ,
      (lcDotPoly p q s₁ s₂ * lcTr4Poly r w x y s₃ s₄ s₅ s₆).coeff 3 =
        (lcDotPoly p q s₁ s₂).coeff 1 * (lcTr4Poly r w x y s₃ s₄ s₅ s₆).coeff 2 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ =>
      coeff_mul_add_eq_of_natDegree_le (df := 1) (dg := 2) (lcDotPoly_natDegree _ _ _ _)
        (lcTr4Poly_natDegree _ _ _ _ _ _ _ _)
  simp only [lcTr6Poly, coeff_add, coeff_sub, hm]

/-- **[R.15a.3.p3.h5zz41] Degree drop of the six-gamma trace:** if three of the vectors are not
shifted (`b`, `f`, `g`) and `f` has no plus component (`f = n`, the Wilson-line direction), every
perfect matching pairs two unshifted vectors or a shifted one with `f`, so the cubic coefficient
vanishes and `lcTr6Poly` has degree at most two (the `S₂` word `tr(p̸₅ p̸₇ k̸ p̸₂ n̸ n̸̄)`). -/
theorem lcTr6Poly_natDegree_le_two (a b c e f g : LC) (sa sc se : ℝ) (hf : f.plus = 0) :
    (lcTr6Poly a b c e f g sa 0 sc se 0 0).natDegree ≤ 2 := by
  have h3 : (lcTr6Poly a b c e f g sa 0 sc se 0 0).coeff 3 = 0 := by
    rw [lcTr6Poly_coeff_three]
    simp only [lcTr4Poly_coeff_two, lcDotPoly_coeff_one, hf]
    push_cast
    ring
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rcases Nat.lt_or_ge 3 i with hi' | hi'
  · exact coeff_eq_zero_of_natDegree_lt ((lcTr6Poly_natDegree _ _ _ _ _ _ _ _ _ _ _ _).trans_lt hi')
  · obtain rfl : i = 3 := by omega
    exact h3

/-- **[R.15a.3.p3.h5zz42] The eight-gamma trace polynomial** [R.15a.3.p3.h5zz24] of minus-shifted
vectors (expansion along `a`). -/
noncomputable def lcTr8Poly (a b c e f g h i : LC) (sa sb sc se sf sg sh si : ℝ) : ℂ[X] :=
  lcDotPoly a b sa sb * lcTr6Poly c e f g h i sc se sf sg sh si -
    lcDotPoly a c sa sc * lcTr6Poly b e f g h i sb se sf sg sh si +
    lcDotPoly a e sa se * lcTr6Poly b c f g h i sb sc sf sg sh si -
    lcDotPoly a f sa sf * lcTr6Poly b c e g h i sb sc se sg sh si +
    lcDotPoly a g sa sg * lcTr6Poly b c e f h i sb sc se sf sh si -
    lcDotPoly a h sa sh * lcTr6Poly b c e f g i sb sc se sf sg si +
    lcDotPoly a i sa si * lcTr6Poly b c e f g h sb sc se sf sg sh

/-- **[R.15a.3.p3.h5zz42]** Evaluation of `lcTr8Poly`: the trace of the shifted vectors. -/
theorem lcTr8Poly_eval (a b c e f g h i : LC) (sa sb sc se sf sg sh si m : ℝ) :
    (lcTr8Poly a b c e f g h i sa sb sc se sf sg sh si).eval (m : ℂ) =
      lcTr8 (a.minusShift (m * sa)) (b.minusShift (m * sb)) (c.minusShift (m * sc))
        (e.minusShift (m * se)) (f.minusShift (m * sf)) (g.minusShift (m * sg))
        (h.minusShift (m * sh)) (i.minusShift (m * si)) := by
  simp only [lcTr8Poly, lcTr8, eval_mul, eval_add, eval_sub, lcDotPoly_eval, lcTr6Poly_eval]

/-- **[R.15a.3.p3.h5zz42]** A polynomial whose values at real points are those of a quadratic
function (interpolated at `0, ±1`) has degree at most two. -/
theorem natDegree_le_two_of_eval_real (Q : ℂ[X]) (F : ℝ → ℂ)
    (hQ : ∀ m : ℝ, Q.eval (m : ℂ) = F m)
    (hF : ∀ m : ℝ, F m = ((F 1 + F (-1)) / 2 - F 0) * (m : ℂ) ^ 2 +
      ((F 1 - F (-1)) / 2) * (m : ℂ) + F 0) :
    Q.natDegree ≤ 2 := by
  have hEq : Q = C ((F 1 + F (-1)) / 2 - F 0) * X ^ 2 + C ((F 1 - F (-1)) / 2) * X + C (F 0) := by
    refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
      Complex.ofReal_injective).mono ?_)
    rintro _ ⟨m, rfl⟩
    simp only [Set.mem_ofPred_eq, hQ, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact hF m
  rw [hEq]
  exact natDegree_quadratic_le

/-- **[R.15a.3.p3.h5zz42]** The Wilson-line direction `n = (0, 1, 0)` against any vector: `n·p = p⁺`. -/
theorem LC.dot_wilsonDir_left (p : LC) : LC.dot wilsonDir p = p.plus := by
  simp [LC.dot, wilsonDir]

/-- **[R.15a.3.p3.h5zz42]** `p·n = p⁺`. -/
theorem LC.dot_wilsonDir_right (p : LC) : LC.dot p wilsonDir = p.plus := by
  simp [LC.dot, wilsonDir]

/-- **[R.15a.3.p3.h5zz42] Degree drop of the eight-gamma trace:** with `a, c, f, i` unshifted and
`h = n` (the Wilson-line direction, which is also the shift direction), the cubic coefficient is
`s_b s_e s_g tr(a̸ n̸ c̸ n̸ f̸ n̸ n̸ i̸) = 0` (`n̸ n̸ = n² = 0`), so the trace has degree at most two
(the `S₂` word `tr(P̸ p̸₇ k̸ p̸₅ P̸ p̸₂ n̸ n̸̄)`). -/
theorem lcTr8Poly_natDegree_le_two (a b c e f g i : LC) (sb se sg : ℝ) :
    (lcTr8Poly a b c e f g wilsonDir i 0 sb 0 se 0 sg 0 0).natDegree ≤ 2 := by
  refine natDegree_le_two_of_eval_real _ _ (lcTr8Poly_eval a b c e f g wilsonDir i 0 sb 0 se 0 sg
    0 0) fun m => ?_
  have hn : wilsonDir.plus = 0 := rfl
  simp only [lcTr8, lcTr6, lcTr4, LC.dot_minusShift, LC.dot_wilsonDir_left,
    LC.dot_wilsonDir_right, hn]
  push_cast
  ring

end DISFact
