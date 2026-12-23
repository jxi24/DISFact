import DISFact.Assembly.Archive.UVCancelVertexLeftK

/-!
# [R.15a.3.p3] Trace reversal of the trace polynomials (B62, route (Q))

The antiquark-flow skeletons (`vertexLeftQ true f`) give the Dirac chain of `vertexLeft` in
reversed order, with the momenta of the uncut quark lines negated (propagator momentum along the
fermion flow, `quarkLineD` with `ho = pair h`) and the cut-line slash unchanged (it uses the left
half-edge, B49). The trace polynomials [R.15a.3.p3.h5zz40] are invariant under reversal of the
slashed vectors (kept cyclically with the last slot fixed), and odd in each negated vector (with its
slope). With these, the anti `S₁` numerator is `vertexLeftN1k` with sign `ζ = +1` (h5zz14.anti-ζ).

**Archived 2026-12-23** (B99 A-4d): numerators of the archived `UVCancelVertexLeftK.lean`.
-/

namespace DISFact

open Polynomial

/-- **[R.15a.3.p3.q3]** `lcDotPoly` is symmetric (with the slopes swapped). -/
theorem lcDotPoly_comm (p q : LC) (s u : ℝ) : lcDotPoly p q s u = lcDotPoly q p u s := by
  have h : LC.dot p q = LC.dot q p := by simp only [LC.dot, real_inner_comm]; ring
  simp only [lcDotPoly, h, add_comm (s * q.plus)]

/-- **[R.15a.3.p3.q3]** `lcDotPoly` is odd in its first vector (negated together with its slope). -/
theorem lcDotPoly_neg_left (p q : LC) (s u : ℝ) :
    lcDotPoly (GE.lcNeg p) q (-s) u = -lcDotPoly p q s u := by
  have h1 : LC.dot (GE.lcNeg p) q = -LC.dot p q := by
    simp only [LC.dot, GE.lcNeg, inner_neg_left]; ring
  have h2 : -s * q.plus + u * (GE.lcNeg p).plus = -(s * q.plus + u * p.plus) := by
    simp only [GE.lcNeg]; ring
  simp only [lcDotPoly, h1, h2]
  push_cast
  simp only [C_neg]
  ring

/-- **[R.15a.3.p3.q3]** `lcDotPoly` is odd in its second vector (negated together with its
slope). -/
theorem lcDotPoly_neg_right (p q : LC) (s u : ℝ) :
    lcDotPoly p (GE.lcNeg q) s (-u) = -lcDotPoly p q s u := by
  rw [lcDotPoly_comm, lcDotPoly_neg_left, lcDotPoly_comm]

/-- **[R.15a.3.p3.q3] Trace reversal, four vectors:** `tr(a̸b̸c̸e̸) = tr(c̸b̸a̸e̸)` for the trace
polynomial [R.15a.3.p3.h5zz40] (reversal, then the cyclic shift that keeps `e` last).
-/
theorem lcTr4Poly_rev (a b c e : LC) (sa sb sc se : ℝ) :
    lcTr4Poly a b c e sa sb sc se = lcTr4Poly c b a e sc sb sa se := by
  unfold lcTr4Poly
  simp only [lcDotPoly_comm]
  ring

/-- **[R.15a.3.p3.q3] Trace reversal, six vectors:** `tr(a̸b̸c̸e̸f̸g̸) = tr(f̸e̸c̸b̸a̸g̸)` for
the trace polynomial [R.15a.3.p3.h5zz40] (reversal, then the cyclic shift that keeps `g` last). -/
theorem lcTr6Poly_rev (a b c e f g : LC) (sa sb sc se sf sg : ℝ) :
    lcTr6Poly a b c e f g sa sb sc se sf sg = lcTr6Poly f e c b a g sf se sc sb sa sg := by
  unfold lcTr6Poly lcTr4Poly
  simp only [lcDotPoly_comm]
  ring

/-- **[R.15a.3.p3.q3] Trace reversal, eight vectors:**
`tr(a̸b̸c̸e̸f̸g̸h̸i̸) = tr(h̸g̸f̸e̸c̸b̸a̸i̸)`
for the trace polynomial [R.15a.3.p3.h5zz40] (reversal, then the cyclic shift that keeps `i`
last). -/
theorem lcTr8Poly_rev (a b c e f g h i : LC) (sa sb sc se sf sg sh si : ℝ) :
    lcTr8Poly a b c e f g h i sa sb sc se sf sg sh si =
      lcTr8Poly h g f e c b a i sh sg sf se sc sb sa si := by
  unfold lcTr8Poly lcTr6Poly lcTr4Poly
  simp only [lcDotPoly_comm]
  ring

/-- **[R.15a.3.p3.q3]** `lcTr4Poly` is odd in its first vector (negated together with its slope). -/
theorem lcTr4Poly_neg_first (a b c e : LC) (sa sb sc se : ℝ) :
    lcTr4Poly (GE.lcNeg a) b c e (-sa) sb sc se = -lcTr4Poly a b c e sa sb sc se := by
  unfold lcTr4Poly
  simp only [lcDotPoly_neg_left]
  ring

/-- **[R.15a.3.p3.q3]** `lcTr6Poly` is odd in its second vector (negated together with its
slope). -/
theorem lcTr6Poly_neg_second (a b c e f g : LC) (sa sb sc se sf sg : ℝ) :
    lcTr6Poly a (GE.lcNeg b) c e f g sa (-sb) sc se sf sg =
      -lcTr6Poly a b c e f g sa sb sc se sf sg := by
  unfold lcTr6Poly lcTr4Poly
  simp only [lcDotPoly_neg_left, lcDotPoly_neg_right]
  ring

/-- **[R.15a.3.p3.q3] The `S₁` numerator of the antiquark flow, `ζ = +1`** (h5zz14.anti, algebra
part): the reversed Dirac chain of `vertexLeft` with the uncut quark momenta `p₅`, `p₂` negated
(with their slopes) and the cut momentum `p₇` unchanged gives exactly `vertexLeftN1k`
([R.15a.3.p3.A6.1]): the hard traces are odd in `p₅` (one sign) and the outer `n·p₂` gives
the other. -/
theorem vertexLeftN1k_anti (q d : ℂ) (k P p2 p5 p7 : LC) (sk s5 s7 : ℝ) (ab : ℂ × ℂ) :
    (C (-ab.1) * (C (Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I *
        (Complex.I * q)))) * (C (1 / 2 : ℂ) * (C 2 *
        lcTr4Poly k p7 (GE.lcNeg p5) ⟨1, 0, 0⟩ sk s7 (-s5) 0 -
        C 2 * lcTr4Poly (GE.lcNeg p5) p7 k ⟨1, 0, 0⟩ (-s5) s7 sk 0 +
        C (2 - d) * lcTr4Poly (GE.lcNeg p5) k p7 ⟨1, 0, 0⟩ (-s5) sk s7 0))) +
      C ab.2 * (C (Complex.I * q * (Complex.I * ((4 * Real.pi : ℝ) : ℂ) * (Complex.I *
        (Complex.I * q)))) * (C (1 / 2 : ℂ) *
        lcTr6Poly P (GE.lcNeg p5) k p7 P ⟨1, 0, 0⟩ 0 (-s5) sk s7 0 0))) *
      C (Complex.I * (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * ((GE.lcNeg p2).plus : ℂ)) =
    vertexLeftN1k q d k P p2 p5 p7 sk s5 s7 ab := by
  have hp2 : ((GE.lcNeg p2).plus : ℂ) = -(p2.plus : ℂ) := by simp [GE.lcNeg]
  simp only [hp2, mul_neg, C_neg, vertexLeftN1k, lcTr6Poly, lcTr4Poly, lcDotPoly_neg_left,
    lcDotPoly_neg_right]
  simp only [lcDotPoly_comm]
  ring

end DISFact
