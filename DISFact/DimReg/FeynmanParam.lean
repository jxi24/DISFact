import Mathlib

/-!
# Chapter 2 — Dimensional regularization: Feynman parameters (P0.F1)

Exact identities of ordinary (Lebesgue) integrals that combine propagator denominators, for
denominators with positive real part (Euclidean). No dimensional regularization is involved.
Design: `NOTES/design-dimreg.md` §2(a) (approved 2026-12-02).
-/

namespace DISFact.DR

open Complex MeasureTheory Set

/-- **[P0.F1a] Feynman-parameter denominator** `x A + (1 − x) B`. -/
noncomputable def feynDen (A B : ℂ) (x : ℝ) : ℂ := (x : ℂ) * A + (1 - (x : ℂ)) * B

/-- **[P0.F1b]** On `[0, 1]` the denominator has positive real part when `A` and `B` do. -/
theorem feynDen_re_pos {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < (feynDen A B x).re := by
  obtain ⟨h0, h1⟩ := hx
  have e : (feynDen A B x).re = x * A.re + (1 - x) * B.re := by
    simp [feynDen]
  rw [e]
  rcases le_or_gt x (1 / 2) with h | h
  · nlinarith [mul_nonneg h0 hA.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) hB.le]

/-- **[P0.F1c]** The denominator does not vanish on `[0, 1]`. -/
theorem feynDen_ne_zero {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : feynDen A B x ≠ 0 := fun h => by
  have := feynDen_re_pos hA hB hx
  rw [h, zero_re] at this
  exact lt_irrefl _ this

/-- **[P0.F1d]** Derivative of the denominator: `d/dx (x A + (1 − x) B) = A − B`. -/
theorem hasDerivAt_feynDen (A B : ℂ) (x : ℝ) : HasDerivAt (feynDen A B) (A - B) x := by
  have h := (hasDerivAt_id x).ofReal_comp
  have h1 := (h.mul_const A).add ((h.const_sub 1).mul_const B)
  have e : feynDen A B = (fun y : ℝ => ((id y : ℝ) : ℂ) * A) +
      fun y : ℝ => (1 - ((id y : ℝ) : ℂ)) * B := by
    funext y; simp [feynDen]
  rw [e]
  convert h1 using 1
  push_cast; ring

/-- **[P0.F1e]** Antiderivative: `d/dx [x / (B (x A + (1 − x) B))] = 1/(x A + (1 − x) B)²`. -/
theorem hasDerivAt_feynPrim {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => (x : ℂ) / (B * feynDen A B x)) (1 / feynDen A B x ^ 2) x := by
  have hB0 : B ≠ 0 := fun h => by rw [h, zero_re] at hB; exact lt_irrefl _ hB
  have hD := feynDen_ne_zero hA hB hx
  have h := ((hasDerivAt_id x).ofReal_comp).div ((hasDerivAt_feynDen A B x).const_mul B)
    (mul_ne_zero hB0 hD)
  convert h using 1
  · funext y; simp
  · have e : feynDen A B x - (x : ℂ) * (A - B) = B := by simp only [feynDen]; ring
    rw [show ((1 : ℝ) : ℂ) * (B * feynDen A B x) - ((id x : ℝ) : ℂ) * (B * (A - B)) = B * B by
      simp only [id, ofReal_one, one_mul]; linear_combination B * e]
    field_simp

/-- **[P0.F1f]** The integrand `1/(x A + (1 − x) B)²` is continuous on `[0, 1]`. -/
theorem continuousOn_feynIntegrand {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) :
    ContinuousOn (fun x : ℝ => 1 / feynDen A B x ^ 2) (Icc 0 1) := by
  have hc : Continuous (feynDen A B) := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_feynDen A B x).continuousAt
  have hc2 : Continuous fun x => feynDen A B x ^ 2 := hc.pow 2
  exact ContinuousOn.div (f := fun _ : ℝ => (1 : ℂ)) continuousOn_const hc2.continuousOn
    fun x hx => pow_ne_zero 2 (feynDen_ne_zero hA hB hx)

/-- **[P0.F1] Two-denominator Feynman parametrization** (Peskin–Schroeder (A.40)). For complex
`A, B` with positive real part, `x ↦ 1/(x A + (1 − x) B)²` is Lebesgue integrable on `[0, 1]` and
`∫₀¹ dx 1/(x A + (1 − x) B)² = 1/(A B)`. -/
theorem feynman_two {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) :
    IntegrableOn (fun x : ℝ => 1 / ((x : ℂ) * A + (1 - (x : ℂ)) * B) ^ 2) (Icc 0 1) ∧
    ∫ x in Icc (0 : ℝ) 1, 1 / ((x : ℂ) * A + (1 - (x : ℂ)) * B) ^ 2 = 1 / (A * B) := by
  have hc := continuousOn_feynIntegrand hA hB
  refine ⟨hc.integrableOn_compact isCompact_Icc, ?_⟩
  have hB0 : B ≠ 0 := fun h => by rw [h, zero_re] at hB; exact lt_irrefl _ hB
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ x in (0 : ℝ)..1, 1 / feynDen A B x ^ 2 = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (x : ℂ) / (B * feynDen A B x))
    (fun x hx => hasDerivAt_feynPrim hA hB (by rwa [uIcc_of_le zero_le_one] at hx))
    ((hc.mono (uIcc_of_le zero_le_one).subset).intervalIntegrable)]
  simp only [feynDen]
  push_cast
  simp [mul_comm]

end DISFact.DR
