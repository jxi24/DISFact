import Mathlib

/-!
# First coupling correction by coefficient matching

At fixed regulator and scale ratio the coefficients are complex numbers.
Only the indicated coefficients of the polynomial identities are required.
In particular, no equality between truncated polynomials at higher orders is assumed.
-/

namespace DISFact.CouplingExpansion

open Polynomial

/-- **[H2.d5]** The linear coefficient of the coupling renormalization
factor follows from the linear part of the squared vertex relation. -/
theorem first_Za (Z₁ Z₂ Z₃ Za : ℂ[X])
    (h₁ : Z₁.coeff 0 = 1) (h₂ : Z₂.coeff 0 = 1) (h₃ : Z₃.coeff 0 = 1)
    (ha : Za.coeff 0 = 1)
    (h : (Za * Z₂ ^ 2 * Z₃).coeff 1 = (Z₁ ^ 2).coeff 1) :
    Za.coeff 1 = 2 * Z₁.coeff 1 - 2 * Z₂.coeff 1 - Z₃.coeff 1 := by
  simp only [pow_two, mul_coeff_one, mul_coeff_zero, h₁, h₂, h₃, ha] at h
  linear_combination h

/-- **[H2.d5]** Only the first coefficient of a polynomial with vanishing
constant contributes to the quadratic coefficient of its square. -/
theorem square_coeff_two (A : ℂ[X]) (hA : A.coeff 0 = 0) :
    (A ^ 2).coeff 2 = A.coeff 1 ^ 2 := by
  rw [pow_two, coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change A.coeff 0 * A.coeff 2 + A.coeff 1 * A.coeff 1 + A.coeff 2 * A.coeff 0 = _
  simp [hA, pow_two]

/-- **[H2.d5]** Match the two lowest positive powers in the bare coupling
relation with quadratic truncation G(u) = u + z u². The factor r is arbitrary,
so matching needs no division by the scale factor or the coupling correction. -/
theorem offDiagonal_of_matching (A : ℂ[X]) (r z : ℂ) (hA : A.coeff 0 = 0)
    (h₁ : (A + C z * A ^ 2).coeff 1 = (C r * (X + C z * X ^ 2)).coeff 1)
    (h₂ : (A + C z * A ^ 2).coeff 2 = (C r * (X + C z * X ^ 2)).coeff 2) :
    A.coeff 2 = z * r * (1 - r) := by
  have hlin : A.coeff 1 = r := by
    simpa [coeff_C_mul, pow_two, mul_coeff_one, hA, coeff_X] using h₁
  have hquad : A.coeff 2 + z * r ^ 2 = r * z := by
    simpa [coeff_C_mul, square_coeff_two A hA, hlin, coeff_X_pow, coeff_X] using h₂
  linear_combination hquad

end DISFact.CouplingExpansion
