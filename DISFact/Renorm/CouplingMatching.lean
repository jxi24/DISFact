import Mathlib

/-!
# Matching a finite truncation of the coupling series

Write G(X) = X Z(X) with Z(0) = 1. For a solution A of G(A) = r G(X)
with zero constant term, compare degree j+d of G(A)^j and r^j G(X)^j.
Only powers A^j through A^(j+d) contribute. The coefficient of A^j is one,
so the equation determines its degree j+d coefficient from smaller gaps.
-/

namespace DISFact.CouplingExpansion

open Polynomial

variable (Z : ℂ[X]) (r : ℂ)

/-- **[H2.d5]** Solve for the coefficients of powers of the rescaled
coupling by recursion on the gap d between the requested degree and j.
Z is the input truncation of the normalized coupling factor Z_a. -/
noncomputable def matchedCoeff (j d : ℕ) : ℂ :=
  r ^ j * (Z ^ j).coeff d -
    ∑ k : Fin d, (Z ^ j).coeff (k.val + 1) *
      matchedCoeff (j + (k.val + 1)) (d - (k.val + 1))
termination_by d
decreasing_by omega

/-- **[H2.d5]** Every solution of the normalized triangular equations agrees
with the recursion at every gap, without a nonzero assumption on r. -/
theorem matchedCoeff_unique (P : ℕ → ℕ → ℂ)
    (h : ∀ j d, P j d + (∑ k : Fin d, (Z ^ j).coeff (k.val + 1) *
      P (j + (k.val + 1)) (d - (k.val + 1))) = r ^ j * (Z ^ j).coeff d)
    (j d : ℕ) : P j d = matchedCoeff Z r j d := by
  induction d using Nat.strongRecOn generalizing j with
  | ind d ih =>
    rw [matchedCoeff, ← h j d]
    have he : (∑ k : Fin d, (Z ^ j).coeff (k.val + 1) *
        P (j + (k.val + 1)) (d - (k.val + 1))) =
        ∑ k : Fin d, (Z ^ j).coeff (k.val + 1) *
        matchedCoeff Z r (j + (k.val + 1)) (d - (k.val + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih (d - (k.val + 1)) (by omega)]
    rw [he, add_sub_cancel_right]

/-- **[H2.d5]** The diagonal agrees with the leading scale factor at every power. -/
theorem matchedCoeff_diag (hZ : Z.coeff 0 = 1) (j : ℕ) :
    matchedCoeff Z r j 0 = r ^ j := by
  have hc : (Z ^ j).coeff 0 = 1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_coeff_zero, ih, hZ, one_mul]
  rw [matchedCoeff]
  simp [hc]

/-- **[H2.d5]** The first off-diagonal entry for arbitrary power j requires
only the linear coefficient of Z^j. -/
theorem matchedCoeff_next (hZ : Z.coeff 0 = 1) (j : ℕ) :
    matchedCoeff Z r j 1 = (Z ^ j).coeff 1 * r ^ j * (1 - r) := by
  rw [matchedCoeff, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, Nat.sub_self, matchedCoeff_diag Z r hZ, pow_succ]
  ring

end DISFact.CouplingExpansion
