import DISFact.Renorm.CouplingQQG

namespace DISFact.CouplingExpansion

open PowerSeries

/-- **[H2.d5]** The squared QQG relation gives the coupling series without
a choice of square root. V, Q and D denote Z₁F, Z₂ and Z₃ for a fixed flavor. -/
noncomputable def qqgZa (V Q D : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  V ^ 2 * (Q ^ 2 * D)⁻¹

/-- **[H2.d5]** For normalized field factors the quotient is the unique
solution of the squared vertex equation at every order. -/
theorem eq_qqgZa_iff (V Q D Z : ℂ⟦X⟧) (hQ : constantCoeff Q = 1)
    (hD : constantCoeff D = 1) :
    Z = qqgZa V Q D ↔ Z * (Q ^ 2 * D) = V ^ 2 := by
  unfold qqgZa
  exact eq_mul_inv_iff_mul_eq (by simp [hQ, hD])

/-- **[H2.d5]** A normalized vertex and fields give a normalized coupling factor. -/
theorem qqgZa_constant (V Q D : ℂ⟦X⟧) (hV : constantCoeff V = 1)
    (hQ : constantCoeff Q = 1) (hD : constantCoeff D = 1) :
    constantCoeff (qqgZa V Q D) = 1 := by
  simp [qqgZa, hV, hQ, hD]

/-- **[H2.d5]** Linear term of a product of two normalized series. -/
theorem linear_product (P R : ℂ⟦X⟧) (hP : constantCoeff P = 1)
    (hR : constantCoeff R = 1) :
    coeff 1 (P * R) = coeff 1 P + coeff 1 R := by
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change coeff 0 P * coeff 1 R + coeff 1 P * coeff 0 R = _
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    hP, hR, one_mul, mul_one, add_comm]

/-- **[H2.d5]** Higher terms of the vertex and field series have no effect
on the coefficient needed at two loops. -/
theorem qqgZa_linear (V Q D : ℂ⟦X⟧) (hV : constantCoeff V = 1)
    (hQ : constantCoeff Q = 1) (hD : constantCoeff D = 1) :
    coeff 1 (qqgZa V Q D) = 2 * coeff 1 V - 2 * coeff 1 Q - coeff 1 D := by
  have h := congrArg (coeff 1)
    ((eq_qqgZa_iff V Q D _ hQ hD).mp (Eq.refl (qqgZa V Q D)))
  rw [linear_product _ _ (qqgZa_constant V Q D hV hQ hD) (by simp [hQ, hD]),
    linear_product _ _ (by simp [hQ]) hD, pow_two, pow_two,
    linear_product Q Q hQ hQ, linear_product V V hV hV] at h
  linear_combination h

/-- **[H2.d5]** Any truncation retaining the linear term gives the same
first off-diagonal result, for every coupling power j. -/
theorem qqgZa_matched_next (V Q D : ℂ⟦X⟧) (hV : constantCoeff V = 1)
    (hQ : constantCoeff Q = 1) (hD : constantCoeff D = 1)
    (n : ℕ) (hn : 1 < n) (r : ℂ) (j : ℕ) :
    matchedCoeff (trunc n (qqgZa V Q D)) r j 1 =
      j * (2 * coeff 1 V - 2 * coeff 1 Q - coeff 1 D) * r ^ j * (1 - r) := by
  have h0 : (trunc n (qqgZa V Q D)).coeff 0 = 1 := by
    rw [coeff_trunc, ite_eq_left (by omega), coeff_zero_eq_constantCoeff_apply,
      qqgZa_constant V Q D hV hQ hD]
  rw [matchedCoeff_next _ r h0, linear_coeff_pow _ h0, coeff_trunc, ite_eq_left hn,
    qqgZa_linear V Q D hV hQ hD]

end DISFact.CouplingExpansion
