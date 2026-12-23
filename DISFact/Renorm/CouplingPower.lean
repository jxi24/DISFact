import DISFact.Renorm.CouplingSubstitution

namespace DISFact.CouplingExpansion

open Polynomial

variable (Z : PowerSeries ℂ) (r : ℂ)

/-- **[H2.d5]** Degree m of the j-th power of the coupling after changing
scale by the factor r in the bare relation. Only the first m−j corrections
to the normalized coupling renormalization factor are required. -/
noncomputable def scalePower (j m : ℕ) : ℂ :=
  if j ≤ m then matchedCoeff (PowerSeries.trunc (m - j + 1) Z) r j (m - j)
  else 0

/-- **[H2.d5]** All the scale coefficients through degree N come from
the powers of a single polynomial satisfying the truncated bare relation. -/
theorem exists_scalePower_matching (hZ : PowerSeries.constantCoeff Z = 1) (N : ℕ) :
    ∃ A : ℂ[X], A.coeff 0 = 0 ∧
      X ^ (N + 1) ∣ (PowerSeries.trunc (N + 1) Z).comp A * A -
        C r * (PowerSeries.trunc (N + 1) Z * X) ∧
      ∀ j m : ℕ, m ≤ N → (A ^ j).coeff m = scalePower Z r j m :=
  exists_matching_powers Z r hZ N

/-- **[H2.d5]** The leading coefficient is the j-th power of the bare
scale factor, including the constant term at j = 0. -/
theorem scalePower_diag (hZ : PowerSeries.constantCoeff Z = 1) (j : ℕ) :
    scalePower Z r j j = r ^ j := by
  rw [scalePower, ite_eq_left (by omega), Nat.sub_self]
  apply matchedCoeff_diag
  rw [PowerSeries.coeff_trunc, ite_eq_left (by omega),
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ]

/-- **[H2.d5]** The zeroth power has no positive-degree coefficients. -/
theorem scalePower_zero_of_pos (hZ : PowerSeries.constantCoeff Z = 1)
    {m : ℕ} (hm : 0 < m) : scalePower Z r 0 m = 0 := by
  obtain ⟨A, _, _, h⟩ := exists_scalePower_matching Z r hZ m
  rw [← h 0 m (by omega), pow_zero, coeff_one, ite_eq_right (by omega)]

/-- **[H2.d5]** A change of scale cannot lower the degree of a coupling power. -/
theorem scalePower_of_lt {j m : ℕ} (h : m < j) : scalePower Z r j m = 0 := by
  rw [scalePower, ite_eq_right (by omega)]

/-- **[H2.d5]** The first off-diagonal scale coefficient uses only the
linear term of the normalized coupling renormalization factor. -/
theorem scalePower_one_two (hZ : PowerSeries.constantCoeff Z = 1) :
    scalePower Z r 1 2 = PowerSeries.coeff 1 Z * r * (1 - r) := by
  have h0 : (PowerSeries.trunc 2 Z).coeff 0 = 1 := by
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ]
  change matchedCoeff (PowerSeries.trunc 2 Z) r 1 1 = _
  rw [matchedCoeff_next _ r h0, pow_one, pow_one,
    PowerSeries.coeff_trunc, ite_eq_left (by omega)]

/-- **[H2.d5]** A scale factor of one acts identically at every order.
The polynomial X itself solves the matching equation to every precision. -/
theorem scalePower_one (hZ : PowerSeries.constantCoeff Z = 1) (j m : ℕ) :
    scalePower Z 1 j m = if m = j then 1 else 0 := by
  by_cases h : j ≤ m
  · let P := PowerSeries.trunc (m - j + 1) Z
    have hc : P.coeff 0 = 1 := by
      unfold P
      rw [PowerSeries.coeff_trunc, ite_eq_left (by omega),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ]
    have he := coeff_pow_eq_matchedCoeff P X 1 (N := m) hc (by simp)
      (by simp) j (m - j) (by omega)
    rw [Nat.add_sub_of_le h, coeff_X_pow] at he
    rw [scalePower, ite_eq_left h]
    exact he.symm
  · rw [scalePower_of_lt _ _ (show m < j by omega), ite_eq_right (by omega)]

end DISFact.CouplingExpansion
