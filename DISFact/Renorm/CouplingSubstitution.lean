import DISFact.Renorm.CouplingComposition

namespace DISFact.CouplingExpansion

open Polynomial

/-- **[H2.d5]** Matching the bare coupling modulo X^(N+1) also matches
each power through degree N. No equality beyond the truncation is required. -/
theorem coeff_matching_power (Z A : ℂ[X]) (r : ℂ) {N : ℕ}
    (h : X ^ (N + 1) ∣ Z.comp A * A - C r * (Z * X))
    (j d : ℕ) (hjd : j + d ≤ N) :
    ((Z ^ j).comp A * A ^ j).coeff (j + d) = r ^ j * (Z ^ j).coeff d := by
  have hp := dvd_trans h (sub_dvd_pow_sub_pow _ _ j)
  have he := X_pow_dvd_iff.mp hp (j + d) (by omega)
  rw [coeff_sub, sub_eq_zero, mul_pow, mul_pow, mul_pow, ← C_pow,
    coeff_C_mul, Nat.add_comm j d, coeff_mul_X_pow] at he
  rw [pow_comp, Nat.add_comm j d]
  exact he

/-- **[H2.d5]** For any polynomial satisfying the scale-change equation
to the requested order, the power coefficients are exactly those computed
by the gap recursion. The induction preserves total degree j+d. -/
theorem coeff_pow_eq_matchedCoeff (Z A : ℂ[X]) (r : ℂ) {N : ℕ}
    (hZ : Z.coeff 0 = 1) (hA : A.coeff 0 = 0)
    (h : X ^ (N + 1) ∣ Z.comp A * A - C r * (Z * X))
    (j d : ℕ) (hjd : j + d ≤ N) :
    (A ^ j).coeff (j + d) = matchedCoeff Z r j d := by
  have hc (m : ℕ) : (Z ^ m).coeff 0 = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_coeff_zero, ih, hZ, one_mul]
  induction d using Nat.strongRecOn generalizing j with
  | ind d ih =>
    have he := coeff_matching_power Z A r h j d hjd
    rw [coeff_comp_mul_pow _ _ hA, Finset.sum_range_succ',
      ← Fin.sum_univ_eq_sum_range, hc, one_mul, Nat.add_zero] at he
    rw [matchedCoeff, ← he]
    have hs : (∑ k : Fin d, (Z ^ j).coeff (k.val + 1) *
        (A ^ (j + (k.val + 1))).coeff (j + d)) =
        ∑ k : Fin d, (Z ^ j).coeff (k.val + 1) *
          matchedCoeff Z r (j + (k.val + 1)) (d - (k.val + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := ih (d - (k.val + 1)) (by omega) (j + (k.val + 1)) (by omega)
      rw [show j + (k.val + 1) + (d - (k.val + 1)) = j + d by omega] at hk
      rw [hk]
    rw [hs, add_sub_cancel_left]

/-- **[H2.d5]** A normalized coupling factor admits a solution to every
finite matching problem. Subtracting the current error corrects one more
degree because the linear term of the bare coupling map is the identity. -/
theorem exists_matching_truncation (Z : ℂ[X]) (r : ℂ)
    (hZ : Z.coeff 0 = 1) (N : ℕ) :
    ∃ A : ℂ[X], A.coeff 0 = 0 ∧ X ^ (N + 1) ∣ Z.comp A * A - C r * (Z * X) := by
  let T := C r * (Z * X)
  have ht : T.coeff 0 = 0 := by simp [T, mul_coeff_zero]
  change ∃ A : ℂ[X], A.coeff 0 = 0 ∧ X ^ (N + 1) ∣ Z.comp A * A - T
  induction N with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [pow_one, X_dvd_iff, coeff_sub, mul_zero]
    simp [ht]
  | succ n ih =>
    obtain ⟨A, hA, h⟩ := ih
    let B := A - (Z.comp A * A - T)
    have hB : B.coeff 0 = 0 := by simp [B, mul_coeff_zero, hA, ht]
    refine ⟨B, hB, ?_⟩
    have hdiff : X ^ (n + 1) ∣ A - B := by simpa [B] using h
    have hcomp : X ^ (n + 1) ∣ Z.comp A - Z.comp B := by
      apply dvd_trans hdiff
      have hd := sub_dvd_eval_sub A B (Z.map C)
      rw [eval_map, eval_map] at hd
      exact hd
    have hlin : X ∣ 1 - Z.comp B := by
      rw [X_dvd_iff, coeff_sub, coeff_zero_eq_eval_zero (Z.comp B), eval_comp,
        ← coeff_zero_eq_eval_zero B, hB, ← coeff_zero_eq_eval_zero Z, hZ]
      simp
    rw [show Z.comp B * B - T = (A - B) * (1 - Z.comp B) -
        (Z.comp A - Z.comp B) * A by unfold B; ring, pow_succ]
    exact dvd_sub (mul_dvd_mul hdiff hlin) (mul_dvd_mul hcomp (X_dvd_iff.mpr hA))

/-- **[H2.d5]** Computing a coefficient with gap d uses the input series
only through degree d, independently of the power j. -/
theorem matchedCoeff_congr (Z W : ℂ[X]) (r : ℂ) (j d : ℕ)
    (h : ∀ k ≤ d, Z.coeff k = W.coeff k) :
    matchedCoeff Z r j d = matchedCoeff W r j d := by
  induction d using Nat.strongRecOn generalizing j with
  | ind d ih =>
    have hd : X ^ (d + 1) ∣ Z - W := by
      apply X_pow_dvd_iff.mpr
      intro k hk
      rw [coeff_sub, h k (by omega), sub_self]
    have hp (k : ℕ) (hk : k ≤ d) : (Z ^ j).coeff k = (W ^ j).coeff k := by
      have he := X_pow_dvd_iff.mp (dvd_trans hd (sub_dvd_pow_sub_pow Z W j)) k (by omega)
      rwa [coeff_sub, sub_eq_zero] at he
    conv_lhs => rw [matchedCoeff, hp d le_rfl]
    conv_rhs => rw [matchedCoeff]
    refine congrArg (fun u => r ^ j * (W ^ j).coeff d - u) (Finset.sum_congr rfl ?_)
    intro k _
    rw [hp (k.val + 1) (by omega), ih (d - (k.val + 1)) (by omega) _
      (fun n hn => h n (by omega))]

/-- **[H2.d5]** Higher truncations of the same formal Z factor give the
same matching result once the gap is covered. -/
theorem matchedCoeff_trunc_stable (Z : PowerSeries ℂ) (r : ℂ) (j d n : ℕ)
    (hn : d < n) :
    matchedCoeff (PowerSeries.trunc n Z) r j d =
      matchedCoeff (PowerSeries.trunc (d + 1) Z) r j d := by
  apply matchedCoeff_congr
  intro k hk
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
    ite_eq_left (show k < n by omega), ite_eq_left (show k < d + 1 by omega)]

/-- **[H2.d5]** One polynomial solution realizes the prescribed coefficients
of every coupling power through a common order N. Only the first m−j
corrections of the normalized input series enter at degree m ≥ j. -/
theorem exists_matching_powers (Z : PowerSeries ℂ) (r : ℂ)
    (hZ : PowerSeries.constantCoeff Z = 1) (N : ℕ) :
    ∃ A : ℂ[X], A.coeff 0 = 0 ∧
      X ^ (N + 1) ∣ (PowerSeries.trunc (N + 1) Z).comp A * A -
        C r * (PowerSeries.trunc (N + 1) Z * X) ∧
      ∀ j m : ℕ, m ≤ N → (A ^ j).coeff m =
        if j ≤ m then matchedCoeff (PowerSeries.trunc (m - j + 1) Z) r j (m - j)
        else 0 := by
  have hc : (PowerSeries.trunc (N + 1) Z).coeff 0 = 1 := by
    rw [PowerSeries.coeff_trunc, ite_eq_left (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ]
  obtain ⟨A, hA, h⟩ := exists_matching_truncation _ r hc N
  refine ⟨A, hA, h, ?_⟩
  intro j m hm
  split
  · have he := coeff_pow_eq_matchedCoeff _ A r hc hA h j (m - j) (by omega)
    rw [show j + (m - j) = m by omega] at he
    exact he.trans (matchedCoeff_trunc_stable Z r j (m - j) (N + 1) (by omega))
  · exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hA) j) m (by omega)

end DISFact.CouplingExpansion
