import DISFact.Renorm.CouplingMatching

namespace DISFact.CouplingExpansion

open Polynomial

/-- **[H2.d5]** If the substituted coupling has zero constant term, then
at degree j + d the product of its j-th power and the substituted kernel
only sees kernel coefficients through d. No degree bound on Z is needed. -/
theorem coeff_comp_mul_pow (Z A : ℂ[X]) (hA : A.coeff 0 = 0) (j d : ℕ) :
    ((Z.comp A) * A ^ j).coeff (j + d) =
      ∑ k ∈ Finset.range (d + 1), Z.coeff k * (A ^ (j + k)).coeff (j + d) := by
  have hexpand : Z.comp A = ∑ k ∈ Z.support ∪ Finset.range (d + 1),
      C (Z.coeff k) * A ^ k := by
    rw [comp_eq_sum_left]
    exact sum_eq_of_subset (fun k z => C z * A ^ k) (by simp) Finset.subset_union_left
  rw [hexpand, Finset.sum_mul, finsetSum_coeff]
  have hterm (k : ℕ) :
      (C (Z.coeff k) * A ^ k * A ^ j).coeff (j + d) =
        Z.coeff k * (A ^ (j + k)).coeff (j + d) := by
    rw [mul_assoc, ← pow_add, Nat.add_comm k j, coeff_C_mul]
  simp_rw [hterm]
  symm
  refine Finset.sum_subset Finset.subset_union_right ?_
  intro k _ hk
  rw [Finset.mem_range] at hk
  have hdvd := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hA) (j + k)
  rw [X_pow_dvd_iff.mp hdvd (j + d) (by omega), mul_zero]

end DISFact.CouplingExpansion
