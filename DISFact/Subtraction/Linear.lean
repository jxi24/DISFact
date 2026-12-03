import DISFact.Subtraction.Identity

/-!
# Chapter 7 — Subtractions: values of the subtraction terms under a linear functional

Abstract groundwork for the one-loop subtraction identity claimed in the docstring of [P4.d1]:
for any additive "value" map `V : M →+ N` (the dim-reg value of an integrand, once it exists, see
`NOTES/blockers.md` B18), the values of the subtraction terms and of the remainder add up to the
value of the graph. Adding counterterm contributions that sum to zero over the regions (the
MS-bar PDF counterterms, Collins (2011) §10.1.4) does not change this. Nothing here depends on the
graph chapter.
-/

namespace DISFact.Subtraction

open Finset

variable {ι M N : Type*} [PartialOrder ι] [Fintype ι] [AddCommGroup M] [AddCommGroup N]

/-- **[I.1] Values of the subtraction terms and the remainder add up to the value of the graph:**
for every additive map `V`, `∑_R V(C_R Γ) + V(Γ − ∑_R C_R Γ) = V(Γ)`. -/
theorem sum_map_subtractionTerm_add_map_remainder (T : ι → M →+ M) (Γ : M) (V : M →+ N) :
    ∑ R, V (subtractionTerm T Γ R) + V (remainder T Γ) = V Γ := by
  rw [remainder, map_sub, map_sum]
  abel

/-- **[I.2] Counterterms that cancel over the regions drop out:** if the value of each region
term is `V(C_R Γ) + c_R` with `∑_R c_R = 0`, then
`∑_R (V(C_R Γ) + c_R) + V(Γ − ∑_R C_R Γ) = V(Γ)`. -/
theorem sum_map_subtractionTerm_add_ct_add_map_remainder (T : ι → M →+ M) (Γ : M)
    (V : M →+ N) (c : ι → N) (hc : ∑ R, c R = 0) :
    ∑ R, (V (subtractionTerm T Γ R) + c R) + V (remainder T Γ) = V Γ := by
  rw [sum_add_distrib, hc, add_zero]
  exact sum_map_subtractionTerm_add_map_remainder T Γ V

/-- **[I.3] Region values through an evaluation map** (option S1 of `NOTES/blockers.md` B18): if
the subtraction is done on structured expressions `M` and evaluated to integrands by an additive
map `e : M →+ N`, the evaluated remainder is the evaluated graph minus the evaluated region
terms. -/
theorem map_remainder_eq (T : ι → M →+ M) (Γ : M) (e : M →+ N) :
    e (remainder T Γ) = e Γ - ∑ R, e (subtractionTerm T Γ R) := by
  rw [remainder, map_sub, map_sum]

end DISFact.Subtraction
