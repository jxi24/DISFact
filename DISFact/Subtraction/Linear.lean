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

/-- **[I.5] Region terms with and without an extra approximator part differ inside an invariant
subgroup:** if every `T R` maps the subgroup `S` into itself and every `K R` maps into `S`, then
the subtraction terms built with `T` and with `T + K` differ by an element of `S`. Used with `S`
the PDF-counterterm terms and `K` the renormalization of the collinear factor (Collins (2011)
§10.1.4; [P4.d1.1]). -/
theorem subtractionTerm_sub_add_mem (T K : ι → M →+ M) (S : AddSubgroup M)
    (hT : ∀ R x, x ∈ S → T R x ∈ S) (hK : ∀ R x, K R x ∈ S) (Γ : M) (R : ι) :
    subtractionTerm T Γ R - subtractionTerm (fun R => T R + K R) Γ R ∈ S := by
  classical
  induction R using (wellFounded_lt (α := ι)).induction with
  | _ R ih =>
  rw [subtractionTerm_eq T Γ R, subtractionTerm_eq (fun R => T R + K R) Γ R, beforeRegion,
    beforeRegion]
  have hd : (∑ R' ∈ univ.filter (· < R), subtractionTerm (fun R => T R + K R) Γ R') -
      ∑ R' ∈ univ.filter (· < R), subtractionTerm T Γ R' ∈ S := by
    rw [← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun R' hR' => ?_
    have := ih R' (Finset.mem_filter.mp hR').2
    rw [← neg_sub]
    exact S.neg_mem this
  have key : T R (Γ - ∑ R' ∈ univ.filter (· < R), subtractionTerm T Γ R') -
      (T R + K R) (Γ - ∑ R' ∈ univ.filter (· < R), subtractionTerm (fun R => T R + K R) Γ R') =
      T R ((∑ R' ∈ univ.filter (· < R), subtractionTerm (fun R => T R + K R) Γ R') -
        ∑ R' ∈ univ.filter (· < R), subtractionTerm T Γ R') -
      K R (Γ - ∑ R' ∈ univ.filter (· < R), subtractionTerm (fun R => T R + K R) Γ R') := by
    simp only [AddMonoidHom.add_apply, map_sub]
    abel
  rw [key]
  exact S.sub_mem (hT R _ hd) (hK R _)

end DISFact.Subtraction
