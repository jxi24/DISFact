import Mathlib

/-!
# Chapter 7 — Subtractions: the subtraction identity (P2), abstractly

Pure combinatorics over a finite partially ordered set `ι` of regions and an arbitrary family of
additive maps `T R : M →+ M` (the approximators) on an additive group `M` (the integrands).
The subtraction terms are defined by the recursion of Collins (2011) §10.8:
`C_R Γ = T_R (Γ − ∑_{R' < R} C_{R'} Γ)`.
Nothing here depends on the graph chapter; `Subtraction.Remainder` specializes it.
-/

namespace DISFact.Subtraction

open Finset

variable {ι M : Type*} [PartialOrder ι] [Fintype ι] [AddCommGroup M]

/-- **[P2.d1] Subtraction terms** `C_R Γ = T_R(Γ − ∑_{R' < R} C_{R'} Γ)`, by well-founded
recursion on the finite poset. -/
noncomputable def subtractionTerm (T : ι → M →+ M) (Γ : M) : ι → M :=
  open Classical in
  (wellFounded_lt (α := ι)).fix fun R rec =>
    T R (Γ - ∑ R' ∈ (univ.filter (· < R)).attach, rec R'.1 (mem_filter.mp R'.2).2)

/-- **[P2.d2]** What is left before `R` is subtracted: `Γ − ∑_{R' < R} C_{R'} Γ`. -/
noncomputable def beforeRegion (T : ι → M →+ M) (Γ : M) (R : ι) : M :=
  open Classical in
  Γ - ∑ R' ∈ univ.filter (· < R), subtractionTerm T Γ R'

/-- **[P2.d3] Remainder** `Γ − ∑_R C_R Γ`. -/
noncomputable def remainder (T : ι → M →+ M) (Γ : M) : M :=
  Γ - ∑ R, subtractionTerm T Γ R

/-- **[P2.1] (TODO) Unfolding the recursion:** `C_R Γ = T_R(Γ − ∑_{R' < R} C_{R'} Γ)`. -/
theorem subtractionTerm_eq (T : ι → M →+ M) (Γ : M) (R : ι) :
    subtractionTerm T Γ R = T R (beforeRegion T Γ R) := by sorry

/-- **[P2.2] (TODO) Local form of the remainder** near a region `R`:
`Γ − ∑ C = (1 − T_R)(Γ − ∑_{R'<R} C_{R'}) − ∑_{R' ≰ R} C_{R'}`. This is the form used in P3:
the first term is small near `R` by H5, the others by the nesting estimates. -/
theorem remainder_eq_local (T : ι → M →+ M) (Γ : M) (R : ι) :
    open Classical in
    remainder T Γ =
      (beforeRegion T Γ R - T R (beforeRegion T Γ R)) -
        ∑ R' ∈ univ.filter (fun R' => ¬ R' ≤ R), subtractionTerm T Γ R' := by sorry

/-- **[P2.d4] Strict chains ending at `R`**, as lists `R₁ < R₂ < ⋯ < R_k = R`. -/
def chainsTo (R : ι) : Set (List ι) :=
  {l | l.IsChain (· < ·) ∧ l.getLast? = some R}

omit [Fintype ι] in
/-- **[P2.3] (TODO)** There are finitely many strict chains ending at `R`. -/
theorem chainsTo_finite [Finite ι] (R : ι) : (chainsTo R).Finite := by sorry

/-- **[P2.d5]** Apply the approximators of a chain in order: `T_{R_k} ⋯ T_{R_1} Γ`. -/
def applyChain (T : ι → M →+ M) (l : List ι) (Γ : M) : M :=
  l.foldl (fun x R => T R x) Γ

/-- **[P2.4] (TODO) Chain (forest) expansion of the subtraction terms:**
`C_R Γ = ∑_{R₁ < ⋯ < R_k = R} (−1)^{k+1} T_{R_k} ⋯ T_{R_1} Γ`. -/
theorem subtractionTerm_eq_chainSum (T : ι → M →+ M) (Γ : M) (R : ι) :
    subtractionTerm T Γ R =
      ∑ l ∈ (chainsTo_finite R).toFinset, (-1 : ℤ) ^ (l.length + 1) • applyChain T l Γ := by
  sorry

/-- **[P2.5] (TODO) Product form on a chain.** If the regions are totally ordered,
`Γ − ∑_R C_R Γ = (1 − T_{R_n}) ⋯ (1 − T_{R_1}) Γ` (regions applied in increasing order). -/
theorem remainder_eq_prod_of_linear (n : ℕ) (T : Fin n → M →+ M) (Γ : M) :
    remainder T Γ = (List.finRange n).foldl (fun x R => x - T R x) Γ := by sorry

/-- **[P2.6] (TODO) Exactness for exact approximators.** If every `T_R` is the identity on the
relevant terms (`T R x = x` for all `x`), the remainder vanishes as soon as there is a region
below every other (a minimum). Sanity check on the recursion. -/
theorem remainder_eq_zero_of_id (Γ : M) (R₀ : ι) (hmin : ∀ R, R₀ ≤ R) :
    remainder (fun _ : ι => AddMonoidHom.id M) Γ = 0 := by sorry

end DISFact.Subtraction
