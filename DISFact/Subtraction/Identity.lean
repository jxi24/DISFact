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
    subtractionTerm T Γ R = T R (beforeRegion T Γ R) := by
  rw [subtractionTerm, WellFounded.fix_eq, beforeRegion, ← subtractionTerm]
  congr 2
  exact Finset.sum_attach _ (fun R' => subtractionTerm T Γ R')

/-- **[P2.2] (TODO) Local form of the remainder** near a region `R`:
`Γ − ∑ C = (1 − T_R)(Γ − ∑_{R'<R} C_{R'}) − ∑_{R' ≰ R} C_{R'}`. This is the form used in P3:
the first term is small near `R` by H5, the others by the nesting estimates. -/
theorem remainder_eq_local (T : ι → M →+ M) (Γ : M) (R : ι) :
    open Classical in
    remainder T Γ =
      (beforeRegion T Γ R - T R (beforeRegion T Γ R)) -
        ∑ R' ∈ univ.filter (fun R' => ¬ R' ≤ R), subtractionTerm T Γ R' := by
  classical
  have hsplit : ∑ R', subtractionTerm T Γ R' =
      ∑ R' ∈ univ.filter (· < R), subtractionTerm T Γ R' + subtractionTerm T Γ R +
        ∑ R' ∈ univ.filter (fun R' => ¬ R' ≤ R), subtractionTerm T Γ R' := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ≤ R)]
    congr 1
    rw [show univ.filter (· ≤ R) = insert R (univ.filter (· < R)) by
      ext R'; simp [le_iff_lt_or_eq, or_comm]]
    rw [Finset.sum_insert (by simp), add_comm]
  rw [remainder, hsplit, ← subtractionTerm_eq, beforeRegion]
  abel

/-- **[P2.d4] Strict chains ending at `R`**, as lists `R₁ < R₂ < ⋯ < R_k = R`. -/
def chainsTo (R : ι) : Set (List ι) :=
  {l | l.IsChain (· < ·) ∧ l.getLast? = some R}

omit [Fintype ι] in
/-- **[P2.3] (TODO)** There are finitely many strict chains ending at `R`. -/
theorem chainsTo_finite [Finite ι] (R : ι) : (chainsTo R).Finite := by
  have := Fintype.ofFinite ι
  refine (List.finite_length_le (α := ι) (n := Fintype.card ι)).subset fun l hl => ?_
  exact List.Nodup.length_le_card (hl.1.pairwise.imp ne_of_lt)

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
    remainder T Γ = (List.finRange n).foldl (fun x R => x - T R x) Γ := by
  classical
  have key : ∀ k ≤ n, Γ - ∑ j ∈ univ.filter (fun j : Fin n => j.val < k), subtractionTerm T Γ j =
      ((List.finRange n).take k).foldl (fun x R => x - T R x) Γ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < n := hk
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk'), List.getElem_finRange,
        Option.toList, List.foldl_append,
        ← ih hk'.le]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [show univ.filter (fun j : Fin n => j.val < k + 1) =
          insert ⟨k, hk'⟩ (univ.filter (fun j : Fin n => j.val < k)) by
        ext j; simp [Fin.ext_iff]; omega,
        Finset.sum_insert (by simp), subtractionTerm_eq, beforeRegion]
      simp only [Finset.sum_filter, Fin.lt_def, Fin.cast_mk]
      abel
  rw [remainder, ← List.take_length (l := List.finRange n), ← key _ (by simp)]
  congr 2
  ext j; simp

/-- **[P2.6] (TODO) Exactness for exact approximators.** If every `T_R` is the identity on the
relevant terms (`T R x = x` for all `x`), the remainder vanishes as soon as there is a region
below every other (a minimum). Sanity check on the recursion. -/
theorem remainder_eq_zero_of_id (Γ : M) (R₀ : ι) (hmin : ∀ R, R₀ ≤ R) :
    remainder (fun _ : ι => AddMonoidHom.id M) Γ = 0 := by
  classical
  have key : ∀ R, subtractionTerm (fun _ : ι => AddMonoidHom.id M) Γ R =
      if R = R₀ then Γ else 0 := by
    intro R
    induction R using (wellFounded_lt (α := ι)).induction with
    | _ R ih =>
      rw [subtractionTerm_eq, beforeRegion, AddMonoidHom.id_apply]
      by_cases hR : R = R₀
      · subst hR
        have : univ.filter (· < R) = ∅ := by
          ext R'; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun h => (h.trans_le (hmin R')).false
        simp [this]
      · have hlt : R₀ < R := lt_of_le_of_ne (hmin R) (Ne.symm hR)
        rw [Finset.sum_congr rfl (fun R' hR' => ih R' (mem_filter.mp hR').2), Finset.sum_ite_eq']
        simp [hlt, hR]
  rw [remainder, Finset.sum_congr rfl (fun R _ => key R)]
  simp

end DISFact.Subtraction
