import Mathlib

/-!
# Chapter 7 — Subtractions: the subtraction identity (P2), abstractly

Pure combinatorics over a finite partially ordered set `ι` of regions and an arbitrary family of
additive maps `T R : M →+ M` (the approximators) on an additive group `M` (the integrands).
The subtraction terms are defined by the recursion of Collins (2011) §10.1.4, (10.3) and (10.4):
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

/-- **[P2.1] Unfolding the recursion:** `C_R Γ = T_R(Γ − ∑_{R' < R} C_{R'} Γ)`. -/
theorem subtractionTerm_eq (T : ι → M →+ M) (Γ : M) (R : ι) :
    subtractionTerm T Γ R = T R (beforeRegion T Γ R) := by
  rw [subtractionTerm, WellFounded.fix_eq, beforeRegion, ← subtractionTerm]
  congr 2
  exact Finset.sum_attach _ (fun R' => subtractionTerm T Γ R')

/-- **[P2.2] Local form of the remainder** near a region `R`:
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
/-- **[P2.3]** There are finitely many strict chains ending at `R`. -/
theorem chainsTo_finite [Finite ι] (R : ι) : (chainsTo R).Finite := by
  have := Fintype.ofFinite ι
  refine (List.finite_length_le (α := ι) (n := Fintype.card ι)).subset fun l hl => ?_
  exact List.Nodup.length_le_card (hl.1.pairwise.imp ne_of_lt)

omit [Fintype ι] in
/-- **[P2.4a]** A strict chain ending at `R` is either `[R]` or a strict chain ending at some
`R' < R`, followed by `R`. -/
theorem mem_chainsTo_iff (R : ι) (l : List ι) : l ∈ chainsTo R ↔
    l = [R] ∨ ∃ R', R' < R ∧ ∃ l' ∈ chainsTo R', l = l' ++ [R] := by
  constructor
  · rintro ⟨hc, hl⟩
    rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append, List.getLast?_concat, Option.some_inj] at hl
      subst hl
      rw [List.concat_eq_append, List.isChain_append] at hc
      rcases h : L.getLast? with _ | R'
      · left; simp_all
      · right
        exact ⟨R', hc.2.2 R' h b (by simp), L, ⟨hc.1, h⟩, List.concat_eq_append ..⟩
  · rintro (rfl | ⟨R', hR', l', ⟨hc, hl⟩, rfl⟩)
    · exact ⟨List.isChain_singleton _, rfl⟩
    · refine ⟨List.isChain_append.2 ⟨hc, List.isChain_singleton _, ?_⟩, by simp⟩
      intro x hx y hy
      rw [hl, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hx hy
      exact hR'

/-- **[P2.d5]** Apply the approximators of a chain in order: `T_{R_k} ⋯ T_{R_1} Γ`. -/
def applyChain (T : ι → M →+ M) (l : List ι) (Γ : M) : M :=
  l.foldl (fun x R => T R x) Γ

/-- **[P2.4] Chain (forest) expansion of the subtraction terms:**
`C_R Γ = ∑_{R₁ < ⋯ < R_k = R} (−1)^{k+1} T_{R_k} ⋯ T_{R_1} Γ`. -/
theorem subtractionTerm_eq_chainSum (T : ι → M →+ M) (Γ : M) (R : ι) :
    subtractionTerm T Γ R =
      ∑ l ∈ (chainsTo_finite R).toFinset, (-1 : ℤ) ^ (l.length + 1) • applyChain T l Γ := by
  classical
  induction R using (wellFounded_lt (α := ι)).induction with
  | _ R ih =>
  have hne : ∀ R' (l : List ι), l ∈ chainsTo R' → l ≠ [] := by
    rintro R' l ⟨-, hl⟩ rfl; simp at hl
  have hS : (chainsTo_finite R).toFinset = insert [R] ((univ.filter (· < R)).biUnion
      fun R' => ((chainsTo_finite R').toFinset).image (· ++ [R])) := by
    ext l
    simp only [Set.Finite.mem_toFinset, mem_insert, mem_biUnion, mem_image, mem_filter, mem_univ,
      true_and, mem_chainsTo_iff R l]
    constructor
    · rintro (h | ⟨R', hR', l', hl', rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨R', hR', l', hl', rfl⟩
    · rintro (h | ⟨R', hR', l', hl', rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨R', hR', l', hl', rfl⟩
  have hnot : [R] ∉ (univ.filter (· < R)).biUnion
      fun R' => ((chainsTo_finite R').toFinset).image (· ++ [R]) := by
    simp only [mem_biUnion, mem_image, Set.Finite.mem_toFinset, not_exists, not_and]
    intro R' _ l hl h
    have : l = [] := by simpa using h
    exact hne R' l hl this
  have hdisj : (univ.filter (· < R) : Set ι).PairwiseDisjoint
      fun R' => ((chainsTo_finite R').toFinset).image (· ++ [R]) := by
    intro R₁ _ R₂ _ h12
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    simp only [mem_image, Set.Finite.mem_toFinset, not_exists, not_and]
    rintro _ ⟨l₁, hl₁, rfl⟩ l₂ hl₂ h
    have : l₂ = l₁ := List.append_cancel_right h
    subst this
    exact h12 (Option.some_inj.mp (hl₁.2.symm.trans hl₂.2))
  have hinj : ∀ R' : ι, Set.InjOn (· ++ [R]) (↑(chainsTo_finite R').toFinset : Set (List ι)) :=
    fun _ _ _ _ _ h => List.append_cancel_right h
  rw [hS, sum_insert hnot, sum_biUnion hdisj, subtractionTerm_eq, beforeRegion, map_sub, map_sum]
  rw [sum_congr rfl fun R' hR' => by rw [ih R' (mem_filter.mp hR').2]]
  rw [sum_congr rfl fun R' _ => sum_image (hinj R')]
  simp only [applyChain, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
    List.length_cons, List.length_nil, pow_succ, mul_neg, mul_one, neg_smul, sum_neg_distrib,
    neg_neg, zero_add]
  simp only [map_neg, map_sum, map_zsmul, sum_neg_distrib, sub_neg_eq_add, pow_zero, one_smul]

/-- **[P2.5] Product form on a chain.** If the regions are totally ordered,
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

/-- **[P2.6] Exactness for exact approximators.** If every `T_R` is the identity on the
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

/-- **[P2.7] Remainder at a top region:** if `R` is a greatest region, the remainder is
`(1 − T_R)(Γ − ∑_{R' < R} C_{R'} Γ)` ([P2.2] with nothing `≰ R`). -/
theorem remainder_eq_of_isTop (T : ι → M →+ M) (Γ : M) {R : ι} (hR : IsTop R) :
    remainder T Γ = beforeRegion T Γ R - T R (beforeRegion T Γ R) := by
  classical
  rw [remainder_eq_local T Γ R]
  have : univ.filter (fun R' => ¬ R' ≤ R) = ∅ := by
    ext R'; simp [hR R']
  rw [this, sum_empty, sub_zero]

/-- **[P2.8]** Nothing is subtracted before a minimal region: `Γ − ∑_{R' < R} C_{R'} Γ = Γ`. -/
theorem beforeRegion_eq_of_isMin (T : ι → M →+ M) (Γ : M) {R : ι} (hR : IsMin R) :
    beforeRegion T Γ R = Γ := by
  classical
  rw [beforeRegion]
  have : univ.filter (· < R) = ∅ := by
    ext R'; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact hR.not_lt
  rw [this, sum_empty, sub_zero]

/-- **[P2.9] Two regions `c < R`:** if every region is `R` or `c ≠ R` and `R` is greatest, then
`Γ − ∑_{R' < R} C_{R'} Γ = (1 − T_c) Γ`. -/
theorem beforeRegion_eq_of_two (T : ι → M →+ M) (Γ : M) {R c : ι} (hR : IsTop R) (hc : c ≠ R)
    (hall : ∀ R', R' = R ∨ R' = c) :
    beforeRegion T Γ R = Γ - T c Γ := by
  classical
  have hcmin : IsMin c := by
    intro b hb
    rcases hall b with rfl | rfl
    · exact absurd (le_antisymm (hR c) hb) hc
    · exact le_rfl
  have : univ.filter (· < R) = {c} := by
    ext R'
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h; rcases hall R' with rfl | rfl
      · exact absurd h (lt_irrefl _)
      · rfl
    · rintro rfl; exact lt_of_le_of_ne (hR R') hc
  rw [beforeRegion, this, sum_singleton, subtractionTerm_eq, beforeRegion_eq_of_isMin T Γ hcmin]

end DISFact.Subtraction
