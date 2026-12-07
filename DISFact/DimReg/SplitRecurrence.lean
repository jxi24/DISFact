import DISFact.DimReg.SplitMassless

/-!
# Chapter 2 — Meromorphic continuation by a degree-raising recurrence (P0.G4 helpers)

Abstract continuation lemma for [P0.G4] (issue #46). A family `L_i` of functions, indexed by
"integrand data" `i`, each holomorphic on a right half-plane `Re s > −κ(i)`, satisfies a recurrence
expressing `L_i` through finitely many `L_j` with `κ(j) ≥ κ(i) + 1` (meromorphic coefficients).
Then every `L_i` continues meromorphically to `ℂ`. This is the shape of the Euler-operator
(integration by parts in the radial variable) recurrence near a massless singular point, and,
after `s ↦ −s`, of the one at infinity.
-/

namespace DISFact.DR

open Complex Set Filter Topology

/-- **[P0.G4.d2] Recurrence data** for a family `L : ι → ℂ → ℂ` with degrees `κ`: for each `i`,
on `Re s > −κ(i)`, `L_i(s) = A_i(s) (B_i(s) + Σ_j c_{ij}(s) L_{j_{ij}}(s))` with meromorphic
`A_i, B_i, c_{ij}` and `κ(j_{ij}) ≥ κ(i) + 1`. -/
structure DegreeRecurrence {ι : Type*} (κ : ι → ℝ) (L : ι → ℂ → ℂ) (i : ι) where
  /-- number of terms -/
  m : ℕ
  /-- the indices of the terms -/
  idx : Fin m → ι
  /-- the coefficients of the terms -/
  coef : Fin m → ℂ → ℂ
  /-- the overall factor -/
  A : ℂ → ℂ
  /-- the inhomogeneous term -/
  B : ℂ → ℂ
  mer_coef : ∀ j, MeromorphicOn (coef j) univ
  mer_A : MeromorphicOn A univ
  mer_B : MeromorphicOn B univ
  deg : ∀ j, κ i + 1 ≤ κ (idx j)
  eq : ∀ s : ℂ, -κ i < s.re → L i s = A s * (B s + ∑ j, coef j s * L (idx j) s)

variable {ι : Type*} {κ : ι → ℝ} {L : ι → ℂ → ℂ}

/-- **[P0.G4.d3] Iterates of the recurrence.** -/
noncomputable def recurIter (D : ∀ i, DegreeRecurrence κ L i) : ℕ → ι → ℂ → ℂ
  | 0, i => L i
  | N + 1, i => fun s => (D i).A s * ((D i).B s + ∑ j, (D i).coef j s * recurIter D N ((D i).idx j) s)

/-- **[P0.G4.h18]** The `N`-th iterate is meromorphic on `Re s > −κ(i) − N`. -/
theorem meromorphicAt_recurIter (D : ∀ i, DegreeRecurrence κ L i)
    (hL : ∀ i, ∀ s : ℂ, -κ i < s.re → MeromorphicAt (L i) s) :
    ∀ (N : ℕ) i, ∀ s : ℂ, -κ i - N < s.re → MeromorphicAt (recurIter D N i) s := by
  intro N
  induction N with
  | zero => intro i s hs; exact hL i s (by simpa using hs)
  | succ N ih =>
    intro i s hs
    change MeromorphicAt (fun s => (D i).A s *
      ((D i).B s + ∑ j, (D i).coef j s * recurIter D N ((D i).idx j) s)) s
    refine ((D i).mer_A s trivial).mul (((D i).mer_B s trivial).add ?_)
    refine MeromorphicAt.fun_sum fun j _ => ((D i).mer_coef j s trivial).mul (ih _ s ?_)
    have := (D i).deg j
    push_cast at hs
    linarith

/-- **[P0.G4.h19]** One more step does not change the `N`-th iterate on `Re s > −κ(i) − N`. -/
theorem recurIter_succ_eq (D : ∀ i, DegreeRecurrence κ L i) :
    ∀ (N : ℕ) i, ∀ s : ℂ, -κ i - N < s.re → recurIter D (N + 1) i s = recurIter D N i s := by
  intro N
  induction N with
  | zero => intro i s hs; exact ((D i).eq s (by simpa using hs)).symm
  | succ N ih =>
    intro i s hs
    change (D i).A s * ((D i).B s + ∑ j, (D i).coef j s * recurIter D (N + 1) ((D i).idx j) s) =
      (D i).A s * ((D i).B s + ∑ j, (D i).coef j s * recurIter D N ((D i).idx j) s)
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih _ s ?_]
    have := (D i).deg j
    push_cast at hs
    linarith

/-- **[P0.G4.h20]** Any number of further steps does not change the `N`-th iterate. -/
theorem recurIter_add_eq (D : ∀ i, DegreeRecurrence κ L i) (k : ℕ) :
    ∀ (N : ℕ) i, ∀ s : ℂ, -κ i - N < s.re → recurIter D (N + k) i s = recurIter D N i s := by
  induction k with
  | zero => intro N i s _; rfl
  | succ k ih =>
    intro N i s hs
    rw [← add_assoc, recurIter_succ_eq D (N + k) i s (by
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]), ih N i s hs]

/-- **[P0.G4.h21] Continuation by a degree-raising recurrence.** If every `L_i` is meromorphic on
`Re s > −κ(i)` and satisfies a [P0.G4.d2] recurrence, then every `L_i` agrees on `Re s > −κ(i)`
with a function meromorphic on `ℂ`. -/
theorem exists_meromorphic_of_degreeRecurrence (D : ∀ i, DegreeRecurrence κ L i)
    (hL : ∀ i, ∀ s : ℂ, -κ i < s.re → MeromorphicAt (L i) s) (i : ι) :
    ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ ∀ s : ℂ, -κ i < s.re → G s = L i s := by
  set N : ℂ → ℕ := fun s => ⌈-κ i - s.re⌉₊ + 1
  have hN : ∀ s : ℂ, -κ i - N s < s.re := fun s => by
    have := Nat.le_ceil (-κ i - s.re)
    simp only [N]; push_cast; linarith
  refine ⟨fun s => recurIter D (N s) i s, fun s₁ _ => ?_, fun s hs => ?_⟩
  · set K₁ := ⌈-κ i - s₁.re + 1⌉₊ + 1
    have hK₁ : -κ i - K₁ < s₁.re := by
      have := Nat.le_ceil (-κ i - s₁.re + 1)
      simp only [K₁]; push_cast; linarith
    have hloc : ∀ᶠ s in 𝓝 s₁, recurIter D K₁ i s = recurIter D (N s) i s := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show s₁ ∈ {s : ℂ | s₁.re - 1 < s.re} by simp)] with s hs
      have hle : N s ≤ K₁ := by
        simp only [N, K₁]
        have hs' : s₁.re - 1 < s.re := hs
        exact Nat.add_le_add_right (Nat.ceil_mono (by linarith)) 1
      have h := recurIter_add_eq D (K₁ - N s) (N s) i s (hN s)
      rwa [Nat.add_sub_cancel' hle] at h
    exact (meromorphicAt_recurIter D hL K₁ i s₁ hK₁).congr (hloc.filter_mono nhdsWithin_le_nhds)
  · have h := recurIter_add_eq D (N s) 0 i s (by simpa using hs)
    rw [zero_add] at h
    exact h

end DISFact.DR
