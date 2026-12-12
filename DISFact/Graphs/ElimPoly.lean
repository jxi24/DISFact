import DISFact.Graphs.Uncross

/-!
# [R.15c.1] helpers: the pair elimination is polynomial in `d`

For the `ε → 0` limit of the tree terms of [R.15c.1] ([R.15c.1.h87]) the integrand [GE.E29] has
to be split as `∑ⱼ cⱼ(ε) Fⱼ(ℓ, η)`. The dimension enters the chain layer through the pair
elimination [N.U8] (`γ^a γ_a = d` in [N.U3]), the CDR steps [N.U11]/[N.E1] and the projector split
[GE.E23b]. Here the elimination is lifted to polynomial coefficients: the atoms of every output term
do not depend on `d`, and the coefficients are polynomials in `d` of degree at most the number of
elimination steps more than the input's (`NOTES/blockers/B61.md`, "Progress
(agent-r15c1-limits)").
-/

namespace DISFact

namespace Chain

open Polynomial

variable {V : Type*}

/-- **[R.15c.1.h89] A flat term with a polynomial coefficient** in `d`. -/
abbrev PTerm (V : Type*) := ℂ[X] × List (Atom V)

/-- **[R.15c.1.h89] Evaluation of a polynomial term** at `d`. -/
noncomputable def PTerm.eval (d : ℂ) (t : PTerm V) : FTerm V := (t.1.eval d, t.2)

/-- **[R.15c.1.h90] [N.U3] with polynomial coefficients:** `cpairRev` with `d` replaced by `X`. -/
noncomputable def cpairRevP : List (Atom V) → List (PTerm V)
  | [] => [(X, [])]
  | x :: R => (C 2, x :: R.reverse) :: (cpairRevP R).map fun t => (-t.1, t.2 ++ [x])

/-- **[R.15c.1.h90]** `cpairRev d` is `cpairRevP` evaluated at `d`. -/
theorem cpairRev_eq_map (d : ℂ) :
    ∀ R : List (Atom V), cpairRev d R = (cpairRevP R).map (PTerm.eval d)
  | [] => by simp [cpairRev, cpairRevP, PTerm.eval]
  | x :: R => by
    simp only [cpairRev, cpairRevP, cpairRev_eq_map d R, List.map_cons, List.map_map,
      PTerm.eval, eval_C, Function.comp_def, eval_neg]

/-- **[R.15c.1.h90]** The coefficients of `cpairRevP` have degree at most `1`. -/
theorem natDegree_cpairRevP_le :
    ∀ (R : List (Atom V)), ∀ t ∈ cpairRevP R, t.1.natDegree ≤ 1
  | [], t, ht => by
    simp only [cpairRevP, List.mem_singleton] at ht
    subst ht
    simp
  | x :: R, t, ht => by
    simp only [cpairRevP, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨t', ht', rfl⟩
    · simp
    · simpa using natDegree_cpairRevP_le R t' ht'

/-- **[R.15c.1.h91] [N.U8] `elimTerm` with polynomial coefficients.** -/
noncomputable def elimTermP (a : ℕ) (t : PTerm V) : List (PTerm V) :=
  match splitPair a t.2 with
  | some (L, M, R) => (cpairRevP M.reverse).map fun t' => (t.1 * t'.1, L ++ t'.2 ++ R)
  | none => [t]

/-- **[R.15c.1.h91]** `elimTerm d` of an evaluated term is `elimTermP` evaluated at `d`. -/
theorem elimTerm_eval (d : ℂ) (a : ℕ) (t : PTerm V) :
    elimTerm d a (t.eval d) = (elimTermP a t).map (PTerm.eval d) := by
  unfold elimTerm elimTermP
  have h2 : (t.eval d).2 = t.2 := rfl
  rw [h2]
  rcases h : splitPair a t.2 with _ | ⟨L, M, R⟩
  · simp [PTerm.eval]
  · simp [cpair, cpairRev_eq_map, PTerm.eval, Function.comp_def]

/-- **[R.15c.1.h91]** One elimination raises the degree of the coefficient by at most `1`. -/
theorem natDegree_elimTermP_le (a : ℕ) (t : PTerm V) :
    ∀ t' ∈ elimTermP a t, t'.1.natDegree ≤ t.1.natDegree + 1 := by
  unfold elimTermP
  split
  · intro t' ht'
    simp only [List.mem_map] at ht'
    obtain ⟨s, hs, rfl⟩ := ht'
    exact natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_cpairRevP_le _ s hs) _)
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    exact Nat.le_succ _

/-- **[R.15c.1.h92] [N.U8] `elimN` with polynomial coefficients.** -/
noncomputable def elimNP : ℕ → PTerm V → List (PTerm V)
  | 0, t => [t]
  | n + 1, t =>
    match pickLabel t.2 with
    | none => [t]
    | some a => (elimTermP a t).flatMap (elimNP n)

/-- **[R.15c.1.h92] The elimination is polynomial in `d`:** `elimN d n` of an evaluated term is
`elimNP n` evaluated at `d`; the atoms of the output terms do not depend on `d`. -/
theorem elimN_eval (d : ℂ) : ∀ (n : ℕ) (t : PTerm V),
    elimN d n (t.eval d) = (elimNP n t).map (PTerm.eval d)
  | 0, t => by simp [elimN, elimNP]
  | n + 1, t => by
    have h2 : (t.eval d).2 = t.2 := rfl
    simp only [elimN, elimNP, h2]
    rcases h : pickLabel t.2 with _ | a
    · simp
    · simp only [elimTerm_eval, List.flatMap_map, List.map_flatMap]
      exact congrArg (fun f => List.flatMap f (elimTermP a t)) (funext fun s => elimN_eval d n s)

/-- **[R.15c.1.h92]** After `n` steps the coefficients have degree at most `n` more than the
input's. -/
theorem natDegree_elimNP_le : ∀ (n : ℕ) (t : PTerm V),
    ∀ t' ∈ elimNP n t, t'.1.natDegree ≤ t.1.natDegree + n
  | 0, t, t', ht => by
    simp only [elimNP, List.mem_singleton] at ht
    subst ht
    simp
  | n + 1, t, t', ht => by
    simp only [elimNP] at ht
    split at ht
    · simp only [List.mem_singleton] at ht
      subst ht
      omega
    · simp only [List.mem_flatMap] at ht
      obtain ⟨s, hs, ht'⟩ := ht
      have h1 := natDegree_elimTermP_le _ t s hs
      have h2 := natDegree_elimNP_le n s t' ht'
      omega

/-- **[R.15c.1.h93] A constant term:** `elimN d n (c, w)` is `elimNP n (C c, w)` at `d`. -/
theorem elimN_const (d c : ℂ) (n : ℕ) (w : List (Atom V)) :
    elimN d n (c, w) = (elimNP n ((C c, w) : PTerm V)).map (PTerm.eval d) := by
  rw [← elimN_eval]
  simp [PTerm.eval]

end Chain

end DISFact
