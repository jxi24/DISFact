import DISFact.Graphs.CDR

/-!
# Chapter 3 — Un-crossing Lorentz contractions on a fermion line (Agent N, Q-G7 (a))

Word-level CDR ([N.D9]) evaluates a `d`-dimensional contraction only as a nested sandwich
`γ^μ X γ_μ`: `DiracModelD.contract d` does not commute with outer products, so a *crossed* pattern
`γ^ν ⋯ γ^ρ ⋯ γ_ν ⋯ γ_ρ` has no value in the model by itself. In the one-loop DIS graphs the photon
pair (contracted with the `F_i` projector across the cut), the gluon pair and the CDR pair of
`l̸_T` sit on one fermion line and cross (decision Q-G7 (a), project lead 2026-12-04).

A fermion line is a flat product of atoms ([N.U1]): slashed vectors, labelled Dirac matrices
`γ^{μ_k}` (each label occurs twice: a contracted pair) and the symbolic `l̸_T`. A pair is
eliminated by the Clifford recursion ([N.U3] `cpair`)

  `γ^a M x̸ γ_a = 2 x̸ M − (γ^a M γ_a) x̸`,  `γ^a γ_a = d`,

where `x` is any atom (a vector, `l̸_T`, or one end of another pair, which is thereby relabelled);
crossed pairs need nothing else. The value of every step is fixed by two properties of the
contraction `S(X) = γ^μ X γ_μ` ([N.U4]): `S(1) = d` and `S(Y x̸) = 2 x̸ Y − S(Y) x̸`. Both hold
* for the model's sandwich `DiracModelD.contract d` at every `d` ([N.U5]): a pair whose interior
  carries no other label is eliminated **exactly** as the nested sandwich, in every dimension;
* for the genuine four-dimensional index sum `Σ_μ η_μμ γ_μ X γ_μ` ([N.U6]), which is a contraction
  for any interior; at `d = 4` the elimination of any pair, crossed or not, is **exact** against
  the index sum ([N.U8]).
At general `d` the value of a crossed pattern is *defined* by the Clifford relation, which is
what CDR means; the model fixes only nested contractions.
-/

namespace DISFact

namespace Chain

/-! ### Flat lines -/

/-- **[N.U1] Atom of a flat fermion line:** a slashed vector `v̸`, a labelled Dirac matrix
`γ^{μ_k}` (each label occurs on exactly two atoms, which are contracted), or `l̸_T`. -/
inductive Atom (V : Type*) where
  | vec (v : V)
  | idx (k : ℕ)
  | lT

/-- **[N.U1]** A term of a flat line: a coefficient times a product of atoms along the fermion
flow. -/
abbrev FTerm (V : Type*) := ℂ × List (Atom V)

namespace Atom

variable {V : Type*}

/-- **[N.U1]** The vector of an atom, for given label vectors `x` and loop momentum `l`. -/
def vecOf (x : ℕ → V) (l : V) : Atom V → V
  | vec v => v
  | idx k => x k
  | lT => l

/-- **[N.U1]** Whether the atom is a labelled Dirac matrix. -/
def isIdx : Atom V → Bool
  | idx _ => true
  | _ => false

/-- **[N.U1]** Whether the atom carries label `a`. -/
def hasLabel (a : ℕ) : Atom V → Bool
  | idx k => k == a
  | _ => false

end Atom

section Eval

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[N.U2] Value of a product of atoms** with label vectors `x` and loop momentum `l`. -/
def wordEnv (x : ℕ → V) (l : V) (w : List (Atom V)) : A :=
  (w.map fun t => D.γ (t.vecOf x l)).prod

/-- **[N.U2] Value of a list of terms.** -/
def fsum (x : ℕ → V) (l : V) (ts : List (FTerm V)) : A :=
  (ts.map fun t => t.1 • wordEnv D x l t.2).sum

@[simp] theorem wordEnv_nil (x : ℕ → V) (l : V) : wordEnv D x l [] = 1 := rfl

theorem wordEnv_cons (x : ℕ → V) (l : V) (t : Atom V) (w : List (Atom V)) :
    wordEnv D x l (t :: w) = D.γ (t.vecOf x l) * wordEnv D x l w := by
  simp [wordEnv]

theorem wordEnv_append (x : ℕ → V) (l : V) (w w' : List (Atom V)) :
    wordEnv D x l (w ++ w') = wordEnv D x l w * wordEnv D x l w' := by
  simp [wordEnv]

theorem fsum_cons (x : ℕ → V) (l : V) (t : FTerm V) (ts : List (FTerm V)) :
    fsum D x l (t :: ts) = t.1 • wordEnv D x l t.2 + fsum D x l ts := by
  simp [fsum]

theorem fsum_append (x : ℕ → V) (l : V) (ts ts' : List (FTerm V)) :
    fsum D x l (ts ++ ts') = fsum D x l ts + fsum D x l ts' := by
  simp [fsum]

end Eval

/-! ### Eliminating one pair -/

/-- **[N.U3] The Clifford recursion for one pair**, on the *reversed* interior `R = Mʳ`:
`γ^a M γ_a` as a list of terms without label `a`, where each term replaces the whole segment
`γ^a M γ_a`. `cpairRev d [] = [(d, [])]` and
`γ^a M x γ_a = 2 · x M − (γ^a M γ_a) · x`. -/
def cpairRev {V : Type*} (d : ℂ) : List (Atom V) → List (FTerm V)
  | [] => [(d, [])]
  | x :: R => (2, x :: R.reverse) :: (cpairRev d R).map fun t => (-t.1, t.2 ++ [x])

/-- **[N.U3]** The pair `γ^a M γ_a` reduced: `cpair d M = cpairRev d Mʳ`. -/
def cpair {V : Type*} (d : ℂ) (M : List (Atom V)) : List (FTerm V) := cpairRev d M.reverse

section Step

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[N.U4.aux]** Negating the terms and appending an atom. -/
theorem fsum_map_neg_append (x : ℕ → V) (l : V) (t : Atom V) (ts : List (FTerm V)) :
    fsum D x l (ts.map fun t' => (-t'.1, t'.2 ++ [t])) =
      -(fsum D x l ts * D.γ (t.vecOf x l)) := by
  induction ts with
  | nil => simp [fsum]
  | cons a ts ih =>
    rw [List.map_cons, fsum_cons, fsum_cons, ih, wordEnv_append]
    simp [wordEnv, add_mul, smul_mul_assoc]
    abel

/-- **[N.U4] The recursion is exact for any contraction rule** `S` with `S(1) = d` and
`S(Y x̸) = 2 x̸ Y − S(Y) x̸`: the reduced pair evaluates to `S` of its interior, for all label
vectors `x` and loop momenta `l`. -/
theorem fsum_cpair (S : A → A) (hS1 : S 1 = algebraMap ℂ A d)
    (hS : ∀ (Y : A) (v : V), S (Y * D.γ v) = (2 : ℂ) • (D.γ v * Y) - S Y * D.γ v)
    (x : ℕ → V) (l : V) (M : List (Atom V)) :
    fsum D x l (cpair d M) = S (wordEnv D x l M) := by
  rw [cpair]
  rw [← List.reverse_reverse M]
  generalize M.reverse = R
  rw [List.reverse_reverse]
  induction R with
  | nil => simp [cpairRev, fsum, hS1, Algebra.algebraMap_eq_smul_one]
  | cons t R ih =>
    have ht : wordEnv D x l [t] = D.γ (t.vecOf x l) := by simp [wordEnv]
    rw [cpairRev, fsum_cons, List.reverse_cons, wordEnv_append, ht, hS, ← ih,
      fsum_map_neg_append, wordEnv_cons]
    abel

end Step

/-! ### The two contraction rules -/

section Model

open DiracModel4

/-- **[N.U5.aux]** `Σ_μ η_μμ g(e_μ, v) γ(e_μ) = γ(v)` in the four-dimensional model. -/
theorem sum_η_g_γ (v : Fin 4 → ℂ) :
    ∑ μ, (η μ * DiracModel4.g (Pi.single μ 1) v) • DiracModel4.γ (Pi.single μ 1) =
      DiracModel4.γ v := by
  conv_rhs => rw [← sum_η_g_single v]
  rw [map_sum]
  simp only [map_smul]

/-- **[N.U6] The genuine four-dimensional index contraction** `S₄(X) = Σ_μ η_μμ γ_μ X γ_μ`. -/
noncomputable def S4 (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ, η μ • (DiracModel4.γ (Pi.single μ 1) * X * DiracModel4.γ (Pi.single μ 1))

/-- **[N.U6]** `S₄(Y x̸) = 2 x̸ Y − S₄(Y) x̸`. -/
theorem S4_mul_slash (Y : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    S4 (Y * DiracModel4.γ v) = (2 : ℂ) • (DiracModel4.γ v * Y) - S4 Y * DiracModel4.γ v := by
  have hc : ∀ μ : Fin 4, DiracModel4.γ v * DiracModel4.γ (Pi.single μ 1) =
      algebraMap ℂ _ (2 * DiracModel4.g (Pi.single μ 1) v) -
        DiracModel4.γ (Pi.single μ 1) * DiracModel4.γ v := by
    intro μ
    have h := DiracModel4.anticomm v (Pi.single μ 1)
    rw [show DiracModel4.g (Pi.single μ 1) v = DiracModel4.g v (Pi.single μ 1) by
      simp [DiracModel4.g]; ring, ← h]
    abel
  calc S4 (Y * DiracModel4.γ v)
      = ∑ μ, ((2 : ℂ) • ((η μ * DiracModel4.g (Pi.single μ 1) v) •
            DiracModel4.γ (Pi.single μ 1) * Y) -
          (η μ • (DiracModel4.γ (Pi.single μ 1) * Y * DiracModel4.γ (Pi.single μ 1))) *
            DiracModel4.γ v) := by
        unfold S4
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [mul_assoc, mul_assoc, hc μ, Algebra.algebraMap_eq_smul_one]
        simp only [mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, smul_sub, smul_smul,
          mul_assoc]
        congr 1
        congr 1
        ring
    _ = (2 : ℂ) • ((∑ μ, (η μ * DiracModel4.g (Pi.single μ 1) v) •
            DiracModel4.γ (Pi.single μ 1)) * Y) - S4 Y * DiracModel4.γ v := by
        rw [Finset.sum_sub_distrib]
        unfold S4
        rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    _ = _ := by rw [sum_η_g_γ]

/-- **[N.U6]** `S₄(1) = 4`. -/
theorem S4_one : S4 1 = algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) 4 := by
  have h : DiracModelD.contract 4 ((LinearMap.mul ℂ (Matrix (Fin 4) (Fin 4) ℂ)).compl₁₂
      DiracModel4.γ DiracModel4.γ) = algebraMap ℂ _ 4 := (DiracModelD.rules 4).contract_gamma
  have hs : (LinearMap.mul ℂ (Matrix (Fin 4) (Fin 4) ℂ)).compl₁₂ DiracModel4.γ DiracModel4.γ =
      DiracTraceRules.sandwich DiracModel4.γ 1 :=
    LinearMap.ext fun x => LinearMap.ext fun y => by simp
  rw [hs, DiracModelD.contract_four, DiracModel4.contract_sandwich] at h
  exact h

/-- **[N.U5] The model's sandwich obeys the recursion in every dimension:**
`γ^μ (Y x̸) γ_μ = 2 x̸ Y − (γ^μ Y γ_μ) x̸` in `DiracModelD.rules d`, for every matrix `Y`. -/
theorem swLin_mul_slash (d : ℂ) (Y : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    swLin (DiracModelD.rules d) (Y * DiracModel4.γ v) =
      (2 : ℂ) • (DiracModel4.γ v * Y) - swLin (DiracModelD.rules d) Y * DiracModel4.γ v := by
  have hsw : ∀ X, swLin (DiracModelD.rules d) X = S4 X + (d - 4) • (γ5 * X * γ5) := by
    intro X
    rw [show swLin (DiracModelD.rules d) X =
        DiracModelD.contract d (DiracTraceRules.sandwich DiracModel4.γ X) from rfl,
      DiracModelD.contract_sandwich, DiracModel4.contract_sandwich]
    rfl
  have h5 : γ5 * (Y * DiracModel4.γ v) * γ5 = -(γ5 * Y * γ5 * DiracModel4.γ v) := by
    have := slash_mul_γ5 v
    calc γ5 * (Y * DiracModel4.γ v) * γ5 = γ5 * Y * (DiracModel4.γ v * γ5) := by
          simp only [mul_assoc]
      _ = _ := by rw [this]; simp only [mul_neg, mul_assoc]
  rw [hsw, hsw, S4_mul_slash, h5, add_mul, smul_mul_assoc]
  simp only [smul_neg]
  abel

/-- **[N.U5.aux]** The Dirac matrices of the model. -/
theorem rules_γ (d : ℂ) : (DiracModelD.rules d).γ = DiracModel4.γ := rfl

/-- **[N.U5]** `γ^μ γ_μ = d` in `DiracModelD.rules d`. -/
theorem swLin_one (d : ℂ) :
    swLin (DiracModelD.rules d) 1 = algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) d :=
  DiracWord.eval_sandwich_one (V := Fin 4 → ℂ) (DiracModelD.rules d)

/-- **[N.U5] Exactness in every dimension (nested pairs):** in `DiracModelD.rules d`, the
reduced pair `γ^a M γ_a` evaluates to the model's sandwich of its interior, for all label
vectors and loop momenta. -/
theorem fsum_cpair_rules (d : ℂ) (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ)
    (M : List (Atom (Fin 4 → ℂ))) :
    fsum (DiracModelD.rules d) x l (cpair d M) =
      swLin (DiracModelD.rules d) (wordEnv (DiracModelD.rules d) x l M) :=
  fsum_cpair (DiracModelD.rules d) (swLin (DiracModelD.rules d)) (swLin_one d)
    (fun Y v => by rw [rules_γ]; exact swLin_mul_slash d Y v) x l M

/-- **[N.U6] Exactness at `d = 4` against the index sum:** the reduced pair evaluates to
`Σ_μ η_μμ γ_μ M γ_μ`, for every interior (crossed pairs included: the other labels are summed
later, with `x`). -/
theorem fsum_cpair_four (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ) (M : List (Atom (Fin 4 → ℂ))) :
    fsum (DiracModelD.rules 4) x l (cpair 4 M) = S4 (wordEnv (DiracModelD.rules 4) x l M) :=
  fsum_cpair (DiracModelD.rules 4) S4 S4_one
    (fun Y v => by rw [rules_γ]; exact S4_mul_slash Y v) x l M

end Model

/-! ### Eliminating all pairs -/

section Elim

variable {V : Type*}

/-- **[N.U7] Label count** of `a` on a line. -/
def labelCount (a : ℕ) (w : List (Atom V)) : ℕ := w.countP (Atom.hasLabel a)

/-- **[N.U7.aux]** The atom with label `a` is `idx a`. -/
theorem Atom.hasLabel_iff (a : ℕ) (t : Atom V) : t.hasLabel a = true ↔ t = Atom.idx a := by
  cases t <;> simp [Atom.hasLabel]

/-- **[N.U7] First occurrence of label `a`:** `w = p ++ γ^a :: s`. -/
def splitAux (a : ℕ) : List (Atom V) → Option (List (Atom V) × List (Atom V))
  | [] => none
  | t :: w => if t.hasLabel a then some ([], w) else (splitAux a w).map fun ps => (t :: ps.1, ps.2)

/-- **[N.U7] The two occurrences of label `a`:** `w = L ++ γ^a :: M ++ γ^a :: R`. -/
def splitPair (a : ℕ) (w : List (Atom V)) : Option (List (Atom V) × List (Atom V) × List (Atom V)) :=
  match splitAux a w with
  | none => none
  | some (L, s) => (splitAux a s).map fun MR => (L, MR.1, MR.2)

theorem splitAux_spec (a : ℕ) {w p s : List (Atom V)} (h : splitAux a w = some (p, s)) :
    w = p ++ Atom.idx a :: s ∧ labelCount a p = 0 := by
  induction w generalizing p s with
  | nil => simp [splitAux] at h
  | cons t w ih =>
    by_cases ht : t.hasLabel a
    · simp only [splitAux, ht, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [(Atom.hasLabel_iff a t).1 ht, labelCount]
    · simp only [splitAux, ht, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', s'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hw, hc⟩ := ih h'
      refine ⟨by rw [hw]; rfl, ?_⟩
      simp only [labelCount, List.countP_cons, ht] at hc ⊢; simpa using hc

theorem splitAux_isSome (a : ℕ) {w : List (Atom V)} (h : 0 < labelCount a w) :
    ∃ p s, splitAux a w = some (p, s) := by
  induction w with
  | nil => simp [labelCount] at h
  | cons t w ih =>
    by_cases ht : t.hasLabel a
    · exact ⟨[], w, by simp [splitAux, ht]⟩
    · have : 0 < labelCount a w := by simpa [labelCount, List.countP_cons, ht] using h
      obtain ⟨p, s, hs⟩ := ih this
      exact ⟨t :: p, s, by simp [splitAux, ht, hs]⟩

/-- **[N.U7.aux]** Counting `a` across one occurrence of `γ^a`. -/
theorem labelCount_split (a : ℕ) (p s : List (Atom V)) :
    labelCount a (p ++ Atom.idx a :: s) = labelCount a p + 1 + labelCount a s := by
  simp [labelCount, List.countP_append, List.countP_cons, Atom.hasLabel]
  omega

/-- **[N.U7]** A label occurring twice splits the line, with no further `a` anywhere. -/
theorem splitPair_spec (a : ℕ) {w : List (Atom V)} (h : labelCount a w = 2) :
    ∃ L M R, splitPair a w = some (L, M, R) ∧ w = L ++ Atom.idx a :: (M ++ Atom.idx a :: R) ∧
      labelCount a L = 0 ∧ labelCount a M = 0 ∧ labelCount a R = 0 := by
  obtain ⟨L, s, h1⟩ := splitAux_isSome a (w := w) (by omega)
  obtain ⟨hw, hL⟩ := splitAux_spec a h1
  have hs : labelCount a s = 1 := by
    rw [hw, labelCount_split] at h; omega
  obtain ⟨M, R, h2⟩ := splitAux_isSome a (w := s) (by omega)
  obtain ⟨hs', hM⟩ := splitAux_spec a h2
  refine ⟨L, M, R, by simp [splitPair, h1, h2], by rw [hw, hs'], hL, hM, ?_⟩
  rw [hs', labelCount_split] at hs; omega

/-- **[N.U3.aux]** Every term of `cpair` is a permutation of the interior. -/
theorem cpair_perm (d : ℂ) (M : List (Atom V)) : ∀ t ∈ cpair d M, t.2.Perm M := by
  rw [cpair]
  rw [← List.reverse_reverse M]
  generalize M.reverse = R
  rw [List.reverse_reverse]
  induction R with
  | nil => simp [cpairRev]
  | cons x R ih =>
    intro t ht
    simp only [cpairRev, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨t', ht', rfl⟩
    · simpa using (List.perm_append_singleton x R.reverse).symm
    · simp only [List.reverse_cons]
      exact (ih t' ht').append_right [x]

/-- **[N.U8] Elimination of label `a` in a term.** -/
def elimTerm (d : ℂ) (a : ℕ) (t : FTerm V) : List (FTerm V) :=
  match splitPair a t.2 with
  | some (L, M, R) => (cpair d M).map fun t' => (t.1 * t'.1, L ++ t'.2 ++ R)
  | none => [t]

/-- **[N.U8.aux]** The label of an atom, if any. -/
def Atom.label? : Atom V → Option ℕ
  | idx k => some k
  | _ => none

/-- **[N.U8.aux]** An innermost pair: two consecutive labels (in the order of the labelled atoms)
that are equal. -/
def innermost : List ℕ → Option ℕ
  | a :: b :: rest => if a = b then some a else innermost (b :: rest)
  | _ => none

/-- **[N.U8] Choice of the pair to eliminate:** an innermost pair if there is one (its interior has
no other label, so [N.U5] applies in every `d`), otherwise the first label. -/
def pickLabel (w : List (Atom V)) : Option ℕ :=
  let ks := w.filterMap Atom.label?
  match innermost ks with
  | some a => some a
  | none => ks.head?

/-- **[N.U8] Eliminating all pairs of a term** (`n` steps). -/
def elimN (d : ℂ) : ℕ → FTerm V → List (FTerm V)
  | 0, t => [t]
  | n + 1, t =>
    match pickLabel t.2 with
    | none => [t]
    | some a => (elimTerm d a t).flatMap (elimN d n)

theorem innermost_mem : ∀ {ks : List ℕ} {a : ℕ}, innermost ks = some a → a ∈ ks
  | a' :: b :: rest, a, h => by
    simp only [innermost] at h
    split_ifs at h with hab
    · simp only [Option.some.injEq] at h; subst h; simp
    · exact List.mem_cons_of_mem _ (innermost_mem h)
  | [], _, h => by simp [innermost] at h
  | [_], _, h => by simp [innermost] at h

theorem labelCount_pos_of_mem {a : ℕ} {w : List (Atom V)} (h : a ∈ w.filterMap Atom.label?) :
    0 < labelCount a w := by
  obtain ⟨t, ht, hl⟩ := List.mem_filterMap.1 h
  cases t <;> simp [Atom.label?] at hl
  subst hl
  exact List.countP_pos_iff.2 ⟨_, ht, by simp [Atom.hasLabel]⟩

theorem pickLabel_pos {w : List (Atom V)} {a : ℕ} (h : pickLabel w = some a) :
    0 < labelCount a w := by
  simp only [pickLabel] at h
  split at h
  · rename_i h'; simp only [Option.some.injEq] at h; subst h
    exact labelCount_pos_of_mem (innermost_mem h')
  · exact labelCount_pos_of_mem (List.mem_of_mem_head? h)

theorem pickLabel_none {w : List (Atom V)} (h : pickLabel w = none) (a : ℕ) :
    labelCount a w = 0 := by
  simp only [pickLabel] at h
  split at h
  · simp at h
  · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
    simp only [labelCount, List.countP_eq_zero]
    intro t ht
    have := h t ht
    cases t <;> simp_all [Atom.label?, Atom.hasLabel]

end Elim

/-! ### Exactness at `d = 4` for every line -/

section Global

open DiracModel4

/-- **[N.U9] The genuine four-dimensional contraction of the labels `ℓs`:** each label is summed
as `Σ_μ η_μμ (⋯ γ(e_μ) ⋯ γ(e_μ) ⋯)`, with `F` the value as a function of the label vectors. -/
noncomputable def semF : List ℕ → ((ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) →
    (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ
  | [], F, x => F x
  | a :: ℓs, F, x => ∑ μ : Fin 4, η μ • semF ℓs F (Function.update x a (Pi.single μ 1))

/-- **[N.U9]** Two labels can be summed in either order. -/
theorem semF_swap (a b : ℕ) (ℓs : List ℕ) (F : (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (x : ℕ → Fin 4 → ℂ) (hab : a ≠ b) : semF (a :: b :: ℓs) F x = semF (b :: a :: ℓs) F x := by
  simp only [semF, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [Function.update_comm hab, mul_comm]

/-- **[N.U9]** The contraction does not depend on the order of the labels. -/
theorem semF_perm {ℓs ℓs' : List ℕ} (h : ℓs.Perm ℓs') :
    ∀ F x, semF ℓs F x = semF ℓs' F x := by
  induction h with
  | nil => intros; rfl
  | cons a _ ih => intro F x; simp only [semF, ih]
  | swap a b ℓs =>
    intro F x
    by_cases hab : b = a
    · subst hab; rfl
    · exact semF_swap b a ℓs F x hab
  | trans _ _ ih1 ih2 => intro F x; rw [ih1, ih2]

/-- **[N.U9]** Summing a label first. -/
theorem semF_cons (a : ℕ) (ℓs : List ℕ) (F : (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (x : ℕ → Fin 4 → ℂ) (ha : a ∉ ℓs) :
    semF (a :: ℓs) F x =
      semF ℓs (fun y => ∑ μ : Fin 4, η μ • F (Function.update y a (Pi.single μ 1))) x := by
  induction ℓs generalizing x with
  | nil => rfl
  | cons b ℓs ih =>
    have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
    rw [semF_swap a b ℓs F x hab]
    show ∑ ν : Fin 4, η ν • semF (a :: ℓs) F (Function.update x b (Pi.single ν 1)) = _
    simp only [semF]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← ih _ (fun h => ha (List.mem_cons_of_mem _ h))]
    rfl

/-- **[N.U9]** The contraction is linear: scalars. -/
theorem semF_smul (ℓs : List ℕ) (c : ℂ) (F : (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (x : ℕ → Fin 4 → ℂ) : semF ℓs (fun y => c • F y) x = c • semF ℓs F x := by
  induction ℓs generalizing x with
  | nil => rfl
  | cons a ℓs ih => simp only [semF, ih, Finset.smul_sum, smul_smul, mul_comm]

/-- **[N.U9.aux]** A Finset sum of list sums. -/
theorem sum_η_list_sum {ι : Type*} (ts : List ι) (g : Fin 4 → ι → Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ μ : Fin 4, η μ • (ts.map (g μ)).sum = (ts.map fun t => ∑ μ : Fin 4, η μ • g μ t).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [Finset.sum_add_distrib, smul_add, ih]

/-- **[N.U9]** The contraction is linear: list sums. -/
theorem semF_sum {ι : Type*} (ℓs : List ℕ) (ts : List ι)
    (f : ι → (ℕ → Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) (x : ℕ → Fin 4 → ℂ) :
    semF ℓs (fun y => (ts.map fun t => f t y).sum) x = (ts.map fun t => semF ℓs (f t) x).sum := by
  induction ℓs generalizing x with
  | nil => rfl
  | cons a ℓs ih =>
    simp only [semF, ih]
    exact sum_η_list_sum ts (fun μ t => semF ℓs (f t) (Function.update x a (Pi.single μ 1)))

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]

/-- **[N.U9.aux]** Changing the vector of a label that does not occur. -/
theorem wordEnv_update (D : DiracTraceRules d V A) (a : ℕ) (v : V) (y : ℕ → V) (l : V)
    (w : List (Atom V)) (h : labelCount a w = 0) :
    wordEnv D (Function.update y a v) l w = wordEnv D y l w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have ht : t.hasLabel a = false := by
      by_contra h'
      simp only [Bool.not_eq_false] at h'
      simp [labelCount, List.countP_cons, h'] at h
    have hw : labelCount a w = 0 := by
      simpa [labelCount, List.countP_cons, ht] using h
    rw [wordEnv_cons, wordEnv_cons, ih hw]
    congr 2
    cases t with
    | idx k =>
      have : k ≠ a := by simpa [Atom.hasLabel] using ht
      simp [Atom.vecOf, Function.update_of_ne this]
    | vec v => rfl
    | lT => rfl

/-- **[N.U9.aux]** A frame around a list of terms. -/
theorem fsum_map_frame (D : DiracTraceRules d V A) (y : ℕ → V) (l : V) (c : ℂ)
    (L R : List (Atom V)) (ts : List (FTerm V)) :
    fsum D y l (ts.map fun t' => (c * t'.1, L ++ t'.2 ++ R)) =
      c • (wordEnv D y l L * fsum D y l ts * wordEnv D y l R) := by
  induction ts with
  | nil => simp [fsum]
  | cons t ts ih =>
    rw [List.map_cons, fsum_cons, fsum_cons, ih, wordEnv_append, wordEnv_append]
    simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]

/-- **[N.U9.aux]** Sums over a `flatMap`. -/
theorem fsum_flatMap (D : DiracTraceRules d V A) (y : ℕ → V) (l : V) (ts : List (FTerm V))
    (g : FTerm V → List (FTerm V)) :
    fsum D y l (ts.flatMap g) = (ts.map fun t => fsum D y l (g t)).sum := by
  induction ts with
  | nil => simp [fsum]
  | cons t ts ih => simp [List.flatMap_cons, fsum_append, ih]

/-- **[N.U9] One elimination step against the index sum** (any interior, crossed or not). -/
theorem step_four (a : ℕ) (c : ℂ) (L M R : List (Atom (Fin 4 → ℂ)))
    (hL : labelCount a L = 0) (hM : labelCount a M = 0) (hR : labelCount a R = 0)
    (y : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ) :
    ∑ μ : Fin 4, η μ • (c • wordEnv (DiracModelD.rules 4) (Function.update y a (Pi.single μ 1))
        l (L ++ Atom.idx a :: (M ++ Atom.idx a :: R))) =
      fsum (DiracModelD.rules 4) y l ((cpair 4 M).map fun t' => (c * t'.1, L ++ t'.2 ++ R)) := by
  rw [fsum_map_frame, fsum_cpair_four]
  simp only [wordEnv_append, wordEnv_cons, wordEnv_update _ a _ y l _ hL,
    wordEnv_update _ a _ y l _ hM, wordEnv_update _ a _ y l _ hR, Atom.vecOf,
    Function.update_self, rules_γ]
  unfold S4
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm]

/-- **[N.U10] Exactness at `d = 4` for every line (X2):** for a term whose labels are exactly
`ℓs`, each occurring twice, eliminating all pairs (crossed or not) gives the genuine
four-dimensional index sum, for every loop momentum `l`. -/
theorem elimN_four (n : ℕ) : ∀ (t : FTerm (Fin 4 → ℂ)) (ℓs : List ℕ) (x : ℕ → Fin 4 → ℂ)
    (l : Fin 4 → ℂ), ℓs.Nodup → (∀ k, labelCount k t.2 = if k ∈ ℓs then 2 else 0) →
    ℓs.length ≤ n →
    semF ℓs (fun y => t.1 • wordEnv (DiracModelD.rules 4) y l t.2) x =
      fsum (DiracModelD.rules 4) x l (elimN 4 n t) := by
  induction n with
  | zero =>
    intro t ℓs x l _ _ hlen
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)]
    simp [semF, elimN, fsum]
  | succ n ih =>
    intro t ℓs x l hnd hc hlen
    cases hp : pickLabel t.2 with
    | none =>
      have hnil : ℓs = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro k hk
        have := hc k
        rw [pickLabel_none hp k, if_pos hk] at this
        omega
      subst hnil
      simp [semF, elimN, hp, fsum]
    | some a =>
      have hpos := pickLabel_pos hp
      have ha : a ∈ ℓs := by
        by_contra h'
        have := hc a; rw [if_neg h'] at this; omega
      have h2 : labelCount a t.2 = 2 := by rw [hc a, if_pos ha]
      obtain ⟨L, M, R, hsp, hw, hL, hM, hR⟩ := splitPair_spec a h2
      have hna : a ∉ ℓs.erase a := hnd.not_mem_erase
      rw [semF_perm (List.perm_cons_erase ha), semF_cons a _ _ _ hna]
      have hpt : ∀ y, ∑ μ : Fin 4, η μ • (t.1 • wordEnv (DiracModelD.rules 4)
          (Function.update y a (Pi.single μ 1)) l t.2) =
          ((elimTerm 4 a t).map fun t' => t'.1 • wordEnv (DiracModelD.rules 4) y l t'.2).sum := by
        intro y
        rw [hw, step_four a t.1 L M R hL hM hR y l]
        simp only [elimTerm, hsp, fsum]
      simp only [hpt]
      rw [semF_sum]
      simp only [elimN, hp, fsum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun t' ht' => ?_)
      simp only [elimTerm, hsp, List.mem_map] at ht'
      obtain ⟨t'', ht'', rfl⟩ := ht'
      refine ih _ _ x l (hnd.erase a) ?_ ?_
      · intro k
        have hperm := cpair_perm 4 M t'' ht''
        have hck := hc k
        rw [hw] at hck
        simp only [labelCount, List.countP_append, List.countP_cons] at hck ⊢
        rw [hperm.countP_eq]
        by_cases hk : k = a
        · subst hk
          simp only [labelCount] at hL hM hR
          rw [hL, hM, hR, if_neg hna]
        · have hk' : (Atom.idx a : Atom (Fin 4 → ℂ)).hasLabel k = false := by
            simp [Atom.hasLabel, Ne.symm hk]
          rw [hk'] at hck
          simp only [Bool.false_eq_true, if_false, add_zero] at hck
          simp only [List.mem_erase_of_ne hk]
          omega
      · rw [List.length_erase_of_mem ha]; omega

end Global

/-! ### CDR on flat lines and the full pipeline -/

section Pipeline

variable {V : Type*}

/-- **[N.U11.aux]** Whether an atom is `l̸_T`. -/
def Atom.isLT : Atom V → Bool
  | lT => true
  | _ => false

/-- **[N.U11.aux]** Number of `l̸_T` on a line. -/
def ltCount (w : List (Atom V)) : ℕ := w.countP Atom.isLT

/-- **[N.U11.aux]** First `l̸_T`: `w = p ++ l̸_T :: s`. -/
def splitLT : List (Atom V) → Option (List (Atom V) × List (Atom V))
  | [] => none
  | t :: w => if t.isLT then some ([], w) else (splitLT w).map fun ps => (t :: ps.1, ps.2)

/-- **[N.U11.aux]** The two `l̸_T`: `w = L ++ l̸_T :: M ++ l̸_T :: R`. -/
def splitLT2 (w : List (Atom V)) : Option (List (Atom V) × List (Atom V) × List (Atom V)) :=
  match splitLT w with
  | none => none
  | some (L, s) => (splitLT s).map fun MR => (L, MR.1, MR.2)

/-- **[N.U11.aux]** A label not used on the line. -/
def freshLabel (w : List (Atom V)) : ℕ := (w.filterMap Atom.label?).foldr max 0 + 1

/-- **[N.U11] CDR of a flat term** (Q-G6 (a)), as `(degree 0, coefficient of l_T²)`:
no `l̸_T`: unchanged; an odd number: `0` (angular average); two:
`l̸ M l̸ ↦ (l_T²/(d − 2)) (γ^a M γ_a − n̸ M n̸̄ − n̸̄ M n̸)` with a fresh label `a` (the transverse
metric `g_T = g − n n̄ − n̄ n`); four or more: `none` (not needed at one loop).

**All-orders:** degree ≥ 4 in `l̸_T` gives `none`; all orders needs higher-rank angular averages
(#51). -/
noncomputable def cdrTerm (n nb : V) (d : ℂ) (t : FTerm V) : Option (List (FTerm V) × List (FTerm V)) :=
  if ltCount t.2 = 0 then some ([t], [])
  else if ltCount t.2 % 2 = 1 then some ([], [])
  else if ltCount t.2 = 2 then
    match splitLT2 t.2 with
    | some (L, M, R) =>
      some ([], [(t.1 / (d - 2), L ++ Atom.idx (freshLabel t.2) :: (M ++ Atom.idx (freshLabel t.2) :: R)),
        (-(t.1 / (d - 2)), L ++ Atom.vec n :: (M ++ Atom.vec nb :: R)),
        (-(t.1 / (d - 2)), L ++ Atom.vec nb :: (M ++ Atom.vec n :: R))])
    | none => none
  else none

/-- **[N.U12.aux]** A line is label-free: only slashed vectors. -/
def labelFree (w : List (Atom V)) : Bool :=
  w.all fun t => match t with
    | Atom.vec _ => true
    | _ => false

/-- **[N.U12] The pipeline:** CDR of every term ([N.U11]), then elimination of every Lorentz pair
([N.U8]). Returns `(w₀, w₁)` with value `w₀ + l_T² w₁` ([N.U12a]), or `none` if a term has four or
more `l̸_T` or a label does not occur exactly twice. -/
noncomputable def uncrossSplit (n nb : V) (d : ℂ) (ts : List (FTerm V)) :
    Option (List (FTerm V) × List (FTerm V)) :=
  match ts.mapM (cdrTerm n nb d) with
  | none => none
  | some parts =>
    let ts0 := (parts.map Prod.fst).flatten.flatMap fun t => elimN d t.2.length t
    let ts1 := (parts.map Prod.snd).flatten.flatMap fun t => elimN d t.2.length t
    if (ts0 ++ ts1).all (fun t => labelFree t.2) then some (ts0, ts1) else none

variable [AddCommGroup V] [Module ℂ V]

/-- **[N.U12] The Dirac word of label-free terms**, `Σ c · v̸₁ ⋯ v̸ₖ` (no sandwich). -/
def toWord (ts : List (FTerm V)) : DiracWord V :=
  wsum (ts.map fun t => DiracWord.smul t.1
    (DiracWord.prod (t.2.map fun a => DiracWord.slash (a.vecOf (fun _ => 0) 0))))

variable {d : ℂ} {A : Type*} [Ring A] [Algebra ℂ A]

theorem wordEnv_labelFree (D : DiracTraceRules d V A) (x : ℕ → V) (l : V) (w : List (Atom V))
    (h : labelFree w = true) :
    wordEnv D x l w = (w.map fun a => D.γ (a.vecOf (fun _ => 0) 0)).prod := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp only [labelFree, List.all_cons, Bool.and_eq_true] at h
    rw [wordEnv_cons, ih h.2, List.map_cons, List.prod_cons]
    cases t <;> simp_all [Atom.vecOf]

/-- **[N.U12]** `toWord` evaluates to the value of the terms, for label-free terms (any label
vectors `x`, any `l`). -/
theorem eval_toWord (D : DiracTraceRules d V A) (x : ℕ → V) (l : V) (ts : List (FTerm V))
    (h : ∀ t ∈ ts, labelFree t.2 = true) : (toWord ts).eval D = fsum D x l ts := by
  induction ts with
  | nil => simp [toWord, wsum, LPoly.zeroW, fsum]
  | cons t ts ih =>
    simp only [toWord, List.map_cons, wsum, DiracWord.eval_add, DiracWord.eval_smul,
      DiracWord.eval_prod, List.map_map, Function.comp_def, DiracWord.eval_slash] at ih ⊢
    rw [fsum_cons, ih (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')),
      wordEnv_labelFree D x l t.2 (h t (List.mem_cons_self ..))]

end Pipeline

/-! ### Checks -/

section Checks

open DiracModel4

/-- **[N.U13] Check, every `d`:** the crossed contraction `γ^ν γ^ρ γ_ν γ_ρ` reduces to
`2d − d² = −d(d − 2)`, the textbook value. -/
theorem crossed_four_gammas (d : ℂ) (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ) :
    fsum (DiracModelD.rules d) x l
        (elimN d 2 ((1 : ℂ), [Atom.idx 0, Atom.idx 1, Atom.idx 0, Atom.idx 1])) =
      (2 * d - d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp [elimN, pickLabel, innermost, Atom.label?, elimTerm, splitPair, splitAux, Atom.hasLabel,
    cpair, cpairRev, fsum, wordEnv]
  module

/-- **[N.U14.aux]** At `d = 4`, `S₄(X) − n̸ X n̸̄ − n̸̄ X n̸ = −(γ₁ X γ₁ + γ₂ X γ₂)` for every matrix
(the transverse contraction, `n = e₀ + e₃`, `n̄ = (e₀ − e₃)/2`). -/
theorem S4_transverse (X : Matrix (Fin 4) (Fin 4) ℂ) :
    S4 X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP =
      -(DiracModel4.γ FourD.e1 * X * DiracModel4.γ FourD.e1 +
        DiracModel4.γ FourD.e2 * X * DiracModel4.γ FourD.e2) := by
  have hn : FourD.nP = Pi.single 0 1 + Pi.single 3 1 := by
    funext i; fin_cases i <;> simp [FourD.nP]
  have hm : FourD.nM = (1 / 2 : ℂ) • (Pi.single 0 1 - Pi.single 3 1) := by
    funext i; fin_cases i <;> simp [FourD.nM] <;> norm_num
  have h1 : FourD.e1 = Pi.single 1 1 := by funext i; fin_cases i <;> simp [FourD.e1]
  have h2 : FourD.e2 = Pi.single 2 1 := by funext i; fin_cases i <;> simp [FourD.e2]
  rw [hn, hm, h1, h2]
  simp only [S4, Fin.sum_univ_four, η, map_add, map_sub, map_smul]
  simp only [Fin.isValue, ite_true, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ite_false, one_smul]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul]
  module

/-- **[N.U14] CDR on a flat line is the angular average at `d = 4`:** for
`l = a e₁ + b e₂`, `l⊥ = −b e₁ + a e₂` and any frame `L`, `R`, the orbit average of `L l̸ X l̸ R`
is `(l_T²/2) · L (S₄(X) − n̸ X n̸̄ − n̸̄ X n̸) R` with `l_T² = −(a² + b²)`: the fresh pair of
`cdrTerm` contracted by the index sum ([N.U9]), minus the `n`, `n̄` terms. -/
theorem orbit_average_four (L X R : Matrix (Fin 4) (Fin 4) ℂ) (a b : ℝ) :
    (1 / 4 : ℂ) • (L * DiracModel4.γ ((a : ℂ) • FourD.e1 + (b : ℂ) • FourD.e2) * X *
          DiracModel4.γ ((a : ℂ) • FourD.e1 + (b : ℂ) • FourD.e2) * R +
        L * DiracModel4.γ (-((a : ℂ) • FourD.e1 + (b : ℂ) • FourD.e2)) * X *
          DiracModel4.γ (-((a : ℂ) • FourD.e1 + (b : ℂ) • FourD.e2)) * R +
        L * DiracModel4.γ ((-(b : ℂ)) • FourD.e1 + (a : ℂ) • FourD.e2) * X *
          DiracModel4.γ ((-(b : ℂ)) • FourD.e1 + (a : ℂ) • FourD.e2) * R +
        L * DiracModel4.γ (-((-(b : ℂ)) • FourD.e1 + (a : ℂ) • FourD.e2)) * X *
          DiracModel4.γ (-((-(b : ℂ)) • FourD.e1 + (a : ℂ) • FourD.e2)) * R) =
      (-((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 2) •
        (L * (S4 X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
          DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) * R) := by
  rw [S4_transverse]
  simp only [map_neg, map_add, map_smul, neg_mul, mul_neg, neg_neg, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_assoc, smul_neg]
  module

/-- **[N.U15.aux]** Value of the transverse sandwich word: `γ^μ M γ_μ − n̸ M n̸̄ − n̸̄ M n̸`. -/
theorem eval_sandwichT_eq {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A]
    [Algebra ℂ A] (D : DiracTraceRules d V A) (n nb : V) (w : DiracWord V) :
    (sandwichT n nb w).eval D =
      swLin D (w.eval D) - D.γ n * w.eval D * D.γ nb - D.γ nb * w.eval D * D.γ n := by
  simp only [sandwichT, DiracWord.eval_add, DiracWord.eval_smul, DiracWord.eval_mul,
    DiracWord.eval_slash, eval_sandwich_eq]
  module

/-- **[N.U15] Composition with the nested CDR in every `d`:** the three terms of `cdrTerm` for
`L l̸ M l̸ R` — the fresh pair, eliminated by [N.U3], minus the `n̸ ⋯ n̸̄` and `n̸̄ ⋯ n̸` terms — give
`c · L (γ^μ M γ_μ − n̸ M n̸̄ − n̸̄ M n̸) R` in `DiracModelD.rules d`, the transverse sandwich
`sandwichT` of the nested CDR [N.D7], [N.D9] ([N.U15.aux]). -/
theorem cdr_pair_rules (d : ℂ) (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ) (c : ℂ)
    (n nb : Fin 4 → ℂ) (L M R : List (Atom (Fin 4 → ℂ))) :
    fsum (DiracModelD.rules d) x l ((cpair d M).map fun t' => (c * t'.1, L ++ t'.2 ++ R)) -
        c • (wordEnv (DiracModelD.rules d) x l L *
          (DiracModel4.γ n * wordEnv (DiracModelD.rules d) x l M * DiracModel4.γ nb) *
          wordEnv (DiracModelD.rules d) x l R) -
        c • (wordEnv (DiracModelD.rules d) x l L *
          (DiracModel4.γ nb * wordEnv (DiracModelD.rules d) x l M * DiracModel4.γ n) *
          wordEnv (DiracModelD.rules d) x l R) =
      c • (wordEnv (DiracModelD.rules d) x l L *
        (swLin (DiracModelD.rules d) (wordEnv (DiracModelD.rules d) x l M) -
          DiracModel4.γ n * wordEnv (DiracModelD.rules d) x l M * DiracModel4.γ nb -
          DiracModel4.γ nb * wordEnv (DiracModelD.rules d) x l M * DiracModel4.γ n) *
        wordEnv (DiracModelD.rules d) x l R) := by
  rw [fsum_map_frame, fsum_cpair_rules]
  simp only [mul_sub, sub_mul, smul_sub]

end Checks

end Chain

end DISFact
