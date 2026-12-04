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

end Chain

end DISFact
