import DISFact.Foundations.Dirac

/-!
# Chapter 1 — Foundations: a model of `DiracTraceRules d` for every `d ∈ ℂ` (B14)

We keep the four-dimensional Dirac representation of `DiracModel4` (vectors `Fin 4 → ℂ`,
Minkowski metric, `4 × 4` matrices, matrix trace) and change only the index contraction:

  `contract_d B = ∑_μ η_μμ B(e_μ, e_μ) + (d − 4) · γ₅ γ⁰ B(e₀, e₀) γ⁰ γ₅`.

On a sandwich `B = (x, y) ↦ x̸ X y̸` the extra term is `(d − 4) γ₅ X γ₅`, i.e. `(d − 4) (−1)ᵏ X`
for a product `X` of `k` slashed vectors. This is what `d − 4` further directions, orthogonal to
the four physical ones and with Dirac matrices anticommuting with the physical ones, contribute
to `γ^μ X γ_μ` (the 't Hooft–Veltman split `d = 4 + (d − 4)`). The extra term is a linear
function of `B`, so no choice of complement is needed and the model is explicit.

Since `contract` is an abstract linear map in `DiracTraceRules`, the dimension of `V` does not pin
`d`: the model shows that the fields of `DiracTraceRules` are consistent for every `d`.
-/

namespace DISFact

namespace DiracModelD

open DiracModel4

/-- **[F1.M.1]** The basis vector `e₀` (time direction, `g(e₀, e₀) = 1`). -/
noncomputable def e0 : Fin 4 → ℂ := Pi.single 0 1

/-- **[F1.M.1]** `γ⁰ γ⁰ = 1`. -/
theorem γe0_mul_self : DiracModel4.γ e0 * DiracModel4.γ e0 = 1 := by
  rw [DiracModel4.slash_mul_self]
  simp [DiracModel4.g, e0]

/-- **[F1.M.2] The extra-dimensional part of the contraction**
`B ↦ γ₅ γ⁰ B(e₀, e₀) γ⁰ γ₅`. On a sandwich it gives `γ₅ X γ₅` (`hidden_sandwich`). -/
noncomputable def hidden :
    ((Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ]
      Matrix (Fin 4) (Fin 4) ℂ where
  toFun B := γ5 * DiracModel4.γ e0 * B e0 e0 * DiracModel4.γ e0 * γ5
  map_add' B B' := by simp [mul_add, add_mul]
  map_smul' c B := by simp [mul_smul_comm, smul_mul_assoc]

/-- **[F1.M.2]** `hidden (x̸ X y̸) = γ₅ X γ₅`. -/
theorem hidden_sandwich (X : Matrix (Fin 4) (Fin 4) ℂ) :
    hidden (DiracTraceRules.sandwich DiracModel4.γ X) = γ5 * X * γ5 := by
  change γ5 * DiracModel4.γ e0 * (DiracModel4.γ e0 * X * DiracModel4.γ e0) *
    DiracModel4.γ e0 * γ5 = _
  have h := γe0_mul_self
  calc γ5 * DiracModel4.γ e0 * (DiracModel4.γ e0 * X * DiracModel4.γ e0) *
        DiracModel4.γ e0 * γ5
      = γ5 * (DiracModel4.γ e0 * DiracModel4.γ e0) * X *
          (DiracModel4.γ e0 * DiracModel4.γ e0) * γ5 := by simp only [mul_assoc]
    _ = γ5 * X * γ5 := by rw [h, mul_one, mul_one]

/-- **[F1.M.3]** `γ₅ (a̸₁ ⋯ a̸ₙ) γ₅ = (−1)ⁿ a̸₁ ⋯ a̸ₙ`. -/
theorem γ5_conj_prod (l : List (Fin 4 → ℂ)) :
    γ5 * (l.map DiracModel4.γ).prod * γ5 =
      (-1 : ℂ) ^ l.length • (l.map DiracModel4.γ).prod := by
  rw [mul_assoc, prod_mul_γ5, mul_smul_comm, ← mul_assoc, γ5_mul_self, one_mul]

/-- **[F1.M.4] The `d`-dimensional index contraction**
`B ↦ ∑_μ η_μμ B(e_μ, e_μ) + (d − 4) γ₅ γ⁰ B(e₀, e₀) γ⁰ γ₅`. -/
noncomputable def contract (d : ℂ) :
    ((Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ) →ₗ[ℂ]
      Matrix (Fin 4) (Fin 4) ℂ :=
  DiracModel4.contract + (d - 4) • hidden

/-- **[F1.M.4]** At `d = 4` the contraction is the four-dimensional one of `DiracModel4`. -/
theorem contract_four : contract 4 = DiracModel4.contract := by
  simp [contract]

/-- **[F1.M.4]** The contraction of a sandwich: `γ^μ X γ_μ = (γ^μ X γ_μ)₄ + (d − 4) γ₅ X γ₅`. -/
theorem contract_sandwich (d : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    contract d (DiracTraceRules.sandwich DiracModel4.γ X) =
      DiracModel4.contract (DiracTraceRules.sandwich DiracModel4.γ X) +
        (d - 4) • (γ5 * X * γ5) := by
  simp [contract, hidden_sandwich]

/-- **[F1.M.5] The model of `DiracTraceRules d` for every `d ∈ ℂ`**: the four-dimensional Dirac
matrices of `DiracModel4` with the contraction `contract d`. -/
noncomputable def rules (d : ℂ) :
    DiracTraceRules d (Fin 4 → ℂ) (Matrix (Fin 4) (Fin 4) ℂ) where
  g := DiracModel4.g
  g_symm v w := by simp [DiracModel4.g]; ring
  γ := DiracModel4.γ
  tr := Matrix.traceLinearMap (Fin 4) ℂ ℂ
  anticomm := DiracModel4.anticomm
  tr_one := by simp
  tr_mul_comm a b := Matrix.trace_mul_comm a b
  tr_odd l hl := trace_prod_odd l hl
  contract := contract d
  contract_metric := by
    have h4 : DiracModel4.contract
        (DiracModel4.g.compr₂ (Algebra.linearMap ℂ (Matrix (Fin 4) (Fin 4) ℂ))) =
          (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [DiracModel4.contract, DiracModel4.g, η, Fin.sum_univ_four] <;> norm_num
    have hh : hidden (DiracModel4.g.compr₂ (Algebra.linearMap ℂ (Matrix (Fin 4) (Fin 4) ℂ))) =
        1 := by
      change γ5 * DiracModel4.γ e0 * algebraMap ℂ _ (DiracModel4.g e0 e0) *
        DiracModel4.γ e0 * γ5 = 1
      have hg : DiracModel4.g e0 e0 = 1 := by simp [DiracModel4.g, e0]
      rw [hg, map_one, mul_one, mul_assoc γ5, γe0_mul_self, mul_one, γ5_mul_self]
    simp only [contract, LinearMap.add_apply, LinearMap.smul_apply, h4, hh,
      Algebra.algebraMap_eq_smul_one, ← add_smul]
    congr 1; ring
  contract_gamma := by
    have hs : (LinearMap.mul ℂ (Matrix (Fin 4) (Fin 4) ℂ)).compl₁₂ DiracModel4.γ DiracModel4.γ =
        DiracTraceRules.sandwich DiracModel4.γ 1 := by
      exact LinearMap.ext fun x => LinearMap.ext fun y => by simp
    rw [hs, contract_sandwich, contract_sandwich_one', mul_one, γ5_mul_self,
      Algebra.algebraMap_eq_smul_one, ← add_smul]
    congr 1; ring
  contract_sandwich_one a := by
    have h5 := γ5_conj_prod [a]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil] at h5
    rw [contract_sandwich, contract_sandwich_slash, h5]
    module
  contract_sandwich_two a b := by
    have h5 := γ5_conj_prod [a, b]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil] at h5
    rw [contract_sandwich, contract_sandwich_slash_two, h5, Algebra.algebraMap_eq_smul_one]
    module
  contract_sandwich_three a b c := by
    have h5 := γ5_conj_prod [a, b, c]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_cons, List.length_nil] at h5
    rw [contract_sandwich, contract_sandwich_slash_three, mul_assoc (DiracModel4.γ a), h5]
    module
  tr_reverse l := by
    have h := congrArg Matrix.trace (prod_transpose l)
    rw [Matrix.trace_transpose, Matrix.trace_smul, mul_assoc, Matrix.trace_mul_comm,
      mul_assoc, neg_C_mul_C, mul_one] at h
    simp only [Matrix.traceLinearMap_apply]
    rcases Nat.even_or_odd l.length with he | ho
    · rw [h, he.neg_one_pow, one_smul]
    · rw [trace_prod_odd l ho, trace_prod_odd l.reverse (by rwa [List.length_reverse])]

/-- **[F1.M.5]** The contraction of `rules d` is `contract d`. -/
@[simp] theorem rules_contract (d : ℂ) : (rules d).contract = contract d := rfl

end DiracModelD

/-- **[F1.M.6] Consistency of the Dirac trace rules in every dimension (B14).** For every
`d ∈ ℂ` the structure `DiracTraceRules d` has a model, on the four-dimensional vectors and
`4 × 4` matrices with the `d`-dimensional contraction `DiracModelD.contract d`. -/
theorem diracTraceRules_nonempty (d : ℂ) :
    Nonempty (DiracTraceRules d (Fin 4 → ℂ) (Matrix (Fin 4) (Fin 4) ℂ)) :=
  ⟨DiracModelD.rules d⟩

/-- **[F1.M.6]** Existential form of `diracTraceRules_nonempty`. -/
theorem diracTraceRules_exists (d : ℂ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (A : Type) (_ : Ring A)
      (_ : Algebra ℂ A), Nonempty (DiracTraceRules d V A) :=
  ⟨Fin 4 → ℂ, inferInstance, inferInstance, Matrix (Fin 4) (Fin 4) ℂ, inferInstance,
    inferInstance, diracTraceRules_nonempty d⟩

end DISFact
