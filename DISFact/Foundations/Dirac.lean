import Mathlib

/-!
# Chapter 1 — Foundations: the Dirac algebra in `d` dimensions

The `d`-dimensional Dirac algebra is stated axiomatically (blueprint ch. 1): an abstract
`ℂ`-algebra `A` with a linear map `γ : V → A` from an abstract "vector" space `V` carrying a
symmetric bilinear metric `g`, the Clifford relation, a cyclic trace with `tr 1 = 4`, vanishing
traces of odd products (no `γ₅` is needed for unpolarized photon DIS), and an abstract index
contraction realising `g^μ_μ = d` and `γ^μ γ_μ = d`.

**Convention (pending confirmation, `NOTES/questions.md` Q2):** `tr 1 = 4` in `d` dimensions.
-/

namespace DISFact

/-- **[F1.D1] Dirac trace rules in `d` dimensions** (axiomatic; no `γ₅`).
`slash v = γ v` is `v̸`. -/
structure DiracTraceRules (d : ℂ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (A : Type*) [Ring A] [Algebra ℂ A] where
  /-- the metric `g(v, w) = v·w` -/
  g : LinearMap.BilinForm ℂ V
  /-- the metric is symmetric -/
  g_symm : ∀ v w, g v w = g w v
  /-- Dirac matrices: `v ↦ v̸` -/
  γ : V →ₗ[ℂ] A
  /-- the Dirac trace -/
  tr : A →ₗ[ℂ] ℂ
  /-- Clifford relation `{v̸, w̸} = 2 v·w` -/
  anticomm : ∀ v w, γ v * γ w + γ w * γ v = algebraMap ℂ A (2 * g v w)
  /-- normalization `tr 1 = 4` -/
  tr_one : tr 1 = 4
  /-- cyclicity of the trace -/
  tr_mul_comm : ∀ a b, tr (a * b) = tr (b * a)
  /-- traces of odd numbers of Dirac matrices vanish -/
  tr_odd : ∀ l : List V, Odd l.length → tr (l.map γ).prod = 0
  /-- abstract index contraction `X ↦ X^μ_μ` of a bilinear `A`-valued expression -/
  contract : (V →ₗ[ℂ] V →ₗ[ℂ] A) →ₗ[ℂ] A
  /-- `g^μ_μ = d` -/
  contract_metric : contract (g.compr₂ (Algebra.linearMap ℂ A)) = algebraMap ℂ A d
  /-- `γ^μ γ_μ = d` -/
  contract_gamma : contract ((LinearMap.mul ℂ A).compl₁₂ γ γ) = algebraMap ℂ A d

namespace DiracTraceRules

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[F1.D2] (TODO)** `v̸ v̸ = v²`. -/
theorem slash_mul_self (v : V) : D.γ v * D.γ v = algebraMap ℂ A (D.g v v) := by sorry

/-- **[F1.D3] (TODO)** Two-gamma trace `tr(a̸ b̸) = 4 a·b`. -/
theorem tr_two (a b : V) : D.tr (D.γ a * D.γ b) = 4 * D.g a b := by sorry

/-- **[F1.D4] (TODO)** Four-gamma trace
`tr(a̸ b̸ c̸ e̸) = 4 (a·b c·e − a·c b·e + a·e b·c)`. -/
theorem tr_four (a b c e : V) :
    D.tr (D.γ a * D.γ b * D.γ c * D.γ e) =
      4 * (D.g a b * D.g c e - D.g a c * D.g b e + D.g a e * D.g b c) := by sorry

end DiracTraceRules

/-- **[F1.D5] (TODO)** Consistency: the trace rules are realized at `d = 4` by `4 × 4` complex
matrices (so the structure is not vacuous). -/
theorem diracTraceRules_four_nonempty :
    Nonempty (DiracTraceRules 4 (Fin 4 → ℂ) (Matrix (Fin 4) (Fin 4) ℂ)) := by sorry

end DISFact
