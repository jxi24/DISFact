import DISFact.DimReg.LebesgueProofInf

/-!
# Decay at infinity of integrands with integrable lift (P0a.4, step B3 → B4 interface)

`InfDecay r f a` is what step B4 (continuation of the outer piece) uses, and what step B3 (vanishing
of the critical homogeneous terms) provides for some `a > r + m` (`NOTES/blockers/B98.md`).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology

namespace DR

/-- **[P0a.4.60] Decay of order `a` at infinity:** `f v ρ = g v (ρ²)`, and for almost every `v` with
`‖v‖ ≥ R`: `g v` is holomorphic on `‖u‖ < ‖v‖² / 4` with `‖g v u‖ ≤ C ‖v‖^{−a}` there, and
`‖f v ρ‖ ≤ C n^{−a}` for all `ρ > 0`, with `n = √(‖v‖² + ρ²)`. -/
def InfDecay (r : ℕ) (f : DRIntegrand r) (a : ℝ) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin r) → ℂ → ℂ,
    (∀ v (ρ : ℝ), 0 ≤ ρ → f v ρ = g v ((ρ : ℂ) ^ 2)) ∧
    ∃ R C : ℝ, 1 ≤ R ∧ 0 ≤ C ∧ ∀ᵐ v : EuclideanSpace ℝ (Fin r), R ≤ ‖v‖ →
      DifferentiableOn ℂ (g v) (Metric.ball 0 (‖v‖ ^ 2 / 4)) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) (‖v‖ ^ 2 / 4), ‖g v u‖ ≤ C * ‖v‖ ^ (-a)) ∧
      ∀ ρ : ℝ, 0 < ρ → ‖f v ρ‖ ≤ C * infSize v ((ρ : ℂ) ^ 2) ^ (-a)

end DR

end DISFact
