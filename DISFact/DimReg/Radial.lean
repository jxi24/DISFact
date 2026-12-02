import Mathlib

/-!
# Chapter 2 — Dimensional regularization: radial integrals

Blueprint "Dimensional regularization by radial continuation", steps 2 and 4.
A radially symmetric integrand in complex dimension `s` is integrated as
`∫ dˢk f(|k|) := (2π^{s/2}/Γ(s/2)) ∫₀^∞ dr r^{s−1} f(r)`.

The concrete class `f(r) = r^a (r² + M²)^{−b}` has the closed form
`∫₀^∞ r^{s−1} (r² + M²)^{−b} dr = M^{s−2b} Γ(s/2) Γ(b − s/2) / (2 Γ(b))`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set

/-- **[P0.d1] Area of the unit sphere in complex dimension `s`:** `2 π^{s/2} / Γ(s/2)`. -/
noncomputable def sphereArea (s : ℂ) : ℂ := 2 * (Real.pi : ℂ) ^ (s / 2) / Gamma (s / 2)

/-- **[P0.d2] Radial integral** `∫₀^∞ r^{s−1} f(r) dr` (Lebesgue integral; Mathlib's junk value `0`
when the integrand is not integrable). -/
noncomputable def radialIntegral (s : ℂ) (f : ℝ → ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * f r

/-- **[P0.d3] Closed form of the propagator radial integral**
`M^{s−2b} Γ(s/2) Γ(b − s/2) / (2 Γ(b))`. This is the definition of its continuation in `s`. -/
noncomputable def propagatorClosedForm (s b : ℂ) (M : ℝ) : ℂ :=
  (M : ℂ) ^ (s - 2 * b) * Gamma (s / 2) * Gamma (b - s / 2) / (2 * Gamma b)

/-- **[P0.1] (TODO) Convergence of the propagator radial integral.** For `M > 0` and
`0 < Re(s + a) < 2 Re b`, `r^{s−1} r^a (r² + M²)^{−b}` is integrable on `(0, ∞)`. -/
theorem integrableOn_propagator {a b s : ℂ} {M : ℝ} (hM : 0 < M) (h₁ : 0 < (s + a).re)
    (h₂ : (s + a).re < 2 * b.re) :
    IntegrableOn
      (fun r : ℝ => (r : ℂ) ^ (s - 1) * ((r : ℂ) ^ a * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b)))
      (Ioi 0) := by sorry

/-- **[P0.2] (TODO) Closed form of the propagator radial integral.** For `M > 0` and
`0 < Re(s + a) < 2 Re b`,
`∫₀^∞ r^{s−1} r^a (r² + M²)^{−b} dr = M^{s+a−2b} Γ((s+a)/2) Γ(b − (s+a)/2) / (2 Γ(b))`. -/
theorem radialIntegral_propagator {a b s : ℂ} {M : ℝ} (hM : 0 < M) (h₁ : 0 < (s + a).re)
    (h₂ : (s + a).re < 2 * b.re) :
    radialIntegral s (fun r => (r : ℂ) ^ a * ((r : ℂ) ^ 2 + (M : ℂ) ^ 2) ^ (-b)) =
      propagatorClosedForm (s + a) b M := by sorry

/-- **[P0a.1] (TODO) Sphere area at integer dimension.** For `n ≥ 1`,
`2π^{n/2}/Γ(n/2) = n · vol(B¹ ⊂ ℝⁿ)`. -/
theorem sphereArea_natCast (n : ℕ) (hn : 1 ≤ n) :
    sphereArea n = n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by sorry

/-- **[P0a.2] (TODO) Polar decomposition.** For `n ≥ 1` and every `f`,
`∫_{ℝⁿ} f(‖x‖) dx = (2π^{n/2}/Γ(n/2)) ∫₀^∞ r^{n−1} f(r) dr`
(both sides use Mathlib's junk value `0` when not integrable; cf. `integral_fun_norm_addHaar`). -/
theorem integral_fun_norm_eq (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ = sphereArea n * radialIntegral n f := by sorry

/-- **[P0a.3] (TODO) The Euclidean propagator integral at integer dimension.** For `n ≥ 1`,
`M > 0`, `n < 2 Re b`:
`∫_{ℝⁿ} (‖x‖² + M²)^{−b} dx = π^{n/2} Γ(b − n/2) / Γ(b) · M^{n−2b}`. -/
theorem integral_propagator_euclidean (n : ℕ) (hn : 1 ≤ n) {b : ℂ} {M : ℝ} (hM : 0 < M)
    (hb : (n : ℝ) < 2 * b.re) :
    ∫ x : EuclideanSpace ℝ (Fin n), (((‖x‖ ^ 2 + M ^ 2 : ℝ)) : ℂ) ^ (-b) =
      (Real.pi : ℂ) ^ ((n : ℂ) / 2) * Gamma (b - n / 2) / Gamma b *
        (M : ℂ) ^ ((n : ℂ) - 2 * b) := by
  sorry

end DISFact.DR
