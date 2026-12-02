import DISFact.DimReg.WilsonAxioms

/-!
# Chapter 2 — Dimensional regularization: one-loop master integrals (sanity tests)

Euclidean one-loop integrals in total dimension `s`, computed with the radial-continuation
functional `radialDimReg`.
-/

namespace DISFact.DR

open Complex Filter

/-- **[P0.M1] (TODO) Massive tadpole:**
`∫ dˢk (k² + M²)^{−b} = π^{s/2} Γ(b − s/2)/Γ(b) · M^{s−2b}` (off a discrete set of `s`). -/
theorem tadpole (b : ℂ) {M : ℝ} (hM : 0 < M) :
    (fun s => radialDimReg.integral s 0 (propagatorIntegrand 0 0 M b)) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b * (M : ℂ) ^ (s - 2 * b) := by
  sorry

/-- **[P0.M2] (TODO) Massless bubble:** for an external momentum `p ≠ 0` (one parallel dimension),
`∫ dˢk (k²)^{−a} ((k+p)²)^{−b}
  = π^{s/2} (p²)^{s/2−a−b} Γ(a+b−s/2) Γ(s/2−a) Γ(s/2−b) / (Γ(a) Γ(b) Γ(s−a−b))`. -/
theorem masslessBubble (a b : ℂ) (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    (fun s => radialDimReg.integral s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]))
      =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b)) := by sorry

/-- **[P0.M3] (TODO) Massless tadpole vanishes** (scaleless). -/
theorem masslessTadpole (b : ℂ) :
    (fun s => radialDimReg.integral s 0 (propagatorIntegrand 0 0 0 b)) =ᶠ[codiscrete ℂ]
      fun _ => 0 := by sorry

end DISFact.DR
