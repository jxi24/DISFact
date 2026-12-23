import DISFact.DimReg.SplitBubble
import DISFact.DimReg.BubbleIBP

/-!
# Chapter 2 — The massless bubble [P0.M2]: helpers

Helpers for [P0.M2] `masslessBubble` (`OpenTasks.lean`, issue #37). On the convergent strip
`Re a, Re b > 0` the value is [P0.G3] (`splitGood_masslessBubble_aux`), since
`radialDimReg.integral s 1 = splitDR 1 · s` by definition. The remaining exponents (`Re a ≤ 0` or
`Re b ≤ 0`) follow from the strip by the IBP raising recurrences of `BubbleIBP.lean`
([P0.M2.14]), modulo the two TODO IBP identities [P0.M2.5], [P0.M2.6] (`NOTES/blockers/B97.md`).
-/

namespace DISFact.DR

open Complex Filter

/-- **[P0.M2.1] Massless bubble on the convergent strip.** For `Re a, Re b > 0` and `p ≠ 0`, the
regulated massless bubble has the closed form of [P0.M2] off a discrete set of `s` ([P0.G3]). -/
theorem masslessBubble_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    (fun s => radialDimReg.integral s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]))
      =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b)) :=
  (splitGood_masslessBubble_aux ha hb p hp).2

/-- **[P0.M2.2] Massless bubble off the convergent strip.** The closed form of [P0.M2]
when `Re a ≤ 0` or `Re b ≤ 0`: [P0.M2.14] (IBP recurrences down from the strip), which still
depends on the TODO IBP identities [P0.M2.5], [P0.M2.6] (`NOTES/blockers/B97.md`). -/
theorem masslessBubble_of_not_re_pos {a b : ℂ} (hab : ¬(0 < a.re ∧ 0 < b.re))
    (p : EuclideanSpace ℝ (Fin 1)) (hp : p ≠ 0) :
    (fun s => radialDimReg.integral s 1 (propagatorProduct 1 [(0, 0, a), (p, 0, b)]))
      =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * ((‖p‖ ^ 2 : ℝ) : ℂ) ^ (s / 2 - a - b) *
          (Gamma (a + b - s / 2) * Gamma (s / 2 - a) * Gamma (s / 2 - b)) /
          (Gamma a * Gamma b * Gamma (s - a - b)) :=
  bubbleI_eq_bubbleG a b p hp

end DISFact.DR
