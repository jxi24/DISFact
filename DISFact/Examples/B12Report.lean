import DISFact.Renorm.MSbar

/-!
# Examples for the B12 report (`NOTES/report-agent-M-B12.md`)

Illustrations, not library results (project lead's review of PR #8, 2026-12-03). Nothing in the
library depends on this file.

* **[B12.v1]** Lebesgue's junk value: a positive, non-integrable function has Bochner integral `0`.
  This is what `∫ ℓ, regionRemainder … ∂cutMeasure Γ` returned in the old form of [R.15] at a `Q`
  where the remainder is not integrable.
* **[B12.v2]** The shape of the P5.1 assembly step: eventual identities plus a big-O bound.
-/

namespace DISFact.B12Report

open Filter Asymptotics MeasureTheory Set

/-- **[B12.v1] The junk integral is a real obstruction.** `x ↦ x⁻¹` is positive on `(0, 1]` and
not integrable there, and its Bochner integral is `0`. So an identity of the old [R.15] shape
`F = ∫ r + (region terms)` that holds for every `Q > 0` silently drops `r` at any `Q` where `r` is
not integrable. -/
theorem inv_junk :
    ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) ∧ (∫ x in Ioc (0 : ℝ) 1, x⁻¹) = 0 ∧
      ∀ x ∈ Ioc (0 : ℝ) 1, 0 < x⁻¹ := by
  have h : ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, intervalIntegrable_inv_iff]
    simp
  exact ⟨h, integral_undef h, fun x hx => inv_pos.2 hx.1⟩

/-- **[B12.v2] Abstract assembly with eventual identities.** If `F = A + B` and `B = C` for all
large `Q`, and `A = O(g)`, then `F − C = O(g)`. -/
theorem assemble {F A B C : ℝ → ℂ} {g : ℝ → ℝ}
    (hsplit : ∀ᶠ Q in atTop, F Q = A Q + B Q) (hA : A =O[atTop] g)
    (hB : ∀ᶠ Q in atTop, B Q = C Q) : (fun Q => F Q - C Q) =O[atTop] g :=
  hA.congr' (by filter_upwards [hsplit, hB] with Q h1 h2; rw [h1, h2]; ring)
    (EventuallyEq.refl _ _)

end DISFact.B12Report
