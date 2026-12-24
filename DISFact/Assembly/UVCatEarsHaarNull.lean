import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# [R.15a.3.E.h2w38] Affine hyperplanes are Haar-null

Moved unchanged from `UVCatEarsCtFGNull.lean`, so that [R.15a.3.E.h2w73] does not depend on the
`ctQuark` files.
-/

namespace DISFact.CtGraphs

open MeasureTheory

/-- **[R.15a.3.E.h2w38] Affine hyperplanes are Haar-null**: for a nonzero linear functional `φ` on a
finite-dimensional real normed space, `φ x ≠ b` for almost every `x`. -/
theorem ae_linearMap_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (φ : E →ₗ[ℝ] ℝ) {x₀ : E} (hx₀ : φ x₀ ≠ 0) (b : ℝ) : ∀ᵐ x ∂μ, φ x ≠ b := by
  set y : E := (b / φ x₀) • x₀ with hy
  have hφy : φ y = b := by rw [hy, map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀]
  have hker : LinearMap.ker φ ≠ ⊤ := fun h => hx₀ (by
    have : x₀ ∈ LinearMap.ker φ := h ▸ Submodule.mem_top
    simpa using this)
  rw [ae_iff]
  have e : {x | ¬ φ x ≠ b} = (fun x => x + -y) ⁻¹' (LinearMap.ker φ : Set E) := by
    ext x; simp [← hφy, add_neg_eq_zero]
  rw [e, measure_preimage_add_right]
  exact Measure.addHaar_submodule μ _ hker

end DISFact.CtGraphs
