import DISFact.Assembly.UVCatEarsOrdinaryN2

/-!
# [R.15a.3.E.h2m] Furry pairing for the N2 quark triangle: abstract helpers (B67)

The two N2 labellings `Γ` and `Γ.relabel 1 (swap h₀ h₁)` (the target gluon legs `h₀`, `h₁`
exchanged) differ by the orientation of the closed quark loop. Their integrands are opposite at
mirrored loop momentum (charge conjugation: three vector vertices). This file holds the
orientation-free pieces of that argument:
* [h2m1] trace reversal of a closed loop of `vertex · propagator` slash pairs;
* [h2m2] negating every propagator momentum gives `(−1)ⁿ`;
* [h2m3] the Furry identity for a closed loop with `n` vector vertices (both together);
* [h2m4] two integrands that are opposite under a measure-preserving involution of the
  integration variables have opposite integrals.
Numeric check of the pairing with the Lean conventions: `scripts/furry_n2_check.py`.
-/

namespace DISFact.CtGraphs

open MeasureTheory

namespace Furry

variable {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*} [Ring A] [Algebra ℂ A]
  (D : DiracTraceRules d V A)

/-- **[R.15a.3.E.h2m1a]** A product of slash pairs is the product of the flattened slash list. -/
theorem prod_pairs_eq_flatMap (l : List (V × V)) :
    (l.map fun xp => D.γ xp.1 * D.γ xp.2).prod =
      ((l.flatMap fun xp => [xp.1, xp.2]).map D.γ).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih, mul_assoc]

/-- **[R.15a.3.E.h2m1b]** The reversed product of swapped slash pairs is the product of the
reversed flattened slash list. -/
theorem prod_pairs_reverse_eq_flatMap (l : List (V × V)) :
    (l.reverse.map fun xp => D.γ xp.2 * D.γ xp.1).prod =
      (((l.flatMap fun xp => [xp.1, xp.2]).reverse).map D.γ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.flatMap_cons,
      List.reverse_append, List.map_append, List.prod_append]
    simp

/-- **[R.15a.3.E.h2m1] Trace reversal of a closed loop of slash pairs**: reading the loop
`x̸₁ p̸₁ x̸₂ p̸₂ ⋯` backwards, `tr(∏ᵢ x̸ᵢ p̸ᵢ) = tr(∏ᵢ (reversed) p̸ᵢ x̸ᵢ)`
([F1.D1] `tr_reverse`). -/
theorem tr_prod_pairs_reverse (l : List (V × V)) :
    D.tr (l.map fun xp => D.γ xp.1 * D.γ xp.2).prod =
      D.tr (l.reverse.map fun xp => D.γ xp.2 * D.γ xp.1).prod := by
  rw [prod_pairs_eq_flatMap, prod_pairs_reverse_eq_flatMap, D.tr_reverse]

/-- **[R.15a.3.E.h2m2] Mirrored propagator momenta**: negating every propagator momentum of a
product of `n` slash pairs multiplies it by `(−1)ⁿ`. -/
theorem prod_pairs_neg (l : List (V × V)) :
    (l.map fun xp => D.γ xp.1 * D.γ (-xp.2)).prod =
      (-1 : ℂ) ^ l.length • (l.map fun xp => D.γ xp.1 * D.γ xp.2).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    simp only [map_neg, mul_neg, neg_mul, mul_smul_comm, List.length_cons, pow_succ]
    module

/-- **[R.15a.3.E.h2m3] Furry identity for a closed fermion loop with `n` vector vertices**:
the loop `∏ᵢ x̸ᵢ (−p)̸ᵢ` at mirrored momenta is `(−1)ⁿ` times the loop read in the opposite
orientation, `∏ᵢ (reversed) p̸ᵢ x̸ᵢ`. For the N2 triangle `n = 3` (the photon vertex and the two
gluon vertices; the propagator scalars `i/(p² + iη)` are even in `p`). -/
theorem tr_loop_furry (l : List (V × V)) :
    D.tr (l.map fun xp => D.γ xp.1 * D.γ (-xp.2)).prod =
      (-1 : ℂ) ^ l.length * D.tr (l.reverse.map fun xp => D.γ xp.2 * D.γ xp.1).prod := by
  rw [prod_pairs_neg, map_smul, tr_prod_pairs_reverse, smul_eq_mul]

end Furry

/-- **[R.15a.3.E.h2m4] Opposite integrands under a measure-preserving change of variables**:
if `g = −f ∘ φ` with `φ` measure preserving (the mirror `ℓ ↦ −ℓ + c` of the triangle loop
momentum), then `∫ g + ∫ f = 0`. -/
theorem Furry.integral_add_eq_zero_of_neg_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : α ≃ᵐ α) (hφ : MeasurePreserving φ μ μ) (f g : α → ℂ) (h : ∀ x, g x = -f (φ x)) :
    ∫ x, g x ∂μ + ∫ x, f x ∂μ = 0 := by
  have hg : ∫ x, g x ∂μ = -∫ x, f (φ x) ∂μ := by
    rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall h)
  rw [hg, hφ.integral_comp' f, neg_add_cancel]

end DISFact.CtGraphs
