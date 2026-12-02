import Mathlib

/-!
# Chapter 1 — Foundations: Minkowski space

Four-vectors are components `(v⁰, v¹, v², v³)` with metric signature `(+,−,−,−)`.

**Convention (pending confirmation, `NOTES/questions.md` Q1):** signature `(+,−,−,−)` as in
Collins (2011).
-/

namespace DISFact

/-- **[F1.1] Minkowski four-vector.** Components `(v⁰, v¹, v², v³)`; `volume` is Lebesgue measure
on `ℝ⁴`, used for 4-dimensional loop integrals. -/
abbrev Mink : Type := Fin 4 → ℝ

namespace Mink

/-- **[F1.2] Minkowski product** `p·q = p⁰q⁰ − p¹q¹ − p²q² − p³q³` (signature `(+,−,−,−)`). -/
def dot (p q : Mink) : ℝ := p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3

/-- **[F1.3] Minkowski square** `p² = p·p`. -/
def sq (p : Mink) : ℝ := dot p p

/-- **[F1.4]** The Minkowski product is symmetric. -/
theorem dot_comm (p q : Mink) : dot p q = dot q p := by
  simp only [dot]; ring

/-- **[F1.5]** The Minkowski product is additive in its first argument. -/
theorem dot_add_left (p p' q : Mink) : dot (p + p') q = dot p q + dot p' q := by
  simp only [dot, Pi.add_apply]; ring

/-- **[F1.6]** The Minkowski product is homogeneous in its first argument. -/
theorem dot_smul_left (c : ℝ) (p q : Mink) : dot (c • p) q = c * dot p q := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

end Mink

end DISFact
