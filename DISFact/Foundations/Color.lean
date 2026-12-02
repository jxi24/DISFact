import Mathlib

/-!
# Chapter 1 — Foundations: SU(N) color factors

Generators `t^a` of the fundamental representation of `su(N)` are traceless Hermitian `N × N`
matrices normalized by `tr(t^a t^b) = T_F δ^{ab}` with `T_F = 1/2`. The structure constants are
`f^{abc} = −2i tr([t^a, t^b] t^c)`, so that `[t^a, t^b] = i f^{abc} t^c`.
(The matrices `i t^a` span the Lie algebra of `Matrix.specialUnitaryGroup`; the link to Mathlib's
Lie algebra library is part of the Chapter 1 work.)
-/

namespace DISFact

open Matrix BigOperators

/-- **[F1.C1]** Fundamental Casimir `C_F = (N² − 1)/(2N)`. -/
def colorCF (N : ℕ) : ℚ := ((N : ℚ) ^ 2 - 1) / (2 * N)

/-- **[F1.C2]** Adjoint Casimir `C_A = N`. -/
def colorCA (N : ℕ) : ℚ := N

/-- **[F1.C3]** Fundamental index `T_F = 1/2`. -/
def colorTF : ℚ := 1 / 2

/-- **[F1.C4] (TODO)** `C_F = 4/3` for SU(3). -/
theorem colorCF_three : colorCF 3 = 4 / 3 := by sorry

/-- **[F1.C5] (TODO)** `C_A = 3` for SU(3). -/
theorem colorCA_three : colorCA 3 = 3 := by sorry

/-- **[F1.C6] Normalized generators of `su(N)` in the fundamental representation.** -/
structure SUNGenerators (N : ℕ) where
  /-- the generators `t^a`, `a = 1, …, N² − 1` -/
  t : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ
  /-- Hermitian -/
  herm : ∀ a, (t a).IsHermitian
  /-- traceless -/
  traceless : ∀ a, (t a).trace = 0
  /-- `tr(t^a t^b) = T_F δ^{ab}` -/
  normalized : ∀ a b, (t a * t b).trace = if a = b then (colorTF : ℂ) else 0

namespace SUNGenerators

variable {N : ℕ} (G : SUNGenerators N)

/-- **[F1.C7] Structure constants** `f^{abc} = −2i tr([t^a, t^b] t^c)`. -/
noncomputable def structConst (a b c : Fin (N ^ 2 - 1)) : ℂ :=
  -2 * Complex.I * ((G.t a * G.t b - G.t b * G.t a) * G.t c).trace

/-- **[F1.C8] (TODO)** Fundamental Casimir: `∑_a t^a t^a = C_F · 1`. -/
theorem casimir_fundamental (hN : 2 ≤ N) : ∑ a, G.t a * G.t a = ((colorCF N : ℚ) : ℂ) • 1 := by
  sorry

/-- **[F1.C9] (TODO)** Adjoint Casimir: `∑_{b,c} f^{abc} f^{ebc} = C_A δ^{ae}`. -/
theorem casimir_adjoint (hN : 2 ≤ N) (a e : Fin (N ^ 2 - 1)) :
    ∑ b, ∑ c, G.structConst a b c * G.structConst e b c =
      if a = e then ((colorCA N : ℚ) : ℂ) else 0 := by sorry

end SUNGenerators

/-- **[F1.C10] (TODO)** Normalized generators exist for every `N ≥ 2` (non-vacuity). -/
theorem sunGenerators_nonempty (N : ℕ) (hN : 2 ≤ N) : Nonempty (SUNGenerators N) := by sorry

end DISFact
