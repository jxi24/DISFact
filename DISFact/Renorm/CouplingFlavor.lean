import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
Flavor choice for the QQG expression for the first coefficient of Z_a.
All inputs are coefficients of Z-series at fixed regulator. No identification
with signed counterterm insertions or flavor symmetry of a scheme is assumed.
-/

namespace DISFact.CouplingExpansion

variable {nf : ℕ} (vertex quark : Fin nf → ℂ) (gluon : ℂ)

/-- **[H2.d5]** First-order coefficient from Z_a Z₂² Z₃ = Z₁F² at flavor f. -/
noncomputable def firstZaQQG (f : Fin nf) : ℂ :=
  2 * vertex f - 2 * quark f - gluon

/-- **[H2.d5]** Flavor choice affects the first coefficient precisely through
the difference of the vertex and quark field coefficients. -/
theorem firstZaQQG_eq_iff (f g : Fin nf) :
    firstZaQQG vertex quark gluon f = firstZaQQG vertex quark gluon g ↔
      vertex f - quark f = vertex g - quark g := by
  unfold firstZaQQG
  constructor
  · intro h
    linear_combination h / 2
  · intro h
    linear_combination 2 * h

/-- **[H2.d5]** For positive flavor count the flavor-zero expression works
at every flavor when the vertex minus quark field coefficient is universal. -/
theorem firstZaQQG_eq_zeroFlavor (hn : 0 < nf)
    (h : ∀ f g, vertex f - quark f = vertex g - quark g) (f : Fin nf) :
    firstZaQQG vertex quark gluon f = firstZaQQG vertex quark gluon ⟨0, hn⟩ :=
  (firstZaQQG_eq_iff vertex quark gluon _ _).2 (h _ _)

/-- **[H2.d5]** The QQG values determine a unique common coefficient exactly
when at least one flavor exists and the differences agree. With no quarks the
matching equations hold vacuously for every complex number. -/
theorem existsUnique_firstZaQQG_iff :
    (∃! z : ℂ, ∀ f, firstZaQQG vertex quark gluon f = z) ↔
      0 < nf ∧ ∀ f g, vertex f - quark f = vertex g - quark g := by
  constructor
  · rintro ⟨z, hz, hu⟩
    constructor
    · by_contra hn
      have hempty (f : Fin nf) : False := hn (Nat.zero_lt_of_lt f.isLt)
      have h0 := hu 0 (fun f => (hempty f).elim)
      have h1 := hu 1 (fun f => (hempty f).elim)
      exact zero_ne_one (h0.trans h1.symm)
    · intro f g
      exact (firstZaQQG_eq_iff vertex quark gluon f g).1 ((hz f).trans (hz g).symm)
  · rintro ⟨hn, h⟩
    refine ⟨firstZaQQG vertex quark gluon ⟨0, hn⟩,
      firstZaQQG_eq_zeroFlavor vertex quark gluon hn h, ?_⟩
    intro z hz
    exact (hz ⟨0, hn⟩).symm

end DISFact.CouplingExpansion
