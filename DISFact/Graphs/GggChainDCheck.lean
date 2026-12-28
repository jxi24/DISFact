import DISFact.Graphs.PairChainD
import DISFact.Foundations.ColorSU3

/-!
# Sanity checks for the three-gluon extension of [GE.15] (B85 (A))

* [GE.15.g3]: the colour part [N.R3c] of the `ggg` rule is not identically `0` (`f^{123} = 1`),
  so the `d`-dimensional colour factor [GE.E25] no longer kills `ggg` graphs;
* [GE.15.g3]: colour part times `GC_10 · VVV1` (the Lorentz part [GE.E24g2]) is the UFO rule
  `bosonRule` used by the four-dimensional vertex factor [GE.E9].
-/

namespace DISFact

namespace Model.SM

/-- **[GE.15.g3]** The colour part [N.R3c] of the three-gluon rule is `f^{abc}`, and
`f^{123} = 1 ≠ 0`. -/
theorem bosonColor_ggg_ne_zero {nf : ℕ} :
    ∃ c : (ℕ → Adj) → ℂ, bosonColor (VertexKind.ggg (nf := nf)) = some c ∧
      c (fun i => if i = 0 then 0 else if i = 1 then 1 else 2) ≠ 0 :=
  ⟨_, rfl, by
    show SU3.su3.structConst 0 1 2 ≠ 0
    rw [SU3.structConst_123]
    exact one_ne_zero⟩

/-- **[GE.15.g3]** The four-dimensional `ggg` rule [N.R3] is the colour part [N.R3c] times the
Lorentz part `± GC_10 · VVV1` of [GE.E24g2], on both sides of the cut; old → new: `−` right of the
cut (B148 (A), project lead 2026-12-27). -/
theorem bosonRule_ggg_eq_color_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool) {nf : ℕ}
    (a : ℕ → Adj) (x p : ℕ → V) :
    bosonRule g G ee left (VertexKind.ggg (nf := nf)) a x p =
      (bosonColor (VertexKind.ggg (nf := nf))).map fun c =>
        c a * ((if left then 1 else -1 : ℂ) * GC_10 G ee *
          VVV1 g (fun i => x i) (fun i => p i)) := by
  rw [bosonRule_ggg]
  simp only [bosonColor, Option.map_some, Option.some.injEq]
  ring

end Model.SM

end DISFact
