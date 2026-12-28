import DISFact.Graphs.GluonPDFContraction
import DISFact.Graphs.Model.Rules
import DISFact.Graphs.GraphExpr

/-!
# The derivative vertices right of the cut (B148 (A), [N.R3e])

The right side of the cut is the complex conjugate of the mirror amplitude. A momentum that leaves a
vertex enters its mirror vertex, so the right rule at the physical outgoing momenta `p` must be the
conjugate of the left rule at `−p`. This checks the sign of [N.R3] for `ggg` and `ghost`.
-/

namespace DISFact

namespace Model.SM

open Complex GluonPDF

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **[N.R3e]** For real slots and momenta the right `ggg` rule at the outgoing momenta `p` is the
complex conjugate of the left rule at `−p`. -/
theorem bosonRule_ggg_right_eq_star (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) {nf : ℕ}
    (a : ℕ → Adj) (x p : ℕ → V) (hxx : ∀ i j, star (g (x i) (x j)) = g (x i) (x j))
    (hxp : ∀ i j, star (g (x i) (p j)) = g (x i) (p j)) :
    bosonRule g G ee false (VertexKind.ggg (nf := nf)) a x p =
      (bosonRule g G ee true (VertexKind.ggg (nf := nf)) a x (fun i => -p i)).map star := by
  simp only [bosonRule, ggg, V_36, VVV1, map_neg, Option.map_some, Option.some.injEq,
    Bool.false_eq_true, ite_false, ite_true, star_mul', star_add, star_sub, star_neg, star_one,
    star_GC_10, star_structConst, hxx, hxp]
  ring

/-- **[N.R3e]** The same for the ghost vertex. -/
theorem bosonRule_ghost_right_eq_star (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) {nf : ℕ}
    (a : ℕ → Adj) (x p : ℕ → V) (hxp : ∀ i j, star (g (x i) (p j)) = g (x i) (p j)) :
    bosonRule g G ee false (VertexKind.ghost (nf := nf)) a x p =
      (bosonRule g G ee true (VertexKind.ghost (nf := nf)) a x (fun i => -p i)).map star := by
  simp only [bosonRule, ghost, V_35, UUV1, map_neg, Option.map_some, Option.some.injEq,
    Bool.false_eq_true, ite_false, ite_true, star_mul', star_add, star_neg, star_one,
    star_GC_10, star_structConst, hxp]
  ring

/-- **[N.R3e]** The case of the evaluator [GE.E9]: real polarizations `ξ` and momenta `k`. -/
theorem bosonRule_ggg_right_eq_star_cvec (G ee : ℝ) {nf : ℕ} (a : ℕ → Adj) (ξ k : ℕ → LC) :
    bosonRule DiracModel4.g G ee false (VertexKind.ggg (nf := nf)) a
        (fun i => GE.cvec (ξ i)) (fun i => GE.cvec (k i)) =
      (bosonRule DiracModel4.g G ee true (VertexKind.ggg (nf := nf)) a
        (fun i => GE.cvec (ξ i)) (fun i => -GE.cvec (k i))).map star :=
  bosonRule_ggg_right_eq_star _ G ee a _ _
    (fun i j => by rw [GE.g_cvec]; exact conj_ofReal _)
    (fun i j => by rw [GE.g_cvec]; exact conj_ofReal _)

end Model.SM

end DISFact
