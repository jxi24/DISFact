import DISFact.Graphs.GluonPDFIntegration
import DISFact.Graphs.Model.Rules

namespace DISFact.GluonPDF

open Model.SM

/-- **[GE.E25]** Sum the two endpoint colors of a closed quark line
with exactly one insertion. The propagator delta identifies the indices.
All other factors are independent of the internal fundamental color. -/
theorem close_quark_color (a : Fin 3 → Adj) (weight : ℂ) :
    (∑ i, ∑ j, weight * qqg_color a i j * (if i = j then (1 : ℂ) else 0)) = 0 := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum]
  change weight * (SU3.su3.t (a 2)).trace = 0
  rw [SU3.su3.traceless, mul_zero]

/-- **[GE.E25]** Extract the matrix directly from the same lineRule call
as colorFactorD. Row 1 and column 0 close through the propagator delta. -/
theorem close_quark_rule (th : QCDTheory) (f : Fin th.nf) (left : Bool)
    (a : ℕ → Adj) (weight : ℂ) :
    let zero : ℕ → Fin 4 → ℂ := fun _ => 0
    match lineRule th (4 * Real.pi) 1 0 left (.qqg f) zero zero 0 with
    | some (_, col) =>
        (∑ i, ∑ j, weight * col a i j * (if i = j then (1 : ℂ) else 0)) = 0
    | none => False := by
  exact close_quark_color (fun i => a i) weight

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : LinearMap.BilinForm ℂ V) (g : ℝ)

/-- **[GE.E25]** The generated ghost vertex with its two ghost ends
paired. Their common adjoint index kills the vertex before integration. -/
theorem close_ghost_vertex (a b : Adj) (x p : Fin 3 → V) :
    ghost B g 1 ![b,b,a] x p = 0 := by
  have h := (tadpole_colors a b).2
  rw [SU3.su3.structConst_cyclic a b b] at h
  simp [ghost, V_35, h]

/-- **[G.38]** Local contact joined to slots 0 and 1 of the generated
three-gluon vertex. Momenta are outgoing. Slot 2 carries the target
polarization e. The two terms are the two field-strength assignments. -/
noncomputable def threeContact (a b c d : Adj) (n j e : V) (p : Fin 3 → V) : ℂ :=
  (g : ℂ) * SU3.su3.structConst a b c *
    (ggg B g 1 ![b,c,d] ![n,j,e] p - ggg B g 1 ![b,c,d] ![j,n,e] p)

/-- **[G.38]** The antisymmetrized Lorentz numerator depends only on
the external plus momentum when the target and j are transverse. -/
theorem threeContact_reduce (a b c d : Adj) (n j e : V) (p : Fin 3 → V)
    (nj : B n j = 0) (jn : B j n = 0) (ne : B n e = 0)
    (flow : B n (p 0) + B n (p 1) + B n (p 2) = 0) :
    threeContact B g a b c d n j e p =
      SU3.su3.structConst a b c * SU3.su3.structConst d b c *
        (3 * (g : ℂ)^2 * B j e * B n (p 2)) := by
  simp [threeContact, ggg, V_36, GC_10, VVV1, nj, jn, ne,
    ← SU3.su3.structConst_cyclic d b c]
  rw [show B n (p 0) = -(B n (p 1)) - B n (p 2) by linear_combination flow]
  ring

/-- **[G.38]** The two internal gluon colors contract to the adjoint
Casimir. This is the local numerator before the two scalar propagators. -/
theorem threeContact_sum (a d : Adj) (n j e : V) (p : Fin 3 → V)
    (nj : B n j = 0) (jn : B j n = 0) (ne : B n e = 0)
    (flow : B n (p 0) + B n (p 1) + B n (p 2) = 0) :
    (∑ b, ∑ c, threeContact B g a b c d n j e p) =
      (if a = d then (3 : ℂ) else 0) * (3 * (g : ℂ)^2 * B j e * B n (p 2)) := by
  rw [← SU3.casimir_adjoint]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    threeContact_reduce B g a b c d n j e p nj jn ne flow

end DISFact.GluonPDF
