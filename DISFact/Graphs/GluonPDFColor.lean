import DISFact.Foundations.ColorSU3

/-!
# Adjoint Wilson generators and local gluon PDF endpoints (B44, Q7)

Indices are in matrix order (outgoing, incoming). The local insertion
uses both assignments of the two labelled gluons to the plus and
transverse components of the field strength.
-/

namespace DISFact.GluonPDF

open Complex

/-- **[GE.E25]** Adjoint generator for a gluon Wilson line. All three
indices are adjoint, including both ends of the eikonal segment. -/
noncomputable def adjointGenerator (a b c : Fin (3 ^ 2 - 1)) : ℂ :=
  -I * SU3.su3.structConst a b c

/-- **[GE.E25]** Reversing the matrix slots negates the adjoint generator. -/
theorem adjointGenerator_swap (a b c : Fin (3 ^ 2 - 1)) :
    adjointGenerator a c b = -adjointGenerator a b c := by
  unfold adjointGenerator
  rw [SU3.su3.structConst_cyclic a c b, SU3.su3.structConst_swap b c a,
    SU3.su3.structConst_cyclic a b c, mul_neg]

/-- **[GE.E25]** Contracting two successive generators gives the SU(3)
adjoint Casimir, fixing the representation and normalization. -/
theorem adjointGenerator_casimir (b d : Fin (3 ^ 2 - 1)) :
    (∑ a, ∑ c, adjointGenerator a b c * adjointGenerator a c d) =
      if b = d then 3 else 0 := by
  rw [← SU3.casimir_adjoint]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [adjointGenerator_swap a d c]
  unfold adjointGenerator
  rw [SU3.su3.structConst_swap b a c, SU3.su3.structConst_swap d a c]
  ring_nf
  simp [I_sq]

/-- **[GE.E25]** Wilson-line emission contracted with the plus component
of the gluon field. The right-side insertion is the conjugate amplitude. -/
noncomputable def wilsonEmission (left : Bool) (g : ℝ) (a b c : Fin (3 ^ 2 - 1))
    (plus : ℂ) : ℂ :=
  let amplitude := I * (g : ℂ) * adjointGenerator a b c * plus
  if left then amplitude else star amplitude

/-- **[G.38]** Local two-gluon field-strength factor with explicit
polarization components. Each labelled assignment is counted once. -/
noncomputable def contact (g : ℝ) (a b c : Fin (3 ^ 2 - 1))
    (plusB transverseB plusC transverseC : ℂ) : ℂ :=
  (g : ℂ) * SU3.su3.structConst a b c * (plusB * transverseC - plusC * transverseB)

/-- **[G.38]** The antisymmetric color and polarization tensors cancel
each other's sign under simultaneous exchange of the two gluons. -/
theorem contact_swap (g : ℝ) (a b c : Fin (3 ^ 2 - 1)) (p t q u : ℂ) :
    contact g a c b q u p t = contact g a b c p t q u := by
  unfold contact
  rw [SU3.su3.structConst_cyclic a c b, SU3.su3.structConst_swap b c a,
    SU3.su3.structConst_cyclic a b c]
  ring

/-- **[G.38]** Nonzero test of the local tensor with colors 1, 2, 3 and
independent plus and transverse components. -/
theorem contact_123 (g : ℝ) : contact g 0 1 2 1 0 0 1 = (g : ℂ) := by
  simp [contact, SU3.structConst_123]

end DISFact.GluonPDF
