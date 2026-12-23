import DISFact.Graphs.GluonPDFEvaluator

namespace DISFact.GluonPDF

open Complex Matrix

variable (b d : Fin (3 ^ 2 - 1))

/-- **[G.38]** Hermiticity makes the adjoint structure constants real,
so the right side of the cut conjugates only the scalar coefficient. -/
theorem star_structConst (a b c : Fin (3 ^ 2 - 1)) :
    star (SU3.su3.structConst a b c) = SU3.su3.structConst a b c := by
  have h := SU3.su3.herm
  unfold Matrix.IsHermitian at h
  unfold SUNGenerators.structConst
  rw [star_mul, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_mul, h, h, h, trace_mul_comm,
    ← neg_sub (SU3.su3.t a * SU3.su3.t b), Matrix.neg_mul, trace_neg]
  simp [Complex.conj_I]
  ring

/-- **[G.38]** Sum the Wilson cut color a and the radiated gluon color c,
leaving both external target colors open. -/
theorem cut_color_sum (x y : ℂ) :
    (∑ a, ∑ c, (SU3.su3.structConst a b c * x) *
      star (SU3.su3.structConst a d c * y)) =
    (if b = d then (3 : ℂ) else 0) * (x * star y) := by
  rw [← SU3.casimir_adjoint]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [star_mul, star_structConst, SU3.su3.structConst_swap b a c,
    SU3.su3.structConst_swap d a c]
  ring

variable (g : ℝ)

/-- **[G.38]** Half-edge colors for the example, with common colors on
both cut edges and independently specified target indices. -/
def cutColors (a c : Fin (3 ^ 2 - 1)) (b d : Fin (3 ^ 2 - 1)) :
    Fin 8 → Fin (3 ^ 2 - 1) := ![b, d, b, c, a, d, c, a]

/-- **[G.38]** The actual double-contact graph yields the diagonal adjoint
Casimir for arbitrary color-independent incident field components. -/
theorem doubleContact_sum (P T : Fin 8 → ℂ) :
    (∑ a, ∑ c, contactValue (Γ := doubleContact) g (cutColors a c b d) P T
        ((doubleContact_slots 1).mpr (Or.inl rfl)) *
      contactValue (Γ := doubleContact) g (cutColors a c b d) P T
        ((doubleContact_slots 2).mpr (Or.inr rfl))) =
    (if b = d then (3 : ℂ) else 0) *
      ((g * (P 2 * T 3 - P 3 * T 2)) * star (g * (P 5 * T 6 - P 6 * T 5))) := by
  rw [← cut_color_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [doubleContact_values]
  change contact g a b c _ _ _ _ * star (contact g a d c _ _ _ _) = _
  unfold contact
  rw [mul_comm (g : ℂ) (SU3.su3.structConst a b c),
    mul_comm (g : ℂ) (SU3.su3.structConst a d c), mul_assoc (SU3.su3.structConst a b c), mul_assoc (SU3.su3.structConst a d c)]

/-- **[GE.E25]** For a Wilson emission of color c, outgoing color a and
incoming target color b, cyclicity puts the tensor in contact order. -/
theorem wilson_in_contact_order (left : Bool) (a b c : Fin (3 ^ 2 - 1)) (p : ℂ) :
    wilsonEmission left g c a b p =
      let z := SU3.su3.structConst a b c * (g * p)
      if left then z else star z := by
  have e : I * (g : ℂ) * adjointGenerator c a b * p =
      SU3.su3.structConst a b c * (g * p) := by
    unfold adjointGenerator
    rw [SU3.su3.structConst_cyclic c a b]
    ring_nf
    simp [I_sq]
  unfold wilsonEmission
  rw [e]

/-- **[G.38]** Both mixed local products with the same cut labels.
The linear endpoint and eikonal propagator are separate factors. -/
theorem mixed_sum (p t q u w p' t' q' u' w' : ℂ) :
    (∑ a, ∑ c, (contact g a b c p t q u * wilsonEmission false g c a d w' +
      wilsonEmission true g c a b w * star (contact g a d c p' t' q' u'))) =
    (if b = d then (3 : ℂ) else 0) *
      ((g * (p * u - q * t)) * star (g * w') + (g * w) * star (g * (p' * u' - q' * t'))) := by
  simp only [Finset.sum_add_distrib, mul_add, ← cut_color_sum]
  have e (a i c : Fin (3 ^ 2 - 1)) (p t q u : ℂ) : contact g a i c p t q u =
      SU3.su3.structConst a i c * (g * (p * u - q * t)) := by unfold contact; ring
  simp only [e, wilson_in_contact_order, Bool.false_eq_true, ite_false, ite_true]

/-- **[G.38]** Q7 target color average for any of the diagonal contractions.
The polarization average remains separate. -/
theorem target_color_average (F : Fin (3 ^ 2 - 1) → Fin (3 ^ 2 - 1) → ℂ) (x : ℂ)
    (h : ∀ i j, F i j = (if i = j then (3 : ℂ) else 0) * x) :
    (∑ i, F i i) / 8 = 3 * x := by
  norm_num [h, Finset.sum_const, nsmul_eq_mul]

end DISFact.GluonPDF
