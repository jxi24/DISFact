import DISFact.Foundations.Residue

/-!
# Chapter 3 — The `l⁻` integral of a virtual light-front loop

A virtual (non-target, uncut) one-loop subintegral has lines `l + rᵢ` with Feynman propagators
`1/((l + rᵢ)² + iη) = 1/(2xᵢ(l⁻ + rᵢ⁻) − Eᵢ + iη)`, where `xᵢ = l⁺ + rᵢ⁺` and
`Eᵢ = |l_T + r_{iT}|²` (`NOTES/design-lightfront.md` §3). At fixed `(l⁺, l_T)` and finite `η > 0`
each is linear in `l⁻` with the simple pole [LF.19] `l⁻ = −rᵢ⁻ + (Eᵢ − iη)/(2xᵢ)`, in the upper
half plane exactly when `xᵢ < 0`.

[LF.20] evaluates the `l⁻` integral with the residue lemma [G.35b]: after the instantaneous terms
are split off (decision Q-G2) the numerator has degree at most `n − 2` in `l⁻`. [LF.21] is the
light-front support property: if all `xᵢ` have the same sign the integral vanishes.
-/

namespace DISFact

namespace LF

open Complex MeasureTheory Polynomial Finset

/-- **[LF.19] Light-front pole** of the Feynman propagator `1/(2x(l⁻ + r⁻) − E + iη)` in the
complex `l⁻` plane: `−r⁻ + (E − iη)/(2x)`. -/
noncomputable def lfPole (x r E η : ℝ) : ℂ := -(r : ℂ) + ((E : ℂ) - η * I) / (2 * x)

/-- **[LF.19a]** The light-front pole lies off the real axis: `Im = −η/(2x)`. -/
theorem lfPole_im (x r E η : ℝ) : (lfPole x r E η).im = -η / (2 * x) := by
  have h : ((E : ℂ) - η * I) / (2 * x) = ((E / (2 * x) : ℝ) : ℂ) - ((η / (2 * x) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [lfPole, h]
  simp only [add_im, neg_im, sub_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero,
    mul_one, add_zero, neg_zero, zero_add, zero_sub]
  ring

/-- **[LF.19b]** For `η > 0` and `x ≠ 0`, the pole is in the upper half plane iff `x < 0`. -/
theorem lfPole_im_pos_iff {x r E η : ℝ} (hη : 0 < η) (hx : x ≠ 0) :
    0 < (lfPole x r E η).im ↔ x < 0 := by
  rw [lfPole_im]
  constructor
  · intro h
    by_contra hx'
    have hxpos : 0 < x := lt_of_le_of_ne (not_lt.mp hx') (Ne.symm hx)
    have : -η / (2 * x) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  · intro h
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-- **[LF.19c]** Factorization of the light-front propagator denominator:
`2x(t + r) − E + iη = 2x (t − pole)`. -/
theorem lf_denom_eq (x r E η : ℝ) (hx : x ≠ 0) (t : ℝ) :
    2 * (x : ℂ) * ((t : ℂ) + r) - E + η * I = 2 * x * ((t : ℂ) - lfPole x r E η) := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  simp only [lfPole]
  field_simp
  ring

/-- **[LF.20] The `l⁻` integral of a virtual light-front loop** at finite `η > 0`: for lines with
`xᵢ ≠ 0`, distinct poles and a numerator `P` of degree at most `n − 2` in `l⁻`,
`∫ dl⁻ P(l⁻)/∏ᵢ(2xᵢ(l⁻ + rᵢ⁻) − Eᵢ + iη) = (∏ᵢ 2xᵢ)⁻¹ · 2πi ∑_{xᵢ < 0} Res`, the residues
[LF.12a] at the poles [LF.19]. -/
theorem integral_lfLoop {n : ℕ} (x r E : Fin n → ℝ) (η : ℝ) (hη : 0 < η) (hx : ∀ j, x j ≠ 0)
    (hinj : Function.Injective fun j => lfPole (x j) (r j) (E j) η) (P : ℂ[X])
    (hdeg : P.natDegree + 2 ≤ n) :
    ∫ t : ℝ, P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I) =
      (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        ∑ j ∈ univ.filter (fun j => x j < 0),
          residue (fun j => lfPole (x j) (r j) (E j) η) P j) := by
  set z : Fin n → ℂ := fun j => lfPole (x j) (r j) (E j) η with hz
  have him : ∀ j, (z j).im ≠ 0 := by
    intro j
    rw [hz, lfPole_im]
    exact div_ne_zero (by linarith) (mul_ne_zero two_ne_zero (hx j))
  have hfun : (fun t : ℝ => P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I)) =
      fun t : ℝ => (∏ j, (2 * (x j : ℂ)))⁻¹ * (P.eval (t : ℂ) / ∏ j, ((t : ℂ) - z j)) := by
    funext t
    simp_rw [lf_denom_eq _ _ _ _ (hx _) t, prod_mul_distrib]
    rw [mul_div_assoc', div_mul_eq_div_div, inv_mul_eq_div]
  rw [hfun, integral_const_mul, integral_rational_eq_residue_sum hinj him P hdeg]
  congr 3
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact lfPole_im_pos_iff hη (hx j)

/-- **[LF.21] Light-front support property.** If every line has `xᵢ > 0`, or every line has
`xᵢ < 0`, all poles lie on one side and the `l⁻` integral vanishes (`NOTES/design-lightfront.md`
§3). For `xᵢ < 0` this uses that the residues sum to zero [LF.14]. -/
theorem integral_lfLoop_eq_zero {n : ℕ} (x r E : Fin n → ℝ) (η : ℝ) (hη : 0 < η)
    (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective fun j => lfPole (x j) (r j) (E j) η)
    (P : ℂ[X]) (hdeg : P.natDegree + 2 ≤ n) (hsign : (∀ j, 0 < x j) ∨ ∀ j, x j < 0) :
    ∫ t : ℝ, P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I) = 0 := by
  rw [integral_lfLoop x r E η hη hx hinj P hdeg]
  rcases hsign with h | h
  · rw [filter_false_of_mem fun j _ => not_lt.mpr (h j).le, sum_empty]
    simp
  · rw [filter_true_of_mem fun j _ => h j, sum_residue_eq_zero hinj P hdeg]
    simp

end LF

end DISFact
