import DISFact.Graphs.LightFrontMinus
import DISFact.Graphs.LightFront

/-!
# Kernels of the struck-line self-energy in `(l⁻, l_T)` [P5.V.d2] (B99 (A))

The three cuts of the struck-line self-energy at fixed `(P⁻, P_T, l⁻, l_T)`, `P` the momentum of the
struck line and `l` the gluon's, in the variables of [GE.E15]. `Φ p l` is what is left of the graph
(target amplitude, photon vertices, trace) with the struck line's `P⁺ = p` and the matrix `l̸` at
`l⁺ = l` between the photon vertices; it is affine in `l`. The kernels are

* `struckRealK`: `π/l⁻ · π/(P⁻ − l⁻) · 2 Φ/P²` at the on-shell gluon and quark (`P̸ γ_μ s̸ γ^μ P̸ = −2 P² l̸`);
* `struckLeftK`, `struckRightK`: `½ · π/P⁻ · ∫dl⁺ (±2i) Φ/((l² ± iη)((P − l)² ± iη))` at `P² = 0` [GE.14r],
  with the value [LF.27a] of the `l⁺` integral.

Results: closed forms of the virtual kernels (`struckLeftK_eq`, `struckRightK_eq`), their limits
`η → 0⁺`, and the cancellation of `1/P²` in the sum of the three cuts (`norm_struck_sum_le`).
The same kernels hold for `Γ` (`P = k + q`) and for `T_{T}Γ` (`P̂ = (k̂⁺ + q⁺, q⁻, 0_T)`).
-/

namespace DISFact

namespace LF

open Complex MeasureTheory Polynomial Finset Filter Topology

/-! ### Two propagators in one light-front variable -/

/-- **[P5.V.d2]** [LF.27j] for two propagators, as a sum over the poles above the real axis. -/
theorem minusValue_two (x₁ x₂ r₁ r₂ E₁ E₂ η : ℝ) (A B : ℂ) (hη : 0 < η) (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hne : lfPole x₁ r₁ E₁ η ≠ lfPole x₂ r₂ E₂ η) :
    minusValue (fun _ : Unit => true) (fun m : Unit → ℝ => (A + B * (m default : ℂ)) /
        ((2 * x₁ * ((m default : ℂ) + r₁) - E₁ + η * I) *
          (2 * x₂ * ((m default : ℂ) + r₂) - E₂ + η * I))) =
      ((2 * x₁) * (2 * x₂) : ℂ)⁻¹ * (2 * Real.pi * I *
        ((if x₁ < 0 then (A + B * lfPole x₁ r₁ E₁ η) /
            (lfPole x₁ r₁ E₁ η - lfPole x₂ r₂ E₂ η) else 0) +
          (if x₂ < 0 then (A + B * lfPole x₂ r₂ E₂ η) /
            (lfPole x₂ r₂ E₂ η - lfPole x₁ r₁ E₁ η) else 0))) := by
  have hx : ∀ j, (![x₁, x₂] : Fin 2 → ℝ) j ≠ 0 := by
    intro j; fin_cases j <;> simpa
  have hinj : Function.Injective fun j : Fin 2 =>
      lfPole ((![x₁, x₂] : Fin 2 → ℝ) j) ((![r₁, r₂] : Fin 2 → ℝ) j)
        ((![E₁, E₂] : Fin 2 → ℝ) j) η := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hdeg : (C A + C B * X : ℂ[X]).natDegree + 1 ≤ 2 := by
    have : (C A + C B * X : ℂ[X]).natDegree ≤ 1 := by compute_degree
    omega
  have h := minusValue_lfLoop (ι := Unit) ![x₁, x₂] ![r₁, r₂] ![E₁, E₂] η hη hx hinj
    (C A + C B * X) hdeg
  simp only [eval_add, eval_mul, eval_C, eval_X, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [h, Finset.sum_filter, Fin.sum_univ_two]
  have e0 : (univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (univ.erase (1 : Fin 2)) = {0} := by decide
  simp only [residue, e0, e1, prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    eval_add, eval_mul, eval_C, eval_X]

/-- **[P5.V.d2]** One pole above the real axis: `x₁ > 0 > x₂`. -/
theorem minusValue_two_of_pos_neg {x₁ x₂ : ℝ} (r₁ r₂ E₁ E₂ : ℝ) {η : ℝ} (A B : ℂ) (hη : 0 < η)
    (h₁ : 0 < x₁) (h₂ : x₂ < 0) :
    minusValue (fun _ : Unit => true) (fun m : Unit → ℝ => (A + B * (m default : ℂ)) /
        ((2 * x₁ * ((m default : ℂ) + r₁) - E₁ + η * I) *
          (2 * x₂ * ((m default : ℂ) + r₂) - E₂ + η * I))) =
      2 * Real.pi * I * (A + B * lfPole x₂ r₂ E₂ η) /
        ((2 * x₂) * (2 * x₁ * (lfPole x₂ r₂ E₂ η + r₁) - E₁ + η * I)) := by
  have hne : lfPole x₁ r₁ E₁ η ≠ lfPole x₂ r₂ E₂ η := by
    intro h
    have := congrArg Complex.im h
    rw [lfPole_im, lfPole_im] at this
    have a1 : -η / (2 * x₁) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    have a2 : 0 < -η / (2 * x₂) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  rw [minusValue_two x₁ x₂ r₁ r₂ E₁ E₂ η A B hη h₁.ne' h₂.ne hne, ite_eq_right (not_lt.mpr h₁.le),
    ite_eq_left h₂, zero_add]
  have c1 : (x₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₁.ne'
  have c2 : (x₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₂.ne
  have e : 2 * (x₁ : ℂ) * (lfPole x₂ r₂ E₂ η + r₁) - E₁ + η * I =
      2 * x₁ * (lfPole x₂ r₂ E₂ η - lfPole x₁ r₁ E₁ η) := by
    conv_rhs => rw [lfPole.eq_def x₁]
    field_simp
    ring
  have d : lfPole x₂ r₂ E₂ η - lfPole x₁ r₁ E₁ η ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [e]
  field_simp

/-- **[P5.V.d2]** Both propagators with the same sign of the slope: the value is the arc constant,
the same for all `E₁`, `E₂`, `η` (so it is removed by the leading ray term of [G.35s.d9]). -/
theorem minusValue_two_of_same_sign {x₁ x₂ : ℝ} (r₁ r₂ E₁ E₂ : ℝ) {η : ℝ} (A B : ℂ) (hη : 0 < η)
    (h : 0 < x₁ * x₂) (hx : x₁ ≠ x₂) :
    minusValue (fun _ : Unit => true) (fun m : Unit → ℝ => (A + B * (m default : ℂ)) /
        ((2 * x₁ * ((m default : ℂ) + r₁) - E₁ + η * I) *
          (2 * x₂ * ((m default : ℂ) + r₂) - E₂ + η * I))) =
      if x₁ < 0 then 2 * Real.pi * I * B / ((2 * x₁) * (2 * x₂)) else 0 := by
  have h₁ : x₁ ≠ 0 := left_ne_zero_of_mul h.ne'
  have h₂ : x₂ ≠ 0 := right_ne_zero_of_mul h.ne'
  have hne : lfPole x₁ r₁ E₁ η ≠ lfPole x₂ r₂ E₂ η := by
    intro he
    have := congrArg Complex.im he
    rw [lfPole_im, lfPole_im, div_eq_div_iff (by simpa) (by simpa)] at this
    exact hx (by nlinarith [mul_left_cancel₀ (neg_ne_zero.mpr hη.ne') this])
  rw [minusValue_two x₁ x₂ r₁ r₂ E₁ E₂ η A B hη h₁ h₂ hne]
  have c1 : (x₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₁
  have c2 : (x₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr h₂
  have d : lfPole x₁ r₁ E₁ η - lfPole x₂ r₂ E₂ η ≠ 0 := sub_ne_zero.mpr hne
  have d' : lfPole x₂ r₂ E₂ η - lfPole x₁ r₁ E₁ η ≠ 0 := sub_ne_zero.mpr hne.symm
  rcases lt_or_gt_of_ne h₁ with hn | hp
  · have hn2 : x₂ < 0 := by nlinarith
    rw [ite_eq_left hn, ite_eq_left hn2, ite_eq_left hn]
    have : (A + B * lfPole x₁ r₁ E₁ η) / (lfPole x₁ r₁ E₁ η - lfPole x₂ r₂ E₂ η) +
        (A + B * lfPole x₂ r₂ E₂ η) / (lfPole x₂ r₂ E₂ η - lfPole x₁ r₁ E₁ η) = B := by
      rw [← neg_sub (lfPole x₁ r₁ E₁ η) (lfPole x₂ r₂ E₂ η), div_neg, ← sub_eq_add_neg, ← sub_div,
        div_eq_iff d]
      ring
    rw [this]
    field_simp
  · have hp2 : 0 < x₂ := by nlinarith
    rw [ite_eq_right (not_lt.mpr hp.le), ite_eq_right (not_lt.mpr hp2.le),
      ite_eq_right (not_lt.mpr hp.le)]
    simp

/-! ### Kinematics -/

/-- **[P5.V.d2]** Transverse momentum of the gluon relative to the struck line,
`δ = l_T − (l⁻/P⁻) P_T`: the collinear point is `δ = 0`. -/
noncomputable def struckRel (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) : (EuclideanSpace ℝ (Fin 2)) := lT - (lm / Pm) • PT

/-- **[P5.V.d2]** `P⁺` of the struck line on the real cut: gluon and quark on shell. -/
noncomputable def struckPlusReal (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖lT‖ ^ 2 / (2 * lm) + ‖PT - lT‖ ^ 2 / (2 * (Pm - lm))

/-- **[P5.V.d2]** `l⁺` at the pole of the loop quark on the virtual cuts. -/
noncomputable def struckLoopPlus (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖PT‖ ^ 2 / (2 * Pm) - ‖PT - lT‖ ^ 2 / (2 * (Pm - lm))

/-- **[P5.V.d2]** `P⁺_real − P⁺_on = δ² P⁻/(2 l⁻ (P⁻ − l⁻))`. -/
theorem struckPlusReal_sub {Pm lm : ℝ} (h0 : lm ≠ 0) (h1 : Pm - lm ≠ 0) (hP : Pm ≠ 0)
    (PT lT : EuclideanSpace ℝ (Fin 2)) :
    struckPlusReal Pm lm PT lT - ‖PT‖ ^ 2 / (2 * Pm) =
      Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 := by
  simp only [struckPlusReal, struckRel, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **[P5.V.d2]** The two poles in `l⁺` differ by the same amount: at `δ = 0` gluon and loop quark
are on shell together. -/
theorem gluonPlus_sub_struckLoopPlus (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) :
    ‖lT‖ ^ 2 / (2 * lm) - struckLoopPlus Pm lm PT lT =
      struckPlusReal Pm lm PT lT - ‖PT‖ ^ 2 / (2 * Pm) := by
  simp only [struckPlusReal, struckLoopPlus]
  ring

/-- **[P5.V.d2]** Virtuality of the struck line on the real cut, `P² = δ² P⁻²/(l⁻ (P⁻ − l⁻))`. -/
theorem struck_virtuality {Pm lm : ℝ} (h0 : lm ≠ 0) (h1 : Pm - lm ≠ 0) (hP : Pm ≠ 0) (PT lT : EuclideanSpace ℝ (Fin 2)) :
    2 * struckPlusReal Pm lm PT lT * Pm - ‖PT‖ ^ 2 =
      Pm ^ 2 / (lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 := by
  have h := struckPlusReal_sub h0 h1 hP PT lT
  have e : struckPlusReal Pm lm PT lT = ‖PT‖ ^ 2 / (2 * Pm) +
      Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 := by linarith
  rw [e]
  field_simp
  ring

/-! ### The kernels -/

/-- **[P5.V.d2] Real cut** of the struck-line self-energy, `Φ p l = a p + b p · l`. -/
noncomputable def struckRealK (a b : ℝ → ℂ) (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (cutFactor lm * cutFactor (Pm - lm) : ℝ) *
    (2 * (a (struckPlusReal Pm lm PT lT) +
        b (struckPlusReal Pm lm PT lT) * (‖lT‖ ^ 2 / (2 * lm) : ℝ)) /
      ((2 * struckPlusReal Pm lm PT lT * Pm - ‖PT‖ ^ 2 : ℝ) : ℂ))

/-- **[P5.V.d2] Virtual cut, loop left of the cut**, at finite `η`: half the residue integrand
[GE.14r], `l⁺` integrated by [LF.27a]. -/
noncomputable def struckLeftK (a b : ℝ → ℂ) (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((cutFactor Pm : ℝ) *
    minusValue (fun _ : Unit => true) fun m : Unit → ℝ =>
      2 * I * (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) * (m default : ℂ)) /
        ((2 * (m default : ℂ) * lm - (‖lT‖ ^ 2 : ℝ) + η * I) *
          (2 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) - (m default : ℂ)) * (Pm - lm) -
            (‖PT - lT‖ ^ 2 : ℝ) + η * I)))

/-- **[P5.V.d2] Virtual cut, loop right of the cut**, at finite `η`: conjugated couplings and
propagators. -/
noncomputable def struckRightK (a b : ℝ → ℂ) (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℂ :=
  (1 / 2 : ℂ) * ((cutFactor Pm : ℝ) *
    minusValue (fun _ : Unit => true) fun m : Unit → ℝ =>
      -(2 * I) * (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) * (m default : ℂ)) /
        ((2 * (m default : ℂ) * lm - (‖lT‖ ^ 2 : ℝ) - η * I) *
          (2 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) - (m default : ℂ)) * (Pm - lm) -
            (‖PT - lT‖ ^ 2 : ℝ) - η * I)))

/-- **[P5.V.d2]** Closed form of the real kernel: `2π²/P⁻² · Φ/δ²`. -/
theorem struckRealK_eq (a b : ℝ → ℂ) {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) (PT lT : EuclideanSpace ℝ (Fin 2)) :
    struckRealK a b Pm lm PT lT = (Real.pi ^ 2 / Pm ^ 2 : ℝ) *
      (2 * (a (struckPlusReal Pm lm PT lT) +
        b (struckPlusReal Pm lm PT lT) * (‖lT‖ ^ 2 / (2 * lm) : ℝ))) /
        (‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  rw [struckRealK, struck_virtuality h0.ne' h2.ne' hP.ne', cutFactor, cutFactor, ite_eq_left h0,
    ite_eq_left h2]
  generalize a (struckPlusReal Pm lm PT lT) +
    b (struckPlusReal Pm lm PT lT) * (‖lT‖ ^ 2 / (2 * lm) : ℝ) = Z
  generalize ‖struckRel Pm lm PT lT‖ ^ 2 = D
  have c0 : (lm : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  have c1 : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have c2 : (Pm : ℂ) - lm ≠ 0 := by exact_mod_cast h2.ne'
  push_cast
  rcases eq_or_ne D 0 with rfl | hD
  · simp
  · have c3 : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD
    field_simp

/-- **[P5.V.d2]** Closed form of the left virtual kernel at finite `η`, `0 < l⁻ < P⁻`: the pole of the
loop quark. -/
theorem struckLeftK_eq (a b : ℝ → ℂ) {Pm lm η : ℝ} (hη : 0 < η) (h0 : 0 < lm) (h1 : lm < Pm)
    (PT lT : EuclideanSpace ℝ (Fin 2)) :
    struckLeftK a b Pm lm PT lT η = (Real.pi ^ 2 / Pm ^ 2 : ℝ) *
      (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) *
        ((struckLoopPlus Pm lm PT lT : ℝ) + (η / (2 * (Pm - lm)) : ℝ) * I)) /
      (-(‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I) := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  set P0 := ‖PT‖ ^ 2 / (2 * Pm) with hP0
  have h := minusValue_two_of_pos_neg (x₁ := lm) (x₂ := -(Pm - lm)) 0 (-P0) (‖lT‖ ^ 2)
    (‖PT - lT‖ ^ 2) (2 * I * a P0) (2 * I * b P0) hη h0 (neg_lt_zero.mpr h2)
  have hz : lfPole (-(Pm - lm)) (-P0) (‖PT - lT‖ ^ 2) η =
      (struckLoopPlus Pm lm PT lT : ℝ) + (η / (2 * (Pm - lm)) : ℝ) * I := by
    have c2 : (Pm : ℂ) - lm ≠ 0 := by exact_mod_cast h2.ne'
    simp only [lfPole, struckLoopPlus, ← hP0]
    push_cast
    field_simp
    ring
  have hd : 2 * ((-(Pm - lm) : ℝ) : ℂ) *
      (2 * lm * (lfPole (-(Pm - lm)) (-P0) (‖PT - lT‖ ^ 2) η + ((0 : ℝ) : ℂ)) - (‖lT‖ ^ 2 : ℝ) + η * I) =
      -(2 * Pm) * (-(‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I) := by
    have hr := struckPlusReal_sub h0.ne' h2.ne' hP.ne' PT lT
    rw [← gluonPlus_sub_struckLoopPlus] at hr
    have hl : struckLoopPlus Pm lm PT lT = ‖lT‖ ^ 2 / (2 * lm) -
        Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 := by linarith
    have c0 : (lm : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    have c2 : (Pm : ℂ) - lm ≠ 0 := by exact_mod_cast h2.ne'
    rw [hz, hl]
    push_cast
    field_simp
    ring
  rw [hd, hz] at h
  have hf : (fun m : Unit → ℝ => 2 * I * (a P0 + b P0 * (m default : ℂ)) /
        ((2 * (m default : ℂ) * lm - (‖lT‖ ^ 2 : ℝ) + η * I) *
          (2 * ((P0 : ℝ) - (m default : ℂ)) * (Pm - lm) - (‖PT - lT‖ ^ 2 : ℝ) + η * I))) =
      fun m : Unit → ℝ => (2 * I * a P0 + 2 * I * b P0 * (m default : ℂ)) /
        ((2 * lm * ((m default : ℂ) + ((0 : ℝ) : ℂ)) - (‖lT‖ ^ 2 : ℝ) + η * I) *
          (2 * ((-(Pm - lm) : ℝ) : ℂ) * ((m default : ℂ) + ((-P0 : ℝ) : ℂ)) -
            (‖PT - lT‖ ^ 2 : ℝ) + η * I)) := by
    funext m
    push_cast
    congr 1
    · ring
    · congr 1 <;> ring
  rw [struckLeftK, ← hP0, hf, h, cutFactor, ite_eq_left hP]
  have c1 : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have hden : (-(‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp only [add_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
      neg_zero, zero_add, add_zero, zero_im] at this
    exact hη.ne' this
  generalize (-(‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I : ℂ) = D at hden ⊢
  generalize ((struckLoopPlus Pm lm PT lT : ℝ) + (η / (2 * (Pm - lm)) : ℝ) * I : ℂ) = z
  have e : 2 * (Real.pi : ℂ) * I * (2 * I * a P0 + 2 * I * b P0 * z) =
      -(4 * Real.pi * (a P0 + b P0 * z)) := by
    linear_combination (4 * Real.pi * (a P0 + b P0 * z)) * I_sq
  rw [e]
  push_cast
  field_simp
  try ring

/-- **[P5.V.d2]** Closed form of the right virtual kernel at finite `η`, `0 < l⁻ < P⁻`: the pole of the
gluon. -/
theorem struckRightK_eq (a b : ℝ → ℂ) {Pm lm η : ℝ} (hη : 0 < η) (h0 : 0 < lm) (h1 : lm < Pm)
    (PT lT : EuclideanSpace ℝ (Fin 2)) :
    struckRightK a b Pm lm PT lT η = -((Real.pi ^ 2 / Pm ^ 2 : ℝ) *
      (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) *
        ((‖lT‖ ^ 2 / (2 * lm) : ℝ) + (η / (2 * lm) : ℝ) * I)) /
      ((‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I)) := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  set P0 := ‖PT‖ ^ 2 / (2 * Pm) with hP0
  have h := minusValue_two_of_pos_neg (x₁ := Pm - lm) (x₂ := -lm) (-P0) 0 (-‖PT - lT‖ ^ 2)
    (-‖lT‖ ^ 2) (-(2 * I) * a P0) (-(2 * I) * b P0) hη h2 (neg_lt_zero.mpr h0)
  have hz : lfPole (-lm) 0 (-‖lT‖ ^ 2) η =
      (‖lT‖ ^ 2 / (2 * lm) : ℝ) + (η / (2 * lm) : ℝ) * I := by
    have c0 : (lm : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    simp only [lfPole]
    push_cast
    field_simp
    ring
  have hd : 2 * ((-lm : ℝ) : ℂ) *
      (2 * ((Pm - lm : ℝ) : ℂ) * (lfPole (-lm) 0 (-‖lT‖ ^ 2) η + ((-P0 : ℝ) : ℂ)) -
        ((-‖PT - lT‖ ^ 2 : ℝ) : ℂ) + η * I) =
      -(2 * Pm) * ((‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I) := by
    have hr := struckPlusReal_sub h0.ne' h2.ne' hP.ne' PT lT
    have hl : ‖PT - lT‖ ^ 2 = 2 * (Pm - lm) * (P0 - ‖lT‖ ^ 2 / (2 * lm) +
        Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2) := by
      rw [← hr, ← hP0, struckPlusReal]
      field_simp
      ring
    have c0 : (lm : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    have c2 : (Pm : ℂ) - lm ≠ 0 := by exact_mod_cast h2.ne'
    rw [hz, hl]
    push_cast
    field_simp
    ring
  rw [hd, hz] at h
  have hf : (fun m : Unit → ℝ => -(2 * I) * (a P0 + b P0 * (m default : ℂ)) /
        ((2 * (m default : ℂ) * lm - (‖lT‖ ^ 2 : ℝ) - η * I) *
          (2 * ((P0 : ℝ) - (m default : ℂ)) * (Pm - lm) - (‖PT - lT‖ ^ 2 : ℝ) - η * I))) =
      fun m : Unit → ℝ => (-(2 * I) * a P0 + -(2 * I) * b P0 * (m default : ℂ)) /
        ((2 * ((Pm - lm : ℝ) : ℂ) * ((m default : ℂ) + ((-P0 : ℝ) : ℂ)) -
            ((-‖PT - lT‖ ^ 2 : ℝ) : ℂ) + η * I) *
          (2 * ((-lm : ℝ) : ℂ) * ((m default : ℂ) + ((0 : ℝ) : ℂ)) -
            ((-‖lT‖ ^ 2 : ℝ) : ℂ) + η * I)) := by
    funext m
    push_cast
    congr 1
    · ring
    · ring
  rw [struckRightK, ← hP0, hf, h, cutFactor, ite_eq_left hP]
  have c1 : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have hden : ((‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp only [add_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
      neg_zero, zero_add, add_zero, zero_im] at this
    exact hη.ne' this
  generalize ((‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) + η * I : ℂ) = D at hden ⊢
  generalize ((‖lT‖ ^ 2 / (2 * lm) : ℝ) + (η / (2 * lm) : ℝ) * I : ℂ) = z
  have e : 2 * (Real.pi : ℂ) * I * (-(2 * I) * a P0 + -(2 * I) * b P0 * z) =
      4 * Real.pi * (a P0 + b P0 * z) := by
    linear_combination (-(4 * Real.pi * (a P0 + b P0 * z))) * I_sq
  rw [e]
  push_cast
  field_simp
  try ring

/-! ### `η → 0⁺` and the cancellation -/

/-- **[P5.V.d2]** The `i0 → 0⁺` limit of a kernel with one propagator left. -/
theorem tendsto_pole_kernel (K A B z D : ℂ) (c : ℝ) (hD : D ≠ 0) :
    Tendsto (fun η : ℝ => K * (A + B * (z + (η / c : ℝ) * I)) / (D + η * I)) (𝓝[>] 0)
      (𝓝 (K * (A + B * z) / D)) := by
  have h1 : Tendsto (fun η : ℝ => ((η : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := continuous_ofReal.tendsto (0 : ℝ)
    rw [ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun η : ℝ => ((η / c : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := h1.div_const (c : ℂ)
    rw [zero_div] at this
    exact this.congr fun η => (ofReal_div η c).symm
  have hn := tendsto_const_nhds (x := K) (f := 𝓝[>] (0 : ℝ)) |>.mul
    ((tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B)).mul
      ((tendsto_const_nhds (x := z)).add (h2.mul_const I))))
  have hd := (tendsto_const_nhds (x := D) (f := 𝓝[>] (0 : ℝ))).add (h1.mul_const I)
  have h := hn.div hd (by rwa [zero_mul, add_zero])
  rwa [zero_mul, add_zero, add_zero] at h

/-- **[P5.V.d2]** The left virtual kernel at `η → 0⁺`, off the collinear point. -/
theorem tendsto_struckLeftK (a b : ℝ → ℂ) {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) {PT lT : EuclideanSpace ℝ (Fin 2)}
    (hd : struckRel Pm lm PT lT ≠ 0) :
    Tendsto (struckLeftK a b Pm lm PT lT) (𝓝[>] 0) (𝓝 (-((Real.pi ^ 2 / Pm ^ 2 : ℝ) *
      (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) * (struckLoopPlus Pm lm PT lT : ℝ)) /
      (‖struckRel Pm lm PT lT‖ ^ 2 : ℝ)))) := by
  have hD : ((‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))
  have h := tendsto_pole_kernel (Real.pi ^ 2 / Pm ^ 2 : ℝ) (a (‖PT‖ ^ 2 / (2 * Pm)))
    (b (‖PT‖ ^ 2 / (2 * Pm))) (struckLoopPlus Pm lm PT lT : ℝ)
    (-(‖struckRel Pm lm PT lT‖ ^ 2 : ℝ)) (2 * (Pm - lm)) (neg_ne_zero.mpr hD)
  rw [div_neg] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (struckLeftK_eq a b hη h0 h1 PT lT).symm

/-- **[P5.V.d2]** The right virtual kernel at `η → 0⁺`, off the collinear point. -/
theorem tendsto_struckRightK (a b : ℝ → ℂ) {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) {PT lT : EuclideanSpace ℝ (Fin 2)}
    (hd : struckRel Pm lm PT lT ≠ 0) :
    Tendsto (struckRightK a b Pm lm PT lT) (𝓝[>] 0) (𝓝 (-((Real.pi ^ 2 / Pm ^ 2 : ℝ) *
      (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) * (‖lT‖ ^ 2 / (2 * lm) : ℝ)) /
      (‖struckRel Pm lm PT lT‖ ^ 2 : ℝ)))) := by
  have hD : ((‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))
  have h := (tendsto_pole_kernel (Real.pi ^ 2 / Pm ^ 2 : ℝ) (a (‖PT‖ ^ 2 / (2 * Pm)))
    (b (‖PT‖ ^ 2 / (2 * Pm))) (‖lT‖ ^ 2 / (2 * lm) : ℝ)
    (‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) (2 * lm) hD).neg
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (struckRightK_eq a b hη h0 h1 PT lT).symm

/-- **[P5.V.d2] Sum of the three cuts** of the struck-line self-energy at fixed `(P⁻, P_T, l⁻, l_T)`,
with the `i0 → 0⁺` values of the virtual cuts. -/
noncomputable def struckSum (a b : ℝ → ℂ) (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  struckRealK a b Pm lm PT lT + limUnder (𝓝[>] 0) (struckLeftK a b Pm lm PT lT) +
    limUnder (𝓝[>] 0) (struckRightK a b Pm lm PT lT)

/-- **[P5.V.d2] The `1/P²` of the three cuts cancels:** the sum is
`(π²/P⁻²)/δ² · [2(Φ(P⁺_real) − Φ(P⁺_on)) + b(P⁺_on)(P⁺_real − P⁺_on)]`, `P⁺_real − P⁺_on ∝ δ²`. -/
theorem struckSum_eq (a b : ℝ → ℂ) {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) {PT lT : EuclideanSpace ℝ (Fin 2)}
    (hd : struckRel Pm lm PT lT ≠ 0) :
    struckSum a b Pm lm PT lT = (Real.pi ^ 2 / Pm ^ 2 : ℝ) *
      (2 * ((a (struckPlusReal Pm lm PT lT) +
            b (struckPlusReal Pm lm PT lT) * (‖lT‖ ^ 2 / (2 * lm) : ℝ)) -
          (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) * (‖lT‖ ^ 2 / (2 * lm) : ℝ))) +
        b (‖PT‖ ^ 2 / (2 * Pm)) *
          (Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 : ℝ)) /
      (‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  have hl : struckLoopPlus Pm lm PT lT = ‖lT‖ ^ 2 / (2 * lm) -
      Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 := by
    have hr := struckPlusReal_sub h0.ne' h2.ne' hP.ne' PT lT
    rw [← gluonPlus_sub_struckLoopPlus] at hr
    linarith
  rw [struckSum, (tendsto_struckLeftK a b h0 h1 hd).limUnder_eq,
    (tendsto_struckRightK a b h0 h1 hd).limUnder_eq, struckRealK_eq a b h0 h1, hl]
  push_cast
  ring

/-- **[P5.V.d2]** If `Φ` takes the same values at `P⁺_real` and `P⁺_on` (the witness amplitude does not
depend on `k⁺` inside its support), the sum of the three cuts is exactly
`π² b/(2 P⁻ l⁻ (P⁻ − l⁻))`: no transverse momentum is left. -/
theorem struckSum_eq_of_const (a b : ℝ → ℂ) {Pm lm : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) {PT lT : EuclideanSpace ℝ (Fin 2)}
    (hd : struckRel Pm lm PT lT ≠ 0)
    (ha : a (struckPlusReal Pm lm PT lT) = a (‖PT‖ ^ 2 / (2 * Pm)))
    (hb : b (struckPlusReal Pm lm PT lT) = b (‖PT‖ ^ 2 / (2 * Pm))) :
    struckSum a b Pm lm PT lT =
      (Real.pi ^ 2 / (2 * Pm * (lm * (Pm - lm))) : ℝ) * b (‖PT‖ ^ 2 / (2 * Pm)) := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  have hD : ((‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))
  rw [struckSum_eq a b h0 h1 hd, ha, hb, sub_self, mul_zero, zero_add, div_eq_iff hD, ofReal_mul]
  have e : (Real.pi ^ 2 / (2 * Pm * (lm * (Pm - lm))) : ℝ) =
      Real.pi ^ 2 / Pm ^ 2 * (Pm / (2 * lm * (Pm - lm))) := by
    field_simp
  rw [e, ofReal_mul]
  ring

/-- **[P5.V.d2] Pointwise bound of the summed cuts** near the collinear point: if `Φ(·, l⁺)` is
Lipschitz between the two values of `P⁺`, the sum of the cuts is at most
`π²/(2P⁻ l⁻ (P⁻ − l⁻)) (2L + |b|)`, with no `1/δ²` left. -/
theorem norm_struckSum_le (a b : ℝ → ℂ) {Pm lm L : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) {PT lT : EuclideanSpace ℝ (Fin 2)}
    (hd : struckRel Pm lm PT lT ≠ 0)
    (hL : ‖(a (struckPlusReal Pm lm PT lT) +
            b (struckPlusReal Pm lm PT lT) * (‖lT‖ ^ 2 / (2 * lm) : ℝ)) -
          (a (‖PT‖ ^ 2 / (2 * Pm)) + b (‖PT‖ ^ 2 / (2 * Pm)) * (‖lT‖ ^ 2 / (2 * lm) : ℝ))‖ ≤
        L * |struckPlusReal Pm lm PT lT - ‖PT‖ ^ 2 / (2 * Pm)|) :
    ‖struckSum a b Pm lm PT lT‖ ≤ Real.pi ^ 2 / (2 * Pm * lm * (Pm - lm)) *
      (2 * L + ‖b (‖PT‖ ^ 2 / (2 * Pm))‖) := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  have hD : 0 < ‖struckRel Pm lm PT lT‖ ^ 2 := by positivity
  rw [struckPlusReal_sub h0.ne' h2.ne' hP.ne', abs_of_nonneg (by positivity)] at hL
  rw [struckSum_eq a b h0 h1 hd, norm_div, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg hD.le, Real.norm_of_nonneg (by positivity), div_le_iff₀ hD]
  set κ := Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    (b := 2 * (L * κ)) (d := ‖b (‖PT‖ ^ 2 / (2 * Pm))‖ * κ) ?_ ?_)) (by positivity)).trans
    (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_ofNat]
    linarith
  · rw [norm_mul, norm_real, Real.norm_of_nonneg hκ0]
  · rw [hκ]
    field_simp

end LF

end DISFact
