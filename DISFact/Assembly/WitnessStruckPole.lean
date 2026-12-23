import DISFact.Assembly.WitnessStruckKernel

/-!
# The virtual struck-line kernels for any routing sign [P5.V.d2] (B99 (A))

The gluon's plus component is `κ m + ρ` in the free loop variable `m` of the evaluator. `minusValue_struck`: the value
[LF.27a] for every `κ ≠ 0` closes on the loop quark's pole (`κ > 0`) or on the gluon's (`κ < 0`), with the factor
`1/|κ|`. `norm_struckCuts_le`: the sum of the three cuts is bounded for every choice of the two poles.
-/

namespace DISFact

namespace LF

open Complex MeasureTheory Finset Filter Topology

/-- **[P5.V.d2]** [LF.27a] over one damped variable, as a limit of integrals over `ℝ`. -/
theorem minusValue_unique {ι : Type*} [Fintype ι] [Unique ι] (F : ℝ → ℂ) :
    minusValue (fun _ : ι => true) (fun m : ι → ℝ => F (m default)) =
      limUnder (𝓝[>] (0 : ℝ)) fun ε => ∫ t : ℝ, (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ * F t := by
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  unfold minusValue
  congr 1
  funext ε
  have h := (volume_preserving_funUnique ι ℝ).integral_comp'
    (fun t : ℝ => (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ * F t)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun m => ?_)) h
  simp only [lfDamp, ↓reduceIte, Fintype.prod_unique, MeasurableEquiv.funUnique_apply,
    Function.eval]

/-- **[P5.V.d2]** The value over one damped variable does not depend on the index type. -/
theorem minusValue_unique_congr {ι : Type*} [Fintype ι] [Unique ι] (F : ℝ → ℂ) :
    minusValue (fun _ : ι => true) (fun m : ι → ℝ => F (m default)) =
      minusValue (fun _ : Unit => true) (fun m : Unit → ℝ => F (m default)) :=
  (minusValue_unique F).trans (minusValue_unique (ι := Unit) F).symm

/-- **[P5.V.d2]** The gluon's plus component at the pole on which the loop closes. -/
noncomputable def struckPole (κ P0 E₁ E₂ lm sm η : ℝ) : ℂ :=
  if 0 < κ then ((P0 - E₂ / (2 * sm) : ℝ) : ℂ) + (η / (2 * sm) : ℝ) * I
  else ((E₁ / (2 * lm) : ℝ) : ℂ) - (η / (2 * lm) : ℝ) * I

/-- **[P5.V.d2] The virtual loop for any sign and size of the loop coefficient `κ`**, `l⁺ = κ m + ρ`. -/
theorem minusValue_struck {ι : Type*} [Fintype ι] [Unique ι] (A B : ℂ) {κ ρ P0 E₁ E₂ lm sm η : ℝ}
    (hη : 0 < η) (hκ : κ ≠ 0) (h0 : 0 < lm) (h1 : 0 < sm) :
    minusValue (fun _ : ι => true) (fun m : ι → ℝ =>
        (A + B * ((κ * m default + ρ : ℝ) : ℂ)) /
          ((((2 * (κ * m default + ρ) * lm - E₁ : ℝ) : ℂ) + η * I) *
            (((2 * (P0 - (κ * m default + ρ)) * sm - E₂ : ℝ) : ℂ) + η * I))) =
      -(Real.pi * I * (A + B * struckPole κ P0 E₁ E₂ lm sm η)) /
        ((|κ| : ℝ) * (((2 * lm * sm * P0 - lm * E₂ - sm * E₁ : ℝ) : ℂ) + (η * (lm + sm) : ℝ) * I)) := by
  have cκ : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  have cl : (lm : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
  have cs : (sm : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1.ne'
  rw [minusValue_unique_congr (fun t : ℝ => (A + B * ((κ * t + ρ : ℝ) : ℂ)) /
          ((((2 * (κ * t + ρ) * lm - E₁ : ℝ) : ℂ) + η * I) *
            (((2 * (P0 - (κ * t + ρ)) * sm - E₂ : ℝ) : ℂ) + η * I)))]
  set Δ : ℂ := ((2 * lm * sm * P0 - lm * E₂ - sm * E₁ : ℝ) : ℂ) + (η * (lm + sm) : ℝ) * I with hΔ
  have hΔ0 : Δ ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp only [hΔ, add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, zero_add,
      add_zero, zero_im] at this
    exact (mul_pos hη (add_pos h0 h1)).ne' this
  rcases lt_or_gt_of_ne hκ with hn | hp
  · have h := minusValue_two_of_pos_neg (x₁ := -κ * sm) (x₂ := κ * lm) ((ρ - P0) / κ) (ρ / κ) E₂ E₁
      (A + B * ρ) (B * κ) hη (mul_pos (neg_pos.mpr hn) h1) (mul_neg_of_neg_of_pos hn h0)
    have hz : κ * lfPole (κ * lm) (ρ / κ) E₁ η + ρ = struckPole κ P0 E₁ E₂ lm sm η := by
      rw [struckPole, ite_eq_right (not_lt.mpr hn.le), lfPole]
      push_cast
      field_simp
      ring
    have hz' : lfPole (κ * lm) (ρ / κ) E₁ η = (struckPole κ P0 E₁ E₂ lm sm η - ρ) / κ := by
      rw [← hz]; field_simp; ring
    have hd : 2 * ((κ * lm : ℝ) : ℂ) * (2 * ((-κ * sm : ℝ) : ℂ) *
        (lfPole (κ * lm) (ρ / κ) E₁ η + (((ρ - P0) / κ : ℝ) : ℂ)) - E₂ + η * I) = 2 * κ * Δ := by
      rw [hz', struckPole, ite_eq_right (not_lt.mpr hn.le), hΔ]
      push_cast
      field_simp
      ring
    have hnum : A + B * ρ + B * κ * lfPole (κ * lm) (ρ / κ) E₁ η =
        A + B * struckPole κ P0 E₁ E₂ lm sm η := by
      rw [← hz]; ring
    rw [hd, hnum] at h
    rw [abs_of_neg hn]
    refine Eq.trans (congrArg _ (funext fun m => ?_)) (h.trans ?_)
    · congr 1
      · push_cast; ring
      · rw [mul_comm]
        congr 1 <;> · push_cast; field_simp; try ring
    · push_cast
      field_simp
  · have h := minusValue_two_of_pos_neg (x₁ := κ * lm) (x₂ := -κ * sm) (ρ / κ) ((ρ - P0) / κ) E₁ E₂
      (A + B * ρ) (B * κ) hη (mul_pos hp h0) (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hp) h1)
    have hz : κ * lfPole (-κ * sm) ((ρ - P0) / κ) E₂ η + ρ = struckPole κ P0 E₁ E₂ lm sm η := by
      rw [struckPole, ite_eq_left hp, lfPole]
      push_cast
      field_simp
      ring
    have hz' : lfPole (-κ * sm) ((ρ - P0) / κ) E₂ η = (struckPole κ P0 E₁ E₂ lm sm η - ρ) / κ := by
      rw [← hz]; field_simp; ring
    have hd : 2 * ((-κ * sm : ℝ) : ℂ) * (2 * ((κ * lm : ℝ) : ℂ) *
        (lfPole (-κ * sm) ((ρ - P0) / κ) E₂ η + ((ρ / κ : ℝ) : ℂ)) - E₁ + η * I) = -(2 * κ * Δ) := by
      rw [hz', struckPole, ite_eq_left hp, hΔ]
      push_cast
      field_simp
      ring
    have hnum : A + B * ρ + B * κ * lfPole (-κ * sm) ((ρ - P0) / κ) E₂ η =
        A + B * struckPole κ P0 E₁ E₂ lm sm η := by
      rw [← hz]; ring
    rw [hd, hnum] at h
    rw [abs_of_pos hp]
    refine Eq.trans (congrArg _ (funext fun m => ?_)) (h.trans ?_)
    · congr 1
      · push_cast; ring
      · congr 1 <;> · push_cast; field_simp; try ring
    · push_cast
      field_simp

/-- **[P5.V.d2]** The pole at `η = 0`. -/
noncomputable def struckPoleR (κ P0 E₁ E₂ lm sm : ℝ) : ℝ :=
  if 0 < κ then P0 - E₂ / (2 * sm) else E₁ / (2 * lm)

set_option maxHeartbeats 1000000 in
/-- **[P5.V.d2]** `minusValue_struck` as `η → 0⁺`. -/
theorem tendsto_minusValue_struck {ι : Type*} [Fintype ι] [Unique ι] (A B : ℂ)
    {κ ρ P0 E₁ E₂ lm sm : ℝ} (hκ : κ ≠ 0) (h0 : 0 < lm) (h1 : 0 < sm)
    (hΔ : 2 * lm * sm * P0 - lm * E₂ - sm * E₁ ≠ 0) :
    Tendsto (fun η : ℝ => minusValue (fun _ : ι => true) (fun m : ι → ℝ =>
        (A + B * ((κ * m default + ρ : ℝ) : ℂ)) /
          ((((2 * (κ * m default + ρ) * lm - E₁ : ℝ) : ℂ) + η * I) *
            (((2 * (P0 - (κ * m default + ρ)) * sm - E₂ : ℝ) : ℂ) + η * I)))) (𝓝[>] 0)
      (𝓝 (-(Real.pi * I * (A + B * (struckPoleR κ P0 E₁ E₂ lm sm : ℝ))) /
        ((|κ| : ℝ) * ((2 * lm * sm * P0 - lm * E₂ - sm * E₁ : ℝ) : ℂ)))) := by
  have hc : Continuous fun η : ℝ => struckPole κ P0 E₁ E₂ lm sm η := by
    unfold struckPole
    split_ifs <;> fun_prop
  have hz : struckPole κ P0 E₁ E₂ lm sm 0 = (struckPoleR κ P0 E₁ E₂ lm sm : ℝ) := by
    unfold struckPole struckPoleR
    split_ifs <;> simp
  have hn : Continuous fun η : ℝ =>
      -((Real.pi : ℂ) * I * (A + B * struckPole κ P0 E₁ E₂ lm sm η)) :=
    (continuous_const.mul (continuous_const.add (continuous_const.mul hc))).neg
  have hd : ∀ D k w : ℝ, Continuous fun η : ℝ => (k : ℂ) * ((D : ℂ) + ((η * w : ℝ) : ℂ) * I) :=
    fun D k w => continuous_const.mul (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))
  have hd' := hd (2 * lm * sm * P0 - lm * E₂ - sm * E₁) |κ| (lm + sm)
  have n0 := hn.tendsto 0
  have d0 := hd'.tendsto 0
  rw [hz] at n0
  rw [zero_mul, ofReal_zero, zero_mul, add_zero] at d0
  have h' := (n0.div d0 (mul_ne_zero (ofReal_ne_zero.mpr (abs_ne_zero.mpr hκ))
    (ofReal_ne_zero.mpr hΔ))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (minusValue_struck A B hη hκ h0 h1).symm

/-- **[P5.V.d2] Outside `0 < l⁻ < P⁻`** both propagators have their poles on the same side: the value is the arc
constant, the same for all transverse momenta and `η`. -/
theorem minusValue_struck_outside {ι : Type*} [Fintype ι] [Unique ι] (A B : ℂ)
    {κ ρ P0 E₁ E₂ lm sm η : ℝ} (hη : 0 < η) (hκ : κ ≠ 0) (h : lm * sm < 0) (hs : lm + sm ≠ 0) :
    minusValue (fun _ : ι => true) (fun m : ι → ℝ =>
        (A + B * ((κ * m default + ρ : ℝ) : ℂ)) /
          ((((2 * (κ * m default + ρ) * lm - E₁ : ℝ) : ℂ) + η * I) *
            (((2 * (P0 - (κ * m default + ρ)) * sm - E₂ : ℝ) : ℂ) + η * I))) =
      if κ * lm < 0 then -(Real.pi * I * B) / (2 * κ * lm * sm) else 0 := by
  have cκ : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  have cl : (lm : ℂ) ≠ 0 := ofReal_ne_zero.mpr (left_ne_zero_of_mul h.ne)
  have cs : (sm : ℂ) ≠ 0 := ofReal_ne_zero.mpr (right_ne_zero_of_mul h.ne)
  rw [minusValue_unique_congr (fun t : ℝ => (A + B * ((κ * t + ρ : ℝ) : ℂ)) /
          ((((2 * (κ * t + ρ) * lm - E₁ : ℝ) : ℂ) + η * I) *
            (((2 * (P0 - (κ * t + ρ)) * sm - E₂ : ℝ) : ℂ) + η * I)))]
  have hxx : 0 < κ * lm * (-κ * sm) := by
    have : 0 < κ ^ 2 := by positivity
    nlinarith [mul_pos this (neg_pos.mpr h)]
  have hx : κ * lm ≠ -κ * sm := by
    intro e
    exact mul_ne_zero hκ hs (by linear_combination e)
  refine Eq.trans (congrArg _ (funext fun m => ?_)) ((minusValue_two_of_same_sign (ρ / κ)
    ((ρ - P0) / κ) E₁ E₂ (A + B * ρ) (B * κ) hη hxx hx).trans ?_)
  · congr 1
    · push_cast; ring
    · congr 1 <;> · push_cast; field_simp; try ring
  · split_ifs
    · push_cast
      field_simp
    · rfl

/-! ### Kinematics of the two virtual cuts -/

/-- **[P5.V.d2]** The remaining denominator on the virtual cuts is `−P⁻ δ²`. -/
theorem struck_virtual_denom {Pm lm : ℝ} (h0 : lm ≠ 0) (h1 : Pm - lm ≠ 0) (hP : Pm ≠ 0) (PT lT : EuclideanSpace ℝ (Fin 2)) :
    2 * lm * (Pm - lm) * (‖PT‖ ^ 2 / (2 * Pm)) - lm * ‖PT - lT‖ ^ 2 - (Pm - lm) * ‖lT‖ ^ 2 =
      -(Pm * ‖struckRel Pm lm PT lT‖ ^ 2) := by
  have hr := struckPlusReal_sub h0 h1 hP PT lT
  have e : ‖PT - lT‖ ^ 2 = 2 * (Pm - lm) * (‖PT‖ ^ 2 / (2 * Pm) - ‖lT‖ ^ 2 / (2 * lm) +
      Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2) := by
    rw [← hr, struckPlusReal]
    field_simp
    ring
  rw [e]
  field_simp
  ring

/-- **[P5.V.d2]** The limit of a virtual cut: `−(π²/P⁻²)(A + B z)/δ²`, `z` the gluon's plus component at the pole. -/
noncomputable def struckVirtK (A B : ℂ) (Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℂ :=
  -((Real.pi ^ 2 / Pm ^ 2 : ℝ) * (A + B * z)) / (‖struckRel Pm lm PT lT‖ ^ 2 : ℝ)

/-- **[P5.V.d2] The three cuts are bounded for every choice of poles.** `ΦR` is the functional on the real cut, `A + B l⁺`
the one on the virtual cuts; each virtual cut closes on the loop quark's or the gluon's pole. -/
theorem norm_struckCuts_le (a b : ℝ → ℂ) {Pm lm M : ℝ} (h0 : 0 < lm) (h1 : lm < Pm) {PT lT : EuclideanSpace ℝ (Fin 2)}
    (hd : struckRel Pm lm PT lT ≠ 0) (A B : ℂ) {z₁ z₂ : ℝ}
    (hz₁ : z₁ = struckLoopPlus Pm lm PT lT ∨ z₁ = ‖lT‖ ^ 2 / (2 * lm))
    (hz₂ : z₂ = struckLoopPlus Pm lm PT lT ∨ z₂ = ‖lT‖ ^ 2 / (2 * lm))
    (hL : ‖(a (struckPlusReal Pm lm PT lT) +
            b (struckPlusReal Pm lm PT lT) * (‖lT‖ ^ 2 / (2 * lm) : ℝ)) -
          (A + B * (‖lT‖ ^ 2 / (2 * lm) : ℝ))‖ ≤
        M * |struckPlusReal Pm lm PT lT - ‖PT‖ ^ 2 / (2 * Pm)|) :
    ‖struckRealK a b Pm lm PT lT + struckVirtK A B Pm lm PT lT z₁ +
        struckVirtK A B Pm lm PT lT z₂‖ ≤
      Real.pi ^ 2 / (2 * Pm * lm * (Pm - lm)) * (2 * M + 2 * ‖B‖) := by
  have hP : 0 < Pm := h0.trans h1
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  have hdn : 0 < ‖struckRel Pm lm PT lT‖ ^ 2 := by
    have := norm_pos_iff.mpr hd; positivity
  set Δ := struckPlusReal Pm lm PT lT - ‖PT‖ ^ 2 / (2 * Pm) with hΔ
  have hΔv : Δ = Pm / (2 * lm * (Pm - lm)) * ‖struckRel Pm lm PT lT‖ ^ 2 :=
    struckPlusReal_sub h0.ne' h2.ne' hP.ne' PT lT
  have hΔ0 : 0 < Δ := by rw [hΔv]; positivity
  have hg : ‖lT‖ ^ 2 / (2 * lm) - struckLoopPlus Pm lm PT lT = Δ :=
    gluonPlus_sub_struckLoopPlus Pm lm PT lT
  set w := ‖lT‖ ^ 2 / (2 * lm) with hw
  have key : ∀ z, (z = struckLoopPlus Pm lm PT lT ∨ z = w) → |w - z| ≤ Δ := by
    rintro z (rfl | rfl)
    · rw [hg, abs_of_pos hΔ0]
    · rw [sub_self, abs_zero]; exact hΔ0.le
  set Φ := a (struckPlusReal Pm lm PT lT) + b (struckPlusReal Pm lm PT lT) * (w : ℝ) with hΦ
  have e : struckRealK a b Pm lm PT lT + struckVirtK A B Pm lm PT lT z₁ +
      struckVirtK A B Pm lm PT lT z₂ = ((Real.pi ^ 2 / Pm ^ 2 / ‖struckRel Pm lm PT lT‖ ^ 2 : ℝ) : ℂ) *
        (2 * (Φ - (A + B * (w : ℝ))) + B * ((w - z₁ : ℝ) : ℂ) + B * ((w - z₂ : ℝ) : ℂ)) := by
    rw [struckRealK_eq a b h0 h1, struckVirtK, struckVirtK, ← hw, ← hΦ]
    push_cast
    ring
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  have hb : ‖2 * (Φ - (A + B * (w : ℝ))) + B * ((w - z₁ : ℝ) : ℂ) + B * ((w - z₂ : ℝ) : ℂ)‖ ≤
      (2 * M + 2 * ‖B‖) * Δ := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have n2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [n2]
    rw [abs_of_pos hΔ0] at hL
    have k1 := mul_le_mul_of_nonneg_left (key z₁ hz₁) (norm_nonneg B)
    have k2 := mul_le_mul_of_nonneg_left (key z₂ hz₂) (norm_nonneg B)
    linarith
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_)
  rw [hΔv]
  field_simp

end LF

end DISFact
