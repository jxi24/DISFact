import DISFact.Assembly.NonVacuityPdfMass
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Chapter 8: the integrals of the PDF graphs of the witness as functions of `ε`

`NOTES/plan-nonvacuity.md`, task P, step P3. `0 < X < 1` is the momentum fraction, `p` the plus momentum of the target leg,
`z = X/p`. The real Wilson graphs give [P5.V.1.P3.d2], with the endpoint singularity `(1 - z)^{-1-ε}`; it is the
integral of [P5.V.1.P3.d3], analytic at `ε = 0`, plus a pole times the density at `X`. The virtual graphs give the same
pole with the opposite sign. The ladder gives [P5.V.1.P3.d4], analytic at `ε = 0`.
-/

namespace DISFact

open Complex Filter Topology MeasureTheory Set OrderTwo

namespace NonVacuityPdf

/-- **[P5.V.1.P3.d1]** `(1 - z)^{-1-ε} |dz/dp|` with `z = X/p`. -/
noncomputable def wW (X : ℝ) (ε : ℂ) (p : ℝ) : ℂ := ((1 - X / p : ℝ) : ℂ) ^ (-1 - ε) * ((X / p ^ 2 : ℝ) : ℂ)

/-- **[P5.V.1.P3.d2]** Integrand of the real Wilson graphs. -/
noncomputable def realF (X : ℝ) (ε : ℂ) (y : ℝ × LF.Momentum) : ℂ :=
  (Ioo X 1).indicator (fun p => wW X ε p * (((1 - p) ^ 2 : ℝ) * wP X (X / p) ε y.2)) y.1

/-- **[P5.V.1.P3.d3]** The same with the endpoint value `p = X` subtracted. -/
noncomputable def subF (X : ℝ) (ε : ℂ) (y : ℝ × LF.Momentum) : ℂ :=
  (Ioo X 1).indicator (fun p => wW X ε p * (((1 - p) ^ 2 : ℝ) * wP X (X / p) ε y.2 - ((1 - X) ^ 2 : ℝ) * wP X 1 ε y.2)) y.1

/-- **[P5.V.1.P3.d4]** Integrand of the ladder. -/
noncomputable def ladF (X : ℝ) (ε : ℂ) (y : ℝ × LF.Momentum) : ℂ :=
  (Ioo X 1).indicator (fun p => ((1 - X / p : ℝ) : ℂ) ^ (-ε) * (((1 - p) ^ 2 / p : ℝ) *
    (ε * wQ X (X / p) ε y.2 + (1 - ε) * ((1 - X / p : ℝ) : ℂ) * wP X (X / p) ε y.2))) y.1

/-- **[P5.V.1.P3.d5]** Integrand of the virtual Wilson graphs. -/
noncomputable def virF (X : ℝ) (ε : ℂ) (y : ℝ × LF.Momentum) : ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun y => (y : ℂ) ^ (-ε - 1) * (1 - (y : ℂ)) ^ (1 - ε)) y.1 *
    (((1 - X) ^ 2 : ℝ) * wP X 1 ε y.2)

variable {X : ℝ} {ε : ℂ}

/-- **[P5.V.1.P3.h1]** Facts about `z = X/p` for `X < p < 1`. -/
theorem z_facts (hX : 0 < X) {p : ℝ} (hp : p ∈ Ioo X 1) :
    0 < p ∧ 0 < X / p ∧ X ≤ X / p ∧ X / p ≤ 1 ∧ 0 < 1 - X / p ∧ p - X ≤ 1 - X / p ∧ 1 - X / p ≤ 1 ∧ X / p ^ 2 ≤ X⁻¹ ∧
      1 / p ≤ X⁻¹ ∧ 0 < p - X := by
  have h0 := hX.trans hp.1
  have h1 : 0 < X / p := by positivity
  have e : 1 - X / p = (p - X) / p := by field_simp
  have h2 : 0 < p - X := sub_pos.2 hp.1
  have h3 : p - X ≤ (p - X) / p := by rw [le_div_iff₀ h0]; nlinarith [hp.2]
  refine ⟨h0, h1, ?_, by rw [div_le_one h0]; exact hp.1.le, by rw [e]; positivity, by rw [e]; exact h3, by linarith, ?_, ?_, h2⟩
  · rw [le_div_iff₀ h0]; nlinarith [hp.2]
  · rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hX]
    nlinarith [hp.1]
  · rw [one_div]; exact inv_anti₀ hX hp.1.le

/-- **[P5.V.1.P3.h2]** `(1 - z)^s ≤ (p - X)^{-1/2}` for `Re s ≥ -1/2`. -/
theorem norm_cpow_z_le (hX : 0 < X) {p : ℝ} (hp : p ∈ Ioo X 1) {s : ℂ} (hs : -(1 / 2) ≤ s.re) :
    ‖((1 - X / p : ℝ) : ℂ) ^ s‖ ≤ (p - X) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨-, -, -, -, h1, h2, h3, -, -, h4⟩ := z_facts hX hp
  rw [norm_cpow_eq_rpow_re_of_pos h1]
  exact (Real.rpow_le_rpow_of_exponent_ge h1 h3 hs).trans (Real.rpow_le_rpow_of_nonpos h4 h2 (by norm_num))

/-- **[P5.V.1.P3.h3]** The majorant in `p` is integrable. -/
theorem integrable_edge {s : ℝ} (hs : -1 < s) (X : ℝ) :
    Integrable ((Ioo X 1).indicator fun p : ℝ => (p - X) ^ s) := by
  rcases le_or_gt 1 X with h | h
  · rw [Ioo_eq_empty (not_lt.2 h), indicator_empty]; exact integrable_zero _ _ _
  rw [integrable_indicator_iff measurableSet_Ioo]
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ s) volume (X - X) (1 - X) := intervalIntegral.intervalIntegrable_rpow' hs
  have h2 := h1.comp_sub_right X
  rw [sub_add_cancel, sub_add_cancel] at h2
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le h.le).1 h2

/-- **[P5.V.1.P3.h3a]** Products of a function of `p` and one of `(k⁻, k_T)`. -/
theorem integrable_pm {f : ℝ → ℂ} {g : LF.Momentum → ℂ} (hf : Integrable f) (hg : Integrable g) :
    Integrable fun y : ℝ × LF.Momentum => f y.1 * g y.2 := hf.mul_prod hg

/-- **[P5.V.1.P3.h3b]** The integral of such a product. -/
theorem integral_pm (f : ℝ → ℂ) (g : LF.Momentum → ℂ) :
    ∫ y : ℝ × LF.Momentum, f y.1 * g y.2 = (∫ p, f p) * ∫ k, g k := integral_prod_mul f g

/-- **[P5.V.1.P3.h4]** The majorant in `(p, (k⁻, k_T))`. -/
noncomputable def edgeDom (X C : ℝ) (y : ℝ × LF.Momentum) : ℝ :=
  C * ((Ioo X 1).indicator (fun p : ℝ => (p - X) ^ (-(1 / 2) : ℝ)) y.1 * legDom y.2)

/-- **[P5.V.1.P3.h4a]** The majorant is integrable. -/
theorem integrable_edgeDom (X C : ℝ) : Integrable (edgeDom X C) :=
  ((integrable_edge (by norm_num) X).mul_prod integrable_legDom).const_mul C

/-- **[P5.V.1.P3.h4b]** Measurability of [P5.V.1.P3.d1]. -/
theorem measurable_wW (X : ℝ) (ε : ℂ) : Measurable (wW X ε) := by unfold wW; fun_prop

/-- **[P5.V.1.P3.a] The subtracted real integrand is a dominated holomorphic family.** -/
theorem dominated_subF (hX : 0 < X) (hX1 : X < 1) :
    DR.DominatedHolo volume (subF X) (edgeDom X (X⁻¹ * (X⁻¹ * wK X + 2 * wK X))) (1 / 2) where
  pos := by norm_num
  bound_integrable := integrable_edgeDom _ _
  meas := fun ε _ => by
    have h1 := measurable_wW X ε
    have h2 := measurable_wP X ε
    have h3 := measurable_wP_one X ε
    have h4 : Measurable fun y : ℝ × LF.Momentum => wW X ε y.1 * (((1 - y.1) ^ 2 : ℝ) * wP X (X / y.1) ε y.2 -
        ((1 - X) ^ 2 : ℝ) * wP X 1 ε y.2) :=
      (h1.comp measurable_fst).mul ((Measurable.mul (by fun_prop) h2).sub ((h3.comp measurable_snd).const_mul _))
    exact (h4.indicator (measurableSet_Ioo.preimage measurable_fst)).aestronglyMeasurable
  holo := .of_forall fun y => by
    unfold subF
    by_cases hp : y.1 ∈ Ioo X 1
    · obtain ⟨-, h1, -, h2, h3, -⟩ := z_facts hX hp
      have hz : ((1 - X / y.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
      simp only [indicator_of_mem hp, wW]
      refine Differentiable.differentiableOn ?_
      refine Differentiable.mul (Differentiable.mul_const (fun ε => (differentiableAt_id.const_sub (-1)).const_cpow (.inl hz)) _) ?_
      exact ((differentiable_wP hX hX1.le h1 h2 y.2).const_mul _).sub ((differentiable_wP hX hX1.le one_pos le_rfl y.2).const_mul _)
    · simp only [indicator_of_notMem hp]; exact differentiableOn_const _
  bound := .of_forall fun y ε hε => by
    have hε1 : ‖ε‖ < 1 / 2 := mem_ball_zero_iff.1 hε
    unfold subF edgeDom
    by_cases hp : y.1 ∈ Ioo X 1
    swap
    · simp only [indicator_of_notMem hp, norm_zero, zero_mul, mul_zero, le_refl]
    simp only [indicator_of_mem hp]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := z_facts hX hp
    have hz : ((1 - X / y.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
    have hK := wK_nonneg hX
    have hL := legDom_nonneg' y.2
    have hre := abs_le.1 (abs_re_le_norm ε)
    have a1 := norm_wP_sub_le hX hX1.le h2 h3 (by linarith : ‖ε‖ ≤ 1) y.2
    have a2 := norm_wP_le hX hX1.le one_pos le_rfl (by linarith : ‖ε‖ ≤ 1) y.2
    have b1 : ‖((1 - y.1) ^ 2 : ℝ) * wP X (X / y.1) ε y.2 - ((1 - X) ^ 2 : ℝ) * wP X 1 ε y.2‖ ≤
        (1 - X / y.1) * ((X⁻¹ * wK X + 2 * wK X) * legDom y.2) := by
      rw [show (((1 - y.1) ^ 2 : ℝ) : ℂ) * wP X (X / y.1) ε y.2 - ((1 - X) ^ 2 : ℝ) * wP X 1 ε y.2 =
        ((1 - y.1) ^ 2 : ℝ) * (wP X (X / y.1) ε y.2 - wP X 1 ε y.2) + (((1 - y.1) ^ 2 - (1 - X) ^ 2 : ℝ) : ℂ) * wP X 1 ε y.2 by
          push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have c1 : (1 - y.1) ^ 2 ≤ 1 := by nlinarith [hp.2]
      have c2 : ‖(1 - y.1) ^ 2 - (1 - X) ^ 2‖ ≤ 2 * (1 - X / y.1) := by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hp.1, hp.2]
      calc _ ≤ 1 * (X⁻¹ * wK X * (1 - X / y.1) * legDom y.2) + 2 * (1 - X / y.1) * (wK X * legDom y.2) :=
            add_le_add (mul_le_mul c1 a1 (norm_nonneg _) zero_le_one) (mul_le_mul c2 a2 (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have b2 : ‖wW X ε y.1‖ * (1 - X / y.1) ≤ (y.1 - X) ^ (-(1 / 2) : ℝ) * X⁻¹ := by
      have : ‖wW X ε y.1‖ * (1 - X / y.1) = ‖((1 - X / y.1 : ℝ) : ℂ) ^ (-ε)‖ * (X / y.1 ^ 2) := by
        unfold wW
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), show (-1 - ε : ℂ) = -1 + -ε from sub_eq_add_neg _ _, cpow_add _ _ hz, cpow_neg_one, norm_mul,
          norm_inv, norm_real, Real.norm_of_nonneg h4.le]
        field_simp
      rw [this]
      exact mul_le_mul (norm_cpow_z_le hX hp (by rw [neg_re]; linarith)) h7 (by positivity) (by positivity)
    rw [norm_mul]
    calc _ ≤ ‖wW X ε y.1‖ * ((1 - X / y.1) * ((X⁻¹ * wK X + 2 * wK X) * legDom y.2)) := by gcongr
      _ = ‖wW X ε y.1‖ * (1 - X / y.1) * ((X⁻¹ * wK X + 2 * wK X) * legDom y.2) := by ring
      _ ≤ (y.1 - X) ^ (-(1 / 2) : ℝ) * X⁻¹ * ((X⁻¹ * wK X + 2 * wK X) * legDom y.2) := by gcongr
      _ = _ := by ring

/-- **[P5.V.1.P3.b] The ladder integrand is a dominated holomorphic family.** -/
theorem dominated_ladF (hX : 0 < X) (hX1 : X < 1) :
    DR.DominatedHolo volume (ladF X) (edgeDom X (X⁻¹ * (3 * wK X))) (1 / 2) where
  pos := by norm_num
  bound_integrable := integrable_edgeDom _ _
  meas := fun ε _ => by
    have h2 := measurable_wP X ε
    have h3 := measurable_wQ X ε
    have h4 : Measurable fun y : ℝ × LF.Momentum => ((1 - X / y.1 : ℝ) : ℂ) ^ (-ε) * (((1 - y.1) ^ 2 / y.1 : ℝ) *
        (ε * wQ X (X / y.1) ε y.2 + (1 - ε) * ((1 - X / y.1 : ℝ) : ℂ) * wP X (X / y.1) ε y.2)) :=
      Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) ((h3.const_mul _).add (Measurable.mul (by fun_prop) h2)))
    exact (h4.indicator (measurableSet_Ioo.preimage measurable_fst)).aestronglyMeasurable
  holo := .of_forall fun y => by
    unfold ladF
    by_cases hp : y.1 ∈ Ioo X 1
    · obtain ⟨-, h1, -, h2, h3, -⟩ := z_facts hX hp
      have hz : ((1 - X / y.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
      simp only [indicator_of_mem hp]
      have e1 := differentiable_wP hX hX1.le h1 h2 y.2
      have e2 := differentiable_wQ hX hX1.le h1 h2 y.2
      have e3 : Differentiable ℂ fun ε : ℂ => ((1 - X / y.1 : ℝ) : ℂ) ^ (-ε) :=
        fun ε => differentiableAt_id.neg.const_cpow (.inl hz)
      refine Differentiable.differentiableOn ?_
      exact e3.mul (((differentiable_id.mul e2).add ((((differentiable_const _).sub differentiable_id).mul_const _).mul e1)).const_mul _)
    · simp only [indicator_of_notMem hp]; exact differentiableOn_const _
  bound := .of_forall fun y ε hε => by
    have hε1 : ‖ε‖ < 1 / 2 := mem_ball_zero_iff.1 hε
    unfold ladF edgeDom
    by_cases hp : y.1 ∈ Ioo X 1
    swap
    · simp only [indicator_of_notMem hp, norm_zero, zero_mul, mul_zero, le_refl]
    simp only [indicator_of_mem hp]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := z_facts hX hp
    have hK := mul_nonneg (wK_nonneg hX) (legDom_nonneg' y.2)
    have hre := abs_le.1 (abs_re_le_norm ε)
    have a1 := norm_wQ_le hX hX1.le h1 h3 (by linarith : ‖ε‖ ≤ 1) y.2
    have a2 := norm_wP_le hX hX1.le h1 h3 (by linarith : ‖ε‖ ≤ 1) y.2
    have n1 : ‖(1 - ε : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have b1 : ‖ε * wQ X (X / y.1) ε y.2 + (1 - ε) * ((1 - X / y.1 : ℝ) : ℂ) * wP X (X / y.1) ε y.2‖ ≤ 3 * (wK X * legDom y.2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg h4.le]
      calc _ ≤ 1 * (wK X * legDom y.2) + 2 * 1 * (wK X * legDom y.2) := by gcongr; linarith
        _ = _ := by ring
    have b2 : (1 - y.1) ^ 2 / y.1 ≤ X⁻¹ := by
      refine le_trans ?_ h8
      have : (1 - y.1) ^ 2 ≤ 1 := by nlinarith [hp.2]
      gcongr
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (y.1 - X) ^ (-(1 / 2) : ℝ) * (X⁻¹ * (3 * (wK X * legDom y.2))) :=
          mul_le_mul (norm_cpow_z_le hX hp (by rw [neg_re]; linarith)) (mul_le_mul b2 b1 (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = _ := by ring

/-- **[P5.V.1.P3.h5]** The endpoint integral for `Re ε < 0`. -/
theorem integral_wW (hX : 0 < X) (hX1 : X < 1) (hre : ε.re < 0) :
    Integrable ((Ioo X 1).indicator (wW X ε)) ∧
      ∫ p, (Ioo X 1).indicator (wW X ε) p = ((1 - X : ℝ) : ℂ) ^ (-ε) / (-ε) := by
  have hε : -ε ≠ 0 := fun h => by rw [neg_eq_zero.1 h] at hre; simp at hre
  have hint : Integrable ((Ioo X 1).indicator (wW X ε)) := by
    refine ((integrable_edge (s := min (-1 - ε.re) 0) (lt_min (by linarith) (by norm_num)) X).const_mul X⁻¹).mono'
      ((measurable_wW X ε).indicator measurableSet_Ioo).aestronglyMeasurable (.of_forall fun p => ?_)
    by_cases hp : p ∈ Ioo X 1
    swap
    · simp only [indicator_of_notMem hp, norm_zero, mul_zero, le_refl]
    simp only [indicator_of_mem hp]
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := z_facts hX hp
    unfold wW
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), norm_cpow_eq_rpow_re_of_pos h4, mul_comm]
    refine mul_le_mul h7 ?_ (by positivity) (by positivity)
    rw [sub_re, neg_re, one_re]
    exact (Real.rpow_le_rpow_of_exponent_ge h4 h6 (min_le_left _ _)).trans (Real.rpow_le_rpow_of_nonpos h9 h5 (min_le_right _ _))
  refine ⟨hint, ?_⟩
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hX1.le]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX1.le (f := fun p : ℝ => ((1 - X / p : ℝ) : ℂ) ^ (-ε) / (-ε))
    (f' := wW X ε) ?_ ?_ ((intervalIntegrable_iff_integrableOn_Ioo_of_le hX1.le).2 ((integrable_indicator_iff measurableSet_Ioo).1 hint))
  · rw [h, div_one, div_self hX.ne', sub_self, ofReal_zero, zero_cpow hε, zero_div, sub_zero]
  · intro p hp
    have hp0 : p ≠ 0 := (hX.trans_le hp.1).ne'
    have h1 : ContinuousAt (fun p : ℝ => ((1 - X / p : ℝ) : ℂ)) p := by
      refine continuous_ofReal.continuousAt.comp (continuousAt_const.sub (continuousAt_const.div continuousAt_id hp0))
    refine ((ContinuousAt.comp (g := fun x : ℂ => x ^ (-ε)) ?_ h1).div_const _).continuousWithinAt
    rcases hp.1.eq_or_lt with h | h
    · rw [← h, div_self hX.ne', sub_self, ofReal_zero]
      exact (continuousAt_cpow_zero_of_re_pos (z := -ε) (by rw [neg_re]; linarith)).comp (f := fun x : ℂ => (x, -ε)) (by fun_prop)
    · refine continuousAt_cpow_const (ofReal_mem_slitPlane.2 ?_)
      rw [sub_pos, div_lt_one (hX.trans h)]; exact h
  · intro p hp
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := z_facts hX hp
    have e1 : HasDerivAt (fun p : ℝ => 1 - X / p) (X / p ^ 2) p := by
      have := ((hasDerivAt_inv h0.ne').const_mul X).const_sub 1
      refine this.congr_deriv ?_
      field_simp
    have e2 : HasDerivAt (fun x : ℂ => x ^ (-ε)) (-ε * ((1 - X / p : ℝ) : ℂ) ^ (-ε - 1)) ((1 - X / p : ℝ) : ℂ) := by
      have := (hasDerivAt_id ((1 - X / p : ℝ) : ℂ)).cpow_const (c := -ε) (.inl h4)
      simpa only [id_eq, mul_one] using this
    have e4 : HasDerivAt (fun p : ℝ => ((1 - X / p : ℝ) : ℂ)) ((X / p ^ 2 : ℝ) : ℂ) p := e1.ofReal_comp
    have e5 : HasDerivAt (fun p : ℝ => ((1 - X / p : ℝ) : ℂ) ^ (-ε))
        (-ε * ((1 - X / p : ℝ) : ℂ) ^ (-ε - 1) * ((X / p ^ 2 : ℝ) : ℂ)) p :=
      HasDerivAt.comp (h₂ := fun x : ℂ => x ^ (-ε)) p e2 e4
    have e3 := e5.div_const (-ε)
    refine e3.congr_deriv ?_
    unfold wW
    rw [show -ε - 1 = -1 - ε by ring, mul_assoc]
    exact mul_div_cancel_left₀ _ hε

/-- **[P5.V.1.P3.c] The real integral for `Re ε < 0`:** the subtracted integral plus the endpoint pole. -/
theorem integral_realF (hX : 0 < X) (hX1 : X < 1) (hre : ε.re < 0) (hε : ‖ε‖ < 1 / 2) :
    Integrable (realF X ε) ∧
      ∫ y, realF X ε y = (∫ y, subF X ε y) + ((1 - X : ℝ) : ℂ) ^ (-ε) / (-ε) * (((1 - X) ^ 2 : ℝ) * wI X ε) := by
  obtain ⟨h1, h2⟩ := integral_wW hX hX1 hre
  have hs := (dominated_subF hX hX1).integrable (mem_ball_zero_iff.2 hε)
  have hp := ((dominated_wP_one hX hX1.le).integrable (mem_ball_zero_iff.2 (by linarith : ‖ε‖ < 1))).const_mul (((1 - X) ^ 2 : ℝ) : ℂ)
  have hc := integrable_pm h1 hp
  have e : realF X ε = fun y => subF X ε y + (Ioo X 1).indicator (wW X ε) y.1 * (((1 - X) ^ 2 : ℝ) * wP X 1 ε y.2) := by
    funext y
    unfold realF subF
    by_cases hp : y.1 ∈ Ioo X 1
    · simp only [indicator_of_mem hp]; ring
    · simp only [indicator_of_notMem hp]; ring
  have hm := integral_pm ((Ioo X 1).indicator (wW X ε)) fun k => (((1 - X) ^ 2 : ℝ) : ℂ) * wP X 1 ε k
  rw [h2, integral_const_mul] at hm
  rw [e]
  exact ⟨hs.add hc, (integral_add hs hc).trans (congrArg _ hm)⟩

/-- **[P5.V.1.P3.d6]** `Γ(1-ε) Γ(2-ε) / Γ(2-2ε)`. -/
noncomputable def wB (ε : ℂ) : ℂ := Gamma (1 - ε) * Gamma (2 - ε) / Gamma (2 - 2 * ε)

/-- **[P5.V.1.P3.d] The virtual integral for `Re ε < 0`:** a pole times the density at `X`. -/
theorem integral_virF (hre : ε.re < 0) : ∫ y, virF X ε y = wB ε / (-ε) * (((1 - X) ^ 2 : ℝ) * wI X ε) := by
  have hε : -ε ≠ 0 := fun h => by rw [neg_eq_zero.1 h] at hre; simp at hre
  have hb : ∫ y : ℝ, (Ioo (0 : ℝ) 1).indicator (fun y => (y : ℂ) ^ (-ε - 1) * (1 - (y : ℂ)) ^ (1 - ε)) y = wB ε / (-ε) := by
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have h := Gamma_mul_Gamma_eq_betaIntegral (s := -ε) (t := 2 - ε) (by rw [neg_re]; linarith) (by simp; linarith)
    have h1 : betaIntegral (-ε) (2 - ε) = ∫ y in (0 : ℝ)..1, (y : ℂ) ^ (-ε - 1) * (1 - (y : ℂ)) ^ (1 - ε) := by
      unfold betaIntegral
      rw [show (2 - ε - 1 : ℂ) = 1 - ε by ring]
    have h2 : Gamma (-ε + (2 - ε)) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [← h1, eq_div_iff hε, wB, show (2 - 2 * ε : ℂ) = -ε + (2 - ε) by ring, eq_div_iff h2,
      show (1 - ε : ℂ) = -ε + 1 by ring, Gamma_add_one _ hε]
    linear_combination (ε) * h
  have hm := integral_pm ((Ioo (0 : ℝ) 1).indicator fun y => (y : ℂ) ^ (-ε - 1) * (1 - (y : ℂ)) ^ (1 - ε))
    fun k => (((1 - X) ^ 2 : ℝ) : ℂ) * wP X 1 ε k
  rw [hb, integral_const_mul] at hm
  exact hm

end NonVacuityPdf

end DISFact
