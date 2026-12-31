import DISFact.Assembly.NonVacuityLadderValue

/-!
# [P5.V.1.L10.1] The exact ladder cut in the variables of the region terms

The integral [P5.V.1.L2.d4] runs over `p = (k⁺, k_T)`, `y`, `r`, `w`. In polar coordinates `r = R sin θ`, `w = R cos θ`, with
`R² = 2X(k⁻ + q⁻) - k_T²`, it becomes an integral over `(k⁻, k_T)`, `X = k⁺ - x`, `y`, `θ`. These are the variables of the region
terms, and the Jacobian cancels the factor `1/X`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory
open scoped ENNReal

/-- **[P5.V.1.L10.1.a]** Polar coordinates on the half plane. -/
theorem lint_half_polar {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w, f (r, w) =
      ∫⁻ R in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal R * f (R * Real.sin θ, R * Real.cos θ) := by
  have hg : Measurable fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun r => f (r, p.1)) p.2 := by
    have : (fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun r => f (r, p.1)) p.2) =
        {p : ℝ × ℝ | 0 < p.2}.indicator fun p => f (p.2, p.1) := by
      funext p; simp [indicator, mem_Ioi]
    rw [this]
    exact (hf.comp (by fun_prop)).indicator (measurableSet_lt measurable_const measurable_snd)
  have h := lintegral_comp_polarCoord_symm fun p : ℝ × ℝ => (Ioi (0 : ℝ)).indicator (fun r => f (r, p.1)) p.2
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hg.aemeasurable] at h
  have h1 : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w, f (r, w) =
      ∫⁻ r, ∫⁻ w, (Ioi (0 : ℝ)).indicator (fun r => f (r, w)) r := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [indicator, hr]
  rw [h1, ← h, polarCoord_target, ← Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun R hR => ?_
    have hsub : Ioo (0 : ℝ) Real.pi ⊆ Ioo (-Real.pi) Real.pi := Ioo_subset_Ioo_left (by linarith [Real.pi_pos])
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ => ?_
    have hR' : (0 : ℝ) < R := hR
    by_cases h0 : θ ∈ Ioo (0 : ℝ) Real.pi
    · have : 0 < R * Real.sin θ := mul_pos hR' (Real.sin_pos_of_mem_Ioo h0)
      rw [indicator_of_mem (hsub h0), indicator_of_mem h0, indicator_of_mem (mem_Ioi.2 this)]
    · rw [indicator_of_notMem h0]
      by_cases h2 : θ ∈ Ioo (-Real.pi) Real.pi
      · have h3 : θ ≤ 0 := by
          by_contra h4
          exact h0 ⟨not_le.1 h4, h2.2⟩
        have : ¬ 0 < R * Real.sin θ := not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hR'.le
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le h3 h2.1.le))
        rw [indicator_of_mem h2, indicator_of_notMem (by simpa using this), mul_zero]
      · rw [indicator_of_notMem h2]
  · exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).smul
      (hg.comp continuous_polarCoord_symm.measurable)).aemeasurable

/-- **[P5.V.1.L10.1.b]** The radius as a function of `k⁻`. -/
theorem lint_radius {X : ℝ} (hX : 0 < X) (M q : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal R * g R =
      ENNReal.ofReal X * ∫⁻ u in {u : ℝ | M < 2 * X * (u + q)}, g (Real.sqrt (2 * X * (u + q) - M)) := by
  have him : (fun R : ℝ => (R ^ 2 + M) / (2 * X) - q) '' Ioi 0 = {u : ℝ | M < 2 * X * (u + q)} := by
    ext u
    constructor
    · rintro ⟨R, hR, rfl⟩
      have : (0 : ℝ) < R := hR
      simp only [mem_ofPred_eq, sub_add_cancel]
      rw [mul_div_cancel₀ _ (by positivity)]
      nlinarith [sq_pos_of_pos this]
    · intro hu
      have h : 0 < 2 * X * (u + q) - M := sub_pos.2 hu
      refine ⟨Real.sqrt (2 * X * (u + q) - M), Real.sqrt_pos.2 h, ?_⟩
      simp only [Real.sq_sqrt h.le]
      field_simp
      ring
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := fun R : ℝ => (R ^ 2 + M) / (2 * X) - q)
    (f' := fun R => R / X) measurableSet_Ioi (fun R _ => by
      have h1 := ((((hasDerivAt_id R).pow 2).add_const M).div_const (2 * X)).sub_const q
      refine (h1.congr_deriv ?_).hasDerivWithinAt
      simp only [id]; field_simp; simp) (fun a ha b hb hab => by
      have h2 : a ^ 2 = b ^ 2 := by
        simp only at hab
        field_simp at hab
        linarith
      exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).1 h2) fun u => g (Real.sqrt (2 * X * (u + q) - M))
  rw [him] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun R hR => ?_
  have hR' : (0 : ℝ) < R := hR
  have e1 : 2 * X * ((R ^ 2 + M) / (2 * X) - q + q) - M = R ^ 2 := by field_simp; ring
  rw [e1, Real.sqrt_sq hR'.le, abs_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hX.le, mul_div_cancel₀ _ hX.ne']

/-- **[P5.V.1.L10.1.d1]** The new variables: `(k⁻, k_T)`, `X`, `y`, `θ`. -/
noncomputable def ladNu : Measure (LF.Momentum × (ℝ × (ℝ × ℝ))) :=
  (volume : Measure LF.Momentum).prod ((volume.restrict (Ioi (0 : ℝ))).prod
    ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))))

/-- **[P5.V.1.L10.1.d2]** `s > 0`. -/
def ladSet (q : ℝ) : Set (LF.Momentum × (ℝ × (ℝ × ℝ))) := {t | ‖t.1.2‖ ^ 2 < 2 * t.2.1 * (t.1.1 + q)}

/-- **[P5.V.1.L10.1.d3]** The old variables as functions of the new ones. -/
noncomputable def ladPhi (x q : ℝ) (t : LF.Momentum × (ℝ × (ℝ × ℝ))) : LF.Momentum × (ℝ × (ℝ × ℝ)) :=
  ((x + t.2.1, t.1.2), (t.2.2.1, (Real.sqrt (2 * t.2.1 * (t.1.1 + q) - ‖t.1.2‖ ^ 2) * Real.sin t.2.2.2,
    Real.sqrt (2 * t.2.1 * (t.1.1 + q) - ‖t.1.2‖ ^ 2) * Real.cos t.2.2.2)))

/-- **[P5.V.1.L10.1.c1]** -/
theorem measurable_ladPhi (x q : ℝ) : Measurable (ladPhi x q) := by unfold ladPhi; fun_prop

/-- **[P5.V.1.L10.1.c2]** -/
theorem measurableSet_ladSet (q : ℝ) : MeasurableSet (ladSet q) :=
  measurableSet_lt (by fun_prop) (by fun_prop)

/-- **[P5.V.1.L10.1.c3] The change of variables** for nonnegative functions. -/
theorem lint_ladPhi (x q : ℝ) {F : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t in ladSet q, F (ladPhi x q t) ∂ladNu =
      ∫⁻ v, (if 0 < v.1.1 - x then ENNReal.ofReal (v.1.1 - x)⁻¹ else 0) * F v ∂ladMu := by
  have hd : Measurable fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (if 0 < v.1.1 - x then ENNReal.ofReal (v.1.1 - x)⁻¹ else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  set H : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℝ≥0∞ := (ladSet q).indicator fun t => F (ladPhi x q t) with hH
  have hHm : Measurable H := (hF.comp (measurable_ladPhi x q)).indicator (measurableSet_ladSet q)
  -- the fibre over `(k_T, X, y)`
  have key : ∀ (X y : ℝ) (k : EuclideanSpace ℝ (Fin 2)), 0 < X →
      ENNReal.ofReal X⁻¹ * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w, F ((x + X, k), (y, (r, w))) =
        ∫⁻ u, ∫⁻ θ in Ioo (0 : ℝ) Real.pi, H ((u, k), (X, (y, θ))) := by
    intro X y k hX
    rw [lint_half_polar (f := fun rw => F ((x + X, k), (y, rw))) (hF.comp (by fun_prop))]
    have h1 : ∀ R : ℝ, ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal R * F ((x + X, k), (y, (R * Real.sin θ, R * Real.cos θ))) =
        ENNReal.ofReal R * ∫⁻ θ in Ioo (0 : ℝ) Real.pi, F ((x + X, k), (y, (R * Real.sin θ, R * Real.cos θ))) := fun R =>
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    simp only [h1]
    rw [lint_radius hX (‖k‖ ^ 2) q fun R => ∫⁻ θ in Ioo (0 : ℝ) Real.pi, F ((x + X, k), (y, (R * Real.sin θ, R * Real.cos θ))),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hX.ne', ENNReal.ofReal_one, one_mul,
      ← lintegral_indicator (measurableSet_lt measurable_const (by fun_prop))]
    refine lintegral_congr fun u => ?_
    by_cases hu : ‖k‖ ^ 2 < 2 * X * (u + q)
    · rw [indicator_of_mem (by exact hu)]
      refine lintegral_congr fun θ => ?_
      rw [hH, indicator_of_mem (by exact hu)]
      rfl
    · rw [indicator_of_notMem (by exact hu)]
      symm
      rw [← lintegral_zero (μ := volume.restrict (Ioo (0 : ℝ) Real.pi))]
      refine lintegral_congr fun θ => ?_
      rw [hH, indicator_of_notMem (by exact hu)]
  -- right side
  have hR : ∫⁻ v, (if 0 < v.1.1 - x then ENNReal.ofReal (v.1.1 - x)⁻¹ else 0) * F v ∂ladMu =
      ∫⁻ k : EuclideanSpace ℝ (Fin 2), ∫⁻ X in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) 1,
        ENNReal.ofReal X⁻¹ * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ w, F ((x + X, k), (y, (r, w))) := by
    have m0 : Measurable fun v => (if 0 < v.1.1 - x then ENNReal.ofReal (v.1.1 - x)⁻¹ else 0) * F v := hd.mul hF
    unfold ladMu
    rw [lintegral_prod _ m0.aemeasurable, Measure.volume_eq_prod, lintegral_prod_symm _ (Measurable.lintegral_prod_right' m0).aemeasurable]
    refine lintegral_congr fun k => ?_
    rw [← lintegral_add_left_eq_self _ x, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun X => ?_
    simp only [add_sub_cancel_left]
    by_cases hX : 0 < X
    · rw [indicator_of_mem (mem_Ioi.2 hX)]
      simp only [hX, ite_true]
      rw [lintegral_prod _ (by fun_prop)]
      refine lintegral_congr fun y => ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ (by fun_prop)]
    · rw [indicator_of_notMem (by simpa using hX)]
      simp [hX]
  have hL : ∫⁻ t in ladSet q, F (ladPhi x q t) ∂ladNu =
      ∫⁻ k : EuclideanSpace ℝ (Fin 2), ∫⁻ X in Ioi (0 : ℝ), ∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ u, ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        H ((u, k), (X, (y, θ))) := by
    rw [← lintegral_indicator (measurableSet_ladSet q), ← hH]
    unfold ladNu
    rw [lintegral_prod _ hHm.aemeasurable, Measure.volume_eq_prod, lintegral_prod_symm _ (Measurable.lintegral_prod_right' hHm).aemeasurable]
    refine lintegral_congr fun k => ?_
    have e : ∀ u : ℝ, ∫⁻ b, H ((u, k), b) ∂((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Real.pi)))) =
        ∫⁻ b, H ((u, k), (b.1, (b.2.1, b.2.2))) ∂((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Real.pi)))) := fun u => rfl
    have m1 : Measurable fun a : ℝ × ℝ => ∫⁻ c, H ((a.1, k), (a.2, c)) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) Real.pi))) :=
      Measurable.lintegral_prod_right' (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => H ((a.1.1, k), (a.1.2, a.2))) (hHm.comp (by fun_prop))
    have s1 : ∀ u : ℝ, ∫⁻ b, H ((u, k), b) ∂((volume.restrict (Ioi (0 : ℝ))).prod
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Real.pi)))) =
        ∫⁻ X in Ioi (0 : ℝ), ∫⁻ c, H ((u, k), (X, c)) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) Real.pi))) := fun u => lintegral_prod _ (hHm.comp (by fun_prop)).aemeasurable
    simp only [s1]
    rw [lintegral_lintegral_swap m1.aemeasurable]
    refine lintegral_congr fun X => ?_
    have m2 : Measurable fun a : ℝ × ℝ => ∫⁻ θ in Ioo (0 : ℝ) Real.pi, H ((a.1, k), (X, (a.2, θ))) :=
      Measurable.lintegral_prod_right' (f := fun a : (ℝ × ℝ) × ℝ => H ((a.1.1, k), (X, (a.1.2, a.2)))) (hHm.comp (by fun_prop))
    have s2 : ∀ u : ℝ, ∫⁻ c, H ((u, k), (X, c)) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (0 : ℝ) Real.pi))) = ∫⁻ y in Ioo (0 : ℝ) 1, ∫⁻ θ in Ioo (0 : ℝ) Real.pi, H ((u, k), (X, (y, θ))) :=
      fun u => lintegral_prod _ (hHm.comp (by fun_prop)).aemeasurable
    simp only [s2]
    rw [lintegral_lintegral_swap m2.aemeasurable]
  rw [hR, hL]
  refine lintegral_congr fun k => setLIntegral_congr_fun measurableSet_Ioi fun X hX => lintegral_congr fun y => (key X y k hX).symm

/-- **[P5.V.1.L10.1] The exact cut in the new variables**, with integrability. -/
theorem integral_ladPhi (x q : ℝ) {F : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℂ} (hF : Measurable F) :
    (∫ v, (if 0 < v.1.1 - x then (((v.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) * F v ∂ladMu = ∫ t in ladSet q, F (ladPhi x q t) ∂ladNu) ∧
      (Integrable (fun v => (if 0 < v.1.1 - x then (((v.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) * F v) ladMu →
        IntegrableOn (fun t => F (ladPhi x q t)) (ladSet q) ladNu) := by
  set d : LF.Momentum × (ℝ × (ℝ × ℝ)) → NNReal := fun v => if 0 < v.1.1 - x then Real.toNNReal (v.1.1 - x)⁻¹ else 0 with hd
  have hdm : Measurable d := Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have hde : ∀ v, d v • F v = (if 0 < v.1.1 - x then (((v.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) * F v := fun v => by
    simp only [hd]
    split_ifs with h
    · rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_pos.2 h).le, real_smul]
    · simp
  have hmap : (ladNu.restrict (ladSet q)).map (ladPhi x q) = ladMu.withDensity fun v => (d v : ℝ≥0∞) := by
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    rw [lintegral_map hg (measurable_ladPhi x q), lint_ladPhi x q hg,
      lintegral_withDensity_eq_lintegral_mul _ hdm.coe_nnreal_ennreal hg]
    refine lintegral_congr fun v => ?_
    simp only [hd, Pi.mul_apply]
    split_ifs <;> simp [ENNReal.ofReal]
  constructor
  · rw [← integral_map (measurable_ladPhi x q).aemeasurable hF.aestronglyMeasurable, hmap,
      integral_withDensity_eq_integral_smul hdm]
    exact integral_congr_ae (Eventually.of_forall fun v => (hde v).symm)
  · intro h
    have h1 : Integrable F (ladMu.withDensity fun v => (d v : ℝ≥0∞)) :=
      (integrable_withDensity_iff_integrable_smul hdm).2 (h.congr (Eventually.of_forall fun v => (hde v).symm))
    rw [← hmap] at h1
    exact h1.comp_measurable (measurable_ladPhi x q)

end DISFact.NonVac
