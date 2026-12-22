import DISFact.DimReg.LebesgueProof

/-!
# P0a.4: the margin rung (M)

Lemma ladder: `NOTES/blockers/B98.md` (rungs 10.x). The weighted lift at `σ = r + m + τ` is the
lift of `|k|^τ f(v, |k|)` to `ℝʳ × ℝᵐ` ([P0a.4.27]), so the margin [P0a.4.10] is a statement in
the lift space: `|k|^{±δ} f(v, |k|)` integrable for some `δ > 0` ([P0a.4.28]). The analytic core of
the cancellation argument is the one-dimensional fact that a trigonometric polynomial with distinct
frequencies is integrable on a half-line only if all coefficients vanish ([P0a.4.29]): this kills
the critical homogeneous terms `|x|^{−(r+m) + i t_j} h_j(x/|x|)` of the combined expansion.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0a.4.27] Weighted lift at `r + m + τ` from the weighted lift to `ℝʳ × ℝᵐ`.** If
`(v, ρ) ↦ f(v, ρ)` is measurable and `(v, k) ↦ |k|^τ f(v, |k|)` is integrable on `ℝʳ × ℝᵐ`
(`m ≥ 1`), the weighted lift at `σ = r + m + τ` is integrable on `ℝʳ × (0, ∞)` ([P0a.4.3] applied
to `ρ^τ f`). -/
theorem integrableOn_weightedLift_of_lift_cpow {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2) (τ : ℝ)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      (‖x.2‖ : ℂ) ^ (τ : ℂ) * f x.1 ‖x.2‖) :
    IntegrableOn (weightedLift r f ((((r + m : ℕ) : ℝ) + τ : ℝ) : ℂ)) (univ ×ˢ Ioi 0) := by
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => (x.2 : ℂ) ^ (τ : ℂ) * f x.1 x.2 :=
    ((Complex.measurable_ofReal.comp measurable_snd).pow_const _).mul hmeas
  have h := integrableOn_weightedLift_natCast (f := fun v ρ => (ρ : ℂ) ^ (τ : ℂ) * f v ρ) hm
    hg.aestronglyMeasurable hint
  refine h.congr_fun (fun x hx => ?_) (MeasurableSet.univ.prod measurableSet_Ioi)
  have hx2 : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx.2)
  simp only [weightedLift, ← mul_assoc, ← cpow_add _ _ hx2]
  congr 2
  push_cast
  ring

/-- **[P0a.4.28] (TODO) Margin in the lift space.** For admissible `f` with integrable lift,
`|k|^{±δ} f(v, |k|)` is integrable on `ℝʳ × ℝᵐ` for some `δ > 0`. Route (B98, rungs 10.x):
homogeneous expansions of the combined integrand at each singular point `(p, 0)` and at infinity;
integrability kills every critical term ([P0a.4.29]); finitely many exponents give `δ`. -/
theorem exists_lift_margin {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    ∃ δ : ℝ, 0 < δ ∧
      (Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
        (‖x.2‖ : ℂ) ^ (δ : ℂ) * f x.1 ‖x.2‖) ∧
      Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
        (‖x.2‖ : ℂ) ^ ((-δ : ℝ) : ℂ) * f x.1 ‖x.2‖ := by
  sorry

/-- **[P0a.4.29a] Oscillating exponentials have bounded primitives.** For `a ≠ 0`,
`|∫₀ᵀ e^{i a u} du| ≤ 2 / |a|`. -/
theorem norm_intervalIntegral_exp_mul_I_le {a : ℝ} (ha : a ≠ 0) (T : ℝ) :
    ‖∫ u in (0 : ℝ)..T, exp (((a * u : ℝ) : ℂ) * I)‖ ≤ 2 / |a| := by
  have hc : (a : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ha) I_ne_zero
  have hfun : (fun u : ℝ => exp (((a * u : ℝ) : ℂ) * I)) = fun u : ℝ => exp ((a * I) * u) := by
    funext u; push_cast; ring_nf
  rw [hfun, integral_exp_mul_complex hc, norm_div]
  have hnum : ‖exp ((a : ℂ) * I * T) - exp ((a : ℂ) * I * (0 : ℝ))‖ ≤ 2 := by
    have h1 : (a : ℂ) * I * T = ((a * T : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, ofReal_zero, mul_zero, exp_zero]
    calc _ ≤ ‖exp (((a * T : ℝ) : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_exp_ofReal_mul_I, norm_one]; norm_num
  have hden : ‖(a : ℂ) * I‖ = |a| := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg a)

/-- **[P0a.4.29] A trigonometric polynomial integrable on a half-line vanishes.** If
`u ↦ ∑ⱼ cⱼ e^{i tⱼ u}` (distinct frequencies `tⱼ`) is integrable on `(0, ∞)`, every coefficient is
zero: `∫₀ᵀ P(u) e^{−i t_{j₀} u} du = c_{j₀} T + O(1)` is bounded by `∫ |P|`. -/
theorem coeff_eq_zero_of_integrableOn_trigPoly {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (t : ι → ℝ) (ht : Set.InjOn t s)
    (hP : IntegrableOn (fun u : ℝ => ∑ j ∈ s, c j * exp (((t j * u : ℝ) : ℂ) * I)) (Ioi 0)) :
    ∀ j ∈ s, c j = 0 := by
  classical
  intro j₀ hj₀
  by_contra hne
  set P : ℝ → ℂ := fun u => ∑ j ∈ s, c j * exp (((t j * u : ℝ) : ℂ) * I) with hPdef
  set L : ℝ := ∫ u in Ioi (0 : ℝ), ‖P u‖
  set B : ℝ := ∑ j ∈ s.erase j₀, ‖c j‖ * (2 / |t j - t j₀|)
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have key : ∀ T : ℝ, 0 ≤ T → ‖c j₀‖ * T ≤ L + B := by
    intro T hT
    set F : ι → ℂ := fun j => c j * ∫ u in (0 : ℝ)..T, exp ((((t j - t j₀) * u : ℝ) : ℂ) * I)
    have hcont : ∀ a : ℝ, Continuous fun u : ℝ => exp (((a * u : ℝ) : ℂ) * I) := fun a => by
      fun_prop
    have hI : ∫ u in (0 : ℝ)..T, P u * exp (((-t j₀ * u : ℝ) : ℂ) * I) = ∑ j ∈ s, F j := by
      have hpt : (fun u => P u * exp (((-t j₀ * u : ℝ) : ℂ) * I)) =
          fun u => ∑ j ∈ s, c j * exp ((((t j - t j₀) * u : ℝ) : ℂ) * I) := by
        funext u
        rw [hPdef, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hpt, intervalIntegral.integral_finsetSum fun j _ =>
        ((hcont _).const_mul (c j)).intervalIntegrable 0 T]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    have hFj₀ : F j₀ = c j₀ * T := by simp [F]
    have hrest : ‖∑ j ∈ s.erase j₀, F j‖ ≤ B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul]
      have hne' : t j - t j₀ ≠ 0 := sub_ne_zero.mpr
        (ht.ne (Finset.mem_of_mem_erase hj) hj₀ (Finset.ne_of_mem_erase hj))
      exact mul_le_mul_of_nonneg_left (norm_intervalIntegral_exp_mul_I_le hne' T) (norm_nonneg _)
    have hIle : ‖∫ u in (0 : ℝ)..T, P u * exp (((-t j₀ * u : ℝ) : ℂ) * I)‖ ≤ L := by
      refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
      simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hP.norm (ae_of_all _ fun _ => norm_nonneg _)
        (ae_of_all _ fun x hx => Ioc_subset_Ioi_self hx)
    have hsplit := Finset.add_sum_erase s F hj₀
    rw [hFj₀] at hsplit
    have heq : c j₀ * T = (∑ j ∈ s, F j) - ∑ j ∈ s.erase j₀, F j := by
      rw [← hsplit]; ring
    calc ‖c j₀‖ * T = ‖c j₀ * (T : ℂ)‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg hT]
      _ ≤ ‖∑ j ∈ s, F j‖ + ‖∑ j ∈ s.erase j₀, F j‖ := by rw [heq]; exact norm_sub_le _ _
      _ ≤ L + B := by rw [← hI]; exact add_le_add hIle hrest
  have hpos : 0 < ‖c j₀‖ := norm_pos_iff.mpr hne
  have h := key ((L + B + 1) / ‖c j₀‖) (by positivity)
  rw [mul_div_cancel₀ _ hpos.ne'] at h
  linarith

end DR

end DISFact
