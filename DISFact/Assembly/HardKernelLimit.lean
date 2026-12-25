import DISFact.Assembly.Coefficient

/-!
# [P4.h14] The hard kernel at order two: dominated `ε → 0` limits

Lemmas for the limit of a finite-`ε` kernel (`CoeffFn`-valued) against a function that is only Hölder at `x`
(the tree PDF `f⁰` under H3) or smooth (the test functions of [A.1f] `IsCoeffLimit`), and the textbook
MS-bar quark coefficient (Collins (9.54), (9.47)). Nothing here depends on graph evaluation.
Paper calculation: `NOTES/design-p4-k2-kernel.md`; script `scripts/p4_k2_end_to_end.py`.
-/

namespace DISFact

open Filter Topology MeasureTheory Set

/-- **[P4.h14.a1]** Hölder estimate behind the plus prescription in [R.8] `conv`: if `f` is bounded by `F`
on `[x, 1]` and `‖f y − f x‖ ≤ L (y − x)^α` there, with `0 < α ≤ 1`, then
`‖f(x/z)/z − f(x)‖ ≤ (L + F)/x · (1 − z)^α` for `z ∈ [x, 1]`. -/
theorem norm_plusTest_le {f : ℝ → ℂ} {x α L F : ℝ} (hx : 0 < x) (hα : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 ≤ L) (hF : ∀ y ∈ Icc x 1, ‖f y‖ ≤ F)
    (hH : ∀ y ∈ Icc x 1, ‖f y - f x‖ ≤ L * (y - x) ^ α) {z : ℝ} (hz : z ∈ Icc x 1) :
    ‖f (x / z) / z - f x‖ ≤ (L + F) / x * (1 - z) ^ α := by
  have hz0 : 0 < z := hx.trans_le hz.1
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hx1 : x ≤ 1 := hz.1.trans hz.2
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF x ⟨le_rfl, hx1⟩)
  have hy : x / z ∈ Icc x 1 :=
    ⟨by rw [le_div_iff₀ hz0]; nlinarith [hz.2], by rw [div_le_one hz0]; exact hz.1⟩
  have h1z : 0 ≤ 1 - z := by linarith [hz.2]
  have hdist : x / z - x ≤ 1 - z := by
    have : x / z - x = x / z * (1 - z) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left h1z hy.2
  have hp : (x / z - x) ^ α ≤ (1 - z) ^ α :=
    Real.rpow_le_rpow (by linarith [hy.1]) hdist hα.le
  have hlin : 1 - z ≤ (1 - z) ^ α := by
    rcases h1z.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hα.ne']
    · calc 1 - z = (1 - z) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - z) ^ α := Real.rpow_le_rpow_of_exponent_ge h (by linarith) hα1
  have hsplit : f (x / z) / z - f x = ((f (x / z) - f x) + f x * ((1 - z : ℝ) : ℂ)) / z := by
    push_cast
    field_simp
    ring
  rw [hsplit, norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le]
  have hnum : ‖(f (x / z) - f x) + f x * ((1 - z : ℝ) : ℂ)‖ ≤ (L + F) * (1 - z) ^ α := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1z, add_mul]
    refine add_le_add ((hH _ hy).trans (mul_le_mul_of_nonneg_left hp hL)) ?_
    exact mul_le_mul (hF x ⟨le_rfl, hx1⟩) hlin h1z hF0
  have hnn : 0 ≤ (L + F) * (1 - z) ^ α := mul_nonneg (add_nonneg hL hF0) (Real.rpow_nonneg h1z _)
  calc _ ≤ (L + F) * (1 - z) ^ α / z := div_le_div_of_nonneg_right hnum hz0.le
    _ ≤ (L + F) * (1 - z) ^ α / x := div_le_div_of_nonneg_left hnn hx hz.1
    _ = _ := by ring

/-- **[P4.h14.a2] Limit of a kernel against a Hölder function.** Let the components of `K ε` tend to those
of `C` (pointwise on `(0, 1)` for the plus and the regular part), with majorants `bp`, `br` such that `bp` is
integrable on `(0, x]`, `(1 − z)^α bp(z)` and `br` are integrable on `(x, 1]`. If `f` is continuous on `(x, 1)`, bounded on
`[x, 1]` and Hölder with exponent `α ∈ (0, 1]` at `x`, then `(K ε ⊗ f)(x) → (C ⊗ f)(x)`.
For the hard kernel at order two `bp(z) = M (1 − z)^{−1−σ}` with `0 < σ < α`. -/
theorem tendsto_conv_of_dominated {l : Filter ℂ} [l.IsCountablyGenerated] {K : ℂ → CoeffFn}
    {C : CoeffFn} {f : ℝ → ℂ} {x α L F : ℝ} {bp br : ℝ → ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hfc : ContinuousOn f (Ioo x 1))
    (hF : ∀ y ∈ Icc x 1, ‖f y‖ ≤ F) (hH : ∀ y ∈ Icc x 1, ‖f y - f x‖ ≤ L * (y - x) ^ α)
    (hd : Tendsto (fun ε => (K ε).delta) l (𝓝 C.delta))
    (hpm : ∀ᶠ ε in l, AEStronglyMeasurable (K ε).plus (volume.restrict (Ioc 0 1)))
    (hp : ∀ z ∈ Ioo (0 : ℝ) 1, Tendsto (fun ε => (K ε).plus z) l (𝓝 (C.plus z)))
    (hpb : ∀ᶠ ε in l, ∀ z ∈ Ioo (0 : ℝ) 1, ‖(K ε).plus z‖ ≤ bp z)
    (hbp0 : IntegrableOn bp (Ioc 0 x))
    (hbp1 : IntegrableOn (fun z => bp z * (1 - z) ^ α) (Ioc x 1))
    (hrm : ∀ᶠ ε in l, AEStronglyMeasurable (K ε).reg (volume.restrict (Ioc 0 1)))
    (hr : ∀ z ∈ Ioo (0 : ℝ) 1, Tendsto (fun ε => (K ε).reg z) l (𝓝 (C.reg z)))
    (hrb : ∀ᶠ ε in l, ∀ z ∈ Ioo (0 : ℝ) 1, ‖(K ε).reg z‖ ≤ br z)
    (hbr : IntegrableOn br (Ioc x 1)) :
    Tendsto (fun ε => conv (K ε) f x) l (𝓝 (conv C f x)) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF x ⟨le_rfl, hx.2.le⟩)
  have hne : ∀ᵐ z : ℝ, z ≠ 1 := by simp [ae_iff, measure_singleton]
  have hsub1 : Ioc x 1 ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_left hx.1.le
  have hsub0 : Ioc 0 x ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right hx.2.le
  have hdiv : AEStronglyMeasurable (fun z : ℝ => f (x / z) / (z : ℂ)) (volume.restrict (Ioc x 1)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have h0 : ∀ z ∈ Ioo x 1, z ≠ 0 := fun z hz => (hx.1.trans hz.1).ne'
    refine (hfc.comp (continuousOn_const.div continuousOn_id h0) fun z hz => ?_).div
      Complex.continuous_ofReal.continuousOn fun z hz => by exact_mod_cast h0 z hz
    have hz0 : 0 < z := hx.1.trans hz.1
    have h1 : x < x / z := by rw [lt_div_iff₀ hz0]; nlinarith [hz.2, hx.1]
    have h2 : x / z < 1 := by rw [div_lt_one hz0]; exact hz.1
    exact ⟨h1, h2⟩
  have hu1 : uIoc x 1 = Ioc x 1 := uIoc_of_le hx.2.le
  have hu0 : uIoc 0 x = Ioc 0 x := uIoc_of_le hx.1.le
  have hI1 : Tendsto (fun ε => ∫ z in x..1, (K ε).plus z * (f (x / z) / z - f x)) l
      (𝓝 (∫ z in x..1, C.plus z * (f (x / z) / z - f x))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun z => (L + F) / x * (bp z * (1 - z) ^ α)) ?_ ?_ ?_ ?_
    · filter_upwards [hpm] with ε h
      rw [hu1]
      exact (h.mono_measure (Measure.restrict_mono hsub1 le_rfl)).mul
        (hdiv.sub aestronglyMeasurable_const)
    · filter_upwards [hpb] with ε h
      filter_upwards [hne] with z hz1 hz
      rw [hu1] at hz
      have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hz.1, lt_of_le_of_ne hz.2 hz1⟩
      have ht := norm_plusTest_le hx.1 hα hα1 hL hF hH ⟨hz.1.le, hz.2⟩
      rw [norm_mul]
      calc _ ≤ bp z * ((L + F) / x * (1 - z) ^ α) :=
            mul_le_mul (h z hz') ht (norm_nonneg _) ((norm_nonneg _).trans (h z hz'))
        _ = _ := by ring
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le]
      exact hbp1.const_mul _
    · filter_upwards [hne] with z hz1 hz
      rw [hu1] at hz
      exact (hp z ⟨hx.1.trans hz.1, lt_of_le_of_ne hz.2 hz1⟩).mul_const _
  have hI0 : Tendsto (fun ε => ∫ z in (0 : ℝ)..x, (K ε).plus z) l
      (𝓝 (∫ z in (0 : ℝ)..x, C.plus z)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bp ?_ ?_ ?_ ?_
    · filter_upwards [hpm] with ε h
      rw [hu0]
      exact h.mono_measure (Measure.restrict_mono hsub0 le_rfl)
    · filter_upwards [hpb] with ε h
      refine Eventually.of_forall fun z hz => ?_
      rw [hu0] at hz
      exact h z ⟨hz.1, hz.2.trans_lt hx.2⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
      exact hbp0
    · refine Eventually.of_forall fun z hz => ?_
      rw [hu0] at hz
      exact hp z ⟨hz.1, hz.2.trans_lt hx.2⟩
  have hI2 : Tendsto (fun ε => ∫ z in x..1, (K ε).reg z * f (x / z) / z) l
      (𝓝 (∫ z in x..1, C.reg z * f (x / z) / z)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun z => F / x * br z) ?_ ?_ ?_ ?_
    · filter_upwards [hrm] with ε h
      rw [hu1]
      simp only [mul_div_assoc]
      exact (h.mono_measure (Measure.restrict_mono hsub1 le_rfl)).mul hdiv
    · filter_upwards [hrb] with ε h
      filter_upwards [hne] with z hz1 hz
      rw [hu1] at hz
      have hz0 : 0 < z := hx.1.trans hz.1
      have hz' : z ∈ Ioo (0 : ℝ) 1 := ⟨hz0, lt_of_le_of_ne hz.2 hz1⟩
      have hy : x / z ∈ Icc x 1 :=
        ⟨by rw [le_div_iff₀ hz0]; nlinarith [hz.2, hx.1], by rw [div_le_one hz0]; exact hz.1.le⟩
      have hb0 : 0 ≤ br z := (norm_nonneg _).trans (h z hz')
      rw [mul_div_assoc, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le]
      have hq : ‖f (x / z)‖ / z ≤ F / x := div_le_div₀ hF0 (hF _ hy) hx.1 hz.1.le
      calc _ ≤ br z * (F / x) := mul_le_mul (h z hz') hq (by positivity) hb0
        _ = _ := by ring
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le]
      exact hbr.const_mul _
    · filter_upwards [hne] with z hz1 hz
      rw [hu1] at hz
      exact ((hr z ⟨hx.1.trans hz.1, lt_of_le_of_ne hz.2 hz1⟩).mul_const _).div_const _
  unfold conv
  exact (((hd.mul_const _).add hI1).sub (hI0.const_mul _)).add hI2

/-- **[P4.h14.c1] `IsCoeffLimit` witness from a dominated kernel.** If the subtracted pairing is near
`ε = 0` the convolution with a kernel `K ε` whose components converge on `(0, 1)` to those of a regular `C`,
with majorants `bp`, `br` integrable as in [P4.h14.a2] for `α = 1` and every `x`, then `C` satisfies the limit
predicate [A.1f]. -/
theorem isCoeffLimit_of_dominated {pair : ℂ → (ℝ → ℂ) → ℝ → ℂ} {K : ℂ → CoeffFn} {C : CoeffFn}
    {bp br : ℝ → ℝ} (hC : C.Regular)
    (hpair : ∀ φ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → ∀ x ∈ Ioo (0 : ℝ) 1,
      ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pair ε φ x = conv (K ε) φ x)
    (hd : Tendsto (fun ε => (K ε).delta) (𝓝[≠] 0) (𝓝 C.delta))
    (hpm : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), AEStronglyMeasurable (K ε).plus (volume.restrict (Ioc 0 1)))
    (hp : ∀ z ∈ Ioo (0 : ℝ) 1, Tendsto (fun ε => (K ε).plus z) (𝓝[≠] 0) (𝓝 (C.plus z)))
    (hpb : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z ∈ Ioo (0 : ℝ) 1, ‖(K ε).plus z‖ ≤ bp z)
    (hbp0 : ∀ x ∈ Ioo (0 : ℝ) 1, IntegrableOn bp (Ioc 0 x))
    (hbp1 : ∀ x ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun z => bp z * (1 - z) ^ (1 : ℝ)) (Ioc x 1))
    (hrm : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), AEStronglyMeasurable (K ε).reg (volume.restrict (Ioc 0 1)))
    (hr : ∀ z ∈ Ioo (0 : ℝ) 1, Tendsto (fun ε => (K ε).reg z) (𝓝[≠] 0) (𝓝 (C.reg z)))
    (hrb : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z ∈ Ioo (0 : ℝ) 1, ‖(K ε).reg z‖ ≤ br z)
    (hbr : ∀ x ∈ Ioo (0 : ℝ) 1, IntegrableOn br (Ioc x 1)) :
    IsCoeffLimit pair C := by
  refine ⟨hC, fun φ hφ x hx => ?_⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuous.continuousOn (s := Icc x 1))
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hφ.continuous_deriv (by simp)).continuousOn (s := Icc x 1))
  have hx1 : x ∈ Icc x 1 := ⟨le_rfl, hx.2.le⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x hx1)
  have hH : ∀ y ∈ Icc x 1, ‖φ y - φ x‖ ≤ L * (y - x) ^ (1 : ℝ) := by
    intro y hy
    have h := (convex_Icc x 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hφ.differentiable (by simp)).differentiableAt) hL hx1 hy
    rwa [Real.norm_of_nonneg (sub_nonneg.2 hy.1), ← Real.rpow_one (y - x)] at h
  refine (tendsto_conv_of_dominated hx one_pos le_rfl hL0 hφ.continuous.continuousOn hF hH hd hpm hp hpb
    (hbp0 x hx) (hbp1 x hx) hrm hr hrb (hbr x hx)).congr' ?_
  filter_upwards [hpair φ hφ x hx] with ε h
  exact h.symm

/-- **[P4.h14.c2] Textbook MS-bar quark coefficient of `F₂/x`** at order `a_s = (g_s/4π)²`, divided by
`C_F e_f²`: Collins (9.54) divided by `z` (his `F₂ = ∫ dξ F̂₂ f`, (8.83b)), with `lf = ln(Q²/μ_f²)`. Used only in
proofs and checks; `coeff` [A.1] is not defined by it. -/
noncomputable def nloQuarkF2 (lf : ℝ) : CoeffFn where
  delta := -9 - 2 * (Real.pi : ℂ) ^ 2 / 3
  plus z := (((4 * Real.log (1 - z) - 3 + lf * (2 * (1 + z ^ 2))) / (1 - z) : ℝ) : ℂ)
  reg z := ((-2 * (1 + z) * Real.log (1 - z) - 2 * (1 + z ^ 2) * (Real.log z / (1 - z)) + 6 + 4 * z : ℝ) : ℂ)

/-- **[P4.h14.c3]** The logarithm at the endpoint is integrable. -/
theorem integrableOn_log_one_sub : IntegrableOn (fun z : ℝ => Real.log (1 - z)) (Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have h := (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  simpa using h

/-- **[P4.h14.c4]** The textbook quark coefficient is regular ([R.5a]). -/
theorem nloQuarkF2_regular (lf : ℝ) : (nloQuarkF2 lf).Regular where
  plus_int δ hδ := by
    refine (ContinuousOn.integrableOn_Icc (a := 0) (b := 1 - δ) ?_).mono_set Ioc_subset_Icc_self
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    have h1 : ∀ z ∈ Icc (0 : ℝ) (1 - δ), 1 - z ≠ 0 := fun z hz => by linarith [hz.2, hδ.1]
    have hs : ContinuousOn (fun z : ℝ => 1 - z) (Icc 0 (1 - δ)) := by fun_prop
    exact (((continuousOn_const.mul (hs.log h1)).sub continuousOn_const).add (by fun_prop)).div hs h1
  plus_weighted := by
    have hg : IntegrableOn (fun z : ℝ => 4 * Real.log (1 - z) - 3 + lf * (2 * (1 + z ^ 2))) (Ioc 0 1) := by
      refine ((integrableOn_log_one_sub.const_mul 4).sub (integrableOn_const (by simp))).add ?_
      exact (Continuous.integrableOn_Icc (a := 0) (b := 1) (by fun_prop)).mono_set Ioc_subset_Icc_self
    have hne : ∀ᵐ z : ℝ ∂volume.restrict (Ioc 0 1), z ≠ 1 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    refine (hg.ofReal (𝕜 := ℂ)).congr ?_
    filter_upwards [hne] with z hz
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    simp only [nloQuarkF2]
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ h1]
    rfl
  reg_int δ hδ := by
    have hlog1 : IntegrableOn (fun z : ℝ => Real.log (1 - z)) (Icc δ 1) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact integrableOn_log_one_sub.mono_set (Ioc_subset_Ioc_left hδ.1.le)
    have hA : IntegrableOn (fun z : ℝ => -2 * (1 + z) * Real.log (1 - z)) (Icc δ 1) :=
      hlog1.continuousOn_mul (by fun_prop) isCompact_Icc
    have hq : IntegrableOn (fun z : ℝ => Real.log z / (1 - z)) (Icc δ 1) := by
      refine Measure.integrableOn_of_bounded (M := 1 / δ) (by simp)
        ((Real.measurable_log.div (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      have hz0 : 0 < z := hδ.1.trans_le hz.1
      rcases hz.2.eq_or_lt with h | h
      · simp [h, hδ.1.le]
      · have h1 : 0 < 1 - z := by linarith
        have hl : 1 - z⁻¹ ≤ Real.log z := Real.one_sub_inv_le_log_of_pos hz0
        have hn : Real.log z ≤ 0 := Real.log_nonpos hz0.le hz.2
        rw [norm_div, Real.norm_of_nonpos hn, Real.norm_of_nonneg h1.le, div_le_iff₀ h1]
        have hinv : z⁻¹ - 1 = 1 / z * (1 - z) := by field_simp
        calc -Real.log z ≤ z⁻¹ - 1 := by linarith
          _ = 1 / z * (1 - z) := hinv
          _ ≤ 1 / δ * (1 - z) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hδ.1 hz.1) h1.le
    have hB : IntegrableOn (fun z : ℝ => 2 * (1 + z ^ 2) * (Real.log z / (1 - z))) (Icc δ 1) :=
      hq.continuousOn_mul (by fun_prop) isCompact_Icc
    have hD : IntegrableOn (fun z : ℝ => 6 + 4 * z) (Icc δ 1) :=
      Continuous.integrableOn_Icc (by fun_prop)
    refine (((hA.sub hB).add hD).ofReal (𝕜 := ℂ)).congr (Eventually.of_forall fun z => ?_)
    have e : -2 * (1 + z) * Real.log (1 - z) - 2 * (1 + z ^ 2) * (Real.log z / (1 - z)) + (6 + 4 * z) =
        -2 * (1 + z) * Real.log (1 - z) - 2 * (1 + z ^ 2) * (Real.log z / (1 - z)) + 6 + 4 * z := by ring
    exact congrArg Complex.ofReal e

end DISFact
