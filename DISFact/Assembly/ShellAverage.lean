import DISFact.Assembly.ShellExpand

/-!
# [R.15a.3.E.h2y30] Angle averages with a weight

Complex combinations of the averages of [R.15a.3.E.h2y29], and the average under an integrable weight
`w(a)` with `|rₙ(a)| ≤ R` on its support: `G(t) → G₀ ∫w` and `t (G(t) − G₀ ∫w) → ∫ w A`.
-/

namespace DISFact.LF

open Filter Topology MeasureTheory Set

variable {ι κ : Type*} {R : ℝ}

/-- **[R.15a.3.E.h2y30a]** The angle average of `F t φ r` is `G + A(r)/t + O(1/t²)` uniformly for `|rₙ| ≤ R`,
with `F` bounded there. -/
def AvgExp (R : ℝ) (F : ℝ → ℝ → (ι → ℝ) → ℂ) (G : ℂ) (A : (ι → ℝ) → ℂ) : Prop :=
  (∀ tt, 1 ≤ tt → Measurable fun p : ℝ × (ι → ℝ) => F tt p.1 p.2) ∧ Continuous A ∧
  ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧ ∀ tt, T ≤ tt → ∀ r ∈ rBox R,
    (∀ φ ∈ Icc 0 (2 * Real.pi), ‖F tt φ r‖ ≤ C) ∧
    ‖(2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), F tt φ r) - G - A r / tt‖ ≤ C / tt ^ 2

variable {F F' : ℝ → ℝ → (ι → ℝ) → ℂ} {G G' : ℂ} {A A' : (ι → ℝ) → ℂ}

/-- **[R.15a.3.E.h2y30a]** -/
theorem AvgExp.intervalIntegrable {C tt : ℝ} (hm : Measurable fun p : ℝ × (ι → ℝ) => F tt p.1 p.2) {r : ι → ℝ} (h : ∀ φ ∈ Icc 0 (2 * Real.pi), ‖F tt φ r‖ ≤ C) :
    IntervalIntegrable (fun φ => F tt φ r) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  refine Measure.integrableOn_of_bounded (M := C) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun φ hφ => h φ (Ioc_subset_Icc_self hφ))

/-- **[R.15a.3.E.h2y30b]** A constant. -/
theorem AvgExp.const (c : ℂ) : AvgExp (ι := ι) R (fun _ _ _ => c) c fun _ => 0 := by
  refine ⟨fun _ _ => measurable_const, continuous_const, ‖c‖, 1, norm_nonneg _, le_rfl,
    fun tt ht r _ => ⟨fun _ _ => le_rfl, ?_⟩⟩
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), c) - c - 0 / tt = 0 := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast; field_simp; ring
  rw [e, norm_zero]; positivity

/-- **[R.15a.3.E.h2y30b]** Sums. -/
theorem AvgExp.add (h : AvgExp R F G A) (h' : AvgExp R F' G' A') :
    AvgExp R (fun tt φ r => F tt φ r + F' tt φ r) (G + G') fun r => A r + A' r := by
  obtain ⟨hm, hA, C, T, hC, hT, h⟩ := h
  obtain ⟨hm', hA', C', T', hC', hT', h'⟩ := h'
  refine ⟨fun tt h1 => (hm tt h1).add (hm' tt h1), hA.add hA', C + C', max T T', by positivity,
    hT.trans (le_max_left _ _), fun tt ht r hr => ?_⟩
  obtain ⟨b, e⟩ := h tt ((le_max_left _ _).trans ht) r hr
  obtain ⟨b', e'⟩ := h' tt ((le_max_right _ _).trans ht) r hr
  refine ⟨fun φ hφ => (norm_add_le _ _).trans (add_le_add (b φ hφ) (b' φ hφ)), ?_⟩
  rw [intervalIntegral.integral_add (AvgExp.intervalIntegrable (hm tt (hT.trans ((le_max_left _ _).trans ht))) b)
    (AvgExp.intervalIntegrable (hm' tt (hT'.trans ((le_max_right _ _).trans ht))) b')]
  refine (le_of_eq ?_).trans ((norm_add_le _ _).trans ((add_le_add e e').trans (le_of_eq ?_)))
  · congr 1; ring
  · ring

/-- **[R.15a.3.E.h2y30b]** Constant factors. -/
theorem AvgExp.const_mul (c : ℂ) (h : AvgExp R F G A) :
    AvgExp R (fun tt φ r => c * F tt φ r) (c * G) fun r => c * A r := by
  obtain ⟨hm, hA, C, T, hC, hT, h⟩ := h
  refine ⟨fun tt h1 => (hm tt h1).const_mul c, hA.const_mul c, ‖c‖ * C, T, by positivity, hT, fun tt ht r hr => ?_⟩
  obtain ⟨b, e⟩ := h tt ht r hr
  refine ⟨fun φ hφ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b φ hφ) (norm_nonneg _), ?_⟩
  rw [intervalIntegral.integral_const_mul]
  have := mul_le_mul_of_nonneg_left e (norm_nonneg c)
  rw [← norm_mul] at this
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · congr 1; ring
  · ring

/-- **[R.15a.3.E.h2y30b]** Finite sums. -/
theorem AvgExp.sum (s : Finset κ) {F : κ → ℝ → ℝ → (ι → ℝ) → ℂ} {G : κ → ℂ} {A : κ → (ι → ℝ) → ℂ}
    (h : ∀ i ∈ s, AvgExp R (F i) (G i) (A i)) :
    AvgExp R (fun tt φ r => ∑ i ∈ s, F i tt φ r) (∑ i ∈ s, G i) fun r => ∑ i ∈ s, A i r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AvgExp.const (ι := ι) (R := R) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **[R.15a.3.E.h2y30b]** Only large `t` matter; the coefficients may be rewritten. -/
theorem AvgExp.congr (h : AvgExp R F G A)
    (e : ∀ tt, 1 ≤ tt → ∀ φ r, F' tt φ r = F tt φ r) (hG : G' = G) (hA : ∀ r, A' r = A r) :
    AvgExp R F' G' A' := by
  obtain rfl : A' = A := funext hA
  obtain ⟨hm, hA, C, T, hC, hT, h⟩ := h
  refine ⟨fun tt h1 => by simpa only [e tt h1] using hm tt h1, hA, C, T, hC, hT, fun tt ht r hr => ?_⟩
  simp only [e tt (hT.trans ht), hG]
  exact h tt ht r hr

/-- **[R.15a.3.E.h2y30c]** From a real expansion [R.15a.3.E.h2y29b] in `δ = 1/√t`. -/
theorem ParityExp.avgExp {f : ℝ → ℝ × (ι → ℝ) → ℝ} {a₀ a₁ a₂ : ℝ × (ι → ℝ) → ℝ}
    (h : ParityExp angleRefl (Icc 0 (2 * Real.pi) ×ˢ rBox R) f a₀ a₁ a₂)
    (hm : ∀ δ, Measurable (f δ)) {g : ℝ} {A : (ι → ℝ) → ℝ} (h0 : ∀ p, a₀ p = g) (hA : Continuous A)
    (h2 : ∀ r, (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), a₂ (φ, r) = A r) :
    AvgExp R (fun tt φ r => ((f (Real.sqrt tt)⁻¹ (φ, r) : ℝ) : ℂ)) g fun r => (A r : ℂ) := by
  obtain ⟨C, T, hC, hT, h⟩ := h.average (fun δ r => (hm δ).comp (measurable_id.prodMk measurable_const)) h0 h2
  refine ⟨fun tt _ => Complex.measurable_ofReal.comp (hm _), Complex.continuous_ofReal.comp hA, C, T, hC, hT,
    fun tt ht r hr => ⟨fun φ hφ => ?_, ?_⟩⟩
  · rw [Complex.norm_real]; exact (h tt ht r hr).1 φ hφ
  · rw [intervalIntegral.integral_ofReal]
    have := (h tt ht r hr).2
    rw [← Real.norm_eq_abs, ← Complex.norm_real] at this
    push_cast at this ⊢
    exact this

/-- **[R.15a.3.E.h2y30d] The weighted average:** `w` integrable, `|rₙ| ≤ R` where `w ≠ 0`. -/
theorem AvgExp.weighted {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ] [Countable ι]
    (h : AvgExp R F G A) {w : α → ℂ} (hw : Integrable w μ) {r : α → ι → ℝ} (hr : Measurable r)
    (hwr : ∀ a, w a ≠ 0 → r a ∈ rBox R) :
    ∃ C T : ℝ, 1 ≤ T ∧ ∀ tt, T ≤ tt →
      ‖(2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ a, w a * F tt φ (r a) ∂μ) - G * ∫ a, w a ∂μ -
        (∫ a, w a * A (r a) ∂μ) / tt‖ ≤ C / tt ^ 2 := by
  obtain ⟨hm, hA, C, T, hC, hT, h⟩ := h
  obtain ⟨B, hB⟩ := (isCompact_rBox (ι := ι) R).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨C * ∫ a, ‖w a‖ ∂μ, T, hT, fun tt ht => ?_⟩
  have hwA : Integrable (fun a => w a * A (r a)) μ := by
    refine (hw.norm.mul_const B).mono' (hw.aestronglyMeasurable.mul
      (hA.measurable.comp hr).aestronglyMeasurable) (Eventually.of_forall fun a => ?_)
    by_cases h0 : w a = 0
    · simp [h0]
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _ (hwr a h0)) (norm_nonneg _)
  have hF : Integrable (fun p : ℝ × α => w p.2 * F tt p.1 (r p.2))
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod μ) := by
    have h1 : Integrable (fun p : ℝ × α => ‖w p.2‖ * C) ((volume.restrict (Ioc 0 (2 * Real.pi))).prod μ) :=
      (hw.norm.mul_const C).comp_snd _
    refine h1.mono' ((hw.aestronglyMeasurable.comp_snd).mul ((hm tt (hT.trans ht)).comp
      (measurable_fst.prodMk (hr.comp measurable_snd))).aestronglyMeasurable) ?_
    have h2 : ∀ᵐ p ∂((volume.restrict (Ioc 0 (2 * Real.pi))).prod μ), p.1 ∈ Ioc 0 (2 * Real.pi) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h2] with p hp
    by_cases h0 : w p.2 = 0
    · simp [h0]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((h tt ht _ (hwr _ h0)).1 _ (Ioc_subset_Icc_self hp)) (norm_nonneg _)
  have hsw : ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ a, w a * F tt φ (r a) ∂μ =
      ∫ a, w a * (∫ φ in (0 : ℝ)..(2 * Real.pi), F tt φ (r a)) ∂μ := by
    simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    rw [integral_integral_swap hF]
    simp only [integral_const_mul]
  have hI : Integrable (fun a => w a * ∫ φ in (0 : ℝ)..(2 * Real.pi), F tt φ (r a)) μ := by
    simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simpa only [integral_const_mul] using hF.integral_prod_right
  have hI2 : Integrable (fun a => (2 * Real.pi : ℂ)⁻¹ * (w a * ∫ φ in (0 : ℝ)..(2 * Real.pi), F tt φ (r a)) -
      G * w a) μ := (hI.const_mul _).sub (hw.const_mul G)
  have e : (2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ a, w a * F tt φ (r a) ∂μ) -
      G * (∫ a, w a ∂μ) - (∫ a, w a * A (r a) ∂μ) / tt =
      ∫ a, w a * ((2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), F tt φ (r a)) - G - A (r a) / tt) ∂μ := by
    rw [hsw, ← integral_const_mul, ← integral_const_mul, ← integral_div,
      ← integral_sub (hI.const_mul _) (hw.const_mul G),
      ← integral_sub hI2 (hwA.div_const _)]
    exact integral_congr_ae (Eventually.of_forall fun a => by ring)
  rw [e]
  refine (norm_integral_le_of_norm_le (hw.norm.mul_const (C / tt ^ 2)) (Eventually.of_forall fun a => ?_)).trans
    (le_of_eq ?_)
  · by_cases h0 : w a = 0
    · simp [h0]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (h tt ht _ (hwr a h0)).2 (norm_nonneg _)
  · rw [integral_mul_const]; ring

/-- **[R.15a.3.E.h2y30e]** The two limits that define `uvLead` and `uvLogCoeff`, from a `C/t²` bound. -/
theorem tendsto_of_expansion {H : ℝ → ℂ} {G₀ A₀ : ℂ} {C T : ℝ}
    (h : ∀ tt, T ≤ tt → ‖H tt - G₀ - A₀ / tt‖ ≤ C / tt ^ 2) :
    Tendsto H atTop (𝓝 G₀) ∧ Tendsto (fun tt : ℝ => (tt : ℂ) * (H tt - G₀)) atTop (𝓝 A₀) := by
  have h1 : Tendsto (fun tt : ℝ => (tt : ℂ) * (H tt - G₀)) atTop (𝓝 A₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun tt : ℝ => C * tt⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with tt ht h0
    have hc : (tt : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have e : (tt : ℂ) * (H tt - G₀) - A₀ = tt * (H tt - G₀ - A₀ / tt) := by field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    refine (mul_le_mul_of_nonneg_left (h tt ht) h0.le).trans (le_of_eq ?_)
    field_simp
  refine ⟨?_, h1⟩
  have hz : Tendsto (fun tt : ℝ => ((tt⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have := (hz.mul h1).add_const G₀
  rw [zero_mul, zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with tt h0
  have hc : (tt : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  push_cast; field_simp; ring

end DISFact.LF
