import DISFact.Assembly.NonVacuityStruckReal

/-!
# [P5.V.1.S4] Pole, constant term and bound of a Mellin integral with a Hoelder density

`struck_pole_limit`: the sum of two Mellin integrals and an explicit pole has a limit at `ε = 0` if the poles cancel, with
an explicit value. `norm_mellin_const_le` bounds the constant term.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Asymptotics _root_.DISFact.DR

/-- **[P5.V.1.S4.a1]** [P5.V.1.S1.g10] with the value of the analytic rest at `ε = 0`. -/
theorem mellin_pole_val {F : ℝ → ℂ} (hm : AEStronglyMeasurable F) {B C C' : ℝ} (hB : 0 < B) (hb : ∀ K, 0 ≤ K → ‖F K‖ ≤ C)
    (hz : ∀ K, B ≤ K → F K = 0) (hh : ∀ K, 0 < K → ‖F K - F 0‖ ≤ C' * K ^ (1 / 2 : ℝ)) :
    ∃ H : ℂ → ℂ, (∀ ε : ℂ, ε.re < 1 / 2 → AnalyticAt ℂ H ε) ∧
      (∀ ε : ℂ, ε.re < 0 → MellinConvergent F (-ε) ∧ mellin F (-ε) = -(F 0 * (B : ℂ) ^ (-ε) / ε) + H ε) ∧
      H 0 = mellin (fun K => F K - (Ioo 0 B).indicator (fun _ => F 0) K) 0 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 le_rfl)
  set F₁ : ℝ → ℂ := fun K => F K - (Ioo 0 B).indicator (fun _ => F 0) K with hF₁
  have hm₁ : AEStronglyMeasurable F₁ := hm.sub (aestronglyMeasurable_const.indicator measurableSet_Ioo)
  have hz₁ : ∀ K, B ≤ K → F₁ K = 0 := fun K hK => by
    simp only [hF₁]; rw [hz K hK, indicator_of_notMem fun h : K ∈ Ioo 0 B => (not_lt.2 hK) h.2, sub_zero]
  have hi₁ : IntegrableOn F₁ (Ioi 0) := by
    have h1 : IntegrableOn ((Ioo (0 : ℝ) B).indicator fun _ => 2 * C) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
    refine Integrable.mono' h1 hm₁.restrict ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun K hK => ?_))
    have hK0 : (0 : ℝ) < K := hK
    by_cases h : K < B
    · rw [indicator_of_mem (show K ∈ Ioo 0 B from ⟨hK0, h⟩)]
      simp only [hF₁]
      rw [indicator_of_mem (show K ∈ Ioo 0 B from ⟨hK0, h⟩)]
      exact (norm_sub_le _ _).trans (by linarith [hb K hK0.le, hb 0 le_rfl])
    · rw [hz₁ K (not_lt.1 h), norm_zero, indicator_of_notMem fun h' : K ∈ Ioo 0 B => h h'.2]
  have hd : ∀ s : ℂ, -(1 / 2) < s.re → DifferentiableAt ℂ (mellin F₁) s := by
    intro s hs
    refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := -(1 / 2)) hi₁.locallyIntegrableOn ?_ (by linarith) ?_ hs
    · refine IsBigO.of_bound 0 ?_
      filter_upwards [eventually_ge_atTop B] with K hK
      rw [hz₁ K hK]; simp
    · refine IsBigO.of_bound C' ?_
      filter_upwards [Ioo_mem_nhdsGT hB] with K hK
      simp only [hF₁]
      rw [indicator_of_mem hK, neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hK.1.le _)]
      exact hh K hK.1
  refine ⟨fun ε => mellin F₁ (-ε), fun ε hε => ?_, fun ε hε => ?_, by simp only [neg_zero, hF₁]⟩
  · have hopen : IsOpen {z : ℂ | z.re < 1 / 2} := isOpen_lt continuous_re continuous_const
    refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re < 1 / 2}) (fun z hz => ?_) (hopen.mem_nhds hε)
    have hz' : z.re < 1 / 2 := hz
    exact ((hd (-z) (by rw [neg_re]; linarith)).comp z differentiableAt_id.neg).differentiableWithinAt
  · obtain ⟨j1, j2⟩ := integral_cpow_Ioo hB hε
    have e2 : ∀ K : ℝ, (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K =
        (Ioo 0 B).indicator (fun K : ℝ => (K : ℂ) ^ (-ε - 1) * F 0) K := fun K => by
      by_cases h : K ∈ Ioo 0 B
      · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
    have i2 : IntegrableOn (fun K : ℝ => (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K) (Ioi 0) := by
      simp only [e2]
      exact ((integrable_indicator_iff measurableSet_Ioo).2 (j1.mul_const _)).integrableOn
    have i1 : IntegrableOn (fun K : ℝ => (K : ℂ) ^ (-ε - 1) • F₁ K) (Ioi 0) := by
      have h := mellinConvergent_of_isBigO_rpow (f := F₁) (a := (-ε).re + 1) (b := -(1 / 2)) (s := -ε)
        hi₁.locallyIntegrableOn ?_ (by linarith) ?_ (by rw [neg_re]; linarith)
      · exact h
      · refine IsBigO.of_bound 0 ?_
        filter_upwards [eventually_ge_atTop B] with K hK
        rw [hz₁ K hK]; simp
      · refine IsBigO.of_bound C' ?_
        filter_upwards [Ioo_mem_nhdsGT hB] with K hK
        simp only [hF₁]
        rw [indicator_of_mem hK, neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hK.1.le _)]
        exact hh K hK.1
    have e0 : ∀ K : ℝ, (K : ℂ) ^ (-ε - 1) • F₁ K + (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K =
        (K : ℂ) ^ (-ε - 1) • F K := fun K => by simp only [hF₁, smul_eq_mul]; ring
    refine ⟨(i1.add i2).congr (Eventually.of_forall e0), ?_⟩
    have e : mellin F (-ε) = ∫ K in Ioi (0 : ℝ), ((K : ℂ) ^ (-ε - 1) • F₁ K +
        (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K) := by
      unfold mellin
      refine integral_congr_ae (Eventually.of_forall fun K => ?_)
      simp only [hF₁, smul_eq_mul]; ring
    rw [e, integral_add i1 i2]
    simp only [e2]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self, integral_mul_const, j2]
    unfold mellin
    ring

/-- **[P5.V.1.S4.a2] Bound of the constant term** for a density with exponent `a` at `0`. -/
theorem norm_mellin_const_le {F : ℝ → ℂ} {B C a : ℝ} (hB : 0 < B) (ha : 0 < a)
    (hz : ∀ K, B ≤ K → F K = 0) (hh : ∀ K, 0 < K → K < B → ‖F K - F 0‖ ≤ C * K ^ a) :
    ‖mellin (fun K => F K - (Ioo 0 B).indicator (fun _ => F 0) K) 0‖ ≤ C * (B ^ a / a) := by
  have hi : IntegrableOn (fun K : ℝ => K ^ (a - 1)) (Ioo 0 B) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := B) (r := a - 1) (by linarith)).1
    exact this.mono_set Ioo_subset_Ioc_self
  have hv : ∫ K in Ioo 0 B, K ^ (a - 1) = B ^ a / a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le, integral_rpow (.inl (by linarith))]
    simp [Real.zero_rpow ha.ne']
  have hi2 : Integrable ((Ioo 0 B).indicator fun K : ℝ => C * K ^ (a - 1)) (volume.restrict (Ioi 0)) :=
    ((integrable_indicator_iff measurableSet_Ioo).2 (hi.const_mul C)).integrableOn
  unfold mellin
  refine (norm_integral_le_of_norm_le hi2 ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun K hK => ?_))).trans
    (le_of_eq ?_)
  · have hK0 : (0 : ℝ) < K := hK
    simp only []
    by_cases h : K < B
    · rw [indicator_of_mem (show K ∈ Ioo 0 B from ⟨hK0, h⟩), indicator_of_mem (show K ∈ Ioo 0 B from ⟨hK0, h⟩), norm_smul,
        norm_cpow_eq_rpow_re_of_pos hK0]
      have e : ((0 : ℂ) - 1).re = -1 := by simp
      rw [e, show a - 1 = -1 + a by ring, Real.rpow_add hK0]
      have := mul_le_mul_of_nonneg_left (hh K hK0 h) (Real.rpow_nonneg hK0.le (-1))
      linarith
    · have hn : K ∉ Ioo 0 B := fun h' => h h'.2
      rw [indicator_of_notMem hn, indicator_of_notMem hn, hz K (not_lt.1 h)]
      simp
  · rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self, integral_const_mul, hv]

/-- **[P5.V.1.S4.a3] Cancellation of the poles:** two Mellin values with coefficients `c` and `c b`, and the pole `P R/ε`.
If the poles cancel, the sum has a limit, the sum of the constant terms. -/
theorem struck_pole_limit {W c b P H₁ H₂ : ℂ → ℂ} {B : ℝ} {φ₁ φ₂ R c' b' P' : ℂ} (hB : 0 < B)
    (hc : HasDerivAt c c' 0) (hb : HasDerivAt b b' 0) (hP : HasDerivAt P P' 0)
    (h₁ : ContinuousAt H₁ 0) (h₂ : ContinuousAt H₂ 0) (h0 : c 0 * (φ₁ + b 0 * φ₂) = P 0 * R)
    (hW : W =ᶠ[𝓝[≠] 0] fun ε => c ε * (-(φ₁ * (B : ℂ) ^ (-ε) / ε) + H₁ ε + b ε * (-(φ₂ * (B : ℂ) ^ (-ε) / ε) + H₂ ε)) +
      P ε / ε * R) :
    Tendsto W (𝓝[≠] 0) (𝓝 (c 0 * (H₁ 0 + b 0 * H₂ 0) +
      (P' * R - (c' - c 0 * Real.log B) * (φ₁ + b 0 * φ₂) - c 0 * (b' * φ₂)))) := by
  have hBC : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hE : HasDerivAt (fun ε : ℂ => (B : ℂ) ^ (-ε)) (-(Real.log B : ℂ)) 0 := by
    have := (hasDerivAt_neg (0 : ℂ)).const_cpow (c := (B : ℂ)) (.inl hBC)
    simpa [ofReal_log hB.le] using this
  set g : ℂ → ℂ := fun ε => P ε * R - c ε * (B : ℂ) ^ (-ε) * (φ₁ + b ε * φ₂) with hg
  have hg' : HasDerivAt g (P' * R - (c' - c 0 * Real.log B) * (φ₁ + b 0 * φ₂) - c 0 * (b' * φ₂)) 0 := by
    have := (hP.mul_const R).sub ((hc.mul hE).mul ((hb.mul_const φ₂).const_add φ₁))
    refine this.congr_deriv ?_
    simp only [neg_zero, cpow_zero, Pi.mul_apply]
    ring
  have hg0 : g 0 = 0 := by simp only [hg, neg_zero, cpow_zero, mul_one]; rw [h0]; ring
  have hs := hasDerivAt_iff_tendsto_slope.1 hg'
  have hr : Tendsto (fun ε => c ε * (H₁ ε + b ε * H₂ ε)) (𝓝[≠] 0) (𝓝 (c 0 * (H₁ 0 + b 0 * H₂ 0))) :=
    (hc.continuousAt.mul (h₁.add (hb.continuousAt.mul h₂))).tendsto.mono_left nhdsWithin_le_nhds
  refine (hr.add hs).congr' ?_
  filter_upwards [hW, self_mem_nhdsWithin] with ε h1 h2
  have h2' : ε ≠ 0 := h2
  rw [h1, slope_def_field, hg0, sub_zero, sub_zero]
  simp only [hg]
  field_simp
  ring

end DISFact.NonVac
