import DISFact.Assembly.DimRegTreePole
import DISFact.Graphs.FeynmanRules

/-!
# [P4.h8.w] The order-one Wilson pole limit

The order-one Wilson terms of the bare PDF carry the eikonal factor `1 / (g⁺ − iη)` in the
plus momentum `g⁺` of the target gluon (Q7, B76 (A)). Under the two-sided Hölder clause
`holder_gluon` of H3 (B82 (A′)) the numerator is Hölder continuous across `g⁺ = 0`, and the
limit `η → 0⁺` is the principal value plus `iπ` times the value at the pole. The proof
subtracts the pole value with the cutoff `wilsonCutoff`, bounds the subtracted kernel by
dominated convergence ([R.15c.1.h271], [R.15c.1.h272]) and evaluates the cutoff term by
[R.15c.1.h273].
-/

namespace DISFact

open Filter MeasureTheory Set Topology

/-- **[P4.h8.w1]** The piecewise linear even cutoff `max 0 (min 1 (2 − |s|/a))`: one on
`|s| ≤ a`, zero for `|s| ≥ 2a`. -/
noncomputable def wilsonCutoff (a s : ℝ) : ℝ := max 0 (min 1 (2 - |s| / a))

/-- **[P4.h8.w2]** The Wilson cutoff is continuous. -/
theorem continuous_wilsonCutoff (a : ℝ) : Continuous (wilsonCutoff a) := by
  unfold wilsonCutoff
  fun_prop

/-- **[P4.h8.w3]** The Wilson cutoff is even. -/
theorem wilsonCutoff_even (a : ℝ) : Function.Even (wilsonCutoff a) := by
  intro s
  simp [wilsonCutoff, abs_neg]

/-- **[P4.h8.w4]** The Wilson cutoff equals one on `|s| ≤ a`. -/
theorem wilsonCutoff_eq_one {a s : ℝ} (ha : 0 < a) (hs : |s| ≤ a) : wilsonCutoff a s = 1 := by
  have : |s| / a ≤ 1 := (div_le_one ha).2 hs
  simp only [wilsonCutoff]
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- **[P4.h8.w5]** The Wilson cutoff takes values in `[0, 1]`. -/
theorem wilsonCutoff_mem_Icc (a s : ℝ) : 0 ≤ wilsonCutoff a s ∧ wilsonCutoff a s ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **[P4.h8.w6]** The Wilson cutoff vanishes outside `[-2a, 2a]`, so it has compact
support. -/
theorem hasCompactSupport_wilsonCutoff {a : ℝ} (ha : 0 < a) :
    HasCompactSupport (wilsonCutoff a) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * a)) (b := 2 * a)) fun s hs => ?_
  have h : 2 * a < |s| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have : 2 < |s| / a := by rw [lt_div_iff₀ ha]; linarith
  simp only [wilsonCutoff]
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

/-- **[P4.h8.w7]** The Wilson cutoff is integrable. -/
theorem integrable_wilsonCutoff {a : ℝ} (ha : 0 < a) : Integrable (wilsonCutoff a) :=
  (continuous_wilsonCutoff a).integrable_of_hasCompactSupport (hasCompactSupport_wilsonCutoff ha)

/-- **[P4.h8.w8]** Regulator-uniform majorant of the subtracted Wilson kernel: away from the
pole, for every `η`, the subtracted kernel is bounded by the integrable function
`1_{(-a,a)} C |s|^(α-1) + (‖f s‖ + ‖f 0‖ χ s) / a`. -/
theorem norm_wilsonPole_subtracted_le {f : ℝ → ℂ} {a C α s η : ℝ} (ha : 0 < a) (hs : s ≠ 0)
    (hhol : ∀ t, |t| < a → ‖f t - f 0‖ ≤ C * |t| ^ α) :
    ‖(f s - f 0 * (wilsonCutoff a s : ℂ)) / ((s : ℂ) - (η : ℂ) * Complex.I)‖ ≤
      (Ioo (-a) a).indicator (fun t => C * |t| ^ (α - 1)) s +
        (‖f s‖ + ‖f 0‖ * wilsonCutoff a s) / a := by
  have hχ := wilsonCutoff_mem_Icc a s
  have hnn : 0 ≤ (‖f s‖ + ‖f 0‖ * wilsonCutoff a s) / a :=
    div_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hχ.1)) ha.le
  by_cases hin : s ∈ Ioo (-a) a
  · rw [indicator_of_mem hin]
    have habs : |s| < a := abs_lt.2 hin
    have h := norm_treePole_subtracted_le (η := η) hs
      (wilsonCutoff_eq_one ha habs.le) (hhol s habs)
    linarith
  · rw [indicator_of_notMem hin, zero_add]
    have habs : a ≤ |s| := by
      by_contra h
      exact hin (abs_lt.1 (not_le.1 h))
    have hn : |s| ≤ ‖(s : ℂ) - (η : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_re_le_norm ((s : ℂ) - (η : ℂ) * Complex.I)
    rw [norm_div]
    have hnum : ‖f s - f 0 * (wilsonCutoff a s : ℂ)‖ ≤ ‖f s‖ + ‖f 0‖ * wilsonCutoff a s := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1]
    exact div_le_div₀ (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hχ.1)) hnum ha
      (habs.trans hn)

/-- **[P4.h8.w9] Wilson pole limit.** For an integrable numerator that is Hölder continuous
at the pole, `∫ f(s) / (s − iη) ds` tends, as `η → 0⁺`, to the principal value
`∫ (f s − f 0 χ s) / s` plus `iπ f 0`. This is the `g⁺` integral of the order-one Wilson
terms, with the Hölder estimate from H3 `holder_gluon` (B82 (A′)). -/
theorem tendsto_integral_wilsonPole {f : ℝ → ℂ} (hf : Integrable f) {a C α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hhol : ∀ t, |t| < a → ‖f t - f 0‖ ≤ C * |t| ^ α) :
    Tendsto (fun η : ℝ => ∫ s : ℝ, f s / ((s : ℂ) - (η : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((∫ s : ℝ, (f s - f 0 * (wilsonCutoff a s : ℂ)) / (s : ℂ)) +
        Complex.I * (Real.pi : ℂ) * f 0)) := by
  set χ := wilsonCutoff a with hχdef
  have hχc : Continuous χ := continuous_wilsonCutoff a
  have hden (s : ℝ) {η : ℝ} (hη : 0 < η) : (s : ℂ) - (η : ℂ) * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hinvc {η : ℝ} (hη : 0 < η) : Continuous fun s : ℝ => ((s : ℂ) - (η : ℂ) * Complex.I)⁻¹ :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ fun s => hden s hη
  have hinvb {η : ℝ} (hη : 0 < η) (s : ℝ) : ‖((s : ℂ) - (η : ℂ) * Complex.I)⁻¹‖ ≤ η⁻¹ := by
    rw [norm_inv]
    refine inv_anti₀ hη ?_
    have h := Complex.abs_im_le_norm ((s : ℂ) - (η : ℂ) * Complex.I)
    simp at h
    exact (le_abs_self η).trans h
  have hχI : Integrable fun s => f 0 * (χ s : ℂ) :=
    ((integrable_wilsonCutoff ha).ofReal).const_mul (f 0)
  have hsubI : Integrable fun s => f s - f 0 * (χ s : ℂ) := hf.sub hχI
  -- integrability of both pieces at fixed `η > 0`
  have hpiece {g : ℝ → ℂ} (hg : Integrable g) {η : ℝ} (hη : 0 < η) :
      Integrable fun s => g s / ((s : ℂ) - (η : ℂ) * Complex.I) := by
    simp only [div_eq_mul_inv]
    exact hg.mul_bdd (hinvc hη).aestronglyMeasurable (ae_of_all _ (hinvb hη))
  -- the subtracted part converges by dominated convergence
  have hmaj : Integrable fun s => (Ioo (-a) a).indicator (fun t => C * |t| ^ (α - 1)) s +
      (‖f s‖ + ‖f 0‖ * χ s) / a :=
    ((integrableOn_treePole_majorant ha hα C).integrable_indicator measurableSet_Ioo).add
      ((hf.norm.add ((integrable_wilsonCutoff ha).const_mul ‖f 0‖)).div_const a)
  have hae : ∀ᵐ s : ℝ, s ≠ 0 := by
    exact compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)
  have hsub : Tendsto (fun η : ℝ => ∫ s : ℝ,
      (f s - f 0 * (χ s : ℂ)) / ((s : ℂ) - (η : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (∫ s : ℝ, (f s - f 0 * (χ s : ℂ)) / (s : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hmaj ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hpiece hsubI hη).aestronglyMeasurable
    · exact Eventually.of_forall fun η => by
        filter_upwards [hae] with s hs
        exact norm_wilsonPole_subtracted_le ha hs hhol
    · filter_upwards [hae] with s hs
      have hc : Tendsto (fun η : ℝ => (s : ℂ) - (η : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
        have h0 : Tendsto (fun η : ℝ => (s : ℂ) - (η : ℂ) * Complex.I) (𝓝 0) (𝓝 (s : ℂ)) := by
          have := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const Complex.I).const_sub
            (s : ℂ)
          simpa using this
        exact h0.mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds (x := f s - f 0 * (χ s : ℂ))).div hc
        (Complex.ofReal_ne_zero.mpr hs)
  have hres := tendsto_integral_treePole_residue hχc (hasCompactSupport_wilsonCutoff ha)
    (wilsonCutoff_even a) (wilsonCutoff_eq_one ha (by simp [ha.le])) (f 0)
  refine (hsub.add hres).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [← integral_add (hpiece hsubI hη) (hpiece hχI hη)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [hχdef]
  ring

/-- **[P4.h8.w13] Both Wilson placements.** With the coefficient `c` of a Wilson placement
(`+G` on the left and `−G` on the right in Q7, B76 (A)), the placement integral tends to
`c` times the Wilson pole limit [P4.h8.w9]. -/
theorem tendsto_integral_wilsonPole_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : Integrable f)
    {a C α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hhol : ∀ t, |t| < a → ‖f t - f 0‖ ≤ C * |t| ^ α) :
    Tendsto (fun η : ℝ => ∫ s : ℝ, c * f s / ((s : ℂ) - (η : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 (c * ((∫ s : ℝ, (f s - f 0 * (wilsonCutoff a s : ℂ)) / (s : ℂ)) +
        Complex.I * (Real.pi : ℂ) * f 0))) := by
  simp only [mul_div_assoc, integral_const_mul]
  exact (tendsto_integral_wilsonPole hf ha hα hhol).const_mul c

/-- **[P4.h8.w14] Conjugate Wilson pole limit.** With the opposite prescription,
`∫ f(s) / (s + iη) ds` tends to the same principal value minus `iπ f 0`. -/
theorem tendsto_integral_wilsonPole_conj {f : ℝ → ℂ} (hf : Integrable f) {a C α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hhol : ∀ t, |t| < a → ‖f t - f 0‖ ≤ C * |t| ^ α) :
    Tendsto (fun η : ℝ => ∫ s : ℝ, f s / ((s : ℂ) + (η : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((∫ s : ℝ, (f s - f 0 * (wilsonCutoff a s : ℂ)) / (s : ℂ)) -
        Complex.I * (Real.pi : ℂ) * f 0)) := by
  have hneg (F : ℝ → ℂ) : (∫ t : ℝ, F (-t)) = ∫ t : ℝ, F t :=
    (Measure.measurePreserving_neg volume).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding F
  have hg : Integrable fun t => f (-t) := hf.comp_neg
  have hhol' : ∀ t, |t| < a → ‖f (-t) - f (-0)‖ ≤ C * |t| ^ α := fun t ht => by
    rw [neg_zero]
    simpa [abs_neg] using hhol (-t) (by rwa [abs_neg])
  have h := tendsto_integral_wilsonPole (f := fun t => f (-t)) hg ha hα hhol'
  have hpv : (∫ t : ℝ, (f (-t) - f (-0) * (wilsonCutoff a t : ℂ)) / (t : ℂ)) =
      -∫ s : ℝ, (f s - f 0 * (wilsonCutoff a s : ℂ)) / (s : ℂ) := by
    rw [← hneg (fun s => (f s - f 0 * (wilsonCutoff a s : ℂ)) / (s : ℂ)), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [neg_zero, wilsonCutoff_even a t, Complex.ofReal_neg]
    rw [div_neg, neg_neg]
  rw [hpv, neg_zero] at h
  have h' := h.neg
  rw [show -(-(∫ s : ℝ, (f s - f 0 * (wilsonCutoff a s : ℂ)) / (s : ℂ)) +
      Complex.I * (Real.pi : ℂ) * f 0) = (∫ s : ℝ, (f s - f 0 * (wilsonCutoff a s : ℂ)) /
      (s : ℂ)) - Complex.I * (Real.pi : ℂ) * f 0 by ring] at h'
  refine h'.congr' (Eventually.of_forall fun η => ?_)
  change _ = ∫ s : ℝ, f s / ((s : ℂ) + (η : ℂ) * Complex.I)
  rw [← hneg (fun s => f s / ((s : ℂ) + (η : ℂ) * Complex.I)), ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Complex.ofReal_neg]
  rw [show -(t : ℂ) + (η : ℂ) * Complex.I = -((t : ℂ) - (η : ℂ) * Complex.I) by ring, div_neg]

namespace TargetSubgraph

variable {nf : ℕ} (T : TargetSubgraph nf)

/-- **[P4.h8.w10]** Collinear distances are nonnegative. -/
theorem collinearDist_nonneg {legs : List (FieldKind nf × Bool)}
    (ks ks' : Fin legs.length → LC) : 0 ≤ T.collinearDist ks ks' := by
  unfold collinearDist
  have hP := T.Pplus_pos
  have hm := T.m_pos
  positivity

/-- **[P4.h8.w11]** The decay weight at power zero is one. -/
theorem decayWeight_zero {legs : List (FieldKind nf × Bool)} (ks : Fin legs.length → LC) :
    T.decayWeight 0 ks = 1 := by
  simp [decayWeight]

/-- **[P4.h8.w12] Wilson pole Hölder bound from H3.** Along a slice `t ↦ ks t` through the
gluon-endpoint neighbourhood [H3.d3g] of a gluon leg (B82 (A′)), whose collinear distance to
the zero-plus point grows at most linearly, the target amplitude obeys the one-variable
Hölder bound `‖amp (ks t) − amp (ks 0)‖ ≤ C |t|^α` of [P4.h8.w9], with `α` and `C` uniform
in the slice. -/
theorem holder_gluon_slice (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, 0 ≤ L →
      ∃ C : ℝ, ∀ (i : Fin legs.length) (ks : ℝ → Fin legs.length → LC) (a : ℝ),
        (∀ t, |t| < a → T.GluonEndpointConserving δ legs i (ks t)) →
        (∀ t, |t| < a → T.collinearDist (ks t) (ks 0) ≤ L * |t|) →
        ∀ t, |t| < a →
          ‖T.amp legs (ks t) spins colors - T.amp legs (ks 0) spins colors‖ ≤ C * |t| ^ α := by
  obtain ⟨α, hα, hα1, H⟩ := hT.holder_gluon
  refine ⟨α, hα, hα1, fun legs spins colors δ hδ L hL => ?_⟩
  obtain ⟨C, hC⟩ := H legs spins colors δ hδ 0
  refine ⟨max C 0 * L ^ α * 2, fun i ks a hks hdist t ht => ?_⟩
  have h0 : |(0 : ℝ)| < a := by rw [abs_zero]; exact (abs_nonneg t).trans_lt ht
  have h := hC i (ks t) (ks 0) (hks t ht) (hks 0 h0)
  rw [T.decayWeight_zero, T.decayWeight_zero] at h
  have hd := T.collinearDist_nonneg (ks t) (ks 0)
  have hpow : T.collinearDist (ks t) (ks 0) ^ α ≤ L ^ α * |t| ^ α := by
    rw [← Real.mul_rpow hL (abs_nonneg t)]
    exact Real.rpow_le_rpow hd (hdist t ht) hα.le
  have hdα : 0 ≤ T.collinearDist (ks t) (ks 0) ^ α := Real.rpow_nonneg hd α
  calc _ ≤ C * T.collinearDist (ks t) (ks 0) ^ α * (1 + 1) := h
    _ ≤ max C 0 * T.collinearDist (ks t) (ks 0) ^ α * 2 := by
        rw [one_add_one_eq_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hdα)
          (by norm_num)
    _ ≤ max C 0 * (L ^ α * |t| ^ α) * 2 := by
        gcongr
    _ = _ := by ring

end TargetSubgraph

end DISFact
