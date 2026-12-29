import DISFact.Assembly.OrderOneWardCut

/-!
# [P4.h12.b] The two-variable Wilson pole limit

Two gluons on the Wilson line give the eikonal denominators `1/((s ∓ iη)(t ∓ iη))`, with `s`, `t` the plus momenta seen by the
two Wilson segments: `s = l₁⁺ + l₂⁺`, `t = l₂⁺` for two gluons on one side of the cut, `s = l₁⁺`, `t = l₂⁺` for one gluon on
each side. The limit `η → 0⁺` exists when the numerator minus its values on the pole lines `s = 0`, `t = 0` is integrable
against `1/|s t|` [P4.h12.b.d1]. This is the condition that H3 must give; as it is written it does not (B161).
-/

namespace DISFact

namespace OrderTwo

open Filter MeasureTheory Set Topology OrderOne

/-- **[P4.h12.b.p1]** The pole [P4.h8.w.d14] times its variable is bounded by one. -/
theorem norm_wardKernel_mul_le (left : Bool) (η s : ℝ) : ‖wardKernel left η s * (s : ℂ)‖ ≤ 1 := by
  rw [wardKernel, norm_mul, norm_inv]
  have h : ‖(s : ℂ)‖ ≤ ‖(s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I‖ := by
    have := Complex.abs_re_le_norm ((s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I)
    simpa using this
  exact inv_mul_le_one_of_le₀ h (norm_nonneg _)

/-- **[P4.h12.b.p2]** The pole is measurable in its variable. -/
theorem measurable_wardKernel (left : Bool) (η : ℝ) : Measurable (wardKernel left η) := by
  unfold wardKernel
  fun_prop

/-- **[P4.h12.b.p3]** Away from zero the pole times its variable tends to one. -/
theorem tendsto_wardKernel_mul (left : Bool) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun η : ℝ => wardKernel left η s * (s : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have h0 : Tendsto (fun η : ℝ => (s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I) (𝓝 0) (𝓝 (s : ℂ)) := by
    have hc : Continuous fun η : ℝ => (s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I := by fun_prop
    simpa using hc.tendsto 0
  have := ((h0.inv₀ hs').mul_const (s : ℂ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [inv_mul_cancel₀ hs'] at this

/-- **[P4.h12.b.p4]** Dominated convergence for a factor bounded by one that tends to one. -/
theorem tendsto_integral_unit_mul {X : Type*} [MeasurableSpace X] {ν : Measure X} {h : X → ℂ} (hh : Integrable h ν)
    {m : ℝ → X → ℂ} (hm : ∀ η, AEStronglyMeasurable (m η) ν) (hb : ∀ η x, ‖m η x‖ ≤ 1)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun η => m η x) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun η : ℝ => ∫ x, m η x * h x ∂ν) (𝓝[>] 0) (𝓝 (∫ x, h x ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖h x‖)
    (Eventually.of_forall fun η => (hm η).mul hh.aestronglyMeasurable)
    (Eventually.of_forall fun η => ae_of_all _ fun x => ?_) hh.norm ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb η x)
  · filter_upwards [hl] with x hx
    simpa using hx.mul_const (h x)

/-- **[P4.h12.b.p5]** The cutoff [P4.h8.w1] against one pole: integrable at every `η > 0`. -/
theorem integrable_wardKernel_cutoff (left : Bool) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Integrable (fun s : ℝ => wardKernel left η s * (wilsonCutoff a s : ℂ)) := by
  have hle : ∀ s : ℝ, ‖wardKernel left η s‖ ≤ η⁻¹ := fun s => by
    rw [wardKernel, norm_inv]
    refine inv_anti₀ hη ?_
    have := Complex.abs_im_le_norm ((s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I)
    refine le_trans (le_of_eq ?_) this
    cases left <;> simp [Chain.i0Sign, abs_of_pos hη]
  exact (integrable_wilsonCutoff ha).ofReal.bdd_mul (measurable_wardKernel left η).aestronglyMeasurable
    (ae_of_all _ hle)

/-- **[P4.h12.b.p6]** The cutoff against one pole has a limit, `± iπ`. -/
theorem tendsto_wardKernel_cutoff (left : Bool) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun η : ℝ => ∫ s : ℝ, wardKernel left η s * (wilsonCutoff a s : ℂ)) (𝓝[>] 0)
      (𝓝 ((Chain.i0Sign left : ℂ) * (Complex.I * Real.pi))) := by
  have h0 : wilsonCutoff a 0 = 1 := wilsonCutoff_eq_one ha (by simp [ha.le])
  have hol : ∀ t : ℝ, |t| < a → ‖((wilsonCutoff a t : ℝ) : ℂ) - ((wilsonCutoff a 0 : ℝ) : ℂ)‖ ≤ 0 * |t| ^ (1 : ℝ) := by
    intro t ht
    rw [h0, wilsonCutoff_eq_one ha ht.le]
    simp
  have hz : (∫ s : ℝ, (((wilsonCutoff a s : ℝ) : ℂ) - ((wilsonCutoff a 0 : ℝ) : ℂ) * (wilsonCutoff a s : ℂ)) / (s : ℂ)) = 0 := by
    simp [h0]
  have hi : Integrable fun s : ℝ => (wilsonCutoff a s : ℂ) := (integrable_wilsonCutoff ha).ofReal
  cases left
  · have h := tendsto_integral_wilsonPole_conj (f := fun s : ℝ => (wilsonCutoff a s : ℂ)) hi ha one_pos hol
    rw [hz, h0] at h
    have e : (0 : ℂ) - Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) =
        (Chain.i0Sign false : ℂ) * (Complex.I * Real.pi) := by simp [Chain.i0Sign]
    rw [e] at h
    refine h.congr fun η => integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [wardKernel, Chain.i0Sign, Bool.false_eq_true, ite_false]
    rw [div_eq_mul_inv, mul_comm]
    congr 2
    push_cast
    ring
  · have h := tendsto_integral_wilsonPole (f := fun s : ℝ => (wilsonCutoff a s : ℂ)) hi ha one_pos hol
    rw [hz, h0] at h
    have e : (0 : ℂ) + Complex.I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) =
        (Chain.i0Sign true : ℂ) * (Complex.I * Real.pi) := by simp [Chain.i0Sign]
    rw [e] at h
    refine h.congr fun η => integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [wardKernel, Chain.i0Sign, ite_true, one_mul]
    rw [div_eq_mul_inv, mul_comm]

variable {Y : Type*} [MeasurableSpace Y]

/-- **[P4.h12.b.d0]** The numerator minus its values on the two pole lines, with the cutoff [P4.h8.w1]:
`F(s,t) − F(s,0) χ(t) − F(0,t) χ(s) + F(0,0) χ(s) χ(t)`. It vanishes on both pole lines near the corner. -/
noncomputable def twoPoleRem (a : ℝ) (F : Y → ℝ → ℝ → ℂ) (y : Y) (s t : ℝ) : ℂ :=
  F y s t - F y s 0 * (wilsonCutoff a t : ℂ) - F y 0 t * (wilsonCutoff a s : ℂ) +
    F y 0 0 * ((wilsonCutoff a s : ℂ) * (wilsonCutoff a t : ℂ))

/-- **[P4.h12.b.d1] Regular numerator for two poles:** the value at the corner `s = t = 0` is integrable in the other
variables, and the subtracted numerators on each pole line and in the plane are integrable against `1/s`, `1/t` and `1/(s t)`.
For one pole this is what [H3] `holder_gluon` gives ([P4.h8.w.d]); for two poles see B161. -/
structure TwoPoleRegular (a : ℝ) (μ : Measure Y) (F : Y → ℝ → ℝ → ℂ) : Prop where
  corner : Integrable (fun y => F y 0 0) μ
  line₁ : Integrable (fun q : Y × ℝ => (F q.1 q.2 0 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ)) / (q.2 : ℂ)) (μ.prod volume)
  line₂ : Integrable (fun q : Y × ℝ => (F q.1 0 q.2 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ)) / (q.2 : ℂ)) (μ.prod volume)
  plane : Integrable (fun q : Y × ℝ × ℝ => twoPoleRem a F q.1 q.2.1 q.2.2 / ((q.2.1 : ℂ) * (q.2.2 : ℂ)))
    (μ.prod (volume.prod volume))

/-- **[P4.h12.b.p7]** One subtracted pole: integrable at each `η`, and convergent. -/
theorem tendsto_linePole {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℂ} {s : X → ℝ} (hs : Measurable s)
    (h0 : ∀ᵐ x ∂ν, s x ≠ 0) (hg : Integrable (fun x => g x / (s x : ℂ)) ν) (σ : Bool) :
    (∀ η, Integrable (fun x => wardKernel σ η (s x) * g x) ν) ∧
      Tendsto (fun η : ℝ => ∫ x, wardKernel σ η (s x) * g x ∂ν) (𝓝[>] 0) (𝓝 (∫ x, g x / (s x : ℂ) ∂ν)) := by
  have hm : ∀ η, AEStronglyMeasurable (fun x => wardKernel σ η (s x) * (s x : ℂ)) ν := fun η =>
    (((measurable_wardKernel σ η).comp hs).mul (Complex.measurable_ofReal.comp hs)).aestronglyMeasurable
  have he : ∀ η, (fun x => wardKernel σ η (s x) * (s x : ℂ) * (g x / (s x : ℂ))) =ᵐ[ν]
      fun x => wardKernel σ η (s x) * g x := fun η => by
    filter_upwards [h0] with x hx
    have : (s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    field_simp
  refine ⟨fun η => ?_, ?_⟩
  · exact (hg.bdd_mul (hm η) (ae_of_all _ fun x => norm_wardKernel_mul_le σ η (s x))).congr (he η)
  · refine (tendsto_integral_unit_mul hg hm (fun η x => norm_wardKernel_mul_le σ η (s x)) ?_).congr
      fun η => integral_congr_ae (he η)
    filter_upwards [h0] with x hx
    exact tendsto_wardKernel_mul σ hx

/-- **[P4.h12.b.p8]** Two subtracted poles: integrable at each `η`, and convergent. -/
theorem tendsto_planePole {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℂ} {s t : X → ℝ} (hs : Measurable s)
    (ht : Measurable t) (h0 : ∀ᵐ x ∂ν, s x ≠ 0) (h0' : ∀ᵐ x ∂ν, t x ≠ 0)
    (hg : Integrable (fun x => g x / ((s x : ℂ) * (t x : ℂ))) ν) (σ τ : Bool) :
    (∀ η, Integrable (fun x => wardKernel σ η (s x) * wardKernel τ η (t x) * g x) ν) ∧
      Tendsto (fun η : ℝ => ∫ x, wardKernel σ η (s x) * wardKernel τ η (t x) * g x ∂ν) (𝓝[>] 0)
        (𝓝 (∫ x, g x / ((s x : ℂ) * (t x : ℂ)) ∂ν)) := by
  have hb : ∀ η x, ‖wardKernel σ η (s x) * (s x : ℂ) * (wardKernel τ η (t x) * (t x : ℂ))‖ ≤ 1 := fun η x => by
    rw [norm_mul]
    exact mul_le_one₀ (norm_wardKernel_mul_le _ _ _) (norm_nonneg _) (norm_wardKernel_mul_le _ _ _)
  have hm : ∀ η, AEStronglyMeasurable
      (fun x => wardKernel σ η (s x) * (s x : ℂ) * (wardKernel τ η (t x) * (t x : ℂ))) ν := fun η =>
    ((((measurable_wardKernel σ η).comp hs).mul (Complex.measurable_ofReal.comp hs)).mul
      (((measurable_wardKernel τ η).comp ht).mul (Complex.measurable_ofReal.comp ht))).aestronglyMeasurable
  have he : ∀ η, (fun x => wardKernel σ η (s x) * (s x : ℂ) * (wardKernel τ η (t x) * (t x : ℂ)) *
      (g x / ((s x : ℂ) * (t x : ℂ)))) =ᵐ[ν] fun x => wardKernel σ η (s x) * wardKernel τ η (t x) * g x := fun η => by
    filter_upwards [h0, h0'] with x hx hx'
    have h1 : (s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    have h2 : (t x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx'
    field_simp
  refine ⟨fun η => (hg.bdd_mul (hm η) (ae_of_all _ (hb η))).congr (he η), ?_⟩
  refine (tendsto_integral_unit_mul hg hm hb ?_).congr fun η => integral_congr_ae (he η)
  filter_upwards [h0, h0'] with x hx hx'
  simpa using (tendsto_wardKernel_mul σ hx).mul (tendsto_wardKernel_mul τ hx')

/-- **[P4.h12.b.p9]** The order of the two pole variables: `(y, s, t) ↦ ((y, t), s)` preserves the measure. -/
theorem measurePreserving_poleSwap (μ : Measure Y) [SFinite μ] :
    MeasurePreserving (fun q : Y × ℝ × ℝ => ((q.1, q.2.2), q.2.1)) (μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      ((μ.prod volume).prod volume) :=
  (measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure ℝ)).symm.comp
    ((MeasurePreserving.id μ).prod Measure.measurePreserving_swap)

/-- **[P4.h12.b.1] The two-variable Wilson pole limit.** For a regular numerator [P4.h12.b.d1], the integral against the two
poles [P4.h8.w.d14], each with its own side of the cut, is integrable at every `η > 0` and has the limit
`∫ F̃/(s t) + iπσ₂ ∫ F̃(s,0)/s + iπσ₁ ∫ F̃(0,t)/t + (iπ)² σ₁σ₂ ∫ F(0,0)` as `η → 0⁺`, `F̃` the subtracted numerators. -/
theorem tendsto_integral_twoPole {μ : Measure Y} [SFinite μ] {a : ℝ} (ha : 0 < a) {F : Y → ℝ → ℝ → ℂ}
    (hF : TwoPoleRegular a μ F) (σ τ : Bool) :
    Tendsto (fun η : ℝ => ∫ q : Y × ℝ × ℝ, wardKernel σ η q.2.1 * wardKernel τ η q.2.2 * F q.1 q.2.1 q.2.2
        ∂(μ.prod (volume.prod volume))) (𝓝[>] 0)
      (𝓝 ((∫ q : Y × ℝ × ℝ, twoPoleRem a F q.1 q.2.1 q.2.2 / ((q.2.1 : ℂ) * (q.2.2 : ℂ)) ∂(μ.prod (volume.prod volume))) +
        (∫ q : Y × ℝ, (F q.1 q.2 0 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ)) / (q.2 : ℂ) ∂(μ.prod volume)) *
          ((Chain.i0Sign τ : ℂ) * (Complex.I * Real.pi)) +
        (∫ q : Y × ℝ, (F q.1 0 q.2 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ)) / (q.2 : ℂ) ∂(μ.prod volume)) *
          ((Chain.i0Sign σ : ℂ) * (Complex.I * Real.pi)) +
        (∫ y, F y 0 0 ∂μ) * (((Chain.i0Sign σ : ℂ) * (Complex.I * Real.pi)) *
          ((Chain.i0Sign τ : ℂ) * (Complex.I * Real.pi))))) := by
  have hne : ∀ᵐ s : ℝ, s ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) 0)
  have n1 : ∀ᵐ q ∂(μ.prod (volume : Measure ℝ)), q.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae hne
  have n2 : ∀ᵐ q ∂(μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))), q.2.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hne)
  have n3 : ∀ᵐ q ∂(μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))), q.2.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hne)
  obtain ⟨i0, l0⟩ := tendsto_planePole (g := fun q : Y × ℝ × ℝ => twoPoleRem a F q.1 q.2.1 q.2.2)
    (s := fun q => q.2.1) (t := fun q => q.2.2) (by fun_prop) (by fun_prop) n2 n3 hF.plane σ τ
  obtain ⟨i1, l1⟩ := tendsto_linePole (g := fun q : Y × ℝ => F q.1 q.2 0 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ))
    (s := fun q => q.2) (by fun_prop) n1 hF.line₁ σ
  obtain ⟨i2, l2⟩ := tendsto_linePole (g := fun q : Y × ℝ => F q.1 0 q.2 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ))
    (s := fun q => q.2) (by fun_prop) n1 hF.line₂ τ
  have c1 := tendsto_wardKernel_cutoff σ ha
  have c2 := tendsto_wardKernel_cutoff τ ha
  refine (((l0.add (l1.mul c2)).add (l2.mul c1)).add ((tendsto_const_nhds (x := ∫ y, F y 0 0 ∂μ)).mul (c1.mul c2))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have k1 := integrable_wardKernel_cutoff σ ha hη
  have k2 := integrable_wardKernel_cutoff τ ha hη
  have pa := (measurePreserving_prodAssoc μ (volume : Measure ℝ) (volume : Measure ℝ)).symm
  have ps := measurePreserving_poleSwap μ
  have P1 := (i1 η).mul_prod k2
  have P2 := (i2 η).mul_prod k1
  have P3 := hF.corner.mul_prod (k1.mul_prod k2)
  have Q1 : Integrable (fun q : Y × ℝ × ℝ => wardKernel σ η q.2.1 * (F q.1 q.2.1 0 - F q.1 0 0 * (wilsonCutoff a q.2.1 : ℂ)) *
      (wardKernel τ η q.2.2 * (wilsonCutoff a q.2.2 : ℂ))) (μ.prod (volume.prod volume)) := pa.integrable_comp_of_integrable P1
  have Q2 : Integrable (fun q : Y × ℝ × ℝ => wardKernel τ η q.2.2 * (F q.1 0 q.2.2 - F q.1 0 0 * (wilsonCutoff a q.2.2 : ℂ)) *
      (wardKernel σ η q.2.1 * (wilsonCutoff a q.2.1 : ℂ))) (μ.prod (volume.prod volume)) := ps.integrable_comp_of_integrable P2
  have e1 : (∫ q : Y × ℝ × ℝ, wardKernel σ η q.2.1 * (F q.1 q.2.1 0 - F q.1 0 0 * (wilsonCutoff a q.2.1 : ℂ)) *
      (wardKernel τ η q.2.2 * (wilsonCutoff a q.2.2 : ℂ)) ∂(μ.prod (volume.prod volume))) =
      (∫ q : Y × ℝ, wardKernel σ η q.2 * (F q.1 q.2 0 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ)) ∂(μ.prod volume)) *
        ∫ s : ℝ, wardKernel τ η s * (wilsonCutoff a s : ℂ) := by
    rw [← integral_prod_mul, ← pa.map_eq, integral_map pa.measurable.aemeasurable (by rw [pa.map_eq]; exact P1.1)]
    rfl
  have e2 : (∫ q : Y × ℝ × ℝ, wardKernel τ η q.2.2 * (F q.1 0 q.2.2 - F q.1 0 0 * (wilsonCutoff a q.2.2 : ℂ)) *
      (wardKernel σ η q.2.1 * (wilsonCutoff a q.2.1 : ℂ)) ∂(μ.prod (volume.prod volume))) =
      (∫ q : Y × ℝ, wardKernel τ η q.2 * (F q.1 0 q.2 - F q.1 0 0 * (wilsonCutoff a q.2 : ℂ)) ∂(μ.prod volume)) *
        ∫ s : ℝ, wardKernel σ η s * (wilsonCutoff a s : ℂ) := by
    rw [← integral_prod_mul, ← ps.map_eq, integral_map ps.measurable.aemeasurable (by rw [ps.map_eq]; exact P2.1)]
  have e3 : (∫ q : Y × ℝ × ℝ, F q.1 0 0 * (wardKernel σ η q.2.1 * (wilsonCutoff a q.2.1 : ℂ) *
      (wardKernel τ η q.2.2 * (wilsonCutoff a q.2.2 : ℂ))) ∂(μ.prod (volume.prod volume))) =
      (∫ y, F y 0 0 ∂μ) * ((∫ s : ℝ, wardKernel σ η s * (wilsonCutoff a s : ℂ)) *
        ∫ s : ℝ, wardKernel τ η s * (wilsonCutoff a s : ℂ)) := by
    rw [← integral_prod_mul, ← integral_prod_mul]
  rw [← e1, ← e2, ← e3]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (integral_add (i0 η) Q1).symm rfl) rfl).trans ?_
  refine (congrArg₂ (· + ·) (integral_add ((i0 η).add Q1) Q2).symm rfl).trans ?_
  refine (integral_add (((i0 η).add Q1).add Q2) P3).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [twoPoleRem, Pi.add_apply, Function.comp_apply]
  ring

/-- **[P4.h12.b.2]** Two poles at a rescaled regulator with a constant factor: the `limUnder` of the region term is the constant
times the `limUnder` of the PDF side. The struck quark has `η/(2q̂⁻)` where the Wilson line has `η` ([P4.h8.w.h49]). -/
theorem limUnder_twoPole {μ : Measure Y} [SFinite μ] {a : ℝ} (ha : 0 < a) {F : Y → ℝ → ℝ → ℂ}
    (hF : TwoPoleRegular a μ F) (σ τ : Bool) (c : ℂ) {r : ℝ} (hr : 0 < r) {V : ℝ → ℂ}
    (hV : ∀ η : ℝ, 0 < η → V η = c * ∫ q : Y × ℝ × ℝ,
      wardKernel σ (η / r) q.2.1 * wardKernel τ (η / r) q.2.2 * F q.1 q.2.1 q.2.2 ∂(μ.prod (volume.prod volume))) :
    limUnder (𝓝[>] (0 : ℝ)) V = c * limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => ∫ q : Y × ℝ × ℝ,
      wardKernel σ η q.2.1 * wardKernel τ η q.2.2 * F q.1 q.2.1 q.2.2 ∂(μ.prod (volume.prod volume)) := by
  have hl := tendsto_integral_twoPole ha hF σ τ
  have hs : Tendsto (fun η : ℝ => η / r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ => η / r) (𝓝 0) (𝓝 (0 / r)) := tendsto_id.div_const r
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact div_pos hη hr
  have h2 := ((hl.comp hs).const_mul c).congr' (f₂ := V) (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hV η hη).symm)
  rw [h2.limUnder_eq, hl.limUnder_eq]

/-- **[P4.h12.b.p10]** From the plus momenta `(l₁, l₂)` of two gluons to the pole variables `(l₁ + l₂, l₂)` of one side. -/
theorem measurePreserving_poleShear (μ : Measure Y) [SFinite μ] :
    MeasurePreserving (fun q : Y × ℝ × ℝ => (q.1, q.2.1 + q.2.2, q.2.2)) (μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      (μ.prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h : MeasurePreserving (fun z : ℝ × ℝ => (z.1 + z.2, z.2)) ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have h1 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).comp
      ((measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)).comp
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
    convert h1 using 1
    funext z
    simp [add_comm]
  exact (MeasurePreserving.id μ).prod h

/-- **[P4.h12.b.p11]** The two poles of one side in the plus momenta of the gluons: `1/((l₁ + l₂ ∓ iη)(l₂ ∓ iη))`. -/
theorem integral_twoPole_shear (μ : Measure Y) [SFinite μ] (F : Y → ℝ → ℝ → ℂ) (σ τ : Bool) (η : ℝ) :
    (∫ q : Y × ℝ × ℝ, wardKernel σ η (q.2.1 + q.2.2) * wardKernel τ η q.2.2 * F q.1 (q.2.1 + q.2.2) q.2.2
        ∂(μ.prod (volume.prod volume))) =
      ∫ q : Y × ℝ × ℝ, wardKernel σ η q.2.1 * wardKernel τ η q.2.2 * F q.1 q.2.1 q.2.2 ∂(μ.prod (volume.prod volume)) := by
  have hinj : MeasurableEmbedding (fun q : Y × ℝ × ℝ => (q.1, q.2.1 + q.2.2, q.2.2)) :=
    (MeasurableEquiv.mk ⟨fun q : Y × ℝ × ℝ => (q.1, q.2.1 + q.2.2, q.2.2), fun q => (q.1, q.2.1 - q.2.2, q.2.2),
      fun q => by simp, fun q => by simp⟩ (by simp only [Equiv.coe_fn_mk]; fun_prop)
      (by simp only [Equiv.coe_fn_symm_mk]; fun_prop)).measurableEmbedding
  exact (measurePreserving_poleShear μ).integral_comp hinj
    fun q : Y × ℝ × ℝ => wardKernel σ η q.2.1 * wardKernel τ η q.2.2 * F q.1 q.2.1 q.2.2

end OrderTwo

end DISFact
