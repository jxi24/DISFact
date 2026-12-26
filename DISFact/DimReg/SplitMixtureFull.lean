import DISFact.DimReg.SplitMixture

/-!
# [P4.h11.c3.e3]–[P4.h11.c3.e5] Lemma E: the continued transverse integral of a mixture

For `|Im μ(ω)| ≥ η > 0` and all moments `∫ |a| |μ|^N` finite, the split continuation [P0.d38] of
`(v, ρ) ↦ ∫ a(ω)/(‖v + q‖² + ρ² + μ(ω)) dω` is `π^{s/2} Γ(1 − s/2) ∫ a(ω) μ(ω)^{s/2−1} dω`, at every
`s ∉ {2, 4, 6, …}`: the regulated integral commutes with the `ω`-integral, also where the raw double
integral diverges (`s = 2 − 2ε`, `Re ε < 0`). With one factor linear in `v + q` the value is `0`.
Finite sums of such terms, and the two-denominator form of the one-loop ladder, follow by linearity.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {a μ : Ω → ℂ} {η : ℝ} {r : ℕ}

/-- **[P4.h11.c3.e3.d1] The mixture as an integrand** `∫ a(ω)/(‖v + q‖² + ρ² + μ(ω)) dω`. -/
noncomputable def mixIntegrand (r : ℕ) (ν : Measure Ω) (a μ : Ω → ℂ)
    (q : EuclideanSpace ℝ (Fin r)) :
    DRIntegrand r :=
  fun v ρ => ∫ ω, a ω / (((‖v + q‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + μ ω) ∂ν

/-- **[P4.h11.c3.e4.d1] The mixture with a numerator linear in `v + q`:**
`⟨e, v + q⟩ ∫ a(ω)/(‖v + q‖² + ρ² + μ(ω)) dω`. -/
noncomputable def mixIntegrandLin (r : ℕ) (ν : Measure Ω) (a μ : Ω → ℂ)
    (q e : EuclideanSpace ℝ (Fin r)) : DRIntegrand r :=
  fun v ρ => ((inner ℝ e (v + q) : ℝ) : ℂ) * mixIntegrand r ν a μ q v ρ

/-- **[P4.h11.c3.e3.h1]** A regulated value known off a discrete set holds at every point where the
right side is analytic (normal form [P0.S9b]). -/
theorem splitDR_eq_of_analyticAt {f : DRIntegrand r} {G : ℂ → ℂ}
    (h : splitDR r f =ᶠ[codiscrete ℂ] G) {s : ℂ} (hG : AnalyticAt ℂ G s) :
    splitDR r f s = G s :=
  (((meromorphicNFOn_splitDR r f (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hG.meromorphicNFAt).mp (mem_codiscrete_iff_forall_mem_nhdsNE.mp h s)).eq_of_nhds

/-- **[P4.h11.c3.e3.d2]** Prefactor of the transverse continuation,
`π^{(s−r)/2} Γ(1 − (s−r)/2)`. -/
noncomputable def mixPrefactor (r : ℕ) (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (1 - (s - r) / 2)

/-- **[P4.h11.c3.e3.h2]** The prefactor is meromorphic. -/
theorem meromorphicOn_mixPrefactor (r : ℕ) : MeromorphicOn (mixPrefactor r) univ := fun s hs =>
  (meromorphicOn_pi_cpow r s hs).mul ((Meromorphic.Gamma _).comp_analyticAt (by fun_prop))

/-- **[P4.h11.c3.e3.h3]** Integrability of `(1 + ‖v + q‖²)^{−t}` for `2t > r`. -/
theorem integrable_one_add_sq_rpow (hr : 1 ≤ r) (q : EuclideanSpace ℝ (Fin r)) {t : ℝ}
    (ht : (r : ℝ) < 2 * t) :
    Integrable fun v : EuclideanSpace ℝ (Fin r) => (1 + ‖v + q‖ ^ 2) ^ (-t) := by
  refine (integral_translatedIsotropic hr q one_mem_slitPlane (c := (t : ℂ))
    (by simpa using ht)).1.norm.congr (Eventually.of_forall fun v => ?_)
  have e : (‖v + q‖ : ℂ) ^ 2 + 1 = ((1 + ‖v + q‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [e]
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, ofReal_re]

namespace MixedMass

/-- **[P4.h11.c3.e3.h4]** Every transverse profile of the mixture is admissible. -/
theorem nonempty_admissible (h : MixedMass ν a μ η) (q v : EuclideanSpace ℝ (Fin r)) :
    Nonempty (RadialAdmissible (mixIntegrand r ν a μ q v)) :=
  ⟨(h.exists_radialAdmissible (‖v + q‖ ^ 2)).choose⟩

/-- **[P4.h11.c3.e3.h5] Transverse continuation of the mixture** at each parallel point. -/
theorem transverseDR_mixIntegrand [SFinite ν] (h : MixedMass ν a μ η)
    (q v : EuclideanSpace ℝ (Fin r)) {s : ℂ} (hs : s - (r : ℂ) ∉ propagatorPoles 0 1) :
    transverseDR s r (mixIntegrand r ν a μ q) v =
      mixPrefactor r s * mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2) := by
  have := h.sphereArea_mul_radialDRAny_mixProfile (‖v + q‖ ^ 2) hs
  rw [neg_sub]
  exact this

/-- **[P4.h11.c3.e3.h6]** The ball integral with a continuous weight is entire in the exponent. -/
theorem differentiable_ball (h : MixedMass ν a μ η) (q : EuclideanSpace ℝ (Fin r))
    {k : EuclideanSpace ℝ (Fin r) → ℂ} (hk : Continuous k) (R : ℝ) :
    Differentiable ℂ fun w : ℂ =>
      ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R,
        k v * mixPower ν a μ w (‖v + q‖ ^ 2) := by
  intro w₀
  obtain ⟨K, hK⟩ := (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin r)) R).exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨g, hg, hb⟩ := h.exists_dominating w₀ ((|R| + ‖q‖) ^ 2)
  have hX : Continuous fun v : EuclideanSpace ℝ (Fin r) => ‖v + q‖ ^ 2 := by fun_prop
  refine differentiableAt_integral_of_holo one_pos (bound := fun _ => K * ∫ ω, g ω ∂ν)
    (integrableOn_const measure_ball_lt_top.ne) (fun w _ => ?_) ?_ ?_
  · exact (hk.mul ((h.continuous_mixPower w).comp hX)).aestronglyMeasurable
  · exact Eventually.of_forall fun v =>
      ((h.differentiable_mixPower (‖v + q‖ ^ 2)).const_mul (k v)).differentiableOn
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv w hw
    have h1 := hK v (Metric.ball_subset_closedBall hv)
    rw [Metric.mem_ball, dist_zero_right] at hv
    have h2 : ‖v + q‖ ≤ |R| + ‖q‖ := (norm_add_le v q).trans (by linarith [le_abs_self R])
    have h3 : ‖mixPower ν a μ w (‖v + q‖ ^ 2)‖ ≤ ∫ ω, g ω ∂ν :=
      norm_integral_le_of_norm_le hg (Eventually.of_forall (hb w hw _ (by
        rw [abs_of_nonneg (by positivity)]; gcongr)))
    rw [norm_mul]
    exact mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)

/-- **[P4.h11.c3.e3.h7] Stable radius with a continuous weight:** if the full parallel integral of
`k(v) ∫ a (‖v + q‖² + μ)^{(s−r)/2−1}` converges to a meromorphic `F(s)` on `Re s < σ`, the
regulated value of `k(v) ∫ a/(‖v + q‖² + ρ² + μ)` is `π^{(s−r)/2} Γ(1 − (s−r)/2) F(s)`. -/
theorem splitDR_weighted [SFinite ν] (h : MixedMass ν a μ η) (q : EuclideanSpace ℝ (Fin r))
    {k : EuclideanSpace ℝ (Fin r) → ℂ} (hk : Continuous k) {F : ℂ → ℂ}
    (hF : MeromorphicOn F univ) (σ : ℝ)
    (hfull : ∀ s : ℂ, s.re < σ →
      Integrable (fun v => k v * mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2)) ∧
        ∫ v, k v * mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2) = F s) :
    SplitGood r (fun v ρ => k v * mixIntegrand r ν a μ q v ρ) ∧
      splitDR r (fun v ρ => k v * mixIntegrand r ν a μ q v ρ) =ᶠ[codiscrete ℂ]
        fun s => mixPrefactor r s * F s := by
  have hX : Continuous fun v : EuclideanSpace ℝ (Fin r) => ‖v + q‖ ^ 2 := by fun_prop
  have key := splitDR_of_ball_full (f := fun v ρ => k v * mixIntegrand r ν a μ q v ρ)
    (meromorphicOn_mixPrefactor r)
    (g := fun s v => k v * mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2)) hF σ ?_ ?_ ?_ ?_
  · refine ⟨⟨⟨1, key.1⟩, fun v => ?_⟩, key.2⟩
    obtain ⟨B⟩ := nonempty_radialAdmissible_zero
    obtain ⟨A⟩ := h.nonempty_admissible q v
    exact ⟨(B.addSmul A (k v)).congr fun ρ _ => by ring⟩
  · filter_upwards [eventually_sub_not_mem_propagatorPoles 0 1 r] with s hs v
    have h1 := h.transverseDR_mixIntegrand q v hs
    unfold transverseDR at h1 ⊢
    rw [radialDRAny_const_mul (h.nonempty_admissible q v), mul_left_comm, h1]
    ring
  · exact fun R _ => (h.differentiable_ball q hk R).comp
      (f := fun s : ℂ => -(1 - (s - r) / 2)) (by fun_prop)
  · exact fun R _ s =>
      ((hk.mul ((h.continuous_mixPower _).comp hX)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall
  · have hmem : leftHalf σ ∈ codiscreteWithin (leftHalf σ) := by simp
    filter_upwards [hmem] with s hs
    exact hfull s hs

/-- **[P4.h11.c3.e3.h8]** The full parallel integral of the mixture for `Re s < 2`. -/
theorem full_integral [SFinite ν] (h : MixedMass ν a μ η) (hr : 1 ≤ r)
    (q : EuclideanSpace ℝ (Fin r)) {s : ℂ} (hs : s.re < 2) :
    Integrable (fun v : EuclideanSpace ℝ (Fin r) =>
        1 * mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2)) ∧
      ∫ v : EuclideanSpace ℝ (Fin r), 1 * mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2) =
        sphereArea r * (Gamma ((r : ℂ) / 2) * Gamma (1 - s / 2) / (2 * Gamma (1 - (s - r) / 2))) *
          mixPower ν a μ (s / 2 - 1) 0 := by
  have hc : (r : ℝ) < 2 * (1 - (s - r) / 2 : ℂ).re := by
    simp only [sub_re, div_ofNat_re, natCast_re, one_re]; linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨h1, h2⟩ := h.integral_mixPower (m := (volume : Measure (EuclideanSpace ℝ (Fin r))))
    (X := fun v => ‖v + q‖ ^ 2) (by fun_prop) (fun v => by positivity) (k := fun _ => 1)
    aestronglyMeasurable_const (c := 1 - (s - r) / 2) (by linarith)
    (by simpa using integrable_one_add_sq_rpow hr q hc)
  refine ⟨h1, h2.trans ?_⟩
  rw [mixPower, ← integral_const_mul]
  congr 1; funext ω
  simp only [one_mul, ofReal_pow]
  rw [(integral_translatedIsotropic hr q (h.mem_slitPlane ω) hc).2, propagatorClosedFormC,
    show (r : ℂ) / 2 - (1 - (s - r) / 2) = s / 2 - 1 by ring,
    show (1 : ℂ) - (s - r) / 2 - r / 2 = 1 - s / 2 by ring, ofReal_zero, zero_add]
  ring

/-- **[P4.h11.c3.e3.h9]** The mixture is a good integrand, with its value off a discrete set. -/
theorem splitGood_mixIntegrand [SFinite ν] (h : MixedMass ν a μ η) (hr : 1 ≤ r)
    (q : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (mixIntegrand r ν a μ q) ∧
      splitDR r (mixIntegrand r ν a μ q) =ᶠ[codiscrete ℂ] fun s =>
        (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * ∫ ω, a ω * μ ω ^ (s / 2 - 1) ∂ν := by
  have hF : MeromorphicOn (fun s : ℂ => sphereArea r *
      (Gamma ((r : ℂ) / 2) * Gamma (1 - s / 2) / (2 * Gamma (1 - (s - r) / 2))) *
        mixPower ν a μ (s / 2 - 1) 0) univ := fun s _ => by
    have h1 : MeromorphicAt (fun s : ℂ => Gamma (1 - s / 2)) s :=
      (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
    have h2 : MeromorphicAt (fun s : ℂ => Gamma (1 - (s - r) / 2)) s :=
      (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
    have h3 : MeromorphicAt (fun s : ℂ => mixPower ν a μ (s / 2 - 1) 0) s :=
      (h.analyticAt_mixPower_comp 0 (by fun_prop)).meromorphicAt
    exact ((MeromorphicAt.const _ s).mul (((MeromorphicAt.const _ s).mul h1).div
      ((MeromorphicAt.const _ s).mul h2))).mul h3
  have key := h.splitDR_weighted q (k := fun _ => 1) continuous_const hF 2
    fun s hs => h.full_integral hr q hs
  have e : (fun v ρ => 1 * mixIntegrand r ν a μ q v ρ) = mixIntegrand r ν a μ q := by
    funext v ρ; rw [one_mul]
  rw [e] at key
  refine ⟨key.1, ?_⟩
  filter_upwards [key.2, gamma_ne_zero_codiscrete_shift (-r) 1] with s hs hg
  have hG : Gamma (1 - (s - r) / 2) ≠ 0 := by
    rw [show (1 : ℂ) - (s - r) / 2 = 1 - (s + -r) / 2 by ring]; exact hg.2
  have hr2 := gamma_half_natCast_ne_zero hr
  have eP : mixPower ν a μ (s / 2 - 1) 0 = ∫ ω, a ω * μ ω ^ (s / 2 - 1) ∂ν := by simp [mixPower]
  rw [hs, eP, mixPrefactor, sphereArea, pi_cpow_split s r]
  generalize Gamma (1 - (s - r) / 2) = G at *
  field_simp

/-- **[P4.h11.c3.e3.h10]** The closed form is analytic off `s = 2, 4, 6, …`. -/
theorem analyticAt_closed (h : MixedMass ν a μ η) {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 + 2 * n) :
    AnalyticAt ℂ (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) *
      ∫ ω, a ω * μ ω ^ (s / 2 - 1) ∂ν) s := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have h2 : AnalyticAt ℂ (fun s : ℂ => Gamma (1 - s / 2)) s :=
    analyticAt_Gamma_comp (by fun_prop) (Gamma_ne_zero fun n hn =>
      hs n (by linear_combination -2 * hn))
  have h3 := h.analyticAt_mixPower_comp 0 (w := fun s : ℂ => s / 2 - 1) (s := s) (by fun_prop)
  simp only [mixPower, ofReal_zero, zero_add] at h3
  exact (h1.mul h2).mul h3

/-- **[P4.h11.c3.e3] Lemma E: the continued transverse integral commutes with the mixture.** Let
`|Im μ(ω)| ≥ η > 0` and let all moments `∫ |a| |μ|^N` be finite. For `r ≥ 1` parallel dimensions,
every translation `q` and every `s ∉ {2, 4, 6, …}`, the regulated value of
`∫ a(ω)/(‖v + q‖² + ρ² + μ(ω)) dω` is `π^{s/2} Γ(1 − s/2) ∫ a(ω) μ(ω)^{s/2−1} dω`. -/
theorem splitDR_mixIntegrand [SFinite ν] (h : MixedMass ν a μ η) (hr : 1 ≤ r)
    (q : EuclideanSpace ℝ (Fin r)) {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 + 2 * n) :
    splitDR r (mixIntegrand r ν a μ q) s =
      (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * ∫ ω, a ω * μ ω ^ (s / 2 - 1) ∂ν :=
  splitDR_eq_of_analyticAt (h.splitGood_mixIntegrand hr q).2 (h.analyticAt_closed hs)

/-- **[P4.h11.c3.e4.h1]** The full parallel integral with a linear numerator vanishes for
`Re s < 1`. -/
theorem full_integral_lin [SFinite ν] (h : MixedMass ν a μ η) (hr : 1 ≤ r)
    (q e : EuclideanSpace ℝ (Fin r)) {s : ℂ} (hs : s.re < 1) :
    Integrable (fun v : EuclideanSpace ℝ (Fin r) => ((inner ℝ e (v + q) : ℝ) : ℂ) *
        mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2)) ∧
      ∫ v : EuclideanSpace ℝ (Fin r), ((inner ℝ e (v + q) : ℝ) : ℂ) *
        mixPower ν a μ (-(1 - (s - r) / 2)) (‖v + q‖ ^ 2) = 0 := by
  set c : ℂ := 1 - (s - r) / 2 with hc_def
  have hc : (r : ℝ) < 2 * (c.re - 1 / 2) := by
    simp only [c, sub_re, div_ofNat_re, natCast_re, one_re]; linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hkc : Continuous fun v : EuclideanSpace ℝ (Fin r) => ((inner ℝ e (v + q) : ℝ) : ℂ) := by
    fun_prop
  refine ⟨(h.integral_mixPower (m := (volume : Measure (EuclideanSpace ℝ (Fin r))))
    (X := fun v => ‖v + q‖ ^ 2) (by fun_prop) (fun v => by positivity)
    (k := fun v => ((inner ℝ e (v + q) : ℝ) : ℂ)) hkc.aestronglyMeasurable (c := c)
    (by linarith) ?_).1, ?_⟩
  · refine ((integrable_one_add_sq_rpow hr q hc).const_mul ‖e‖).mono' ?_
      (Eventually.of_forall fun v => ?_)
    · exact (hkc.norm.mul (Continuous.rpow_const (by fun_prop)
        fun v => Or.inl (by positivity))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity), norm_real]
      have h1 : ‖v + q‖ ≤ (1 + ‖v + q‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by linarith)
      have h2 : ‖(inner ℝ e (v + q) : ℝ)‖ ≤ ‖e‖ * (1 + ‖v + q‖ ^ 2) ^ (1 / 2 : ℝ) :=
        (norm_inner_le_norm e (v + q)).trans (by gcongr)
      calc _ ≤ ‖e‖ * (1 + ‖v + q‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖v + q‖ ^ 2) ^ (-c.re) := by gcongr
        _ = _ := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          congr 2; ring
  · set g : EuclideanSpace ℝ (Fin r) → ℂ := fun w =>
      ((inner ℝ e w : ℝ) : ℂ) * mixPower ν a μ (-c) (‖w‖ ^ 2)
    have h1 : ∫ v, g (v + q) = ∫ v, g v := integral_add_right_eq_self g q
    have h2 : ∫ v, g (-v) = ∫ v, g v := integral_neg_eq_self g volume
    have h3 : ∀ v, g (-v) = -g v := fun v => by simp [g, inner_neg_right]
    simp only [h3, integral_neg] at h2
    change ∫ v, g (v + q) = 0
    rw [h1]
    linear_combination -h2 / 2

/-- **[P4.h11.c3.e4.h2]** The mixture with a linear numerator is a good integrand of value `0`. -/
theorem splitGood_mixIntegrandLin [SFinite ν] (h : MixedMass ν a μ η) (hr : 1 ≤ r)
    (q e : EuclideanSpace ℝ (Fin r)) :
    SplitGood r (mixIntegrandLin r ν a μ q e) ∧
      splitDR r (mixIntegrandLin r ν a μ q e) =ᶠ[codiscrete ℂ] fun _ => 0 := by
  have key := h.splitDR_weighted q (k := fun v => ((inner ℝ e (v + q) : ℝ) : ℂ)) (by fun_prop)
    (F := fun _ => 0) (fun s _ => MeromorphicAt.const 0 s) 1
    fun s hs => h.full_integral_lin hr q e hs
  simp only [mul_zero] at key
  exact key

/-- **[P4.h11.c3.e4] A numerator linear in `v + q` gives `0`**, at every `s`. -/
theorem splitDR_mixIntegrandLin [SFinite ν] (h : MixedMass ν a μ η) (hr : 1 ≤ r)
    (q e : EuclideanSpace ℝ (Fin r)) (s : ℂ) : splitDR r (mixIntegrandLin r ν a μ q e) s = 0 :=
  splitDR_eq_of_analyticAt (h.splitGood_mixIntegrandLin hr q e).2 analyticAt_const

end MixedMass

end DISFact.DR
