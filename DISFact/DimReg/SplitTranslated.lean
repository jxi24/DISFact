import DISFact.DimReg.SplitLebesgue

/-!
# Chapter 2 — Dimensional regularization: translated integrands at `r ≥ 1` (P0.T)

First step towards the `r = 2` hard-loop transverse integrands (decision of the project lead,
2026-12-04, PR #28): at fixed `l^±` each propagator is translated by an external transverse
momentum. Here the transverse continuation is `A(s) (‖v + p‖² + μ)^{(s−r)/2 − c₀}`, isotropic about
`−p` rather than about the origin. The ball piece `∫_{|v|<R}` is entire in `s` up to `A`, because
the integrand is bounded on bounded sets (`μ` in the slit plane). The full `v`-integral is
translation invariant, so the UV piece is the untranslated closed form minus the ball piece.
Every radius is stable, and the value does not depend on `p` ([P0.T4]). The complex-mass tadpole
translated by `p` is the instance [P0.T5].

Products of several propagators with different translations (the general hard loop) are not
covered here: they need the Feynman-parameter form of the transverse continuation.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[P0.T1]** Uniform bound of `(X + μ)^w` for `X ∈ [0, X₁]` and `w` near `w₀`. -/
theorem exists_bound_cpow_ofReal_add {μ : ℂ} (hμ : μ ∈ slitPlane) {X₁ : ℝ} (hX₁ : 0 ≤ X₁)
    (w₀ : ℂ) :
    ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → X ≤ X₁ → ∀ w ∈ Metric.ball w₀ 1, ‖((X : ℂ) + μ) ^ w‖ ≤ C := by
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_norm_ofReal_add hμ
  set M := X₁ + ‖μ‖
  set t₁ := w₀.re - 1
  set t₂ := w₀.re + 1
  refine ⟨(m ^ t₁ + m ^ t₂ + M ^ t₁ + M ^ t₂) * Real.exp (Real.pi * (|w₀.im| + 1)),
    fun X hX hXle w hw => ?_⟩
  have hd : ‖w - w₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  have hz := norm_cpow_neg_le ((X : ℂ) + μ) (-w)
  simp only [neg_neg, neg_re, neg_im, abs_neg] at hz
  have hzlo : m ≤ ‖(X : ℂ) + μ‖ := hmle X hX
  have hzhi : ‖(X : ℂ) + μ‖ ≤ M := by
    calc ‖(X : ℂ) + μ‖ ≤ ‖(X : ℂ)‖ + ‖μ‖ := norm_add_le _ _
      _ = X + ‖μ‖ := by rw [norm_real, Real.norm_of_nonneg hX]
      _ ≤ M := by simp only [M]; linarith
  have hre : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
    rw [← sub_re]; exact abs_re_le_norm _
  have him : |w.im| ≤ |w₀.im| + 1 := by
    have : |w.im - w₀.im| ≤ ‖w - w₀‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have := abs_sub_abs_le_abs_sub w.im w₀.im
    linarith
  have h2 : ‖(X : ℂ) + μ‖ ^ w.re ≤ m ^ t₁ + m ^ t₂ + M ^ t₁ + M ^ t₂ :=
    rpow_le_of_mem_Icc hm ⟨hzlo, hzhi⟩ ⟨by
      have := abs_le.mp hre; simp only [t₁]; linarith [this.1], by
      have := abs_le.mp hre; simp only [t₂]; linarith [this.2]⟩
  have h3 : Real.exp (Real.pi * |w.im|) ≤ Real.exp (Real.pi * (|w₀.im| + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
  exact hz.trans (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))

/-- **[P0.T2a]** The translated isotropic integrand, written with a real base. -/
theorem norm_add_sq_cast {r : ℕ} (v p : EuclideanSpace ℝ (Fin r)) (μ : ℂ) :
    (‖v + p‖ : ℂ) ^ 2 + μ = ((‖v + p‖ ^ 2 : ℝ) : ℂ) + μ := by push_cast; ring

/-- **[P0.T2b]** The translated isotropic integrand is continuous in `v`. -/
theorem continuous_translatedIsotropic {r : ℕ} (p : EuclideanSpace ℝ (Fin r)) {μ : ℂ}
    (hμ : μ ∈ slitPlane) (w : ℂ) :
    Continuous fun v : EuclideanSpace ℝ (Fin r) => ((‖v + p‖ : ℂ) ^ 2 + μ) ^ w := by
  simp only [norm_add_sq_cast]
  exact ((continuous_ofReal.comp (by fun_prop)).add continuous_const).cpow continuous_const
    fun v => ofReal_add_mem_slitPlane hμ (by positivity)

/-- **[P0.T2] The ball integral of the translated integrand is entire in the exponent.** -/
theorem differentiable_ballTranslated {r : ℕ} (R : ℝ) (p : EuclideanSpace ℝ (Fin r)) {μ : ℂ}
    (hμ : μ ∈ slitPlane) :
    Differentiable ℂ fun w : ℂ =>
      ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R, ((‖v + p‖ : ℂ) ^ 2 + μ) ^ w := by
  intro w₀
  set X₁ : ℝ := (|R| + ‖p‖) ^ 2
  obtain ⟨C, hC⟩ := exists_bound_cpow_ofReal_add hμ (X₁ := X₁) (by positivity) w₀
  refine differentiableAt_integral_of_holo one_pos (bound := fun _ => C)
    (integrableOn_const measure_ball_lt_top.ne) (fun w _ => ?_) ?_ ?_
  · exact (continuous_translatedIsotropic p hμ w).aestronglyMeasurable
  · refine Eventually.of_forall fun v => fun w _ => ?_
    have hne : (‖v + p‖ : ℂ) ^ 2 + μ ≠ 0 := by
      rw [norm_add_sq_cast]
      exact slitPlane_ne_zero (ofReal_add_mem_slitPlane hμ (by positivity))
    exact (differentiableAt_id.const_cpow (Or.inl hne)).differentiableWithinAt
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with v hv w hw
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [norm_add_sq_cast]
    refine hC _ (by positivity) ?_ w hw
    have h1 : ‖v + p‖ ≤ |R| + ‖p‖ :=
      (norm_add_le v p).trans (by linarith [le_abs_self R])
    simp only [X₁]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- **[P0.T3] The full integral of the translated integrand.** For `r < 2 Re c` it converges and,
by translation invariance, equals the untranslated closed form
`Ω_r · μ^{r/2−c} Γ(r/2) Γ(c − r/2)/(2Γ(c))`. -/
theorem integral_translatedIsotropic {r : ℕ} (hr : 1 ≤ r) (p : EuclideanSpace ℝ (Fin r))
    {μ : ℂ} (hμ : μ ∈ slitPlane) {c : ℂ} (hc : (r : ℝ) < 2 * c.re) :
    Integrable (fun v : EuclideanSpace ℝ (Fin r) => ((‖v + p‖ : ℂ) ^ 2 + μ) ^ (-c)) ∧
      ∫ v : EuclideanSpace ℝ (Fin r), ((‖v + p‖ : ℂ) ^ 2 + μ) ^ (-c) =
        sphereArea r * propagatorClosedFormC (r : ℂ) c μ := by
  set g : ℝ → ℂ := fun t => ((t : ℂ) ^ 2 + μ) ^ (-c)
  have h₁ : 0 < (r : ℂ).re := by rw [natCast_re]; exact_mod_cast hr
  have h₂ : (r : ℂ).re < 2 * c.re := by rw [natCast_re]; exact hc
  have hI : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g t) (Ioi 0) :=
    integrableOn_radialC hμ h₁ h₂
  have hG : Integrable fun w : EuclideanSpace ℝ (Fin r) => g ‖w‖ := integrable_fun_norm_of hr hI
  refine ⟨hG.comp_add_right p, ?_⟩
  rw [integral_add_right_eq_self (fun w : EuclideanSpace ℝ (Fin r) => g ‖w‖) p,
    integral_fun_norm_eq r hr g, radialIntegral, radialIntegralC_eq hμ h₁ h₂]

/-- **[P0.T4] Translated isotropic integrands at `r ≥ 1`.** Suppose that off a discrete set of
`s` the transverse continuation is `A(s) (‖v + p‖² + μ)^{−c(s)}`, `c(s) = c₀ − (s − r)/2`, with `A`
meromorphic and `μ` in the slit plane. Then every radius `R ≥ 1` is stable, and the regulated
value is `A(s) Ω_r μ^{r/2 − c} Γ(r/2) Γ(c − r/2)/(2Γ(c))`, independent of `p`. -/
theorem splitDR_translated {r : ℕ} (hr : 1 ≤ r) {f : DRIntegrand r} {A : ℂ → ℂ}
    (hA : MeromorphicOn A univ) (p : EuclideanSpace ℝ (Fin r)) {μ : ℂ} (hμ : μ ∈ slitPlane)
    (c₀ : ℂ)
    (hf : ∀ᶠ s in codiscrete ℂ, ∀ v, transverseDR s r f v =
      A s * ((‖v + p‖ : ℂ) ^ 2 + μ) ^ (-(c₀ - (s - r) / 2))) :
    StableRadius r f 1 ∧ splitDR r f =ᶠ[codiscrete ℂ] fun s =>
      A s * (sphereArea r * propagatorClosedFormC (r : ℂ) (c₀ - (s - r) / 2) μ) := by
  set c : ℂ → ℂ := fun s => c₀ - (s - r) / 2 with hc_def
  set G : ℂ → EuclideanSpace ℝ (Fin r) → ℂ := fun s v => ((‖v + p‖ : ℂ) ^ 2 + μ) ^ (-c s)
  set I : ℝ → ℂ → ℂ := fun R s => ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R, G s v
  have hI : ∀ R, Differentiable ℂ (I R) := fun R =>
    (differentiable_ballTranslated R p hμ).comp (by fun_prop : Differentiable ℂ fun s => -c s)
  set Gfull : ℂ → ℂ := fun s => A s * (sphereArea r * propagatorClosedFormC (r : ℂ) (c s) μ)
  have hGfull : MeromorphicOn Gfull univ := fun s hs =>
    (hA s hs).mul ((MeromorphicAt.const _ s).mul
      (meromorphicOn_closedFormC_shift (r : ℂ) c₀ r hμ s hs))
  have hf' : ∀ᶠ s in codiscrete ℂ, transverseDR s r f = fun v => A s * G s v := by
    filter_upwards [hf] with s hs
    funext v
    rw [hs v]
  have hball : ∀ R s, transverseDR s r f = (fun v => A s * G s v) →
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R) ∧
        A s * I R s = pieceIntegral r f (Metric.ball 0 R) s := by
    intro R s hs
    refine ⟨?_, ?_⟩
    · rw [hs]
      exact (((continuous_translatedIsotropic p hμ (-c s)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set Metric.ball_subset_closedBall).const_mul (A s)
    · rw [pieceIntegral, hs, integral_const_mul]
  have hcompl : ∀ R s, s.re < 2 * c₀.re → transverseDR s r f = (fun v => A s * G s v) →
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R)ᶜ ∧
        Gfull s - A s * I R s = pieceIntegral r f (Metric.ball 0 R)ᶜ s := by
    intro R s hsre hs
    have hc : (r : ℝ) < 2 * (c s).re := by
      simp only [c, sub_re, div_re, natCast_re]
      norm_num
      linarith
    obtain ⟨hint, hval⟩ := integral_translatedIsotropic hr p hμ hc
    refine ⟨?_, ?_⟩
    · rw [hs]; exact (hint.const_mul (A s)).integrableOn
    · have hsplit := integral_add_compl (μ := volume) Metric.isOpen_ball.measurableSet
        (s := Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R) hint
      rw [pieceIntegral, hs, integral_const_mul]
      simp only [Gfull, I]
      rw [← hval, ← hsplit]
      ring
  refine splitDR_of_pieces one_pos fun R _ => ?_
  have hIRmer : MeromorphicOn (fun s => A s * I R s) univ := fun s hs =>
    (hA s hs).mul ((hI R).analyticAt s).meromorphicAt
  refine ⟨fun s => A s * I R s, fun s => Gfull s - A s * I R s,
    ⟨0, hIRmer, ?_⟩, ⟨2 * c₀.re, hGfull.sub hIRmer, ?_⟩,
    Eventually.of_forall fun s => by simp⟩
  · filter_upwards [hf'.filter_mono (codiscreteWithin_mono (subset_univ _))] with s hs
    exact hball R s hs
  · have hmem : leftHalf (2 * c₀.re) ∈ codiscreteWithin (leftHalf (2 * c₀.re)) := by simp
    filter_upwards [hf'.filter_mono (codiscreteWithin_mono (subset_univ _)), hmem] with s hs hsl
    exact hcompl R s hsl hs

/-! ### Instance: the translated complex-mass propagator -/

/-- **[P0.T5a]** At fixed `v`, the translated propagator `(‖v + p‖² + k_⊥² + μ)^{−b}` is the
radial profile `k_⊥^0 (k_⊥² + μ_v)^{−b}` with `μ_v = ‖v + p‖² + μ`. -/
theorem propagatorIntegrandC_eqOn_translated (r : ℕ) (p : EuclideanSpace ℝ (Fin r)) (μ b : ℂ)
    (v : EuclideanSpace ℝ (Fin r)) :
    EqOn (propagatorRadialC 0 b (((‖v + p‖ ^ 2 : ℝ) : ℂ) + μ)) (propagatorIntegrandC r p μ b v)
      (Ioi 0) := by
  intro ρ _
  simp only [propagatorRadialC, propagatorIntegrandC, cpow_zero, one_mul]
  push_cast; ring_nf

/-- **[P0.T5b]** Transverse continuation of the translated propagator: the `(s − r)`-dimensional
tadpole with mass `‖v + p‖² + μ`. -/
theorem transverseDR_propagatorIntegrandC_translated {r : ℕ} (p : EuclideanSpace ℝ (Fin r))
    {μ : ℂ} (hμ : μ ∈ slitPlane) (b : ℂ) {s : ℂ} (hs : s - (r : ℂ) ∉ propagatorPoles 0 b)
    (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (propagatorIntegrandC r p μ b) v =
      (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b *
        ((‖v + p‖ : ℂ) ^ 2 + μ) ^ (-(b - (s - r) / 2)) := by
  have hμv := ofReal_add_mem_slitPlane hμ (sq_nonneg ‖v + p‖)
  rw [transverseDR, ← radialDRAny_congr (propagatorIntegrandC_eqOn_translated r p μ b v),
    radialDRAny_eq (propagatorAdmissibleC 0 b hμv), radialDR_propagatorC 0 b hμv one_pos hs,
    sphereArea_mul_propagatorClosedFormC hs, tadpoleC, norm_add_sq_cast,
    show (s - r) / 2 - b = -(b - (s - r) / 2) by ring]

/-- **[P0.T5] Translated complex-mass tadpole at `r ≥ 1`.** For `μ` in the slit plane and any
translation `p ∈ ℝʳ`, `(‖v + p‖² + k_⊥² + μ)^{−b}` has stable radius 1, and off a discrete set
of `s` its regulated value is the `s`-dimensional tadpole `π^{s/2} Γ(b − s/2)/Γ(b) μ^{s/2−b}`. -/
theorem tadpoleC_parallel_translated {r : ℕ} (hr : 1 ≤ r) (p : EuclideanSpace ℝ (Fin r))
    (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    StableRadius r (propagatorIntegrandC r p μ b) 1 ∧
      (fun s => radialDimReg.integral s r (propagatorIntegrandC r p μ b)) =ᶠ[codiscrete ℂ]
        fun s => tadpoleC s b μ := by
  set A : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b
  have hA : MeromorphicOn A univ := fun s hs =>
    ((meromorphicOn_pi_cpow r s hs).mul
      ((Meromorphic.Gamma _).comp_analyticAt (by fun_prop))).div (MeromorphicAt.const _ s)
  have hf : ∀ᶠ s in codiscrete ℂ, ∀ v, transverseDR s r (propagatorIntegrandC r p μ b) v =
      A s * ((‖v + p‖ : ℂ) ^ 2 + μ) ^ (-(b - (s - r) / 2)) := by
    filter_upwards [eventually_sub_not_mem_propagatorPoles 0 b r] with s hs v
    exact transverseDR_propagatorIntegrandC_translated p hμ b hs v
  obtain ⟨hst, heq⟩ := splitDR_translated hr hA p hμ b hf
  refine ⟨hst, ?_⟩
  filter_upwards [heq, gamma_ne_zero_codiscrete_shift (-r) b] with s hs hg
  change splitDR r _ s = _
  rw [hs]
  have halg := tadpole_parallel_alg hr b μ s (by
    rw [show b - (s - r) / 2 = b - (s + -r) / 2 by ring]; exact hg.2)
  simpa using halg

end DISFact.DR
