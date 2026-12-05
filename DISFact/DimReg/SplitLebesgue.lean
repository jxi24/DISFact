import DISFact.DimReg.SplitIsotropic

/-!
# Chapter 2 — Dimensional regularization: agreement with Lebesgue on the good class (P0a.4g)

Decision of the project lead (2026-12-04, PR #28): P0a.4 `radialDimReg_eq_lebesgue` and P0b keep
their statements and stay TODO. Agreement with the Lebesgue integral is proved here for integrands
with a stable radius ([P0.d37]) whose two pieces are meromorphic on a half-plane reaching past
the integer dimension and holomorphic at it: the IR (ball) piece on `Re s > r + m − δ`, the UV
piece on `Re s < r + m + δ`. Each family on the one-loop R.15 path is to verify these conditions.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0.L1] Identity theorem for meromorphic functions.** If `G` is meromorphic on `ℂ`, `I` is
meromorphic on a preconnected open `U`, and `G = I` off a discrete subset of a nonempty open
`H ⊆ U`, then `G = I` on a punctured neighbourhood of every point of `U`. -/
theorem eventuallyEq_nhdsNE_of_codiscreteWithin {G I : ℂ → ℂ} {U H : Set ℂ}
    (hG : MeromorphicOn G univ) (hI : MeromorphicOn I U)
    (hUc : IsPreconnected U) (hH : IsOpen H) (hHU : H ⊆ U) (hne : H.Nonempty)
    (h : ∀ᶠ s in codiscreteWithin H, G s = I s) {x : ℂ} (hx : x ∈ U) :
    G =ᶠ[𝓝[≠] x] I := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hm : MeromorphicOn (G - I) U :=
    (hG.mono_set (subset_univ U)).sub hI
  have h₀ : meromorphicOrderAt (G - I) x₀ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have h' := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp h) x₀ hx₀
    have hH' : H ∈ 𝓝[≠] x₀ := nhdsWithin_le_nhds (hH.mem_nhds hx₀)
    filter_upwards [h', hH'] with s hs hsH
    rcases hs with hs | hs
    · simp only [Pi.sub_apply, sub_eq_zero]; exact hs
    · exact absurd hsH hs
  have h₁ := hm.meromorphicOrderAt_eq_top_of_isPreconnected hUc (hHU hx₀) hx h₀
  rw [meromorphicOrderAt_eq_top_iff] at h₁
  filter_upwards [h₁] with s hs
  simpa [sub_eq_zero] using hs

/-- **[P0.L2]** Half-planes are preconnected. -/
theorem isPreconnected_rightHalf (σ : ℝ) : IsPreconnected (rightHalf σ) :=
  (convex_halfSpace_re_gt σ).isPreconnected

/-- **[P0.L3]** Half-planes are preconnected. -/
theorem isPreconnected_leftHalf (σ : ℝ) : IsPreconnected (leftHalf σ) :=
  (convex_halfSpace_re_lt σ).isPreconnected

/-- **[P0.L4] Value at a point where both pieces are holomorphic.** Suppose `R₀` is a stable
radius, the ball integral is meromorphic on a right half-plane containing `s₀`, and the outer
integral is meromorphic on a left half-plane containing `s₀`. If both are holomorphic at `s₀`, the
regulated value at `s₀` is the sum of the two piece integrals there. -/
theorem splitDR_apply_of_meromorphicOn {r : ℕ} {f : DRIntegrand r} {R₀ : ℝ}
    (hst : StableRadius r f R₀) {s₀ : ℂ} {σ₁ σ₂ : ℝ} (h₁ : σ₁ < s₀.re) (h₂ : s₀.re < σ₂)
    (hIR : MeromorphicOn (pieceIntegral r f (Metric.ball 0 R₀)) (rightHalf σ₁))
    (hUV : MeromorphicOn (pieceIntegral r f (Metric.ball 0 R₀)ᶜ) (leftHalf σ₂))
    (hIRa : AnalyticAt ℂ (pieceIntegral r f (Metric.ball 0 R₀)) s₀)
    (hUVa : AnalyticAt ℂ (pieceIntegral r f (Metric.ball 0 R₀)ᶜ) s₀) :
    splitDR r f s₀ =
      pieceIntegral r f (Metric.ball 0 R₀) s₀ + pieceIntegral r f (Metric.ball 0 R₀)ᶜ s₀ := by
  obtain ⟨⟨G₁, σ, hG₁m, hG₁⟩, ⟨G₂, σ', hG₂m, hG₂⟩, -⟩ := hst.2 R₀ le_rfl
  have hs₁ : s₀ ∈ rightHalf σ₁ := h₁
  have hs₂ : s₀ ∈ leftHalf σ₂ := h₂
  -- the IR continuation agrees with the ball integral near `s₀`
  have e₁ : G₁ =ᶠ[𝓝[≠] s₀] pieceIntegral r f (Metric.ball 0 R₀) := by
    refine eventuallyEq_nhdsNE_of_codiscreteWithin hG₁m hIR
      (isPreconnected_rightHalf σ₁) (isOpen_rightHalf (max σ σ₁))
      (rightHalf_mono (le_max_right σ σ₁)) (rightHalf_nonempty _) ?_ hs₁
    filter_upwards [hG₁.filter_mono (codiscreteWithin_mono
      (rightHalf_mono (le_max_left σ σ₁)))] with s hs
    exact hs.2
  have e₂ : G₂ =ᶠ[𝓝[≠] s₀] pieceIntegral r f (Metric.ball 0 R₀)ᶜ := by
    refine eventuallyEq_nhdsNE_of_codiscreteWithin hG₂m hUV
      (isPreconnected_leftHalf σ₂) (isOpen_leftHalf (min σ' σ₂))
      (leftHalf_mono (min_le_right σ' σ₂)) (leftHalf_nonempty _) ?_ hs₂
    filter_upwards [hG₂.filter_mono (codiscreteWithin_mono
      (leftHalf_mono (min_le_left σ' σ₂)))] with s hs
    exact hs.2
  have hsv := splitValue_eventuallyEq ⟨σ, hG₁m, hG₁⟩ ⟨σ', hG₂m, hG₂⟩
  have hsv' : splitValue r f R₀ =ᶠ[𝓝[≠] s₀] G₁ + G₂ :=
    (mem_codiscrete_iff_forall_mem_nhdsNE.mp hsv) s₀
  set K := fun s => pieceIntegral r f (Metric.ball 0 R₀) s +
    pieceIntegral r f (Metric.ball 0 R₀)ᶜ s
  have hK : AnalyticAt ℂ K s₀ := hIRa.add hUVa
  have hne : splitValue r f R₀ =ᶠ[𝓝[≠] s₀] K := by
    filter_upwards [hsv', e₁, e₂] with s h h1 h2
    rw [h, Pi.add_apply, h1, h2]
  have hn := ((meromorphicNFOn_splitValue r f R₀) (mem_univ s₀)
    ).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hK.meromorphicNFAt |>.mp hne
  rw [splitDR_eq hst]
  exact hn.eq_of_nhds

/-- **[P0.L5] Transverse continuation at integer dimension.** At `s = r + m`, `m ≥ 1`, where
`k ↦ f(v, |k|)` is integrable on `ℝᵐ`, the transverse continuation is the Lebesgue integral. -/
theorem transverseDR_natCast {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    {v : EuclideanSpace ℝ (Fin r)} (hadm : Nonempty (RadialAdmissible (f v)))
    (hint : Integrable fun k : EuclideanSpace ℝ (Fin m) => f v ‖k‖) :
    transverseDR ((r + m : ℕ) : ℂ) r f v = ∫ k : EuclideanSpace ℝ (Fin m), f v ‖k‖ := by
  obtain ⟨A⟩ := hadm
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hrad : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((m : ℂ) - 1) * f v t) (Ioi 0) := by
    rw [integrable_fun_norm_addHaar (μ := volume) (f := f v), finrank_euclideanSpace_fin] at hint
    exact hint.congr_fun (fun t ht => rpow_smul_eq_cpow_mul hm ht _) measurableSet_Ioi
  rw [transverseDR, show ((r + m : ℕ) : ℂ) - r = (m : ℂ) by push_cast; ring,
    radialDRAny_eq A, radialDR_eq_radialIntegral A one_pos hrad, integral_fun_norm_eq m hm]

end DR

/-- **[P0a.4g] Agreement with Lebesgue integration on the good class** (project lead,
2026-12-04, PR #28). Let `f` have a stable radius `R₀` and radially admissible profiles. Suppose its
ball integral `∫_{|v|<R₀}` is meromorphic on `Re s > r + m − δ`, its outer integral `∫_{|v|≥R₀}` is
meromorphic on `Re s < r + m + δ`, and both are holomorphic at `s = r + m`. Suppose also that its
lift `(v, k) ↦ f(v, |k|)` to `ℝʳ × ℝᵐ`, `m ≥ 1`, is integrable. Then the regulated value in
dimension `r + m` is the Lebesgue integral. P0a.4 itself (every admissible `f`) stays TODO. -/
theorem radialDimReg_eq_lebesgue_of_good (r m : ℕ) (hm : 1 ≤ m) {f : DRIntegrand r} {R₀ : ℝ}
    (hst : StableRadius r f R₀) (hadm : ∀ v, Nonempty (RadialAdmissible (f v))) {δ : ℝ}
    (hδ : 0 < δ)
    (hIR : MeromorphicOn (pieceIntegral r f (Metric.ball 0 R₀)) (rightHalf ((r + m : ℕ) - δ)))
    (hUV : MeromorphicOn (pieceIntegral r f (Metric.ball 0 R₀)ᶜ) (leftHalf ((r + m : ℕ) + δ)))
    (hIRa : AnalyticAt ℂ (pieceIntegral r f (Metric.ball 0 R₀)) ((r + m : ℕ) : ℂ))
    (hUVa : AnalyticAt ℂ (pieceIntegral r f (Metric.ball 0 R₀)ᶜ) ((r + m : ℕ) : ℂ))
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r f =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m), f x.1 ‖x.2‖ := by
  have hre : (((r + m : ℕ) : ℂ)).re = ((r + m : ℕ) : ℝ) := by simp
  change splitDR r f _ = _
  rw [splitDR_apply_of_meromorphicOn hst (by rw [hre]; linarith) (by rw [hre]; linarith)
    hIR hUV hIRa hUVa]
  have hae : (fun v => transverseDR ((r + m : ℕ) : ℂ) r f v) =ᵐ[volume]
      fun v => ∫ k : EuclideanSpace ℝ (Fin m), f v ‖k‖ := by
    filter_upwards [hint.prod_right_ae] with v hv
    exact transverseDR_natCast hm (hadm v) hv
  have hTi : Integrable (transverseDR ((r + m : ℕ) : ℂ) r f) :=
    hint.integral_prod_left.congr hae.symm
  rw [pieceIntegral, pieceIntegral, integral_add_compl Metric.isOpen_ball.measurableSet hTi,
    integral_congr_ae hae, ← integral_prod _ hint]
  rfl

/-! ### An instance: the complex-mass tadpole at `r ≥ 1` -/

namespace DR

/-- **[P0.L6]** The transverse continuation of the isotropic propagator in the form used by
[P0.I3c], [P0.I3d], at every `s` with `s − r` off the poles. -/
theorem transverseDR_propagatorIntegrandC_eq {r : ℕ} {μ : ℂ} (hμ : μ ∈ slitPlane) (b : ℂ)
    {s : ℂ} (hs : s - (r : ℂ) ∉ propagatorPoles 0 b) :
    transverseDR s r (propagatorIntegrandC r 0 μ b) = fun v =>
      (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b *
        ((‖v‖ : ℂ) ^ (2 * 0) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-(b - (s - r) / 2))) := by
  funext v
  rw [transverseDR_propagatorIntegrandC hμ b hs v, tadpoleC,
    show (s - r) / 2 - b = -(b - (s - r) / 2) by ring]
  push_cast; ring

/-- **[P0.L7]** For `2 Re b > r + m`, the lift `(v, k) ↦ (‖v‖² + ‖k‖² + μ)^{−b}` is integrable on
`ℝʳ × ℝᵐ` (bound by `(1 + ‖x‖)^{−2 Re b}`). -/
theorem integrable_propagatorIntegrandC_lift {r m : ℕ} {b : ℂ}
    (hb : ((r + m : ℕ) : ℝ) < 2 * b.re) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      propagatorIntegrandC r 0 μ b x.1 ‖x.2‖ := by
  obtain ⟨κ, hκ, hle⟩ := exists_pos_mul_le_norm_ofReal_add hμ
  have hb0 : 0 < b.re := by
    have : (0 : ℝ) ≤ ((r + m : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  set C : ℝ := (κ / 2) ^ (-b.re) * Real.exp (Real.pi * |b.im|)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) : ℝ) <
      2 * b.re := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact_mod_cast hb
  have : (volume : Measure (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m))).IsAddHaarMeasure
      := by rw [Measure.volume_eq_prod]; infer_instance
  have hg := (integrable_one_add_norm (μ := volume) hfin).const_mul C
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      propagatorIntegrandC r 0 μ b x.1 ‖x.2‖ := by
    simp only [propagatorIntegrandC]
    exact ((continuous_ofReal.comp (by fun_prop)).add continuous_const).cpow continuous_const
      fun x => ofReal_add_mem_slitPlane hμ (by positivity)
  refine hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [propagatorIntegrandC, add_zero]
  set X : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2
  have hX : 0 ≤ X := by positivity
  have h1 := norm_cpow_neg_le ((X : ℂ) + μ) b
  have h2 : κ * (X + 1) ≤ ‖(X : ℂ) + μ‖ := hle X hX
  have h3 : κ / 2 * (1 + ‖x‖) ^ 2 ≤ κ * (X + 1) := by
    have hn : ‖x‖ = max ‖x.1‖ ‖x.2‖ := Prod.norm_def x
    have hm2 : ‖x‖ ^ 2 ≤ X := by
      rw [hn]
      rcases le_total ‖x.1‖ ‖x.2‖ with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg ‖x.1‖]
      · rw [max_eq_left h]; nlinarith [sq_nonneg ‖x.2‖]
    nlinarith [sq_nonneg (1 - ‖x‖), norm_nonneg x]
  have hpos : 0 < κ / 2 * (1 + ‖x‖) ^ 2 := by positivity
  have h4 : ‖(X : ℂ) + μ‖ ^ (-b.re) ≤ (κ / 2 * (1 + ‖x‖) ^ 2) ^ (-b.re) :=
    Real.rpow_le_rpow_of_nonpos hpos (h3.trans h2) (by linarith)
  have h5 : (κ / 2 * (1 + ‖x‖) ^ 2) ^ (-b.re) = (κ / 2) ^ (-b.re) * (1 + ‖x‖) ^ (-(2 * b.re)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast; ring
  calc ‖((X : ℂ) + μ) ^ (-b)‖ ≤ ‖(X : ℂ) + μ‖ ^ (-b.re) * Real.exp (Real.pi * |b.im|) := h1
    _ ≤ (κ / 2 * (1 + ‖x‖) ^ 2) ^ (-b.re) * Real.exp (Real.pi * |b.im|) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = C * (1 + ‖x‖) ^ (-(2 * b.re)) := by rw [h5]; ring

end DR

/-- **[P0a.4t] P0a.4g applies: the complex-mass tadpole at `r ≥ 1`.** For `μ` in the slit plane
and `2 Re b > r + m`, the regulated value of `(‖v‖² + k_⊥² + μ)^{−b}` in dimension `r + m` is
its Lebesgue integral over `ℝʳ × ℝᵐ`. The hypotheses of [P0a.4g] are all checked here: stable
radius 1 ([P0.I4]); the ball piece is `A(s) Ω_r J(s)`, with `J` entire; the outer piece is
`tadpoleC − A Ω_r J` near `r + m` and meromorphic for `Re s < 2 Re b`. -/
theorem tadpoleC_eq_lebesgue {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) {b : ℂ}
    (hb : ((r + m : ℕ) : ℝ) < 2 * b.re) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r (propagatorIntegrandC r 0 μ b) =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m),
        propagatorIntegrandC r 0 μ b x.1 ‖x.2‖ := by
  set f := propagatorIntegrandC r 0 μ b
  set s₀ : ℂ := ((r + m : ℕ) : ℂ)
  have hs₀re : s₀.re = ((r + m : ℕ) : ℝ) := by simp [s₀]
  set A : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b
  set c : ℂ → ℂ := fun s => b - (s - r) / 2
  set J : ℂ → ℂ := fun s =>
    ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (((r + 2 * 0 : ℕ) : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c s)
  have hJ : Differentiable ℂ J :=
    (differentiable_ballRadial (a := r + 2 * 0) (by omega) one_pos hμ).comp
      (by fun_prop : Differentiable ℂ fun s => -c s)
  set KIR : ℂ → ℂ := fun s => A s * (sphereArea r * J s)
  set KUV : ℂ → ℂ := fun s =>
    A s * (sphereArea r * (propagatorClosedFormC ((r + 2 * 0 : ℕ) : ℂ) (c s) μ - J s))
  have hA : MeromorphicOn A univ := fun s hs =>
    ((meromorphicOn_pi_cpow r s hs).mul
      ((Meromorphic.Gamma _).comp_analyticAt (by fun_prop))).div (MeromorphicAt.const _ s)
  have hKIR : MeromorphicOn KIR univ := fun s hs =>
    (hA s hs).mul ((MeromorphicAt.const _ s).mul (hJ.analyticAt s).meromorphicAt)
  have hKUV : MeromorphicOn KUV univ := fun s hs =>
    (hA s hs).mul ((MeromorphicAt.const _ s).mul
      ((meromorphicOn_closedFormC_shift _ b r hμ s hs).sub (hJ.analyticAt s).meromorphicAt))
  -- the set where the transverse formula holds
  set W : Set ℂ := {s | s - (r : ℂ) ∉ propagatorPoles 0 b}
  have hWo : IsOpen W :=
    (isClosed_propagatorPoles 0 b).isOpen_compl.preimage (by fun_prop)
  have hWc : W ∈ codiscrete ℂ := eventually_sub_not_mem_propagatorPoles 0 b r
  have hWne : ∀ x, W ∈ 𝓝[≠] x := mem_codiscrete_iff_forall_mem_nhdsNE.mp hWc
  have eIR : ∀ s ∈ W, pieceIntegral r f (Metric.ball 0 1) s = KIR s := by
    intro s hs
    rw [(pieceIntegral_ball_isotropic hr hμ 0 one_pos
      (transverseDR_propagatorIntegrandC_eq hμ b hs)).2]
  have eUV : ∀ s ∈ W, s.re < 2 * b.re → pieceIntegral r f (Metric.ball 0 1)ᶜ s = KUV s := by
    intro s hs hsre
    have hc : ((r + 2 * 0 : ℕ) : ℝ) < 2 * (b - (s - r) / 2).re := by
      simp only [sub_re, div_re, natCast_re]
      push_cast
      norm_num
      linarith
    rw [(pieceIntegral_compl_ball_isotropic hr hμ 0 one_pos hc
      (transverseDR_propagatorIntegrandC_eq hμ b hs)).2]
  -- `s₀` is a regular point
  have hΓ : ∀ z : ℂ, 0 < z.re → Gamma z ≠ 0 := fun z hz => Gamma_ne_zero_of_re_pos hz
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hbr : ((r + m : ℕ) : ℝ) = r + m := by push_cast; ring
  have hs₀W : s₀ ∈ W := by
    change ¬ (Gamma ((s₀ - r + 0) / 2) = 0 ∨ Gamma (b - (s₀ - r + 0) / 2) = 0)
    rw [not_or]
    refine ⟨hΓ _ ?_, hΓ _ ?_⟩
    · simp [s₀]; linarith
    · simp [s₀]; linarith
  have hs₀P : s₀ ∉ propagatorPoles 0 b := by
    change ¬ (Gamma ((s₀ + 0) / 2) = 0 ∨ Gamma (b - (s₀ + 0) / 2) = 0)
    rw [not_or]
    refine ⟨hΓ _ ?_, hΓ _ ?_⟩
    · simp [s₀]; linarith
    · simp [s₀]; linarith
  have hΓs₀ : Gamma (b - (s₀ - r) / 2) ≠ 0 := hΓ _ (by simp [s₀]; linarith)
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((s - r) / 2)) s₀ :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hga : AnalyticAt ℂ (fun s : ℂ => Gamma (b - (s - r) / 2)) s₀ :=
    analyticAt_Gamma_comp (g := fun s : ℂ => b - (s - r) / 2) (by fun_prop) hΓs₀
  have hAa' : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((s - r) / 2) *
      Gamma (b - (s - r) / 2) / Gamma b) s₀ := (hpi.mul hga).div_const
  have hAa : AnalyticAt ℂ A s₀ := hAa'
  have hKIRa : AnalyticAt ℂ KIR s₀ :=
    hAa.mul ((analyticAt_const (v := sphereArea (r : ℂ))).mul (hJ.analyticAt s₀))
  -- the tadpole closed form is analytic at `s₀`
  have hT : AnalyticAt ℂ (fun s => tadpoleC s b μ) s₀ := by
    have hP : (propagatorPoles 0 b)ᶜ ∈ 𝓝 s₀ :=
      (isClosed_propagatorPoles 0 b).isOpen_compl.mem_nhds hs₀P
    refine ((analyticAt_sphereArea s₀).mul
      (analyticAt_propagatorClosedFormC 0 b hμ hs₀P)).congr ?_
    filter_upwards [hP] with s hs
    exact sphereArea_mul_propagatorClosedFormC hs
  have hδ : 0 < (2 * b.re - ((r + m : ℕ) : ℝ)) / 2 := by linarith
  refine radialDimReg_eq_lebesgue_of_good r m hm (tadpoleC_parallel hr b hμ).1
    (nonempty_radialAdmissible_propagatorIntegrandC r hμ b) hδ ?_ ?_ ?_ ?_
    (integrable_propagatorIntegrandC_lift hb hμ)
  · -- IR piece meromorphic
    intro x _
    refine (hKIR x (mem_univ x)).congr ?_
    filter_upwards [hWne x] with s hs
    exact (eIR s hs).symm
  · -- UV piece meromorphic on `Re s < r + m + δ`
    intro x (hx : x.re < ((r + m : ℕ) : ℝ) + (2 * b.re - ((r + m : ℕ) : ℝ)) / 2)
    have hx' : x.re < 2 * b.re := by linarith
    have hL : leftHalf (2 * b.re) ∈ 𝓝[≠] x :=
      nhdsWithin_le_nhds ((isOpen_leftHalf _).mem_nhds hx')
    refine (hKUV x (mem_univ x)).congr ?_
    filter_upwards [hWne x, hL] with s hs (hsl : s.re < 2 * b.re)
    exact (eUV s hs hsl).symm
  · -- IR piece analytic at `s₀`
    refine hKIRa.congr ?_
    filter_upwards [hWo.mem_nhds hs₀W] with s hs
    exact (eIR s hs).symm
  · -- UV piece analytic at `s₀`: it is the tadpole minus the IR piece
    have hL : leftHalf (2 * b.re) ∈ 𝓝 s₀ :=
      (isOpen_leftHalf _).mem_nhds (show s₀.re < 2 * b.re by rw [hs₀re]; exact hb)
    refine (hT.sub hKIRa).congr ?_
    filter_upwards [hWo.mem_nhds hs₀W, hL] with s hs (hsl : s.re < 2 * b.re)
    rw [eUV s hs hsl]
    have hg : Gamma (b - (s - r) / 2) ≠ 0 := by
      have h : ¬ (Gamma ((s - r + 0) / 2) = 0 ∨ Gamma (b - (s - r + 0) / 2) = 0) := hs
      rw [not_or, add_zero] at h
      exact h.2
    have halg := tadpole_parallel_alg hr b μ s hg
    change tadpoleC s b μ - KIR s = KUV s
    rw [← halg]
    simp only [KUV, KIR]
    ring

end DISFact
