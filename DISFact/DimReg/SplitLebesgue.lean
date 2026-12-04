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

end DISFact
