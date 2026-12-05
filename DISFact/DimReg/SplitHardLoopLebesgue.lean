import DISFact.DimReg.SplitHardLoop

/-!
# Chapter 2 — Dimensional regularization: the hard loop agrees with Lebesgue (P0a.4h)

The hypotheses of [P0a.4g] for the general hard loop [P0.H] at `r ≥ 1`. For
`2 Re Σb − Re a − K > r + m` and `Re a ≥ 0`:
- the ball piece is `hardLoopPrefactor · I_R` with `I_R` entire ([P0.H4]);
- the outer piece is `hardLoopPrefactor · (hardLoopFull − I_R)` on the left half-plane
  `Re s < 2 Re Σb − Re a − K` ([P0.H9]);
- both are holomorphic at `s = r + m`: the Gamma arguments there have positive real part, and
  `1/Γ` is entire;
- the lift to `ℝʳ × ℝᵐ` is bounded by `C (1 + ‖x‖)^{K + Re a − 2 Re Σb}`, integrable.

So the regulated value in dimension `r + m` is the Lebesgue integral.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0.Hl1]** One propagator of the hard loop, lifted: for `μ` in the slit plane and
`Re β ≥ 0`, `‖(ρ² + ‖v + p‖² + μ)^{−β}‖ ≤ C (1 + max(‖v‖, ρ))^{−2 Re β}` for `ρ ≥ 0`. -/
theorem exists_norm_propagator_lift_le {r : ℕ} (p : EuclideanSpace ℝ (Fin r)) {μ : ℂ}
    (hμ : μ ∈ slitPlane) {β : ℂ} (hβ : 0 ≤ β.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ), 0 ≤ ρ →
      ‖((ρ : ℂ) ^ 2 + (((‖v + p‖ ^ 2 : ℝ) : ℂ) + μ)) ^ (-β)‖ ≤
        C * (1 + max ‖v‖ ρ) ^ (-(2 * β.re)) := by
  obtain ⟨κ, hκ, hle⟩ := exists_pos_mul_le_norm_ofReal_add hμ
  set D : ℝ := 2 + 2 * ‖p‖ ^ 2
  have hD : 0 < D := by positivity
  refine ⟨(κ / (2 * D)) ^ (-β.re) * Real.exp (Real.pi * |β.im|), by positivity,
    fun v ρ hρ => ?_⟩
  set X : ℝ := ρ ^ 2 + ‖v + p‖ ^ 2
  have hX : 0 ≤ X := by positivity
  have hcast : (ρ : ℂ) ^ 2 + (((‖v + p‖ ^ 2 : ℝ) : ℂ) + μ) = (X : ℂ) + μ := by
    simp only [X]; push_cast; ring
  rw [hcast]
  set N := max ‖v‖ ρ
  have hN : 0 ≤ N := le_max_of_le_right hρ
  have h2 : κ * (X + 1) ≤ ‖(X : ℂ) + μ‖ := hle X hX
  have hvp : ‖v‖ ≤ ‖v + p‖ + ‖p‖ := by
    calc ‖v‖ = ‖(v + p) - p‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have hN2 : N ^ 2 ≤ ‖v‖ ^ 2 + ρ ^ 2 := by
    rcases le_total ‖v‖ ρ with h | h
    · rw [show N = ρ from max_eq_right h]; nlinarith [sq_nonneg ‖v‖]
    · rw [show N = ‖v‖ from max_eq_left h]; nlinarith [sq_nonneg ρ]
  have h3 : κ / (2 * D) * (1 + N) ^ 2 ≤ κ * (X + 1) := by
    have hv2 : ‖v‖ ^ 2 ≤ 2 * ‖v + p‖ ^ 2 + 2 * ‖p‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v + p‖ - ‖p‖), norm_nonneg v, norm_nonneg (v + p), norm_nonneg p]
    have h1N : (1 + N) ^ 2 ≤ 2 * D * (X + 1) := by
      have : (1 + N) ^ 2 ≤ 2 * (1 + N ^ 2) := by nlinarith [sq_nonneg (1 - N)]
      nlinarith [mul_nonneg (sq_nonneg ‖p‖) (sq_nonneg ρ),
        mul_nonneg (sq_nonneg ‖p‖) (sq_nonneg ‖v + p‖), sq_nonneg ‖p‖]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hpos : 0 < κ / (2 * D) * (1 + N) ^ 2 := by positivity
  have h4 : ‖(X : ℂ) + μ‖ ^ (-β.re) ≤ (κ / (2 * D) * (1 + N) ^ 2) ^ (-β.re) :=
    Real.rpow_le_rpow_of_nonpos hpos (h3.trans h2) (by linarith)
  have h5 : (κ / (2 * D) * (1 + N) ^ 2) ^ (-β.re) =
      (κ / (2 * D)) ^ (-β.re) * (1 + N) ^ (-(2 * β.re)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    push_cast; ring
  calc ‖((X : ℂ) + μ) ^ (-β)‖ ≤ ‖(X : ℂ) + μ‖ ^ (-β.re) * Real.exp (Real.pi * |β.im|) :=
        norm_cpow_neg_le _ β
    _ ≤ (κ / (2 * D) * (1 + N) ^ 2) ^ (-β.re) * Real.exp (Real.pi * |β.im|) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by rw [h5]; ring

/-- **[P0.Hl2] Integrability of the lifted hard loop.** For `Re a ≥ 0` and
`r + m < 2 Re Σb − Re a − K`, the lift `(v, k) ↦ ∏ₗ ⟨eₗ, v⟩ ‖k‖^a ∏ᵢ (‖k‖² + ‖v + pᵢ‖² + μᵢ)^{−bᵢ}`
is integrable on `ℝʳ × ℝᵐ`: it is bounded by `C (1 + ‖x‖)^{K + Re a − 2 Re Σb}`. -/
theorem integrable_hardLoop_lift {r m n K : ℕ} (a : ℂ) (ha : 0 ≤ a.re)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r))
    (hs : ((r + m : ℕ) : ℝ) < 2 * (∑ i, b i).re - a.re - K) :
    Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      hardLoopIntegrand a p μ b e x.1 ‖x.2‖ := by
  have hC := fun i => exists_norm_propagator_lift_le (p i)
    (mem_slitPlane_of_mem_lowerSlit (hμ i)) (hb i).le
  choose C hC0 hCb using hC
  set Ce := ∏ l, ‖e l‖
  set τ : ℝ := 2 * (∑ i, b i).re - a.re - K
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m)) : ℝ) < τ := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    exact_mod_cast hs
  have : (volume : Measure (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m))).IsAddHaarMeasure
      := by rw [Measure.volume_eq_prod]; infer_instance
  have hg := (integrable_one_add_norm (μ := volume) hfin).const_mul (Ce * ∏ i, C i)
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      hardLoopIntegrand a p μ b e x.1 ‖x.2‖ := by
    unfold hardLoopIntegrand radialProductC massAt
    have hl : Measurable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
        linProd e x.1 := (continuous_linProd e).measurable.comp measurable_fst
    refine hl.mul ?_
    fun_prop
  refine hg.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  set v := x.1
  set ρ := ‖x.2‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  set N := ‖x‖
  have hNdef : N = max ‖v‖ ρ := Prod.norm_def x
  have hN : 0 ≤ N := norm_nonneg _
  have h1N : 0 < 1 + N := by linarith
  -- the three factors
  have hlin : ‖linProd e v‖ ≤ Ce * (1 + N) ^ (K : ℝ) := by
    have h := norm_prod_inner_le e Finset.univ v
    simp only [Finset.card_univ, Fintype.card_fin] at h
    refine (h.trans ?_)
    rw [Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
      (Finset.prod_nonneg fun l _ => norm_nonneg _)
    rw [hNdef]; linarith [le_max_left ‖v‖ ρ]
  have hpowa : ‖(ρ : ℂ) ^ a‖ ≤ (1 + N) ^ a.re := by
    refine (norm_cpow_le _ _).trans ?_
    rw [arg_ofReal_of_nonneg hρ, zero_mul, Real.exp_zero, div_one, norm_real,
      Real.norm_of_nonneg hρ]
    exact Real.rpow_le_rpow hρ (by rw [hNdef]; linarith [le_max_right ‖v‖ ρ]) ha
  have hprod : ‖∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)‖ ≤
      (∏ i, C i) * (1 + N) ^ (-(2 * (∑ i, b i).re)) := by
    rw [norm_prod, re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos h1N, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [hNdef]
    exact hCb i v ρ hρ
  have hCp : 0 ≤ ∏ i, C i := Finset.prod_nonneg fun i _ => hC0 i
  calc ‖hardLoopIntegrand a p μ b e v ρ‖
      = ‖linProd e v‖ * (‖(ρ : ℂ) ^ a‖ * ‖∏ i, ((ρ : ℂ) ^ 2 + massAt p μ v i) ^ (-b i)‖) := by
        simp only [hardLoopIntegrand, radialProductC, norm_mul]
    _ ≤ (Ce * (1 + N) ^ (K : ℝ)) * ((1 + N) ^ a.re *
          ((∏ i, C i) * (1 + N) ^ (-(2 * (∑ i, b i).re)))) := by
        gcongr
    _ = Ce * (∏ i, C i) * (1 + N) ^ (-τ) := by
        rw [show -τ = (K : ℝ) + (a.re + -(2 * (∑ i, b i).re)) by simp only [τ]; ring,
          Real.rpow_add h1N, Real.rpow_add h1N]
        ring

end DR

/-- **[P0a.4h] P0a.4g applies: the general hard loop at `r ≥ 1`.** For `μᵢ ∈ lowerSlit`,
`Re bᵢ > 0`, `Re a ≥ 0` and `2 Re Σb − Re a − K > r + m`, the regulated value in dimension `r + m`
of `∏ₗ ⟨eₗ, v⟩ · ρ^a ∏ᵢ (‖v + pᵢ‖² + ρ² + μᵢ)^{−bᵢ}` is its Lebesgue integral over `ℝʳ × ℝᵐ`. The
hypotheses of [P0a.4g] are checked here: stable radius 1 ([P0.H]); the ball piece is
`prefactor · I₁` with `I₁` entire ([P0.H4]); the outer piece is `prefactor · (hardLoopFull − I₁)`
for `Re s < 2 Re Σb − Re a − K` ([P0.H9]); both are holomorphic at `r + m`; the lift is
integrable ([P0.Hl2]). -/
theorem hardLoop_eq_lebesgue {r m n K : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (a : ℂ) (ha : 0 ≤ a.re)
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin r)) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re)
    (e : Fin K → EuclideanSpace ℝ (Fin r))
    (hs : ((r + m : ℕ) : ℝ) < 2 * (∑ i, b i).re - a.re - K) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r (hardLoopIntegrand a p μ b e) =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m),
        hardLoopIntegrand a p μ b e x.1 ‖x.2‖ := by
  set f := hardLoopIntegrand a p μ b e
  set s₀ : ℂ := ((r + m : ℕ) : ℂ)
  set B := ∑ i, b i
  set σ : ℝ := 2 * B.re - a.re - K
  set P := hardLoopPrefactor r a b
  set g : ℂ → EuclideanSpace ℝ (Fin r) → ℂ :=
    fun s v => linProd e v * feynMassIntegralC (s - r + a) (massAt p μ v) b
  set I : ℂ → ℂ := fun s => ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) 1, g s v
  set F := hardLoopFull a p μ b e
  have hI : Differentiable ℂ I := (hardLoop_ball (continuous_linProd e) a p hμ hb 1).2
  have hP : MeromorphicOn P univ := meromorphicOn_hardLoopPrefactor r a b
  have hF : MeromorphicOn F univ := meromorphicOn_hardLoopFull a p hμ hb e
  -- the set where the transverse formula holds
  set W : Set ℂ := {s | s - (r : ℂ) ∉ propagatorPoles a B}
  have hWo : IsOpen W :=
    (isClosed_propagatorPoles a B).isOpen_compl.preimage (by fun_prop)
  have hWc : W ∈ codiscrete ℂ := eventually_sub_not_mem_propagatorPoles a B r
  have hWne : ∀ x, W ∈ 𝓝[≠] x := mem_codiscrete_iff_forall_mem_nhdsNE.mp hWc
  have hT : ∀ s ∈ W, transverseDR s r f = fun v => P s * g s v := fun s hs =>
    funext (transverseDR_hardLoop a p hμ hb e hs)
  have eIR : ∀ s ∈ W, pieceIntegral r f (Metric.ball 0 1) s = P s * I s := by
    intro s hs
    rw [pieceIntegral, hT s hs, integral_const_mul]
  have eUV : ∀ s ∈ W, s.re < σ →
      pieceIntegral r f (Metric.ball 0 1)ᶜ s = P s * (F s - I s) := by
    intro s hs hsre
    obtain ⟨hint, hval⟩ := hardLoop_full hr a p hμ hb e hsre
    have hsplit := integral_add_compl (μ := volume) Metric.isOpen_ball.measurableSet
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin r)) 1) hint
    rw [pieceIntegral, hT s hs, integral_const_mul]
    have h2 : F s - I s = ∫ v in (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) 1)ᶜ, g s v := by
      simp only [F, I, g]
      rw [← hval, ← hsplit]
      ring
    rw [h2]
  -- real parts at `s₀`
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsσ : (r : ℝ) + m < σ := by
    have : ((r + m : ℕ) : ℝ) = r + m := by push_cast; ring
    linarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hre1 : 0 < ((s₀ - r + a) / 2).re := by simp [s₀]; linarith
  have hre2 : 0 < (B - (s₀ - r + a) / 2).re := by simp [s₀]; linarith
  have hΓ : ∀ z : ℂ, 0 < z.re → Gamma z ≠ 0 := fun z hz => Gamma_ne_zero_of_re_pos hz
  have hs₀W : s₀ ∈ W := by
    change ¬ (Gamma ((s₀ - r + a) / 2) = 0 ∨ Gamma (B - (s₀ - r + a) / 2) = 0)
    rw [not_or]
    exact ⟨hΓ _ hre1, hΓ _ hre2⟩
  -- the prefactor is analytic at `s₀`
  have hPa : AnalyticAt ℂ P s₀ := by
    have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ ((s - r) / 2)) s₀ :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
    have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma ((s - r) / 2))⁻¹) s₀ :=
      (differentiable_one_div_Gamma.comp (f := fun s : ℂ => (s - r) / 2) (by fun_prop)).analyticAt
        s₀
    have hG1 : AnalyticAt ℂ (fun s : ℂ => Gamma ((s - r + a) / 2)) s₀ :=
      analyticAt_Gamma_comp (g := fun s : ℂ => (s - r + a) / 2) (by fun_prop) (hΓ _ hre1)
    have hG2 : AnalyticAt ℂ (fun s : ℂ => Gamma (B - (s - r + a) / 2)) s₀ :=
      analyticAt_Gamma_comp (g := fun s : ℂ => B - (s - r + a) / 2) (by fun_prop) (hΓ _ hre2)
    have hPe : P = fun s : ℂ => (Real.pi : ℂ) ^ ((s - r) / 2) *
        Gamma ((s - r + a) / 2) * (Gamma ((s - r) / 2))⁻¹ *
        Gamma (B - (s - r + a) / 2) * (∏ i, Gamma (b i))⁻¹ := by
      funext s; simp only [P, B, hardLoopPrefactor, div_eq_mul_inv]
    rw [hPe]
    exact (((hpi.mul hG1).mul hinv).mul hG2).mul analyticAt_const
  -- the continued full integral is analytic at `s₀`
  have hFa : AnalyticAt ℂ F s₀ := by
    have hFe : F = fun s => ∑ S ∈ (Finset.univ : Finset (Fin K)).powerset,
        sphereMoment e S * Gamma (((r + S.card : ℕ) : ℂ) / 2) * 2⁻¹ *
          (Gamma (hardLoopC r a b s - ((r + S.card : ℕ) : ℂ) / 2) *
            (Gamma (hardLoopC r a b s))⁻¹ * hardLoopJ a p μ b e S s) := by
      funext s
      simp only [F, hardLoopFull]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hFe]
    refine Finset.analyticAt_fun_sum _ fun S _ => ?_
    have hc : AnalyticAt ℂ (fun s => hardLoopC r a b s) s₀ := by unfold hardLoopC; fun_prop
    have hcard : (S.card : ℝ) ≤ K := by
      have := Finset.card_le_univ S
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hre3 : 0 < (hardLoopC r a b s₀ - ((r + S.card : ℕ) : ℂ) / 2).re := by
      have hσdef : σ = 2 * (∑ i, (b i).re) - a.re - K := by simp only [σ, B, re_sum]
      simp only [hardLoopC, s₀]
      simp
      linarith
    have hG : AnalyticAt ℂ (fun s => Gamma (hardLoopC r a b s - ((r + S.card : ℕ) : ℂ) / 2)) s₀ :=
      analyticAt_Gamma_comp (hc.sub analyticAt_const) (hΓ _ hre3)
    have hinv : AnalyticAt ℂ (fun s => (Gamma (hardLoopC r a b s))⁻¹) s₀ :=
      (differentiable_one_div_Gamma.analyticAt _).comp hc
    have hJ : AnalyticAt ℂ (hardLoopJ a p μ b e S) s₀ :=
      (differentiable_hardLoopJ a p hμ hb e S).analyticAt s₀
    exact analyticAt_const.mul ((hG.mul hinv).mul hJ)
  have hIa : AnalyticAt ℂ I s₀ := hI.analyticAt s₀
  have hδ : 0 < (σ - ((r + m : ℕ) : ℝ)) / 2 := by
    have : ((r + m : ℕ) : ℝ) = r + m := by push_cast; ring
    linarith
  refine radialDimReg_eq_lebesgue_of_good r m hm (splitDR_hardLoop hr a p hμ hb e).1
    (splitGood_hardLoop hr a p hμ hb e).2 hδ ?_ ?_ ?_ ?_
    (integrable_hardLoop_lift a ha p hμ hb e hs)
  · -- IR piece meromorphic
    intro x _
    refine ((hP x (mem_univ x)).mul (hI.analyticAt x).meromorphicAt).congr ?_
    filter_upwards [hWne x] with s hs
    exact (eIR s hs).symm
  · -- UV piece meromorphic on `Re s < r + m + δ`
    intro x (hx : x.re < ((r + m : ℕ) : ℝ) + (σ - ((r + m : ℕ) : ℝ)) / 2)
    have hx' : x.re < σ := by linarith
    have hL : leftHalf σ ∈ 𝓝[≠] x :=
      nhdsWithin_le_nhds ((isOpen_leftHalf _).mem_nhds hx')
    refine ((hP x (mem_univ x)).mul ((hF x (mem_univ x)).sub
      (hI.analyticAt x).meromorphicAt)).congr ?_
    filter_upwards [hWne x, hL] with s hs (hsl : s.re < σ)
    exact (eUV s hs hsl).symm
  · -- IR piece analytic at `s₀`
    refine (hPa.mul hIa).congr ?_
    filter_upwards [hWo.mem_nhds hs₀W] with s hs
    exact (eIR s hs).symm
  · -- UV piece analytic at `s₀`
    have hs₀re : s₀.re < σ := by
      have : s₀.re = ((r + m : ℕ) : ℝ) := by simp [s₀]
      rw [this]; linarith
    refine (hPa.mul (hFa.sub hIa)).congr ?_
    filter_upwards [hWo.mem_nhds hs₀W, (isOpen_leftHalf σ).mem_nhds hs₀re] with s hs
      (hsl : s.re < σ)
    exact (eUV s hs hsl).symm

end DISFact
