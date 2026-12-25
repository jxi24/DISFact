import DISFact.DimReg.LebesgueProofIR

/-!
# P0a.4: one-sided limits of the two pieces at integer dimension

Lemma ladder: `NOTES/blockers/B98.md`, "Shorter route", steps A and C. Let `σ₀ = r + m`. A
meromorphic function with a finite limit along one real ray into `σ₀` has that limit on a punctured
neighbourhood ([P0a.4.32]). So each continued piece needs dominated convergence from one side only:

* ball piece ([P0a.4.37]): the part `ρ ≤ 1` from the right, the tail `ρ > 1` from the left;
* outer piece ([P0a.4.38]): from the left, given integrability at some `σ₁ < σ₀`.

The regulated value is then the sum of the two literal piece integrals, i.e. the Lebesgue integral
([P0a.4.39]). No integrability at any `σ > σ₀` is used.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-! ### Meromorphic functions along a ray -/

/-- **[P0a.4.32] A limit along a path is a punctured limit.** If `F` is meromorphic at `x` and has
the finite limit `c` along some path `u → x`, `u ≠ x`, then `F → c` on `𝓝[≠] x`. -/
theorem tendsto_nhdsNE_of_tendsto_comp {F : ℂ → ℂ} {x c : ℂ} (hF : MeromorphicAt F x)
    {l : Filter ℝ} [l.NeBot] {u : ℝ → ℂ} (hu : Tendsto u l (𝓝[≠] x))
    (h : Tendsto (fun t => F (u t)) l (𝓝 c)) : Tendsto F (𝓝[≠] x) (𝓝 c) := by
  rcases lt_or_ge (meromorphicOrderAt F x) 0 with ho | ho
  · refine absurd ?_ (not_tendsto_atTop_of_tendsto_nhds h.norm)
    exact (tendsto_norm_atTop_iff_cobounded.mpr
      (tendsto_cobounded_of_meromorphicOrderAt_neg ho)).comp hu
  · obtain ⟨c', hc'⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hF ho
    rwa [tendsto_nhds_unique h (hc'.comp hu)]

/-- **[P0a.4.32a]** The real ray from the right into `σ`. -/
theorem tendsto_ofReal_nhdsGT (σ : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] σ) (𝓝[≠] (σ : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto σ).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => (ne_of_gt ht) (ofReal_injective h)⟩

/-- **[P0a.4.32b]** The real ray from the left into `σ`. -/
theorem tendsto_ofReal_nhdsLT (σ : ℝ) :
    Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] σ) (𝓝[≠] (σ : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto σ).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => (ne_of_lt ht) (ofReal_injective h)⟩

/-- **[P0a.4.32c] Identity theorem up to a boundary point.** If `G` is meromorphic on `ℂ`, `F` is
analytic on a preconnected `U`, and `G = F` off a discrete subset of a nonempty open `H ⊆ U`, then
near every `x ∈ ℂ` (also on the boundary of `U`) `G = F` holds at every point of `U`, `≠ x`. -/
theorem eventually_eq_of_codiscreteWithin {G F : ℂ → ℂ} {U H : Set ℂ}
    (hG : MeromorphicOn G univ) (hF : ∀ z ∈ U, AnalyticAt ℂ F z) (hUc : IsPreconnected U)
    (hH : IsOpen H) (hHU : H ⊆ U) (hne : H.Nonempty)
    (h : ∀ᶠ s in codiscreteWithin H, G s = F s) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, z ∈ U → G z = F z := by
  filter_upwards [(hG x (mem_univ x)).eventually_analyticAt] with z hz hzU
  exact tendsto_nhds_unique_of_eventuallyEq
    (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hF z hzU).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventuallyEq_nhdsNE_of_codiscreteWithin hG (fun w hw => (hF w hw).meromorphicAt) hUc hH hHU
      hne h hzU)

/-! ### Dominated convergence for the weighted lift -/

/-- **[P0a.4.33a]** The weighted lift is integrable where it has an integrable bound. -/
theorem integrableOn_weightedLift_of_bound {r : ℕ} {f : DRIntegrand r}
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    {S : Set (EuclideanSpace ℝ (Fin r) × ℝ)} (hS : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin r) × ℝ → ℝ} (hg : IntegrableOn g S) {s : ℂ}
    (hb : ∀ x ∈ S, ‖weightedLift r f s x‖ ≤ g x) : IntegrableOn (weightedLift r f s) S :=
  hg.mono' (((Complex.measurable_ofReal.comp measurable_snd).pow_const _).mul
    hmeas).aestronglyMeasurable (ae_restrict_of_forall_mem hS hb)

/-- **[P0a.4.33] Dominated convergence in the dimension.** If `|weightedLift t| ≤ g` on `S` for
real `t` near `σ` along `l`, with `g` integrable on `S ⊆ {ρ > 0}`, then
`sphereArea(t − r) ∫_S weightedLift t` converges to its value at `σ` along `l`. -/
theorem tendsto_sphereArea_mul_setIntegral {r : ℕ} {f : DRIntegrand r}
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    {S : Set (EuclideanSpace ℝ (Fin r) × ℝ)} (hS : MeasurableSet S) (hpos : ∀ x ∈ S, 0 < x.2)
    {l : Filter ℝ} [l.IsCountablyGenerated] {σ : ℝ} (hl : l ≤ 𝓝 σ)
    {g : EuclideanSpace ℝ (Fin r) × ℝ → ℝ} (hg : IntegrableOn g S)
    (hb : ∀ᶠ t : ℝ in l, ∀ x ∈ S, ‖weightedLift r f t x‖ ≤ g x) :
    Tendsto (fun t : ℝ => sphereArea ((t : ℂ) - r) * ∫ x in S, weightedLift r f t x) l
      (𝓝 (sphereArea ((σ : ℂ) - r) * ∫ x in S, weightedLift r f σ x)) := by
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) l (𝓝 (σ : ℂ)) :=
    (continuous_ofReal.tendsto σ).mono_left hl
  refine Tendsto.mul ((analyticAt_sphereArea _).continuousAt.tendsto.comp (hc.sub_const _)) ?_
  refine tendsto_integral_filter_of_dominated_convergence g
    (hb.mono fun t ht => (integrableOn_weightedLift_of_bound hmeas hS hg ht).aestronglyMeasurable)
    (hb.mono fun t ht => ae_restrict_of_forall_mem hS ht) hg
    (ae_restrict_of_forall_mem hS fun x hx => ?_)
  have hx0 : (x.2 : ℂ) ≠ 0 := by exact_mod_cast (hpos x hx).ne'
  exact (((hc.sub_const _).sub_const _).const_cpow (Or.inl hx0)).mul_const _

/-- **[P0a.4.33b] One-sided power bound on `[1, ∞)`.** For `t ≥ 1` and `Re s ≤ σ`,
`|t^{s−c} y| ≤ |t^{σ−c} y|` (mirror of [P0a.4.9f]). -/
theorem norm_cpow_mul_le_of_one_le {t : ℝ} (ht : 1 ≤ t) (y c : ℂ) {σ : ℝ} {s : ℂ}
    (hs : s.re ≤ σ) : ‖(t : ℂ) ^ (s - c) * y‖ ≤ ‖(t : ℂ) ^ ((σ : ℂ) - c) * y‖ := by
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le ht),
    Complex.sub_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (norm_nonneg _)

/-! ### The tail where it converges -/

/-- **[P0a.4.34]** Where `r^{s−1} f` is integrable on `(ρ, ∞)`, the continued UV piece is the
integral (UV mirror of [P0.E2.c5]). -/
theorem uvPart_eq_integral {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : UVExpansion f) {s : ℂ}
    (hE : s.re < E.order) {ρ : ℝ} (hρ : 0 < ρ)
    (hi : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * f r) (Ioi ρ)) :
    uvPart E ρ s = ∫ r in Ioi ρ, (r : ℂ) ^ (s - 1) * f r := by
  have hrem := integrableOn_uv hf E hE hρ
  have hP : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum E.terms r) (Ioi ρ) := by
    convert hi.sub hrem using 1; funext r; simp only [Pi.sub_apply]; ring
  simp only [uvPart]
  rw [sub_eq_add_neg, ← integral_powerSum_uv_of_coef E.terms
    (coefOf_eq_zero_of_integrableOn_Ioi E.terms hρ hP) hρ, ← integral_add hrem hP]
  congr 1; funext r; ring

/-- **[P0a.4.34a]** The radial tail is the literal integral over `(1, ∞)` where that converges. -/
theorem radialTail_eq_integral {g : ℝ → ℂ} (hg : Nonempty (RadialAdmissible g)) {x : ℂ}
    (hi : IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (x - 1) * g ρ) (Ioi 1)) :
    radialTail g x = ∫ ρ in Ioi (1 : ℝ), (ρ : ℂ) ^ (x - 1) * g ρ := by
  rw [radialTail, dite_eq_left hg]
  exact uvPart_eq_integral hg.some.cont _ (hg.some.order_bounds x).2 one_pos hi

/-- **[P0a.4.36] The tail part of a piece where it converges.** If the weighted lift at `s` is
integrable on `A × (1, ∞)`, the tail part of the piece is integrable, and its integral is
`sphereArea(s − r) ∫_{A × (1, ∞)} weightedLift s`. -/
theorem integral_tail_eq {r : ℕ} {f : DRIntegrand r}
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v))) {A : Set (EuclideanSpace ℝ (Fin r))} {s : ℂ}
    (hs : IntegrableOn (weightedLift r f s) (A ×ˢ Ioi 1)) :
    IntegrableOn (fun v => sphereArea (s - r) * radialTail (f v) (s - r)) A ∧
      ∫ v in A, sphereArea (s - r) * radialTail (f v) (s - r) =
        sphereArea (s - r) * ∫ x in A ×ˢ Ioi 1, weightedLift r f s x := by
  obtain ⟨h1, h2, h3⟩ := setIntegral_prod_volume hs
  have hae : (fun v => sphereArea (s - r) * ∫ ρ in Ioi (1 : ℝ), weightedLift r f s (v, ρ))
      =ᵐ[volume.restrict A] fun v => sphereArea (s - r) * radialTail (f v) (s - r) := by
    filter_upwards [h1] with v hv
    rw [radialTail_eq_integral (hadm v) hv]
    rfl
  exact ⟨(h2.const_mul _).congr hae, by rw [← integral_congr_ae hae, integral_const_mul, h3]⟩

/-- **[P0a.4.36a] A piece where the weighted lift is integrable** is the literal integral
`sphereArea(s − r) ∫_{A × (0, ∞)} weightedLift s`. -/
theorem pieceIntegral_eq_setIntegral {r : ℕ} {f : DRIntegrand r}
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v))) {A : Set (EuclideanSpace ℝ (Fin r))} {s : ℂ}
    (hs : IntegrableOn (weightedLift r f s) (A ×ˢ Ioi 0)) :
    pieceIntegral r f A s = sphereArea (s - r) * ∫ x in A ×ˢ Ioi 0, weightedLift r f s x := by
  obtain ⟨h1, -, h3⟩ := setIntegral_prod_volume hs
  rw [h3, pieceIntegral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h1] with v hv
  obtain ⟨Av⟩ := hadm v
  rw [transverseDR, radialDRAny_eq Av, radialDR_eq_radialIntegral (s := s - r) Av one_pos hv]
  rfl

/-! ### The two pieces at `σ₀` -/

/-- **[P0a.4.37] Limit of the ball piece, without a margin.** Let the weighted lift be integrable on
`A × (0, ∞)` at `σ₀`, and let the tail part of the piece over `A` be continued from all of `ℂ`. Then
every continuation `G` of the piece from a right half-plane tends to the literal piece integral at
`σ₀` on a punctured neighbourhood of `σ₀`. -/
theorem tendsto_of_continuesPiece_rightHalf {r : ℕ} {f : DRIntegrand r}
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v)))
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    {A : Set (EuclideanSpace ℝ (Fin r))} (hA : MeasurableSet A) {σ₀ σ : ℝ}
    (h₀ : IntegrableOn (weightedLift r f σ₀) (A ×ˢ Ioi 0)) {G₁ G : ℂ → ℂ}
    (hT : TailContinues r f A univ G₁) (hG : ContinuesPiece r f A (rightHalf σ) G) :
    Tendsto G (𝓝[≠] (σ₀ : ℂ)) (𝓝 (pieceIntegral r f A σ₀)) := by
  have hlow : IntegrableOn (weightedLift r f σ₀) (A ×ˢ Ioc 0 1) :=
    h₀.mono_set (prod_mono le_rfl Ioc_subset_Ioi_self)
  have hup : IntegrableOn (weightedLift r f σ₀) (A ×ˢ Ioi 1) :=
    h₀.mono_set (prod_mono le_rfl (Ioi_subset_Ioi zero_le_one))
  have hSup : MeasurableSet (A ×ˢ Ioi (1 : ℝ)) := hA.prod measurableSet_Ioi
  have hbup : ∀ s : ℂ, s.re ≤ σ₀ → ∀ x ∈ A ×ˢ Ioi (1 : ℝ),
      ‖weightedLift r f s x‖ ≤ ‖weightedLift r f σ₀ x‖ := fun s hs x hx => by
    simp only [weightedLift_eq]
    exact norm_cpow_mul_le_of_one_le (le_of_lt hx.2) _ _ hs
  -- the tail, from the left
  have hT₀ : Tendsto G₁ (𝓝[≠] (σ₀ : ℂ))
      (𝓝 (sphereArea ((σ₀ : ℂ) - r) * ∫ x in A ×ˢ Ioi 1, weightedLift r f σ₀ x)) := by
    refine tendsto_nhdsNE_of_tendsto_comp (hT.1 _ (mem_univ _)) (tendsto_ofReal_nhdsLT σ₀) ?_
    refine (tendsto_sphereArea_mul_setIntegral hmeas hSup
      (fun x hx => zero_lt_one.trans hx.2) nhdsWithin_le_nhds hup.norm ?_).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hbup t (le_of_lt ht)
    · have h2 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hT.2) σ₀ (mem_univ _)
      filter_upwards [(tendsto_ofReal_nhdsLT σ₀).eventually h2, self_mem_nhdsWithin] with t h ht
      rcases h with h | h
      · rw [h.2, (integral_tail_eq hadm (integrableOn_weightedLift_of_bound hmeas hSup hup.norm
          (hbup t (le_of_lt ht)))).2]
      · exact absurd (mem_univ _) h
  -- the part `ρ ≤ 1`, from the right
  have hP₀ : Tendsto (G - G₁) (𝓝[≠] (σ₀ : ℂ))
      (𝓝 (sphereArea ((σ₀ : ℂ) - r) * ∫ x in A ×ˢ Ioc 0 1, weightedLift r f σ₀ x)) := by
    have hm : MeromorphicOn (G - G₁) univ := hG.1.sub hT.1
    refine tendsto_nhdsNE_of_tendsto_comp (hm _ (mem_univ _)) (tendsto_ofReal_nhdsGT σ₀) ?_
    refine (tendsto_sphereArea_mul_setIntegral hmeas (hA.prod measurableSet_Ioc)
      (fun x hx => hx.2.1) nhdsWithin_le_nhds hlow.norm ?_).congr' ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht x hx
      simp only [weightedLift_eq]
      exact norm_cpow_mul_le_of_le_one hx.2.1 hx.2.2 _ _ (le_of_lt ht)
    · have h := eventually_eq_of_codiscreteWithin hm
        (fun z (hz : z ∈ rightHalf σ₀) => analyticAt_lowPart hA hlow hz)
        (isPreconnected_rightHalf σ₀) (isOpen_rightHalf (max σ σ₀))
        (rightHalf_mono (le_max_right σ σ₀)) (rightHalf_nonempty _) (by
          filter_upwards [hG.2.filter_mono (codiscreteWithin_mono
            (rightHalf_mono (le_max_left σ σ₀))), hT.2.filter_mono (codiscreteWithin_mono
            (subset_univ _)), self_mem_codiscreteWithin _] with s h1 h2 h3
          have hs : σ₀ ≤ s.re := (le_max_right σ σ₀).trans (le_of_lt h3)
          rw [Pi.sub_apply, h1.2, h2.2, pieceIntegral_eq_add_of_tail hadm
            (integrableOn_weightedLift_Ioc hA hs hlow) h2.1, add_sub_cancel_right]) σ₀
      filter_upwards [(tendsto_ofReal_nhdsGT σ₀).eventually h, self_mem_nhdsWithin] with t h ht
      exact (h (show σ₀ < (t : ℂ).re from ht)).symm
  obtain ⟨hTi, hTv⟩ := integral_tail_eq hadm hup
  rw [pieceIntegral_eq_add_of_tail hadm hlow hTi, hTv]
  exact (hP₀.add hT₀).congr fun s => by simp

/-- **[P0a.4.38] Limit of the outer piece from the left.** If the weighted lift is integrable on
`A × (0, ∞)` at `σ₁ < σ₀` and at `σ₀`, every continuation `G` of the piece over `A` from a left
half-plane `Re s < σ_UV`, `σ_UV > σ₁`, tends to the literal piece integral at `σ₀` on a punctured
neighbourhood of `σ₀`. -/
theorem tendsto_of_continuesPiece_leftHalf {r : ℕ} {f : DRIntegrand r}
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v)))
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    {A : Set (EuclideanSpace ℝ (Fin r))} (hA : MeasurableSet A) {σ₀ σ₁ σUV : ℝ}
    (hσ₁ : σ₁ < σ₀) (hUV : σ₁ < σUV)
    (h₁ : IntegrableOn (weightedLift r f σ₁) (A ×ˢ Ioi 0))
    (h₀ : IntegrableOn (weightedLift r f σ₀) (A ×ˢ Ioi 0)) {G : ℂ → ℂ}
    (hG : ContinuesPiece r f A (leftHalf σUV) G) :
    Tendsto G (𝓝[≠] (σ₀ : ℂ)) (𝓝 (pieceIntegral r f A σ₀)) := by
  have hS : MeasurableSet (A ×ˢ Ioi (0 : ℝ)) := hA.prod measurableSet_Ioi
  have hb : ∀ t : ℝ, σ₁ < t → t < σ₀ → ∀ x ∈ A ×ˢ Ioi (0 : ℝ), ‖weightedLift r f t x‖ ≤
      ‖weightedLift r f σ₁ x‖ + ‖weightedLift r f σ₀ x‖ := fun t h1 h2 x hx => by
    simp only [weightedLift_eq]
    exact norm_cpow_mul_le_add hx.2 _ _ (le_of_lt h1) (le_of_lt h2)
  have hbi := h₁.norm.add h₀.norm
  have hIoo : ∀ᶠ t in 𝓝[<] σ₀, t ∈ Ioo σ₁ σ₀ := Ioo_mem_nhdsLT hσ₁
  refine tendsto_nhdsNE_of_tendsto_comp (hG.1 _ (mem_univ _)) (tendsto_ofReal_nhdsLT σ₀) ?_
  rw [pieceIntegral_eq_setIntegral hadm h₀]
  refine (tendsto_sphereArea_mul_setIntegral hmeas hS (fun x hx => hx.2) nhdsWithin_le_nhds hbi
    (hIoo.mono fun t ht => hb t ht.1 ht.2)).congr' ?_
  have hUo : IsOpen (rightHalf σ₁ ∩ leftHalf σ₀ ∩ leftHalf σUV) :=
    ((isOpen_rightHalf σ₁).inter (isOpen_leftHalf σ₀)).inter (isOpen_leftHalf σUV)
  obtain ⟨a, ha₁, ha⟩ := exists_between (lt_min hσ₁ hUV)
  have h := eventually_eq_of_codiscreteWithin hG.1
    (fun z (hz : z ∈ rightHalf σ₁ ∩ leftHalf σ₀) =>
      analyticAt_pieceIntegral_of_weighted hadm hA h₁ h₀ hz.1 hz.2)
    ((convex_halfSpace_re_gt σ₁).inter (convex_halfSpace_re_lt σ₀)).isPreconnected hUo
    inter_subset_left
    ⟨(a : ℂ), ⟨ha₁, ha.trans_le (min_le_left _ _)⟩, ha.trans_le (min_le_right _ _)⟩
    ((hG.2.filter_mono (codiscreteWithin_mono inter_subset_right)).mono fun s hs => hs.2) σ₀
  filter_upwards [(tendsto_ofReal_nhdsLT σ₀).eventually h, hIoo] with t h ht
  rw [h ⟨ht.1, ht.2⟩, pieceIntegral_eq_setIntegral hadm
    (integrableOn_weightedLift_of_bound hmeas hS hbi (hb t ht.1 ht.2))]

/-! ### Assembly -/

/-- **[P0a.4.39a] The regulated value from punctured limits.** If the continued pieces at a stable
radius have finite limits `c₁`, `c₂` on a punctured neighbourhood of `s₀`, the regulated value at
`s₀` is `c₁ + c₂`. -/
theorem splitDR_apply_of_tendsto {r : ℕ} {f : DRIntegrand r} {R₀ : ℝ} (hst : StableRadius r f R₀)
    {G₁ G₂ : ℂ → ℂ} (h₁ : IRContinues r f R₀ G₁) (h₂ : UVContinues r f R₀ G₂) {s₀ c₁ c₂ : ℂ}
    (ht₁ : Tendsto G₁ (𝓝[≠] s₀) (𝓝 c₁)) (ht₂ : Tendsto G₂ (𝓝[≠] s₀) (𝓝 c₂)) :
    splitDR r f s₀ = c₁ + c₂ := by
  have hsv : splitValue r f R₀ =ᶠ[𝓝[≠] s₀] G₁ + G₂ :=
    (mem_codiscrete_iff_forall_mem_nhdsNE.mp (splitValue_eventuallyEq h₁ h₂)) s₀
  have ht : Tendsto (splitValue r f R₀) (𝓝[≠] s₀) (𝓝 (c₁ + c₂)) := (ht₁.add ht₂).congr' hsv.symm
  have hn := meromorphicNFOn_splitValue r f R₀ (mem_univ s₀)
  have ha := hn.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hn.meromorphicAt).mp ⟨_, ht⟩)
  rw [splitDR_eq hst]
  exact tendsto_nhds_unique (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht

/-- **[P0a.4.39b]** Every radius beyond a stable radius is stable. -/
theorem StableRadius.mono {r : ℕ} {f : DRIntegrand r} {R₀ R : ℝ} (h : StableRadius r f R₀)
    (hR : R₀ ≤ R) : StableRadius r f R :=
  ⟨h.1.trans_le hR, fun R' hR' => ⟨(h.2 R' (hR.trans hR')).1, (h.2 R' (hR.trans hR')).2.1,
    (h.2 R' (hR.trans hR')).2.2.trans (h.2 R hR).2.2.symm⟩⟩

/-- **[P0a.4.39] Agreement with Lebesgue integration from the outer piece alone.** Let `f` be
admissible with integrable lift to `ℝʳ × ℝᵐ`, `m ≥ 1`, and let `R₀` be a stable radius. Suppose that
for some `σ₁ < r + m` the weighted lift is integrable over `|v| ≥ R₀` at `σ₁`, and that the outer
piece is continued from `Re s < σ_UV` with `σ_UV > σ₁`. Then the regulated value in dimension
`r + m` is the Lebesgue integral. -/
theorem radialDimReg_eq_lebesgue_of_outer (r m : ℕ) (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) {R₀ : ℝ} (hst : StableRadius r f R₀) {σ₁ σUV : ℝ}
    (hσ₁ : σ₁ < ((r + m : ℕ) : ℝ)) (hUV : σ₁ < σUV) {G₂ : ℂ → ℂ}
    (hG₂ : ContinuesPiece r f (Metric.ball 0 R₀)ᶜ (leftHalf σUV) G₂)
    (h₁ : IntegrableOn (weightedLift r f σ₁) ((Metric.ball 0 R₀)ᶜ ×ˢ Ioi 0)) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r f =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m), f x.1 ‖x.2‖ := by
  obtain ⟨-, hadm⟩ := splitGood_of_mem_admissible hf
  have hmeas := measurable_uncurry_of_mem_admissible hf
  obtain ⟨T, hT⟩ := exists_tailContinues_of_mem_admissible hf R₀
  obtain ⟨⟨G₁, σ, hG₁⟩, -, -⟩ := hst.2 R₀ le_rfl
  have h₀ := integrableOn_weightedLift_of_mem_admissible hm hf hint
  have hB : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R₀) := measurableSet_ball
  rw [← ofReal_natCast] at h₀ ⊢
  change splitDR r f _ = _
  rw [splitDR_apply_of_tendsto hst ⟨σ, hG₁⟩ ⟨σUV, hG₂⟩
    (tendsto_of_continuesPiece_rightHalf hadm hmeas hB
      (h₀.mono_set (prod_mono (subset_univ _) le_rfl)) hT hG₁)
    (tendsto_of_continuesPiece_leftHalf hadm hmeas hB.compl hσ₁ hUV h₁
      (h₀.mono_set (prod_mono (subset_univ _) le_rfl)) hG₂), ofReal_natCast]
  have hae : (fun v => transverseDR ((r + m : ℕ) : ℂ) r f v) =ᵐ[volume]
      fun v => ∫ k : EuclideanSpace ℝ (Fin m), f v ‖k‖ := by
    filter_upwards [hint.prod_right_ae] with v hv
    exact transverseDR_natCast hm (hadm v) hv
  have hTi : Integrable (transverseDR ((r + m : ℕ) : ℂ) r f) :=
    hint.integral_prod_left.congr hae.symm
  rw [pieceIntegral, pieceIntegral, integral_add_compl hB hTi, integral_congr_ae hae,
    ← integral_prod _ hint]
  rfl

end DR

end DISFact
