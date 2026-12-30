import DISFact.DimReg.SplitDR
import DISFact.DimReg.SplitUVTerms
import DISFact.DimReg.LimitCont
import DISFact.DimReg.EndpointBetaGen

/-!
# [P5.V.1.X8.1] Complex conjugation of the regulated integrals

For every integrand `f`: the split continuation of `conj f` at `s` is the conjugate of that of `f` at `conj s`. The same holds
for the radial continuation, the endpoint integral and the continued limit `η → 0`. Also: a term that does not depend on the
loop momentum drops out of the split continuation, at every `s`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate

/-- **[P5.V.1.X8.1a]** The function `z ↦ conj (F (conj z))`. -/
noncomputable def cj (F : ℂ → ℂ) : ℂ → ℂ := fun z => conj (F (conj z))

/-- **[P5.V.1.X8.1a]** It is an involution. -/
theorem cj_cj (F : ℂ → ℂ) : cj (cj F) = F := funext fun z => by simp [cj]

/-- **[P5.V.1.X8.1b]** Conjugation maps punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_conj_nhdsNE (x : ℂ) : Tendsto (fun z : ℂ => conj z) (𝓝[≠] x) (𝓝[≠] (conj x)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuous_conj.continuousAt.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hz h => hz ((starRingEnd ℂ).injective h))

/-- **[P5.V.1.X8.1c]** Analytic functions. -/
theorem analyticAt_cj {F : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ F (conj x)) : AnalyticAt ℂ (cj F) x := by
  rw [analyticAt_iff_eventually_differentiableAt] at h ⊢
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 x) (𝓝 (conj x)) := continuous_conj.continuousAt
  filter_upwards [hc.eventually h] with z hz
  have := hz.conj_conj
  rw [conj_conj] at this
  exact this

/-- **[P5.V.1.X8.1d]** Meromorphic functions. -/
theorem meromorphicAt_cj {F : ℂ → ℂ} {x : ℂ} (h : MeromorphicAt F (conj x)) : MeromorphicAt (cj F) x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, (analyticAt_cj hn).congr (Eventually.of_forall fun z => ?_)⟩
  simp [cj]

/-- **[P5.V.1.X8.1e]** Functions in meromorphic normal form. -/
theorem meromorphicNFAt_cj {F : ℂ → ℂ} {x : ℂ} (h : MeromorphicNFAt F (conj x)) : MeromorphicNFAt (cj F) x := by
  have hc : Tendsto (fun z : ℂ => conj z) (𝓝 x) (𝓝 (conj x)) := continuous_conj.continuousAt
  rcases h with h | ⟨n, g, h1, h2, h3⟩
  · left
    filter_upwards [hc.eventually h] with z hz
    simp only [cj, hz, Pi.zero_apply, map_zero]
  · right
    refine ⟨n, cj g, analyticAt_cj h1, by simpa [cj] using h2, ?_⟩
    filter_upwards [hc.eventually h3] with z hz
    simp [cj, hz, map_zpow₀]

/-- **[P5.V.1.X8.1f]** Discrete exceptional sets in a symmetric set. -/
theorem tendsto_conj_codiscreteWithin {H : Set ℂ} (hH : ∀ z ∈ H, conj z ∈ H) :
    Tendsto (fun z : ℂ => conj z) (codiscreteWithin H) (codiscreteWithin H) := by
  intro A hA
  rw [mem_map]
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE] at hA ⊢
  intro x hx
  filter_upwards [tendsto_conj_nhdsNE x (hA _ (hH x hx))] with z hz
  rcases hz with h | h
  · exact .inl h
  · exact .inr fun hz => h (hH z hz)

/-! ### The radial continuation -/

/-- **[P5.V.1.X8.1g]** Powers of a nonnegative base. -/
theorem conj_cpow_ofReal {x : ℝ} (hx : 0 ≤ x) (z : ℂ) : conj ((x : ℂ) ^ z) = (x : ℂ) ^ conj z := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm), conj_ofReal]

/-- **[P5.V.1.X8.1g]** The conjugate terms of an expansion. -/
noncomputable def cjTerms (L : List (ℂ × ℂ)) : List (ℂ × ℂ) := L.map fun t => (conj t.1, conj t.2)

/-- **[P5.V.1.X8.1g]** -/
theorem powerSum_cj (L : List (ℂ × ℂ)) {x : ℝ} (hx : 0 ≤ x) : powerSum (cjTerms L) x = conj (powerSum L x) := by
  unfold powerSum cjTerms
  rw [map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp [conj_cpow_ofReal hx]

/-- **[P5.V.1.X8.1g]** -/
theorem powerSumIntegral_cj (L : List (ℂ × ℂ)) {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    powerSumIntegral (cjTerms L) x (conj s) = conj (powerSumIntegral L x s) := by
  unfold powerSumIntegral cjTerms
  rw [map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp [conj_cpow_ofReal hx]

/-- **[P5.V.1.X8.1h]** The conjugate small-`r` expansion. -/
noncomputable def IRExpansion.conj {f : ℝ → ℂ} (E : IRExpansion f) : IRExpansion fun x => starRingEnd ℂ (f x) where
  terms := cjTerms E.terms
  order := E.order
  bound := by
    refine (E.bound.norm_left.congr' ?_ EventuallyEq.rfl).of_norm_left
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [powerSum_cj _ (le_of_lt hx), ← map_sub, norm_conj]

/-- **[P5.V.1.X8.1h]** The conjugate large-`r` expansion. -/
noncomputable def UVExpansion.conj {f : ℝ → ℂ} (E : UVExpansion f) : UVExpansion fun x => starRingEnd ℂ (f x) where
  terms := cjTerms E.terms
  order := E.order
  bound := by
    refine (E.bound.norm_left.congr' ?_ EventuallyEq.rfl).of_norm_left
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [powerSum_cj _ hx, ← map_sub, norm_conj]

/-- **[P5.V.1.X8.1h]** The conjugate admissibility data. -/
noncomputable def RadialAdmissible.conj {f : ℝ → ℂ} (A : RadialAdmissible f) : RadialAdmissible fun x => starRingEnd ℂ (f x) where
  cont := continuous_conj.comp_continuousOn A.cont
  ir N := (A.ir N).conj
  ir_order := A.ir_order
  uv N := (A.uv N).conj
  uv_order := A.uv_order

/-- **[P5.V.1.X8.1i]** -/
theorem irPart_conj {f : ℝ → ℂ} (E : IRExpansion f) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℂ) :
    irPart E.conj ρ (conj s) = conj (irPart E ρ s) := by
  unfold irPart
  rw [map_add, intervalIntegral.integral_of_le hρ, intervalIntegral.integral_of_le hρ, ← integral_conj]
  refine congrArg₂ (· + ·) (setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) (powerSumIntegral_cj _ hρ s)
  simp only [IRExpansion.conj]
  rw [powerSum_cj _ hx.1.le, map_mul, conj_cpow_ofReal hx.1.le, map_sub, map_sub, map_one]

/-- **[P5.V.1.X8.1i]** -/
theorem uvPart_conj {f : ℝ → ℂ} (E : UVExpansion f) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℂ) :
    uvPart E.conj ρ (conj s) = conj (uvPart E ρ s) := by
  unfold uvPart
  rw [map_sub, ← integral_conj]
  refine congrArg₂ (· - ·) (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_) (powerSumIntegral_cj _ hρ s)
  have hx0 : 0 ≤ x := hρ.trans (le_of_lt hx)
  simp only [UVExpansion.conj]
  rw [powerSum_cj _ hx0, map_mul, conj_cpow_ofReal hx0, map_sub, map_sub, map_one]

/-- **[P5.V.1.X8.1j] The radial continuation of the conjugate.** -/
theorem radialDRAny_conj (f : ℝ → ℂ) (s : ℂ) : radialDRAny (fun x => conj (f x)) s = conj (radialDRAny f (conj s)) := by
  by_cases h : Nonempty (RadialAdmissible f)
  · obtain ⟨A⟩ := h
    have hc : cutoffOrder s = cutoffOrder (conj s) := by simp [cutoffOrder]
    rw [radialDRAny_eq A.conj, radialDRAny_eq A]
    unfold radialDR
    rw [map_add, ← irPart_conj _ zero_le_one, ← uvPart_conj _ zero_le_one, conj_conj, hc]
    rfl
  · have h' : ¬ Nonempty (RadialAdmissible fun x => conj (f x)) := fun ⟨A⟩ => h ⟨by simpa using A.conj⟩
    unfold radialDRAny
    rw [dite_eq_right h, dite_eq_right h', map_zero]

/-! ### The split continuation -/

/-- **[P5.V.1.X8.1k]** The area factor. -/
theorem sphereArea_conj (s : ℂ) : sphereArea (conj s) = conj (sphereArea s) := by
  unfold sphereArea
  rw [map_div₀, map_mul, conj_cpow_ofReal Real.pi_pos.le, ← Gamma_conj, map_div₀, map_ofNat]

/-- **[P5.V.1.X8.1k]** The transverse continuation. -/
theorem transverseDR_conj {r : ℕ} (f : DRIntegrand r) (s : ℂ) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (fun v ρ => conj (f v ρ)) v = conj (transverseDR (conj s) r f v) := by
  unfold transverseDR
  rw [map_mul, ← sphereArea_conj, radialDRAny_conj]
  simp

/-- **[P5.V.1.X8.1l]** Continuation of a piece from a symmetric set. -/
theorem ContinuesPiece.conj {r : ℕ} {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))} {H : Set ℂ} {G : ℂ → ℂ}
    (hH : ∀ z ∈ H, starRingEnd ℂ z ∈ H) (h : ContinuesPiece r f A H G) :
    ContinuesPiece r (fun v ρ => starRingEnd ℂ (f v ρ)) A H (cj G) := by
  refine ⟨fun z _ => meromorphicAt_cj (h.1 _ (mem_univ _)), ?_⟩
  filter_upwards [(tendsto_conj_codiscreteWithin hH).eventually h.2] with s hs
  have e : transverseDR s r (fun v ρ => starRingEnd ℂ (f v ρ)) = fun v => starRingEnd ℂ (transverseDR (starRingEnd ℂ s) r f v) :=
    funext fun v => transverseDR_conj f s v
  constructor
  · rw [e]
    exact conjCLE.toContinuousLinearMap.integrable_comp hs.1
  · unfold pieceIntegral at hs ⊢
    rw [e, integral_conj, ← hs.2]
    rfl

/-- **[P5.V.1.X8.1m]** The conjugate of a stable radius. -/
theorem StableRadius.conj {r : ℕ} {f : DRIntegrand r} {R₀ : ℝ} (h : StableRadius r f R₀) :
    StableRadius r (fun v ρ => starRingEnd ℂ (f v ρ)) R₀ ∧
      splitValue r (fun v ρ => starRingEnd ℂ (f v ρ)) R₀ = cj (splitValue r f R₀) := by
  have hR : ∀ σ : ℝ, ∀ z ∈ rightHalf σ, starRingEnd ℂ z ∈ rightHalf σ := fun σ z hz => by simpa [rightHalf] using hz
  have hL : ∀ σ : ℝ, ∀ z ∈ leftHalf σ, starRingEnd ℂ z ∈ leftHalf σ := fun σ z hz => by simpa [leftHalf] using hz
  have key : ∀ R, R₀ ≤ R → (∃ G, IRContinues r (fun v ρ => starRingEnd ℂ (f v ρ)) R G) ∧
      (∃ G, UVContinues r (fun v ρ => starRingEnd ℂ (f v ρ)) R G) ∧
      splitValue r (fun v ρ => starRingEnd ℂ (f v ρ)) R = cj (splitValue r f R) := fun R h0 => by
    obtain ⟨⟨G₁, σ₁, h₁⟩, ⟨G₂, σ₂, h₂⟩, -⟩ := h.2 R h0
    have i₁ : IRContinues r (fun v ρ => starRingEnd ℂ (f v ρ)) R (cj G₁) := ⟨σ₁, h₁.conj (hR σ₁)⟩
    have i₂ : UVContinues r (fun v ρ => starRingEnd ℂ (f v ρ)) R (cj G₂) := ⟨σ₂, h₂.conj (hL σ₂)⟩
    refine ⟨⟨_, i₁⟩, ⟨_, i₂⟩, eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_splitValue _ _ _)
      (fun z _ => meromorphicNFAt_cj (meromorphicNFOn_splitValue r f R (mem_univ _)))
      ((splitValue_eventuallyEq i₁ i₂).trans ?_)⟩
    have h3 := splitValue_eventuallyEq (R := R) ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
    filter_upwards [(tendsto_conj_codiscreteWithin (H := univ) fun _ _ => mem_univ _).eventually h3] with z hz
    simp only [cj, hz, Pi.add_apply, map_add]
  refine ⟨⟨h.1, fun R h0 => ⟨(key R h0).1, (key R h0).2.1, ?_⟩⟩, (key R₀ le_rfl).2.2⟩
  rw [(key R h0).2.2, (key R₀ le_rfl).2.2, (h.2 R h0).2.2]

/-- **[P5.V.1.X8.1] The split continuation [P0.d38] of the conjugate**, for every integrand and every `s`. -/
theorem splitDR_conj {r : ℕ} (f : DRIntegrand r) (s : ℂ) :
    splitDR r (fun v ρ => conj (f v ρ)) s = conj (splitDR r f (conj s)) := by
  by_cases h : ∃ R₀, StableRadius r f R₀
  · obtain ⟨R₀, h⟩ := h
    rw [splitDR_eq h.conj.1, splitDR_eq h, h.conj.2]
    rfl
  · have h' : ¬ ∃ R₀, StableRadius r (fun v ρ => conj (f v ρ)) R₀ := fun ⟨R₀, h0⟩ => h ⟨R₀, by simpa using h0.conj.1⟩
    unfold splitDR
    rw [dite_eq_right h, dite_eq_right h']
    simp

/-- **[P5.V.1.X8.1n]** The split continuation depends on the transverse continuation only. -/
theorem splitDR_congr_transverse {r : ℕ} {f g : DRIntegrand r} (h : ∀ s v, transverseDR s r f v = transverseDR s r g v) :
    splitDR r f = splitDR r g := by
  have e0 : ∀ s, transverseDR s r f = transverseDR s r g := fun s => funext (h s)
  have e1 : IRContinues r f = IRContinues r g := by
    funext R G; unfold IRContinues ContinuesPiece pieceIntegral; simp only [e0]
  have e2 : UVContinues r f = UVContinues r g := by
    funext R G; unfold UVContinues ContinuesPiece pieceIntegral; simp only [e0]
  have e3 : splitValue r f = splitValue r g := by
    funext R; unfold splitValue irValue uvValue; rw [e1, e2]
  have e4 : StableRadius r f = StableRadius r g := by
    funext R; unfold StableRadius; simp only [e1, e2, e3]
  unfold splitDR
  rw [e3, e4]

/-- **[P5.V.1.X8.1o] A constant drops out** of the split continuation of any integrand, at every `s`. -/
theorem splitDR_add_const {r : ℕ} (f : DRIntegrand r) (c : ℂ) : splitDR r (fun v ρ => f v ρ + c) = splitDR r f := by
  refine splitDR_congr_transverse fun s v => ?_
  unfold transverseDR
  congr 1
  have hc := nonempty_radialAdmissible_const c
  by_cases h : Nonempty (RadialAdmissible (f v))
  · have := radialDRAny_add_smul h hc 1 (s - r)
    simp only [one_mul] at this
    rw [this, radialDRAny_const, add_zero]
  · have h' : ¬ Nonempty (RadialAdmissible fun ρ => f v ρ + c) := fun ⟨A⟩ => h
      ⟨(A.addSmul hc.some (-1)).congr fun ρ _ => by ring⟩
    unfold radialDRAny
    rw [dite_eq_right h, dite_eq_right h']

/-! ### The endpoint integral -/

/-- **[P5.V.1.X8.1p]** The conjugate endpoint data. -/
noncomputable def EndpointData.conj {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) : EndpointData (fun x => starRingEnd ℂ (g x)) L where
  L_pos := D.L_pos
  cont := continuous_conj.comp_continuousOn D.cont
  lo := D.lo.conj
  lo_order := D.lo_order
  hi := D.hi.conj
  hi_order := D.hi_order

/-- **[P5.V.1.X8.1p] The endpoint integral [P0.E2.d4] of the conjugate.** -/
theorem endpointRegAny_conj (g : ℝ → ℂ) (L : ℝ) : endpointRegAny (fun x => conj (g x)) L = conj (endpointRegAny g L) := by
  by_cases h : Nonempty (EndpointData g L)
  · obtain ⟨D⟩ := h
    have hL := D.L_pos
    rw [endpointRegAny_eq D.conj, endpointRegAny_eq D]
    unfold endpointReg
    have h1 := irPart_conj D.lo (ρ := L / 2) (by linarith) 1
    have h2 := irPart_conj D.hi (ρ := L - L / 2) (by linarith) 1
    rw [map_one] at h1 h2
    rw [map_add, ← h1, ← h2]
    rfl
  · have h' : ¬ Nonempty (EndpointData (fun x => conj (g x)) L) := fun ⟨D⟩ => h ⟨by simpa using D.conj⟩
    unfold endpointRegAny
    rw [dite_eq_right h, dite_eq_right h', map_zero]

/-- **[P5.V.1.X8.1q]** The reflected endpoint data. -/
noncomputable def EndpointData.refl {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) : EndpointData (fun x => g (L - x)) L where
  L_pos := D.L_pos
  cont := continuousOn_reflect D.cont
  lo := D.hi
  lo_order := D.hi_order
  hi := ⟨D.lo.terms, D.lo.order, by simpa only [sub_sub_cancel] using D.lo.bound⟩
  hi_order := D.lo_order

/-- **[P5.V.1.X8.1q] The endpoint integral is invariant under `x ↦ L - x`.** -/
theorem endpointRegAny_reflect (g : ℝ → ℂ) (L : ℝ) : endpointRegAny (fun x => g (L - x)) L = endpointRegAny g L := by
  by_cases h : Nonempty (EndpointData g L)
  · obtain ⟨D⟩ := h
    rw [endpointRegAny_eq D.refl, endpointRegAny_eq D]
    unfold endpointReg EndpointData.refl irPart
    simp only [sub_sub_cancel, sub_half]
    ring
  · have h' : ¬ Nonempty (EndpointData (fun x => g (L - x)) L) := fun ⟨D⟩ => h ⟨by simpa using D.refl⟩
    unfold endpointRegAny
    rw [dite_eq_right h, dite_eq_right h']

/-! ### The continued limit -/

/-- **[P5.V.1.X8.1r]** -/
theorem IsLimCont.conj {v v' : ℝ → ℂ → ℂ} (hv : ∀ z : ℂ, z.re < 0 → ∀ η, 0 < η → v' η z = starRingEnd ℂ (v η (starRingEnd ℂ z)))
    {G : ℂ → ℂ} {r : ℝ} (h : IsLimCont v G r) : IsLimCont v' (cj G) r := by
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) r, starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_conj]
  refine ⟨fun z hz => meromorphicNFAt_cj (h.1 (hb z hz)), fun z hz hr => ?_⟩
  refine ((continuous_conj.tendsto _).comp (h.2 _ (hb z hz) (by simpa using hr))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (hv z hr η hη).symm

/-- **[P5.V.1.X8.1s] The continued limit [P0.d41] of the conjugate.** Only `Re ε < 0` and `η > 0` are needed. -/
theorem limCont_conj {v v' : ℝ → ℂ → ℂ} (hv : ∀ z : ℂ, z.re < 0 → ∀ η, 0 < η → v' η z = conj (v η (conj z))) (ε : ℂ) :
    limCont v' ε = conj (limCont v (conj ε)) := by
  have hv' : ∀ z : ℂ, z.re < 0 → ∀ η, 0 < η → v η z = conj (v' η (conj z)) := fun z hz η hη => by
    rw [hv _ (by simpa using hz) η hη, conj_conj, conj_conj]
  by_cases h : ∃ p : (ℂ → ℂ) × ℝ, ‖ε‖ < p.2 ∧ IsLimCont v p.1 p.2
  · obtain ⟨⟨G, r⟩, h1, h2⟩ := h
    rw [limCont_eq (h2.conj hv) h1, limCont_eq h2 (by rwa [norm_conj])]
    rfl
  · have h1 : ¬ ∃ p : (ℂ → ℂ) × ℝ, ‖conj ε‖ < p.2 ∧ IsLimCont v p.1 p.2 := by rwa [norm_conj]
    have h2 : ¬ ∃ p : (ℂ → ℂ) × ℝ, ‖ε‖ < p.2 ∧ IsLimCont v' p.1 p.2 := fun ⟨p, a, b⟩ =>
      h ⟨(cj p.1, p.2), a, b.conj hv'⟩
    unfold limCont
    rw [dite_eq_right h1, dite_eq_right h2, map_zero]

end DISFact.DR
