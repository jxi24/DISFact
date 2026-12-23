import DISFact.Assembly.DimRegTermLimit

/-!
# [R.15c.1] helpers: tree terms from a finite `ε`-decomposition

[R.15c.1.h22] gives the per-term statement of [R.15c.1.h15] for a remainder term of a tree graph
under the hypotheses (a)–(d) of [R.15c.1.h18] on the integrand [GE.E29]. Here these hypotheses are
reduced to statements that do not mix `η` and `ε` (`NOTES/blockers/B61.md`, "Progress
(agent-r15c1-limits)"):

* [R.15c.1.h85] the `d = 4` bridge for the integrated value: [GE.E29] at `ε = 0` (no hard
  direction, `l_reg² = 0`) is [GE.E15p] as soon as the pre-integrands agree, [GE.E26] at `d = 4`
  with [GE.E13];
* [R.15c.1.h86] (a)–(d) of [R.15c.1.h14] for a family that is a finite sum
  `∑ⱼ cⱼ(ε) Fⱼ(ℓ, η)`, with `cⱼ` continuous at `0` and each `Fⱼ` dominated, measurable and
  convergent as `η → 0⁺`;
* [R.15c.1.h87] the per-term statement for a remainder term of a tree graph from such a
  decomposition of [GE.E29] and the bridge [R.15c.1.h85]: the `ε → 0` limit (d) then comes for free;
* [R.15c.1.h88] the decomposition of [GE.E29] from one of the pre-integrand [GE.E26] in `d`, with
  each piece integrable over the free minus components.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[R.15c.1.h85] The `d = 4` bridge, integrated:** if the `d`-dimensional pre-integrand
[GE.E26] without hard direction (`dir = 0`, `l_reg² = 0`, scheme `r = 2`) agrees at `d = 4` with
the four-dimensional pre-integrand [GE.E13], then [GE.E29] at `ε = 0` (no hard factor) is the
four-dimensional value [GE.E15p] in `(ℓ⁺, ℓ_T)` at finite `η`. Old → new (B99 (A), project lead
2026-12-22): right side [GE.E15] → [GE.E15p], its former body; [GE.E15] is now in `(ℓ⁻, ℓ_T)` and equals
this only after integration ([R.15c.1.m16]). -/
theorem termEvalDAt_zero_eq_termEvalPlusAt {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ)
    (hb : ∀ (L : GE.FullLoop Γ) (η : ℝ),
      GE.preIntegrandD t ⟨0, L, 0, true⟩ η 4 = GE.preIntegrand t L η)
    (ℓ : LoopMomenta Γ) (η : ℝ) :
    GE.termEvalDAt t false 0 0 ℓ η 0 = GE.termEvalPlusAt t ℓ η := by
  have h4 : (4 : ℂ) - 2 * 0 = 4 := by ring
  simp only [GE.termEvalDAt, GE.termEvalPlusAt, Bool.false_eq_true, ↓reduceIte, mul_one, h4, hb]

/-- **[R.15c.1.h86] Hypotheses of [R.15c.1.h14] from a finite `ε`-decomposition.** Let
`g ℓ η ε = ∑ⱼ cⱼ(ε) Fⱼ(ℓ, η)` for `ε` near `0` and `η > 0`, with each `cⱼ` continuous at `0`, and
each `Fⱼ` measurable and dominated by an integrable `Bⱼ` for small `η > 0`, with pointwise limits
`F0ⱼ` as `η → 0⁺`. Then (a)–(d) of [R.15c.1.h14] hold with the bound `∑ⱼ (‖cⱼ(0)‖ + 1) Bⱼ` and
the `η`-limits `G ℓ ε = ∑ⱼ cⱼ(ε) F0ⱼ(ℓ)`, whose `ε → 0` limit is `∑ⱼ cⱼ(0) F0ⱼ(ℓ)`. -/
theorem dominated_hyps_of_decomp {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) {g : X → ℝ → ℂ → ℂ} {c : ι → ℂ → ℂ} {F : ι → X → ℝ → ℂ} {F0 : ι → X → ℂ}
    {B : ι → X → ℝ}
    (hdec : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ η : ℝ, 0 < η → ∀ ℓ, g ℓ η ε = ∑ j ∈ s, c j ε * F j ℓ η)
    (hc : ∀ j ∈ s, ContinuousAt (c j) 0) (hB : ∀ j ∈ s, Integrable (B j) μ)
    (hmeas : ∀ j ∈ s, ∀ᶠ η in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun ℓ => F j ℓ η) μ)
    (hbound : ∀ j ∈ s, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ, ‖F j ℓ η‖ ≤ B j ℓ)
    (hlim : ∀ j ∈ s, ∀ᵐ ℓ ∂μ, Tendsto (F j ℓ) (𝓝[>] 0) (𝓝 (F0 j ℓ))) :
    Integrable (fun ℓ => ∑ j ∈ s, (‖c j 0‖ + 1) * B j ℓ) μ ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun ℓ => g ℓ η ε) μ) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ,
        ‖g ℓ η ε‖ ≤ ∑ j ∈ s, (‖c j 0‖ + 1) * B j ℓ) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ ∂μ,
        Tendsto (fun η => g ℓ η ε) (𝓝[>] 0) (𝓝 (∑ j ∈ s, c j ε * F0 j ℓ))) ∧
      (∀ᵐ ℓ ∂μ, Tendsto (fun ε => ∑ j ∈ s, c j ε * F0 j ℓ) (𝓝[≠] 0)
        (𝓝 (∑ j ∈ s, c j 0 * F0 j ℓ))) := by
  have hdec' : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ η : ℝ, 0 < η → ∀ ℓ,
      g ℓ η ε = ∑ j ∈ s, c j ε * F j ℓ η := nhdsWithin_le_nhds hdec
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hcb : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ j ∈ s, ‖c j ε‖ ≤ ‖c j 0‖ + 1 := by
    refine (eventually_all_finset s).2 fun j hj => ?_
    have := (hc j hj).norm.eventually (gt_mem_nhds (lt_add_one ‖c j 0‖))
    exact this.mono fun _ h => h.le
  have hmeasA : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j ∈ s, AEStronglyMeasurable (fun ℓ => F j ℓ η) μ :=
    (eventually_all_finset s).2 hmeas
  have hboundA : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j ∈ s, ∀ ℓ, ‖F j ℓ η‖ ≤ B j ℓ :=
    (eventually_all_finset s).2 hbound
  have hlimA : ∀ᵐ ℓ ∂μ, ∀ j ∈ s, Tendsto (F j ℓ) (𝓝[>] 0) (𝓝 (F0 j ℓ)) :=
    (eventually_all_finset s).2 hlim
  refine ⟨integrable_finsetSum s fun j hj => (hB j hj).const_mul _, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hdec'] with ε hε
    filter_upwards [hpos, hmeasA] with η hη hm
    have he : (fun ℓ => g ℓ η ε) = fun ℓ => ∑ j ∈ s, c j ε * F j ℓ η :=
      funext fun ℓ => hε η hη ℓ
    rw [he]
    exact Finset.aestronglyMeasurable_fun_sum s fun j hj => (hm j hj).const_mul _
  · filter_upwards [hdec', nhdsWithin_le_nhds hcb] with ε hε hcε
    filter_upwards [hpos, hboundA] with η hη hb ℓ
    rw [hε η hη ℓ]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul]
    exact mul_le_mul (hcε j hj) (hb j hj ℓ) (norm_nonneg _) (by positivity)
  · filter_upwards [hdec'] with ε hε
    filter_upwards [hlimA] with ℓ hℓ
    refine Tendsto.congr' (hpos.mono fun η hη => (hε η hη ℓ).symm) ?_
    exact tendsto_finsetSum s fun j hj => (hℓ j hj).const_mul _
  · exact ae_of_all _ fun ℓ => tendsto_finsetSum s fun j hj =>
      ((hc j hj).tendsto.mono_left nhdsWithin_le_nhds).mul_const _

/-- **[R.15c.1.h87] Remainder terms of a tree graph from a decomposition:** in the setting of
[R.15c.1.h22], let the integrand [GE.E29] be `∑ⱼ cⱼ(ε) Fⱼ(ℓ, η)` for `ε` near `0` (including
`ε = 0`) and `η > 0`, with `cⱼ` continuous at `0` and each `Fⱼ` dominated, measurable and
convergent as `η → 0⁺` ([R.15c.1.h86]), and let [GE.E29] at `ε = 0` be [GE.E15p] (the bridge,
[R.15c.1.h85]). Then the term satisfies the per-term statement of [R.15c.1.h15]. Old → new (B99 (A),
project lead 2026-12-22): the bridge is to [GE.E15p], and `hcv` is new: the `η → 0⁺` limits of [GE.E15p]
and the 4-d value [GE.14] have the same integral over the loop variables. -/
theorem tendsto_term_of_remainder_tree_decomp (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μr : ℝ)
    {R : GE.MomentumRouting Γ} (hR : GE.routing Γ = some R) (hhas : GE.hasCt (Γ := Γ) = false)
    (huv : GE.uvSubsOf R = []) (htree : GE.hardShape R = .tree) (hμ : μr ≠ 0)
    {u : GE.Term Γ} (hu : u ∈ (regionRemainderExpr th ct T Γ i x Q μr).support)
    (hos : GE.onShellInsertion u = false)
    (hbridge : ∀ ℓ η, GE.termEvalDAt u false 0 0 ℓ η 0 = GE.termEvalPlusAt u ℓ η)
    (hcv : Integrable (fun ℓ => limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalPlusAt u ℓ η) →
      Integrable (GE.termEval u) ∧ ∫ ℓ, GE.termEval u ℓ =
        ∫ ℓ, limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalPlusAt u ℓ η)
    {ι : Type*} (s : Finset ι) {c : ι → ℂ → ℂ} {F : ι → LoopMomenta Γ → ℝ → ℂ}
    {F0 : ι → LoopMomenta Γ → ℂ} {B : ι → LoopMomenta Γ → ℝ}
    (hdec : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ η : ℝ, 0 < η → ∀ ℓ,
      GE.termEvalDAt u false 0 0 ℓ η ε = ∑ j ∈ s, c j ε * F j ℓ η)
    (hc : ∀ j ∈ s, ContinuousAt (c j) 0) (hB : ∀ j ∈ s, Integrable (B j))
    (hmeas : ∀ j ∈ s, ∀ᶠ η in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun ℓ => F j ℓ η))
    (hbound : ∀ j ∈ s, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ, ‖F j ℓ η‖ ≤ B j ℓ)
    (hlim : ∀ j ∈ s, ∀ᵐ ℓ, Tendsto (F j ℓ) (𝓝[>] 0) (𝓝 (F0 j ℓ))) :
    Integrable (GE.termEval u) ∧
      Tendsto (fun ε => GE.termEvalD D u ε - termUVValueD (th := th) D u ε) (𝓝[≠] 0)
        (𝓝 (∫ ℓ, GE.termEval u ℓ)) := by
  obtain ⟨hBi, hm, hb, hη, hε⟩ := dominated_hyps_of_decomp s hdec hc hB hmeas hbound hlim
  suffices h : ∀ᵐ ℓ, Tendsto (fun ε => ∑ j ∈ s, c j ε * F0 j ℓ) (𝓝[≠] 0)
      (𝓝 (limUnder (𝓝[>] (0 : ℝ)) fun η => GE.termEvalPlusAt u ℓ η)) by
    obtain ⟨h1, h2⟩ := tendsto_term_of_remainder_tree_integrand D ct T i x Q μr hR hhas huv htree hμ
      hu hos hBi hm hb hη h
    obtain ⟨h3, h4⟩ := hcv h1
    exact ⟨h3, h4 ▸ h2⟩
  -- the 4-d `η`-limit is the decomposition at `ε = 0`, by the bridge
  have h0 := hdec.self_of_nhds
  filter_upwards [hε, (eventually_all_finset s).2 hlim] with ℓ hℓ hl
  have hT : Tendsto (fun η => GE.termEvalPlusAt u ℓ η) (𝓝[>] 0) (𝓝 (∑ j ∈ s, c j 0 * F0 j ℓ)) := by
    have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
    refine Tendsto.congr' (hpos.mono fun η hη => ?_)
      (tendsto_finsetSum s fun j hj => (hl j hj).const_mul _)
    show _ = GE.termEvalPlusAt u ℓ η
    rw [← hbridge ℓ η, h0 η hη ℓ]
  rw [hT.limUnder_eq]
  exact hℓ

/-- **[R.15c.1.h88] The decomposition of [GE.E29] from the pre-integrand:** if for `ε` near `0`
and `η > 0` the pre-integrand [GE.E26] (no hard direction, `l_reg² = 0`, `d = 4 − 2ε`) is
`∑ⱼ cⱼ(ε) pⱼ(L, η)`, and each piece, times the hard Jacobian factor, is integrable over the free
minus components, then [GE.E29] is `∑ⱼ cⱼ(ε) Fⱼ(ℓ, η)` with `Fⱼ` the value [GE.E15p] of the piece
`pⱼ`: `(2π)^{−4·loops}`, the cut Jacobian and the Lebesgue integral over the free minus
components. -/
theorem termEvalDAt_eq_sum_of_decomp {nf : ℕ} {Γ : CutGraph nf} (t : GE.Term Γ) {ι : Type*}
    (s : Finset ι) {c : ι → ℂ → ℂ} {p : ι → GE.FullLoop Γ → ℝ → ℂ}
    (hdec : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ η : ℝ, 0 < η → ∀ L,
      GE.preIntegrandD t ⟨0, L, 0, true⟩ η (4 - 2 * ε) = ∑ j ∈ s, c j ε * p j L η)
    (hint : ∀ j ∈ s, ∀ η : ℝ, 0 < η → ∀ ℓ, Integrable (fun m : GE.FreeLoop t → ℝ =>
      ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * p j (GE.hardMap t 0 0 ℓ m).1 η)) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ η : ℝ, 0 < η → ∀ ℓ,
      GE.termEvalDAt t false 0 0 ℓ η ε = ∑ j ∈ s, c j ε *
        (((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (GE.cutJac t ℓ : ℂ) *
          ∫ m : GE.FreeLoop t → ℝ,
            ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * p j (GE.hardMap t 0 0 ℓ m).1 η) := by
  filter_upwards [hdec] with ε hε η hη ℓ
  have hI : (∫ m : GE.FreeLoop t → ℝ, ((GE.hardMap t 0 0 ℓ m).2 : ℂ) *
        GE.preIntegrandD t ⟨0, (GE.hardMap t 0 0 ℓ m).1, 0, true⟩ η (4 - 2 * ε)) =
      ∑ j ∈ s, c j ε *
        ∫ m : GE.FreeLoop t → ℝ, ((GE.hardMap t 0 0 ℓ m).2 : ℂ) * p j (GE.hardMap t 0 0 ℓ m).1 η :=
    calc _ = ∫ m : GE.FreeLoop t → ℝ, ∑ j ∈ s,
          c j ε * (((GE.hardMap t 0 0 ℓ m).2 : ℂ) * p j (GE.hardMap t 0 0 ℓ m).1 η) :=
          integral_congr_ae (ae_of_all _ fun m => by
            rw [hε η hη, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring)
      _ = _ := by
          rw [integral_finsetSum s fun j hj => (hint j hj η hη ℓ).const_mul (c j ε)]
          exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hInt : Integrable (fun m : GE.FreeLoop t → ℝ => ((GE.hardMap t 0 0 ℓ m).2 : ℂ) *
      GE.preIntegrandD t ⟨0, (GE.hardMap t 0 0 ℓ m).1, 0, true⟩ η (4 - 2 * ε)) := by
    refine (integrable_finsetSum s fun j hj => (hint j hj η hη ℓ).const_mul (c j ε)).congr
      (ae_of_all _ fun m => ?_)
    simp only
    rw [hε η hη, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [GE.termEvalDAt_of_integrable t false 0 0 ℓ η ε hInt]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
  rw [hI, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end DISFact
