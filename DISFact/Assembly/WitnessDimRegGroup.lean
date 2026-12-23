import DISFact.Assembly.WitnessDimRegReal

/-!
# Grouped order-two limits for the spacelike witness [P5.V.d2]

For a quark-initiated order-two forward graph the real and virtual cuts are separately
singular in four dimensions (final-state collinear pair pole, endpoint poles); only their sum
over cuts is integrable. The lemmas here take the two limits `η → 0⁺` and then `ε → 0` for the
grouped sum: domination and pointwise limits are only required of the signed sum.

* [P5.V.d2] `tendsto_sum_limUnder_integral_of_grouped`: the grouped double limit for terms that
  each have an integral representation and an `η`-limit at fixed `ε ≠ 0` (e.g. real-cut trees);
* [P5.V.d2] `dimRegContinuity_spacelikeWitness_of_grouped_kernel`: the witness `dimReg` clause
  for one forward graph from one grouped kernel on the forward loop space.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

/-- **[P5.V.d2] Grouped double limit.** Let `g i ℓ η ε` (`i ∈ s`) be integrable for small
`η > 0` and small `ε ≠ 0`, with `∫ g i · η ε` converging as `η → 0⁺` for every `i` and small
`ε ≠ 0`. If the signed sum `∑ c i * g i` is dominated by one integrable `B` and has pointwise
limits `G ℓ ε` (`η → 0⁺`) and `g0 ℓ` (`ε → 0`), then `g0` is integrable and the sum of the
termwise values `c i * lim_{η → 0⁺} ∫ g i · η ε` tends to `∫ g0`. No term needs a bound of
its own. -/
theorem tendsto_sum_limUnder_integral_of_grouped {ι X : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) (c : ι → ℂ) {g : ι → X → ℝ → ℂ → ℂ} {G : X → ℂ → ℂ}
    {g0 : X → ℂ} {B : X → ℝ} (hB : Integrable B μ)
    (hint : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i ∈ s,
      Integrable (fun ℓ => g i ℓ η ε) μ)
    (hconv : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ i ∈ s,
      ∃ L, Tendsto (fun η => ∫ ℓ, g i ℓ η ε ∂μ) (𝓝[>] 0) (𝓝 L))
    (hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ,
      ‖∑ i ∈ s, c i * g i ℓ η ε‖ ≤ B ℓ)
    (hη : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ ∂μ,
      Tendsto (fun η => ∑ i ∈ s, c i * g i ℓ η ε) (𝓝[>] 0) (𝓝 (G ℓ ε)))
    (hε : ∀ᵐ ℓ ∂μ, Tendsto (G ℓ) (𝓝[≠] 0) (𝓝 (g0 ℓ))) :
    Integrable g0 μ ∧
      Tendsto (fun ε => ∑ i ∈ s, c i * limUnder (𝓝[>] (0 : ℝ)) fun η => ∫ ℓ, g i ℓ η ε ∂μ)
        (𝓝[≠] 0) (𝓝 (∫ ℓ, g0 ℓ ∂μ)) := by
  have hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ℓ => ∑ i ∈ s, c i * g i ℓ η ε) μ := by
    filter_upwards [hint] with ε h
    filter_upwards [h] with η h
    exact (integrable_finsetSum s fun i hi => (h i hi).const_mul (c i)).aestronglyMeasurable
  obtain ⟨h1, h2⟩ := tendsto_limUnder_integral_of_dominated
    (g := fun ℓ η ε => ∑ i ∈ s, c i * g i ℓ η ε) hB hmeas hbound hη hε
  refine ⟨h1, h2.congr' ?_⟩
  filter_upwards [hint, hconv] with ε hi hc
  have hT : Tendsto (fun η => ∑ i ∈ s, c i * ∫ ℓ, g i ℓ η ε ∂μ) (𝓝[>] 0)
      (𝓝 (∑ i ∈ s, c i * limUnder (𝓝[>] (0 : ℝ)) fun η => ∫ ℓ, g i ℓ η ε ∂μ)) := by
    refine tendsto_finsetSum s fun i his => ?_
    obtain ⟨L, hL⟩ := hc i his
    exact (hL.limUnder_eq ▸ hL).const_mul (c i)
  have hT' : Tendsto (fun η => ∫ ℓ, ∑ i ∈ s, c i * g i ℓ η ε ∂μ) (𝓝[>] 0)
      (𝓝 (∑ i ∈ s, c i * limUnder (𝓝[>] (0 : ℝ)) fun η => ∫ ℓ, g i ℓ η ε ∂μ)) := by
    refine hT.congr' (hi.mono fun η h => ?_)
    change _ = ∫ ℓ, ∑ i ∈ s, c i * g i ℓ η ε ∂μ
    rw [integral_finsetSum s fun i his => (h i his).const_mul (c i)]
    simp only [integral_const_mul]
  exact hT'.limUnder_eq

/-- **[P5.V.d2]** The witness `dimReg` clause for one forward graph from one grouped kernel.
Suppose that, for large `Q`, the UV-subtracted dim-reg values of the supported terms, summed
over the cuts of `G` with their coefficients, equal `lim_{η → 0⁺} ∫ K Q · η ε` over the forward
loop space for small `ε ≠ 0`, and that `K Q` is measurable, dominated by one integrable `B Q`
and has pointwise limits `η → 0⁺` and then `ε → 0` ending at the summed four-dimensional
integrand. Then the clause holds. Only the grouped value needs an integral representation: a
virtual term with an endpoint pole is the continuation [GE.E33] of its own endpoint integral, and
only the signed sum is an ordinary integral (`endpointDR_sum_eq_integral_of_spacelikeWitness_group`).
Real and virtual cuts are grouped, so endpoint and collinear cancellations happen inside `K`. -/
theorem dimRegContinuity_spacelikeWitness_of_grouped_kernel
    (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (k : ℕ)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf)
    (K : ℝ → FwdLoop G → ℝ → ℂ → ℂ) (Gl : ℝ → FwdLoop G → ℂ → ℂ)
    (B : ℝ → FwdLoop G → ℝ) :
    let e := fun (s : Fin G.nV → Bool) Q =>
      regionRemainderExpr th ren.ct (spacelikeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr
    (∀ᶠ Q in atTop,
      Integrable (B Q) (fwdMeasure G) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℂ),
        (∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f (e s Q),
          e s Q t * (GE.termEvalD radialDimReg t ε - termUVValueD (th := th) radialDimReg t ε)) =
            limUnder (𝓝[>] (0 : ℝ)) fun η => ∫ ℓ, K Q ℓ η ε ∂fwdMeasure G) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (fun ℓ => K Q ℓ η ε) (fwdMeasure G)) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ℓ, ‖K Q ℓ η ε‖ ≤ B Q ℓ) ∧
      (∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ ℓ ∂fwdMeasure G,
        Tendsto (fun η => K Q ℓ η ε) (𝓝[>] 0) (𝓝 (Gl Q ℓ ε))) ∧
      (∀ᵐ ℓ ∂fwdMeasure G, Tendsto (Gl Q ℓ) (𝓝[≠] 0)
        (𝓝 (∑ s ∈ cutsOf th.nf k G, ∑ t ∈ spacelikeWitnessSupportedTerms f (e s Q),
          e s Q t * GE.termEval t ℓ)))) →
      DimRegContinuityAt ren (spacelikeQuarkTarget th.nf f) k i x μr G := by
  intro e h
  apply dimRegContinuity_spacelikeWitness_of_supported_sum ren f k i x μr G
  filter_upwards [h] with Q ⟨hB, hval, hmeas, hbound, hη, hε⟩
  obtain ⟨-, hlim⟩ := tendsto_limUnder_integral_of_dominated hB hmeas hbound hη hε
  exact hlim.congr' (hval.mono fun ε h => h.symm)

/-- **[P5.V.d2] Endpoint grouping over common breakpoints.** If several terms share the
plus intervals `L` of a hard loop (as in [GE.E33] `hardValue`, with `h i ε' y` the plus integrand
of term `i`), the signed sum of their interval-wise endpoint values is the sum over the
intervals of the ordinary integrals of the signed integrand. Each term needs endpoint data at
the given `ε`; only the signed sum needs to be interval integrable. -/
theorem sum_endpointDR_intervals_eq_integral {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (h : ι → ℂ → ℝ → ℂ) (L : List (ℝ × ℝ)) (ε : ℂ) (hL : ∀ ab ∈ L, 0 < ab.2 - ab.1)
    (hg : ∀ ab ∈ L, ∀ i ∈ s,
      Nonempty (DR.EndpointData (fun x => h i ε (ab.1 + x)) (ab.2 - ab.1)))
    (hi : ∀ ab ∈ L, IntervalIntegrable (fun x => ∑ i ∈ s, c i * h i ε (ab.1 + x)) volume 0
      (ab.2 - ab.1)) :
    (∑ i ∈ s, c i *
        (L.map fun ab => DR.endpointDR (fun ε' x => h i ε' (ab.1 + x)) (ab.2 - ab.1) ε).sum) =
      (L.map fun ab => ∫ x in (0 : ℝ)..(ab.2 - ab.1), ∑ i ∈ s, c i * h i ε (ab.1 + x)).sum := by
  induction L with
  | nil => simp
  | cons ab L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    have hab : ab ∈ ab :: L := by simp
    rw [ih (fun a ha => hL a (by simp [ha])) (fun a ha => hg a (by simp [ha]))
        (fun a ha => hi a (by simp [ha])),
      endpointDR_sum_eq_integral_of_spacelikeWitness_group s c
        (fun i ε' x => h i ε' (ab.1 + x)) (hL ab hab) ε (hg ab hab) (hi ab hab)]

end DISFact
