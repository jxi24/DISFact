import DISFact.Assembly.Factorize

/-!
# Chapter 8: the one-loop argument split into matching and power counting (P5.S)

The one-loop theorem [P5.1a] combines two arguments of different kind. This file states them
separately.

* Matching ([P5.S.1]): if the sum over graphs of the dimensionally regularized remainders tends to a
  power-suppressed function of `Q`, then the structure function is `C ⊗ f` up to a power-suppressed
  rest. It uses [P4] and does not use H4 or H5.
* Power counting ([P5.S.2]): H4 and H5 give that property of the remainder. This step does not use
  [P4].

H4 and H5 alone also give a statement for each forward graph ([P5.S.3]), in which the UV
subtractions of the remainder are kept in `d` dimensions. The sum over graphs is needed only to
trade these subtractions for the MS-bar counterterms ([R.15a.3], [R.15a.3.E]).

The main theorems do not use this file.
-/

namespace DISFact

open Filter Asymptotics Set Topology

variable {th : QCDTheory}

/-- **[P5.S.d1] The summed dim-reg remainder is power suppressed.** `K` is the highest `g_s` power.
For every `k ≤ K`, structure function, `x` and `μr > 0`, the dim-reg values [P4.d1.d2] of the
remainders `Γ − ∑_R C_R Γ`, summed over the DIS cut graphs with `gPower = k`, tend as `ε → 0` to a
limit `L Q` for all large `Q`, and `L = O((m/Q)^p log^N(Q/m))` with some `p > 0`.

This is a strong assumption: given [P4] (with its hypotheses) and H1 finiteness, it is equivalent to
the conclusion of [P5.S.1] for all `k ≤ K`, by [P4.d1.3] (here `K ≤ 2`). H4 and H5 imply it for
`K = 2` at `ξ = 1` ([P5.S.2]). -/
def SummedRemainderSuppressed (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf)
    (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr →
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k,
        regionRemainderValue ren T Γ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q))

/-- **[P5.S.d2] The dim-reg remainder of each forward graph is power suppressed.** `K` is the
highest `g_s` power. As [P5.S.d1], with two differences: the sum runs over the cuts of one
forward graph `G`, and the value is [R.15a.d2], in which the UV subtractions of the remainder are kept in `d`
dimensions. H4 and H5 imply it ([P5.S.3]).

It does not give [P5.S.d1] by itself. The two differ by the UV values [R.15a.d1], whose sum over all
graphs is treated in [R.15a.3] and [R.15a.3.E]. -/
def GraphRemainderSuppressed (ren : MSbarScheme th radialDimReg) (T : TargetSubgraph th.nf)
    (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ G ∈ forwardGraphs th.nf k,
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale T.m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G,
        remainderValueDExt radialDimReg th ren.ct T ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q))

/-- **[P5.S.1] Matching.** If the summed dim-reg remainder is power suppressed ([P5.S.d1]), then for
`k ≤ 2` the structure function minus `i.weight x · ∑_j ∑_a coeff ⊗ pdf` is
`O((m/Q)^p log^N(Q/m))`. This is the bound of [P5.1a], with H4 and H5 replaced by [P5.S.d1].

This is not the factorization theorem. Given [P4] and H1 finiteness, [P5.S.d1] is equivalent to the
conclusion, so all power counting is in the hypothesis. The theorem isolates what [P4] proves: the
region terms sum to `C ⊗ f`, with `C := coeff ren` independent of the target. The power counting is
[P5.S.2].

**Proof:** before the limit the DIS sum is the sum of the region terms and the remainders
([P4.d1.3]). The first part tends to `C ⊗ f` by [P4], the second to `L Q`.
The case `k = 2` rests on the open case of [P4]. -/
theorem factorization_of_summedRemainderSuppressed (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hS : SummedRemainderSuppressed ren T 2)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr)
    (hμf : 0 < μf) :
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨L, ⟨p, hp, N, hL⟩, hlim⟩ := hS k hk i x μr hμr
  refine ⟨p, hp, N, hL.congr' ?_ (Eventually.of_forall fun Q => rfl)⟩
  filter_upwards [hlim, tendsto_sum_regionTermValue hξ ren hren T hT hfin hk hk i x hμr hμf]
    with Q h1 h2
  have h3 := h2.add h1
  simp only [sum_regionTermValue_add_remainderValue ren T hk i x Q μr μf] at h3
  have hF : F ren T k i x Q μr = _ := h3.limUnder_eq
  rw [hF]; ring

/-- **[P5.S.2] Power counting.** For a target obeying H3, H1 finiteness, H4 and H5, at `ξ = 1`, the
summed dim-reg remainder is power suppressed through `k = 2` ([P5.S.d1]).

**Proof:** by [R.15a] the summed remainder tends to the integral of the 4-d remainder plus a limit
`L Q`, up to the UV values of the graphs failing `Keep`. The integral is bounded by [P3], `L Q` is
power suppressed by [R.15a], and the last sum by [R.15a.3.E]. -/
theorem summedRemainderSuppressed_of_H4_H5 (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) : SummedRemainderSuppressed ren T 2 := by
  intro k hk i x μr hμr
  obtain ⟨p, hp, N, hO⟩ := remainder_bound ren T hLR hPC hk i x hμr
  obtain ⟨L, ⟨p', hp', N', hL⟩, hE⟩ :=
    tendsto_sum_notKeep_remainderUVValueD hξ ren hren T hT hfin hLR hPC hk i x hμr
  obtain ⟨L₂, ⟨p₂, hp₂, N₂, hL₂⟩, hF⟩ :=
    tendsto_sum_regionRemainderValue hξ ren hren T hT hfin hLR hPC hk i x hμr
  obtain ⟨q₁, hq₁, M₁, hO₁⟩ := isBigO_add_powerScale T.m_pos hp hp' hO hL
  obtain ⟨q, hq, M, hO'⟩ := isBigO_add_powerScale T.m_pos hq₁ hp₂ hO₁ hL₂
  refine ⟨_, ⟨q, hq, M, hO'⟩, ?_⟩
  filter_upwards [hF, hE] with Q h1 h2
  have h := h1.add h2
  refine (h.congr fun ε => ?_).trans (le_of_eq (congrArg 𝓝 ?_)) <;> ring

/-- **[P5.S.3] H4 and H5 give the bound for each forward graph** ([P5.S.d2]) through `k = 2`. The
limit is the integral of the 4-d remainder of the graph ([R.15a.2], from the H5 clause `dimReg`),
and [P3.e] bounds it. No other hypothesis is needed: not `ξ = 1`, H1, H2 or H3. -/
theorem graphRemainderSuppressed_of_H4_H5 (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) : GraphRemainderSuppressed ren T 2 :=
  fun k hk i x μr hμr G hG =>
    ⟨_, remainder_isBigO_of_graph ren T hLR hPC hk i x hμr G hG,
      tendsto_sum_remainderValueDExt_of_dimReg (hPC.dimReg k hk i x μr hμr G hG)⟩

end DISFact
