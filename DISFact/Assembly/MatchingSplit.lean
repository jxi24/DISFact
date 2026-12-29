import DISFact.Assembly.FactorizeRemainder

/-!
# Power counting inputs for the one-loop matching split

The definitions live below the UV lemmas in the import graph. [P5.S.3] converts H4 and H5
once for all orders through two. The two halves [P5.S.1] and [P5.S.2] meet in Factorize.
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
