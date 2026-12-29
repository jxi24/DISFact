import DISFact.Assembly.Factorize
import DISFact.Assembly.OneLoopCoeff

/-!
# Chapter 8: one-loop factorization from power counting per forward graph (P5.S)

[P5.S.5] is the one-loop theorem [P5.1] with H4 and H5 replaced by one assumption per forward graph,
[P5.S.d2]: the dim-reg remainder of the graph, summed over its cuts, tends to a power-suppressed
function of `Q`. [P5.S.6] derives the statement of [P5.1] from it, by [P5.S.3].

The UV comparison and [P5.S.h12] are shared with [P5.1a] in Factorize.
-/

namespace DISFact

open Filter Asymptotics Set Topology CtGraphs CtStruck

variable {th : QCDTheory}

/-- **[P5.S.4] Converse of [P5.S.1].** For a target obeying H3 and H1 finiteness, at `ξ = 1`: if the
one-loop bound holds for every `k ≤ 2`, structure function, `x` and scales, with `C := coeff ren`, then the
summed dim-reg remainder is power suppressed ([P5.S.d1]). So, given [P4] and H1 finiteness, [P5.S.d1] and
the conclusion are equivalent. -/
theorem summedRemainderSuppressed_of_factorization (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (hfin : ren.FiniteFor T 2)
    (H : ∀ k ≤ 2, ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ), 0 < μr → 0 < μf →
      ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
        (fun Q => F ren T k i x Q μr
            - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
                conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
          =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N)) :
    SummedRemainderSuppressed ren T 2 := by
  intro k hk i x μr hμr
  obtain ⟨p, hp, N, hO⟩ := H k hk i x μr 1 hμr one_pos
  refine ⟨_, ⟨p, hp, N, hO⟩, ?_⟩
  filter_upwards [tendsto_sum_regionTermValue hξ ren hren T hT hfin hk hk i x hμr one_pos,
    eventually_gt_atTop (0 : ℝ)] with Q h2 hQ
  have hF := tendsto_nhds_limUnder (hfin.dis_finite k hk i x Q μr x.2.1 x.2.2 hQ hμr)
  refine (hF.sub h2).congr fun ε => ?_
  rw [← sum_regionTermValue_add_remainderValue ren T hk i x Q μr 1]
  ring

/-- **[P5.S.5] One-loop factorization from power counting per forward graph** (approved by the project
lead, 2026-12-28). The statement of [P5.1] with H4 and H5 replaced by [P5.S.d2]: for each forward graph
the dim-reg remainder, summed over its cuts, tends to a power-suppressed function of `Q`.

* Power counting is assumed here, not proved. Summed over all graphs the assumption is equivalent to the
  conclusion, given [P4], H1 finiteness and the UV comparison ([P5.S.1], [P5.S.4], [P5.S.h11]).
* H4 and H5 imply the assumption ([P5.S.3]). So [P5.1] follows ([P5.S.6]).
* The assumption does not ask for absolute integrability. H5 does, and it is expected to fail for targets
  with a `γ⁻` component that is not `0` at `k⁻ = 0` (B103: paper argument and model numerics). That such targets
  satisfy [P5.S.d2] is supported by model numerics only. Neither is proved in Lean.
* For the gluon-pair amplitudes of a target the values are expected to be `0`, by the scope of [GE.15]
  (paper argument, B135). The theorem then says nothing about the gluon channel.
* That the hypotheses hold together for a target with nonzero `F` is not proved ([P5.V] is open).

The order-two case uses [P4.h16]. -/
theorem dis_factorization_oneLoop_of_graphRemainder {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) :
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, (∀ j i a rr rf, (C j i a rr rf).Regular) ∧
    ∀ (T : TargetSubgraph th.nf) (_ : T.CollinearScaling) (_ : ren.FiniteFor T 2)
      (_ : GraphRemainderSuppressed ren T 2),
    ∀ (k : ℕ) (_ : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (_ : 0 < μr)
      (_ : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  refine ⟨oneLoopCoeff ren, fun j i a rr rf => oneLoopCoeff_regular ren hren j i a rr rf,
    fun T hT hfin hW k hk i x μr μf hμr hμf => ?_⟩
  simpa only [sum_conv_oneLoopCoeff_eq ren T hk] using
    factorization_of_summedRemainderSuppressed hξ ren hren T hT hfin
      (summedRemainderSuppressed_of_graphRemainderSuppressed hξ ren hren T hT hfin hW) hk i x hμr hμf

/-- **[P5.S.6] The statement of [P5.1] from [P5.S.5] and [P5.S.3].** Same type as
`dis_factorization_oneLoop` (`Main.lean`), which keeps its own proof. -/
theorem dis_factorization_oneLoop_of_H4_H5 {th : QCDTheory} (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid) : -- H2
    ∃ C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn, -- chosen before the target
    (∀ j i a rr rf, (C j i a rr rf).Regular) ∧
    ∀ (T : TargetSubgraph th.nf) (_ : T.CollinearScaling) -- H3
      (_ : ren.FiniteFor T 2) -- H1 finiteness through one loop
      (hLR : LeadingRegions.InclusiveDIS ren T) -- H4
      (_ : ApproximatorBounds ren T hLR), -- H5
    ∀ (k : ℕ) (_ : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr μf : ℝ) (_ : 0 < μr)
      (_ : 0 < μf),
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨C, hC, h⟩ := dis_factorization_oneLoop_of_graphRemainder hξ ren hren
  exact ⟨C, hC, fun T hT hfin hLR hPC =>
    h T hT hfin (graphRemainderSuppressed_of_H4_H5 ren T hLR hPC)⟩

end DISFact
