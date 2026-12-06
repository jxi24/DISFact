import DISFact.Assembly.Coefficient
import DISFact.Subtraction.Remainder

/-!
# Chapter 8 — PDFs and coefficient functions: assembly (P4)

After the Ward identity (P1), the sum of the subtraction terms `C_R Γ` over all DIS cut graphs
with `gPower = k` and their regions reorganizes into `∑_{j ≤ k/2} ∑_a C^{(j)}_{i,a} ⊗
f^{(k−2j)}_{a}`, with the target-independent coefficients of [A.1] (powers of `a_s`) and the
MS-bar PDFs of [R.11] (powers of `g_s/(4π)`; decision Q-D6, 2026-12-02).
-/

namespace DISFact

open Filter Set Topology MeasureTheory Asymptotics

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.d1] TODO-def. Dim-reg value of a subtraction term.** The value at `d = 4 − 2ε` of
`C_R Γ` integrated with the dim-reg functional `D`, with the approximator including the MS-bar
renormalization of the parton densities at the factorization scale `μf` (Collins (2011)
§10.1.4: "we define the approximator to include such renormalization"). Needs a `d`-dimensional
extension of the integrands of [G.35] (`NOTES/blockers.md` B1).

`C_R Γ` is built from the same integrand as the remainder: the `d`-dimensional extension of
`disIntegrand` [G.35] with its integrand-level UV subtractions (decision of the project lead,
2026-12-03, B12 option (iii)). So `∑_R regionTermValue + DR[remainder] = DR[disIntegrand]`, and
the PDF counterterms cancel in the sum over the regions of each graph. -/
noncomputable def regionTermValue (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr μf : ℝ) (R : Region Γ) (ε : ℂ) : ℂ :=
  sorry

/-- **[R.15] (TODO) Split of the structure function at one loop.** For a target obeying H3, H1
finiteness, H4 and H5, `k ≤ 2` (decision Q-D6, 2026-12-02) and all large `Q`: the dim-reg
subtraction terms, summed over graphs and regions, converge as `ε → 0` to the structure function
at `g_s` power `k` minus the integrals of the remainders over the light-front loop variables
`(k⁺, k_T)` ([G.31]) against the cut measure `cutMeasure Γ = volume` ([G.31a]; decision Q-D1,
2026-12-02, and `NOTES/design-lightfront.md` §1–§2), with each loop's `k⁻` integral already done
(by residues, [G.35b], or by the cut `δ⁺`, [LF.10]). (The PDF counterterms in the region terms
cancel in the sum over the regions of each graph, and the remainder is an unregulated, `d = 4`
integrand; beyond one loop see `NOTES/blockers.md` B1.)

Restated (decision of the project lead, 2026-12-03, B12; `NOTES/report-agent-M-B12.md` §1.2):
H4 and H5 are hypotheses, `x : Ioo 0 1`, the split holds `∀ᶠ Q in atTop` (H5 gives integrability
of the remainder only for large `Q`; at a `Q` where it is not integrable `∫` is Lebesgue's junk
`0`, [B12.v1]), and the existence of the `ε`-limit is asserted (`Tendsto` instead of
`limUnder`). The UV subtractions of `disIntegrand` [G.35], with their finite compensators,
reproduce the MS-bar counterterms at one loop (option (iii′) of B12, decision of the project lead,
2026-12-04; [G.35s.5]), so no finite-renormalization term appears.

**All-orders:** one-loop split with a 4-d remainder (#48); restate without `k ≤ 2` once H4/H5 do
(#53). -/
theorem F_eq_remainder_add_regionTerms (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 (F ren T k i x Q μr -
          ∑ Γ ∈ disGraphs th.nf k,
            ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ)) := by
  sorry

/-- **[P4] (TODO) Assembly into `C ⊗ f`.** For every target obeying H3, for all large `Q`, the
sum over graphs with `gPower = k` of the dim-reg subtraction terms (with MS-bar PDF
renormalization at `μf`) tends, as `ε → 0`, to the `(g_s/4π)^k` term of the product of
coefficients (powers of `a_s`) and PDFs (powers of `g_s/(4π)`), decision Q-D6, 2026-12-02,
times the weight `i.weight x` ([G.3a]: `x` for `F2`; decision of the project lead,
2026-12-04, B26). -/
theorem tendsto_sum_regionTermValue (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {K : ℕ} (hfin : ren.FiniteFor T K) {k : ℕ} (hk : k ≤ K)
    (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
          conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)) := by sorry


/-- **[P5.1a] P5.1 for one instance, from [R.15], [P4] and [P3].** For one target obeying H3, H1
finiteness, H4 and H5, one `k ≤ 2`, `i`, `x` and positive scales, the structure function minus
`i.weight x · ∑_j ∑_a coeff ⊗ pdf` ([G.3a], B26) is `O((m/Q)^p log^N(Q/m))`. The two
`ε`-limits ([R.15], restated by
decision of the project lead, 2026-12-03, and [P4]) agree by uniqueness of limits, and [P3]
bounds the remainder. What P5.1 adds: the choice `C := coeff ren` before the target, and
`CoeffFn.Regular`.

**All-orders:** `k ≤ 2` and `FiniteFor T 2` only because H4/H5 and R.15 are one-loop (#53). -/
theorem oneLoop_bound_of_R15_P4_P3 (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T 2) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - (i.weight x : ℂ) * ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨p, hp, N, hO⟩ := remainder_bound ren T hLR hPC hk i x hμr
  refine ⟨p, hp, N, hO.congr' ?_ (EventuallyEq.refl _ _)⟩
  filter_upwards [F_eq_remainder_add_regionTerms ren hren T hT hfin hLR hPC hk i x hμr hμf,
    tendsto_sum_regionTermValue ren hren T hT hfin hk i x hμr hμf] with Q h1 h2
  linear_combination -(tendsto_nhds_unique h1 h2)

end DISFact
