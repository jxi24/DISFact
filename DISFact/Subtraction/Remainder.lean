import DISFact.Regions.Hypotheses

/-!
# Chapter 7 — Subtractions: the remainder bound (P3)

Specialization of the subtraction identity to the region poset of each DIS cut graph, and the
power-suppression bound on the remainder, from H4 and H5.

Proof plan (one loop): by [RG.17] the region poset of a graph of order `≤ 1` has a top `R_H`,
and every other region is minimal. By [P2.2] at `R_H` (nothing is `≰ R_H`) the remainder is
`(1 − T_{R_H})(Γ − ∑_{R<R_H} C_RΓ)`. H5 `hard` bounds it by `C (m/λ)^b E`; writing it instead as
`(1 − T_c)Γ − T_{R_H}(1 − T_c)Γ`, H5 `collinear` bounds it by `2C (λ/Q)^a E`. So
`|r| ≤ 2C · accuracyWeight · E` a.e., and H4 `envelope_bound` integrates this. Finitely many
graphs, so the exponents can be taken uniform.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}

/-- **[RG.17] (TODO) Regions of one-loop graphs.** For a DIS cut graph of order `n ≤ 1` the region
poset has a greatest element (the hard region) and every other region is minimal. -/
theorem regions_oneLoop {n : ℕ} (hn : n ≤ 1) (Γ : CutGraph th.nf) (hΓ : Γ ∈ disGraphs th.nf n) :
    ∃ top : Region Γ, IsTop top ∧ ∀ R : Region Γ, R ≠ top → IsMin R := by sorry

/-- **[P3.2] (TODO) Specialized subtraction identity:** `Γ = ∑_R C_R Γ + remainder`. -/
theorem disIntegrand_eq_sum_add_remainder (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    disIntegrand th ct T Γ i x Q μr =
      ∑ R : Region Γ, regionTerm th ct T Γ i x Q μr R + regionRemainder th ct T Γ i x Q μr := by
  sorry

/-- **[P3] (TODO) Remainder bound** (one loop): summed over order-`n` DIS cut graphs, `n ≤ 1`, the
integral of the remainder is `O((m/Q)^p log^k(Q/m))` as `Q → ∞`. -/
theorem remainder_bound (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren)
    (hPC : ApproximatorBounds ren hLR) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {n : ℕ} (hn : n ≤ 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ k : ℕ,
      (fun Q => ∑ Γ ∈ disGraphs th.nf n, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ)
        =O[atTop] powerScale T.m p k := by sorry

end DISFact
