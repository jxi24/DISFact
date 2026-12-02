import DISFact.Regions.Hypotheses

/-!
# Chapter 7 — Subtractions: the remainder bound (P3)

Specialization of the subtraction identity to the region poset of each DIS cut graph, and the
power-suppression bound on the remainder, from H4 and H5.

Proof plan: split loop-momentum space into the complement of `⋃_R U_R` (H4 for `Γ`, H5 `outside`
for the `C_R Γ`) and the neighborhoods `U_R`, on which the local form of the remainder [P2.2]
is bounded by H5 `local_` and `nonnested`. Finitely many graphs and regions, so the exponents
can be taken uniform.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}

/-- **[P3.1] (TODO)** Region neighborhoods are measurable. -/
theorem measurableSet_regionNbhd {nf : ℕ} (T : TargetSubgraph nf) (Γ : CutGraph nf)
    (R : Region Γ) (κ x Q : ℝ) : MeasurableSet (regionNbhd T Γ R κ x Q) := by sorry

/-- **[P3.2] (TODO) Specialized subtraction identity:** `Γ = ∑_R C_R Γ + remainder`. -/
theorem disIntegrand_eq_sum_add_remainder (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    disIntegrand th ct T Γ i x Q μr =
      ∑ R : Region Γ, regionTerm th ct T Γ i x Q μr R + regionRemainder th ct T Γ i x Q μr := by
  sorry

/-- **[P3] (TODO) Remainder bound:** summed over order-`n` DIS cut graphs, the integral of the
remainder is `O((m/Q)^p log^k(Q/m))` as `Q → ∞`. -/
theorem remainder_bound (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren)
    (hPC : ApproximatorBounds ren) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (n : ℕ) (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ) :
    ∃ p > (0 : ℝ), ∃ k : ℕ,
      (fun Q => ∑ Γ ∈ disGraphs th.nf n, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ)
        =O[atTop] powerScale T.m p k := by sorry

end DISFact
