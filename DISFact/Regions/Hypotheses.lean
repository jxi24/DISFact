import DISFact.Regions.Approximator
import DISFact.Renorm.PDF

/-!
# Chapter 5 — Regions: hypotheses H3, H4, H5

* **H3** (`TargetSubgraph.CollinearScaling`) is stated with the target subgraph in
  `DISFact.Graphs.FeynmanRules`, because H2's finiteness clause also refers to it.
* **H4** (`LeadingRegions.InclusiveDIS`): after summing over final-state cuts (all order-`n` DIS
  cut graphs), the integral outside the union of the H–A region neighborhoods is power
  suppressed.
* **H5** (`ApproximatorBounds`): near each region `R`, the integrand minus its `T_R`
  approximation (after the nested subtractions of smaller regions) is power suppressed;
  subtraction terms of regions not below `R` are power suppressed near `R` and outside all
  neighborhoods; and all subtraction terms are integrable.

All statements are DRAFTS for review with D. Soper (`NOTES/questions.md` Q10, Q13, Q14).
The error scale is `(m/Q)^p log^k(Q/m)` as `Q → ∞` at fixed `x`.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}

/-- **[H4.d1]** Power-suppressed error scale `(m/Q)^p log^k(Q/m)`. -/
noncomputable def powerScale (m p : ℝ) (k : ℕ) (Q : ℝ) : ℝ := (m / Q) ^ p * Real.log (Q / m) ^ k

/-- **[H4] Leading regions of inclusive DIS** (DRAFT). For every target obeying H3, order `n`,
structure function `i`, `x ∈ (0,1)` and `μr`, there is a neighborhood size `κ` such that, summed
over all order-`n` DIS cut graphs (hence over all final-state cuts), the integral over the
complement of the union of the H–A region neighborhoods is power suppressed. -/
structure LeadingRegions.InclusiveDIS (ren : MSbarScheme th D) : Prop where
  cover : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr : ℝ), ∃ κ > (0 : ℝ), ∃ p > (0 : ℝ), ∃ k : ℕ,
      (fun Q => ∑ Γ ∈ disGraphs th.nf n,
          ∫ ℓ in (⋃ R : Region Γ, regionNbhd T Γ R κ x Q)ᶜ,
            disIntegrand th ren.ct T Γ i x Q μr ℓ)
        =O[atTop] powerScale T.m p k

/-- **[H5] Approximator bounds** (DRAFT). For every target obeying H3 and every neighborhood size
`κ > 0`, for each order-`n` DIS cut graph `Γ` and region `R`:
* `integrable`: the integrand and the remainder `Γ − ∑_R C_R Γ` are integrable (for large `Q`).
  Individual subtraction terms are *not* integrable in 4 dimensions: the collinear terms have a
  UV-divergent `k_T` integral, removed by PDF renormalization in dim reg (Collins §10.1.4;
  `NOTES/blockers.md` B1). They are integrated in dim reg instead (`regionTermValue`);
* `local_`: `∫_{U_R} |(1 − T_R)(Γ − ∑_{R'<R} C_{R'}Γ)|` is power suppressed;
* `nonnested`: for `R' ≰ R`, `∫_{U_R} |C_{R'}Γ|` is power suppressed;
* `outside`: `∫` over the complement of all neighborhoods of `|C_{R'}Γ|` is power suppressed. -/
structure ApproximatorBounds (ren : MSbarScheme th D) : Prop where
  integrable : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr : ℝ), ∀ Γ ∈ disGraphs th.nf n, ∀ᶠ Q in atTop,
      Integrable (disIntegrand th ren.ct T Γ i x Q μr) ∧
      Integrable (regionRemainder th ren.ct T Γ i x Q μr)
  local_ : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr κ : ℝ), 0 < κ → ∀ Γ ∈ disGraphs th.nf n, ∀ R : Region Γ,
      ∃ p > (0 : ℝ), ∃ k : ℕ,
        (fun Q => ∫ ℓ in regionNbhd T Γ R κ x Q,
            ‖regionBefore th ren.ct T Γ i x Q μr R ℓ -
              approx T Γ R x Q (regionBefore th ren.ct T Γ i x Q μr R) ℓ‖)
          =O[atTop] powerScale T.m p k
  nonnested : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr κ : ℝ), 0 < κ → ∀ Γ ∈ disGraphs th.nf n, ∀ R R' : Region Γ,
      ¬ R' ≤ R → ∃ p > (0 : ℝ), ∃ k : ℕ,
        (fun Q => ∫ ℓ in regionNbhd T Γ R κ x Q, ‖regionTerm th ren.ct T Γ i x Q μr R' ℓ‖)
          =O[atTop] powerScale T.m p k
  outside : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) (μr κ : ℝ), 0 < κ → ∀ Γ ∈ disGraphs th.nf n, ∀ R' : Region Γ,
      ∃ p > (0 : ℝ), ∃ k : ℕ,
        (fun Q => ∫ ℓ in (⋃ R : Region Γ, regionNbhd T Γ R κ x Q)ᶜ,
            ‖regionTerm th ren.ct T Γ i x Q μr R' ℓ‖)
          =O[atTop] powerScale T.m p k

/-- **[H3.1] (TODO) H3 is not vacuous:** some target subgraph with a nonzero two-quark amplitude
satisfies collinear scaling. -/
theorem exists_collinearScaling_nontrivial (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧
      ∃ ks spins colors, T.amp [(.quark f, true), (.antiquark f, false)] ks spins colors ≠ 0 := by
  sorry

end DISFact
