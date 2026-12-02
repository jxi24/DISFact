import DISFact.Regions.Approximator
import DISFact.Renorm.PDF

/-!
# Chapter 5 — Regions: hypotheses H3, H4, H5

* **H3** (`TargetSubgraph.CollinearScaling`) is stated with the target subgraph in
  `DISFact.Graphs.FeynmanRules`, because H2's finiteness clause also refers to it.
* **H4** (`LeadingRegions.InclusiveDIS`): power counting — an envelope for each graph whose
  integral against the cut measure, weighted by the accuracy weight `min((λ*/Q)^a, (m/λ*)^b)`, is
  power suppressed.
* **H5** (`ApproximatorBounds`): integrability of the integrand and the remainder, and pointwise
  bounds relative to the envelope: the collinear-subtracted integrand and the maximal-region terms
  are `O((λ*/Q)^a E)`, and the remainder is `O((m/λ*)^b E)`.

Multi-scale form (decision Q-RG17/D4 option 1, 2026-12-02; `NOTES/design-qd.md` appendix): each
region `R` has its own scale `λ_R` ([RG.12]) and the graph's collinear scale is
`λ* = min_{R not maximal} λ_R` ([RG.12a]). Collins's mechanism: the remainder is small because the
collinear and hard approximation errors combine into `min((λ*/Q)^a, (m/λ*)^b)`. H4 and H5 are
stated for `gPower ≤ 2` (decision Q-D6, 2026-12-02: the handbag at `k = 0`, the O(g) target-gluon
graphs at `k = 1`, one-loop graphs at `k = 2`). Integrals and almost-everywhere bounds are with
respect to `cutMeasure Γ` ([G.31a], decision Q-D1, 2026-12-02). All-order statements:
`NOTES/questions.md` Q10 (Soper). The error scale is `(m/Q)^p log^N(Q/m)` as `Q → ∞` at fixed `x`.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}

/-- **[H4.d1]** Power-suppressed error scale `(m/Q)^p log^k(Q/m)`. -/
noncomputable def powerScale (m p : ℝ) (k : ℕ) (Q : ℝ) : ℝ := (m / Q) ^ p * Real.log (Q / m) ^ k

/-- **[H4.d2] Accuracy weight** at collinear scale `λ*`: `min((λ*/Q)^a, (m/λ*)^b)`, with no case
split (decision Q-RG17/D4 option 1, 2026-12-02). A graph with no non-maximal region has
`λ* = Q` ([RG.12a]), hence weight `min(1, (m/Q)^b)`. -/
noncomputable def accuracyWeight (m a b lam Q : ℝ) : ℝ := min ((lam / Q) ^ a) ((m / lam) ^ b)

/-- **[H4] Leading regions and power counting** (one loop, `gPower ≤ 2`; decisions 2026-12-02,
Q-D1, Q-D6 and Q-RG17/D4 option 1). Data: accuracy exponents `a, b > 0` and a nonnegative
envelope `E(Q, ℓ)` for each graph, such that the envelope weighted by the accuracy weight at the
collinear scale `λ*` integrates (against `cutMeasure Γ`) to a power-suppressed amount. With H5
(pointwise accuracy relative to `E`) this encodes the Libby–Sterman result that the collinear and
hard regions are the only leading ones (Collins §10.1). Statement beyond one loop:
`NOTES/blockers.md` B1, `NOTES/questions.md` Q10. -/
structure LeadingRegions.InclusiveDIS (ren : MSbarScheme th D) where
  /-- accuracy exponent of the collinear approximators -/
  a : ℝ
  /-- accuracy exponent of the hard approximators -/
  b : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  /-- envelope `E(Q, ℓ)` of graph `Γ` for target `T`, structure function `i`, `x`, `μr` -/
  envelope : TargetSubgraph th.nf → StructFn → ℝ → ℝ → (Γ : CutGraph th.nf) → ℝ →
    LoopMomenta Γ → ℝ
  envelope_nonneg : ∀ T i x μr Γ Q ℓ, 0 ≤ envelope T i x μr Γ Q ℓ
  /-- the weighted envelope is integrable and its integral is power suppressed -/
  envelope_bound : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf k,
      (∀ᶠ Q in atTop, Integrable (fun ℓ =>
        accuracyWeight T.m a b (collinearScale T Γ Q ℓ) Q * envelope T i x μr Γ Q ℓ)
          (cutMeasure Γ)) ∧
      ∃ p > (0 : ℝ), ∃ N : ℕ,
        (fun Q => ∫ ℓ, accuracyWeight T.m a b (collinearScale T Γ Q ℓ) Q *
            envelope T i x μr Γ Q ℓ ∂cutMeasure Γ) =O[atTop] powerScale T.m p N

/-- **[H5] Approximator accuracy** (one loop, `gPower ≤ 2`; decisions 2026-12-02, Q-D1, Q-D6 and
Q-RG17/D4 option 1), relative to the envelope of H4, at the collinear scale `λ* = λ*(Q, ℓ)`
([RG.12a]), almost everywhere with respect to `cutMeasure Γ` and for all large `Q`:
* `integrable`: the integrand and the remainder `Γ − ∑_R C_R Γ` are integrable. Individual
  subtraction terms are *not* integrable in 4 dimensions (UV-divergent collinear `k_T` integral,
  removed by PDF renormalization in dim reg, Collins §10.1.4; `NOTES/blockers.md` B1); they are
  integrated in dim reg instead (`regionTermValue`);
* `collinear` (Collins §10.7, theorems 1–2 for the maximal regions): the collinear-subtracted
  integrand `Γ − ∑_{R not maximal} C_R Γ` and the maximal-region terms `∑_{R maximal} C_R Γ` are
  both `≤ C (λ*/Q)^a E`;
* `hard` (accuracy of the maximal-region approximators near the closest collinear pinch surface,
  Collins (10.80)): the remainder `Γ − ∑_R C_R Γ` is `≤ C (m/λ*)^b E`.
For a chain `c < R_H` this is the earlier single-scale H5; for graphs with no region (`λ* = Q`)
`hard` says `|Γ| ≤ C (m/Q)^b E`. -/
structure ApproximatorBounds (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren) :
    Prop where
  integrable : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf k,
      ∀ᶠ Q in atTop,
        Integrable (disIntegrand th ren.ct T Γ i x Q μr) (cutMeasure Γ) ∧
        Integrable (regionRemainder th ren.ct T Γ i x Q μr) (cutMeasure Γ)
  collinear : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf k,
      ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ᵐ ℓ ∂cutMeasure Γ,
        ‖collinearSubtracted th ren.ct T Γ i x Q μr ℓ‖ ≤
          C * (collinearScale T Γ Q ℓ / Q) ^ hLR.a * hLR.envelope T i x μr Γ Q ℓ ∧
        ‖maximalTerms th ren.ct T Γ i x Q μr ℓ‖ ≤
          C * (collinearScale T Γ Q ℓ / Q) ^ hLR.a * hLR.envelope T i x μr Γ Q ℓ
  hard : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (k : ℕ), k ≤ 2 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf k,
      ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ᵐ ℓ ∂cutMeasure Γ,
        ‖regionRemainder th ren.ct T Γ i x Q μr ℓ‖ ≤
          C * (T.m / collinearScale T Γ Q ℓ) ^ hLR.b * hLR.envelope T i x μr Γ Q ℓ

/-- **[H3.1] (TODO) H3 is not vacuous:** some target subgraph with a nonzero two-quark amplitude
satisfies collinear scaling. -/
theorem exists_collinearScaling_nontrivial (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧
      ∃ ks spins colors, T.amp [(.quark f, true), (.antiquark f, false)] ks spins colors ≠ 0 := by
  sorry

end DISFact
