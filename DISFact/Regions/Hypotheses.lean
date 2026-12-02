import DISFact.Regions.Approximator
import DISFact.Renorm.PDF

/-!
# Chapter 5 — Regions: hypotheses H3, H4, H5

* **H3** (`TargetSubgraph.CollinearScaling`) is stated with the target subgraph in
  `DISFact.Graphs.FeynmanRules`, because H2's finiteness clause also refers to it.
* **H4** (`LeadingRegions.InclusiveDIS`): power counting — an envelope for each graph whose
  integral, weighted by the approximator accuracy `min((λ/Q)^a, (m/λ)^b)`, is power suppressed.
* **H5** (`ApproximatorBounds`): pointwise accuracy of the collinear and hard approximators
  relative to that envelope, plus integrability of the integrand and the remainder.

H4 and H5 are stated for one loop (`n ≤ 1`), following Collins's mechanism: the remainder
`(1 − T_H)(1 − T_c)Γ` is small because the two approximation errors multiply. The earlier
neighborhood-based draft was false at one loop (its `cover`/`outside` clauses bound `∫|Γ|` over
`κm ≲ λ ≲ Q/κ`, which is `~ log(Q/m)`). All-order statements: `NOTES/questions.md` Q10 (Soper).
The error scale is `(m/Q)^p log^k(Q/m)` as `Q → ∞` at fixed `x`.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}

/-- **[H4.d1]** Power-suppressed error scale `(m/Q)^p log^k(Q/m)`. -/
noncomputable def powerScale (m p : ℝ) (k : ℕ) (Q : ℝ) : ℝ := (m / Q) ^ p * Real.log (Q / m) ^ k

/-- **[H4.d2] Accuracy weight** of a graph at region scale `λ`: `min((λ/Q)^a, (m/λ)^b)` if `Γ` has
a non-minimal region (a collinear and a hard approximation are both available), and `(λ/Q)^a`
if its only regions are minimal (tree level: only the collinear approximation). -/
noncomputable def accuracyWeight {nf : ℕ} (Γ : CutGraph nf) (m a b lam Q : ℝ) : ℝ :=
  open Classical in
  if ∃ R : Region Γ, ¬ IsMin R then min ((lam / Q) ^ a) ((m / lam) ^ b) else (lam / Q) ^ a

/-- **[H4] Leading regions and power counting** (one loop, `n ≤ 1`; decision 2026-12-02). Data:
accuracy exponents `a, b > 0` and a nonnegative envelope `E(Q, ℓ)` for each graph, such that the
envelope weighted by the accuracy weight integrates to a power-suppressed amount. With H5
(pointwise accuracy relative to `E`) this encodes the Libby–Sterman result that the collinear and
hard regions are the only leading ones (Collins §10.1). Statement for `n ≥ 2`: `NOTES/blockers.md`
B1, `NOTES/questions.md` Q10. -/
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
  envelope_bound : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ), n ≤ 1 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf n,
      (∀ᶠ Q in atTop, Integrable fun ℓ =>
        accuracyWeight Γ T.m a b (regionScale T Γ ℓ) Q * envelope T i x μr Γ Q ℓ) ∧
      ∃ p > (0 : ℝ), ∃ k : ℕ,
        (fun Q => ∫ ℓ, accuracyWeight Γ T.m a b (regionScale T Γ ℓ) Q *
            envelope T i x μr Γ Q ℓ) =O[atTop] powerScale T.m p k

/-- **[H5] Approximator accuracy** (one loop, `n ≤ 1`; decision 2026-12-02), relative to the
envelope of H4, almost everywhere in loop momentum and for all large `Q`:
* `integrable`: the integrand and the remainder `Γ − ∑_R C_R Γ` are integrable. Individual
  subtraction terms are *not* integrable in 4 dimensions (UV-divergent collinear `k_T` integral,
  removed by PDF renormalization in dim reg, Collins §10.1.4; `NOTES/blockers.md` B1); they are
  integrated in dim reg instead (`regionTermValue`);
* `collinear`: for a minimal (collinear) region `R`, `|(1 − T_R)Γ| ≤ C (λ/Q)^a E`, and the same
  bound for `T_{R'}(1 − T_R)Γ` with `R' > R`;
* `hard`: for a non-minimal region `R`, `|(1 − T_R)(Γ − ∑_{R'<R} C_{R'}Γ)| ≤ C (m/λ)^b E`. -/
structure ApproximatorBounds (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren) :
    Prop where
  integrable : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ), n ≤ 1 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf n,
      ∀ᶠ Q in atTop,
        Integrable (disIntegrand th ren.ct T Γ i x Q μr) ∧
        Integrable (regionRemainder th ren.ct T Γ i x Q μr)
  collinear : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ), n ≤ 1 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf n,
      ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ R : Region Γ, IsMin R → ∀ᵐ ℓ,
        ‖regionBefore th ren.ct T Γ i x Q μr R ℓ -
            approx T Γ R x Q (regionBefore th ren.ct T Γ i x Q μr R) ℓ‖ ≤
          C * (regionScale T Γ ℓ / Q) ^ hLR.a * hLR.envelope T i x μr Γ Q ℓ ∧
        ∀ R' : Region Γ, R < R' →
          ‖approx T Γ R' x Q (regionBefore th ren.ct T Γ i x Q μr R -
              approx T Γ R x Q (regionBefore th ren.ct T Γ i x Q μr R)) ℓ‖ ≤
            C * (regionScale T Γ ℓ / Q) ^ hLR.a * hLR.envelope T i x μr Γ Q ℓ
  hard : ∀ T : TargetSubgraph th.nf, T.CollinearScaling → ∀ (n : ℕ), n ≤ 1 →
    ∀ (i : StructFn) (x : Ioo (0 : ℝ) 1) (μr : ℝ), 0 < μr → ∀ Γ ∈ disGraphs th.nf n,
      ∃ C : ℝ, ∀ᶠ Q in atTop, ∀ R : Region Γ, ¬ IsMin R → ∀ᵐ ℓ,
        ‖regionBefore th ren.ct T Γ i x Q μr R ℓ -
            approx T Γ R x Q (regionBefore th ren.ct T Γ i x Q μr R) ℓ‖ ≤
          C * (T.m / regionScale T Γ ℓ) ^ hLR.b * hLR.envelope T i x μr Γ Q ℓ

/-- **[H3.1] (TODO) H3 is not vacuous:** some target subgraph with a nonzero two-quark amplitude
satisfies collinear scaling. -/
theorem exists_collinearScaling_nontrivial (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧
      ∃ ks spins colors, T.amp [(.quark f, true), (.antiquark f, false)] ks spins colors ≠ 0 := by
  sorry

end DISFact
