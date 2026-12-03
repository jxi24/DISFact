import DISFact.Assembly.Factorize

/-!
# B12 report lemmas (Agent M, 2026-12-03)

Small lemmas for `NOTES/report-agent-M-B12.md`. They change no statement themselves.

* **[B12.v1]** Lebesgue's junk value: a positive, non-integrable function has Bochner integral `0`.
  This is what `∫ ℓ, regionRemainder … ∂cutMeasure Γ` returns in [R.15] at a `Q` where the
  remainder is not integrable, which H5 does not exclude (its `integrable` clause holds only
  eventually in `Q`).
* **[B12.v2]**, **[B12.v3]**: the P5.1 proof plan goes through with the proposed fixed form of
  [R.15] (conclusion `∀ᶠ Q in atTop`), using [P3] `remainder_bound` and the conclusion of [P4].
* **[B12.v4]**: the per-instance P5.1 bound from the restated [R.15] (decision of the project
  lead, 2026-12-03) and [P4] themselves.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set Topology

/-- **[B12.v1] The junk integral is a real obstruction.** `x ↦ x⁻¹` is positive on `(0, 1]` and
not integrable there, and its Bochner integral is `0`. So an identity of the [R.15] shape
`F = ∫ r + (region terms)` that holds for every `Q > 0` silently drops `r` at any `Q` where `r` is
not integrable. -/
theorem B12_v1_inv_junk :
    ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) ∧ (∫ x in Ioc (0 : ℝ) 1, x⁻¹) = 0 ∧
      ∀ x ∈ Ioc (0 : ℝ) 1, 0 < x⁻¹ := by
  have h : ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, intervalIntegrable_inv_iff]
    simp
  exact ⟨h, integral_undef h, fun x hx => inv_pos.2 hx.1⟩

/-- **[B12.v2] Abstract assembly with eventual identities.** If `F = A + B` and `B = C` for all
large `Q`, and `A = O(g)`, then `F − C = O(g)`. This is all P5.1 needs from [R.15] and [P4]. -/
theorem B12_v2_assemble {F A B C : ℝ → ℂ} {g : ℝ → ℝ}
    (hsplit : ∀ᶠ Q in atTop, F Q = A Q + B Q) (hA : A =O[atTop] g)
    (hB : ∀ᶠ Q in atTop, B Q = C Q) : (fun Q => F Q - C Q) =O[atTop] g :=
  hA.congr' (by filter_upwards [hsplit, hB] with Q h1 h2; rw [h1, h2]; ring)
    (EventuallyEq.refl _ _)

/-- **[B12.v3] P5.1 from the fixed [R.15].** For one target obeying H4 and H5, one `k ≤ 2`, `i`,
`x` and coefficient family `C`: the proposed form of [R.15] (the split for all large `Q`) and the
conclusion of [P4] (for that `C`) give the P5.1 bound, with [P3] `remainder_bound` for the
remainder. The `limUnder` in [R.15] is identified with the [P4] limit by
`Filter.Tendsto.limUnder_eq`. -/
theorem B12_v3_oneLoop_of_split {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr)
    (C : ℕ → StructFn → Parton th.nf → ℝ → ℝ → CoeffFn)
    (hsplit : ∀ᶠ Q in atTop, F ren T k i x Q μr =
      ∑ Γ ∈ disGraphs th.nf k, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ +
        limUnder (𝓝[≠] (0 : ℂ)) fun ε =>
          ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ, regionTermValue ren T Γ i x Q μr μf R ε)
    (hP4 : ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf k, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 (∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
          conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x))) :
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (C j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨p, hp, N, hO⟩ := remainder_bound ren T hLR hPC hk i x hμr
  exact ⟨p, hp, N, B12_v2_assemble hsplit hO (hP4.mono fun Q h => h.limUnder_eq)⟩

/-- **[B12.v4] P5.1 for one instance, from [R.15] and [P4].** For one target obeying H3, H1
finiteness, H4 and H5, one `k ≤ 2`, `i`, `x` and positive scales, the structure function minus
`∑_j ∑_a coeff ⊗ pdf` is `O((m/Q)^p log^N(Q/m))`. The two `ε`-limits ([R.15] restated,
decision of the project lead, 2026-12-03, and [P4]) agree by uniqueness of limits, and [P3]
bounds the remainder. What P5.1 adds on top: the choice `C := coeff ren` before the target, and
`CoeffFn.Regular`. -/
theorem B12_v4_oneLoop_bound {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    (hfin : ren.FiniteFor T) (hLR : LeadingRegions.InclusiveDIS ren T)
    (hPC : ApproximatorBounds ren T hLR) {k : ℕ} (hk : k ≤ 2) (i : StructFn)
    (x : Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf) :
    ∃ (p : ℝ) (_ : 0 < p) (N : ℕ),
      (fun Q => F ren T k i x Q μr
          - ∑ j ∈ Finset.range (k / 2 + 1), ∑ a : Parton th.nf,
              conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (k - 2 * j) a μf μr) x)
        =O[atTop] (fun Q => (T.m / Q) ^ p * Real.log (Q / T.m) ^ N) := by
  obtain ⟨p, hp, N, hO⟩ := remainder_bound ren T hLR hPC hk i x hμr
  refine ⟨p, hp, N, hO.congr' ?_ (EventuallyEq.refl _ _)⟩
  filter_upwards [F_eq_remainder_add_regionTerms ren hren T hT hfin hLR hPC hk i x hμr hμf,
    tendsto_sum_regionTermValue ren hren T hT hfin k i x hμr hμf] with Q h1 h2
  linear_combination -(tendsto_nhds_unique h1 h2)

end DISFact
