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

/-- **[H3.1.d1] Witness target for H3.1:** `P⁺ = m = 1`, and for every leg list the amplitude
`∏ⱼ (1 + |kⱼ⁻| + |kⱼ_T|²)^{−3}` (a smooth bump in `k⁻`, `k_T` on the collinear scale), times the
indicator that the total left plus momentum is in `(0, P⁺]`, every leg has `|kⱼ⁺| ≤ P⁺`, and
momentum is conserved across the cut (left total = right total, componentwise). Spin and color
labels are ignored. -/
noncomputable def bumpTarget (nf : ℕ) : TargetSubgraph nf where
  Pplus := 1
  Pplus_pos := one_pos
  m := 1
  m_pos := one_pos
  amp legs ks _ _ :=
    open Classical in
    if 0 < ∑ j with (legs.get j).2 = true, (ks j).plus ∧
        ∑ j with (legs.get j).2 = true, (ks j).plus ≤ 1 ∧ (∀ j, |(ks j).plus| ≤ 1) ∧
        ((∑ j with (legs.get j).2 = true, (ks j).plus) =
            ∑ j with (legs.get j).2 = false, (ks j).plus ∧
          (∑ j with (legs.get j).2 = true, (ks j).minus) =
            ∑ j with (legs.get j).2 = false, (ks j).minus ∧
          (∑ j with (legs.get j).2 = true, (ks j).perp) =
            ∑ j with (legs.get j).2 = false, (ks j).perp) then
      ((∏ j, (1 + (|(ks j).minus| * 1 + ‖(ks j).perp‖ ^ 2) / 1 ^ 2) ^ (-(3 : ℝ)) : ℝ) : ℂ)
    else 0

/-- **[H3.1.a]** The decay factor `(1 + (|k⁻| P⁺ + |k_T|²)/m²)^{−N}` is positive. -/
theorem decayFactor_pos {nf : ℕ} (T : TargetSubgraph nf) (k : LC) (N : ℝ) :
    0 < (1 + (|k.minus| * T.Pplus + ‖k.perp‖ ^ 2) / T.m ^ 2) ^ (-N) := by
  have := T.Pplus_pos
  have := T.m_pos
  apply Real.rpow_pos_of_pos
  positivity

/-- **[H3.1.a1]** Pointwise bound of `bumpTarget`:
`|amp| ≤ 1 · ∏ⱼ (1 + (|kⱼ⁻| P⁺ + |kⱼ_T|²)/m²)^{−3}`. -/
theorem bumpTarget_norm_amp_le (nf : ℕ) (legs : List (FieldKind nf × Bool))
    (ks : Fin legs.length → LC) (spins : (j : Fin legs.length) → (legs.get j).1.spinIdx)
    (colors : (j : Fin legs.length) → (legs.get j).1.colorIdx) :
    ‖(bumpTarget nf).amp legs ks spins colors‖ ≤
      1 * ∏ j, (1 + (|(ks j).minus| * (bumpTarget nf).Pplus + ‖(ks j).perp‖ ^ 2) /
        (bumpTarget nf).m ^ 2) ^ (-(3 : ℝ)) := by
  have hpos : ∀ j, 0 < (1 + (|(ks j).minus| * (bumpTarget nf).Pplus + ‖(ks j).perp‖ ^ 2) /
      (bumpTarget nf).m ^ 2) ^ (-(3 : ℝ)) := fun j => decayFactor_pos _ _ _
  simp only [bumpTarget] at hpos ⊢
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => (hpos j).le),
      one_mul]
  · rw [norm_zero, one_mul]
    exact Finset.prod_nonneg fun j _ => (hpos j).le

/-- **[H3.1.b]** `bumpTarget` obeys H3 (`CollinearScaling`), with decay exponent `N = 3`. -/
theorem bumpTarget_collinearScaling (nf : ℕ) : (bumpTarget nf).CollinearScaling where
  support legs ks spins colors h := by
    simp only [bumpTarget] at h ⊢
    split_ifs at h with hc
    · exact ⟨by simpa using hc.1, by simpa using hc.2.1⟩
    · exact absurd rfl h
  leg_support legs ks spins colors h := by
    simp only [bumpTarget] at h ⊢
    split_ifs at h with hc
    · exact hc.2.2.1
    · exact absurd rfl h
  conservation legs ks spins colors h := by
    simp only [bumpTarget] at h ⊢
    split_ifs at h with hc
    · exact hc.2.2.2
    · exact absurd rfl h
  decay legs spins colors :=
    ⟨1, 3, by norm_num, fun ks => bumpTarget_norm_amp_le nf legs ks spins colors⟩

/-- **[H3.1.c] Faster decay than H3 requires:** `bumpTarget` obeys the decay bound with `N = 3`,
which exceeds both candidate thresholds for strengthening H3's decay (`N > 1` for the two-leg PDF
integral, `N > 2` for each leg's integral alone; `NOTES/blockers.md` B10, still open). -/
theorem bumpTarget_strengthened (nf : ℕ) :
    ∀ legs spins colors, ∃ C N : ℝ, 2 < N ∧ ∀ ks,
      ‖(bumpTarget nf).amp legs ks spins colors‖ ≤
        C * ∏ j, (1 + (|(ks j).minus| * (bumpTarget nf).Pplus + ‖(ks j).perp‖ ^ 2) /
          (bumpTarget nf).m ^ 2) ^ (-N) :=
  fun legs spins colors =>
    ⟨1, 3, by norm_num, fun ks => bumpTarget_norm_amp_le nf legs ks spins colors⟩

/-- **[H3.1] H3 is not vacuous:** some target subgraph with a nonzero two-quark amplitude
satisfies collinear scaling, including per-leg support and momentum conservation (witness
[H3.1.d1] `bumpTarget`, which also decays faster than H3 requires, [H3.1.c]). -/
theorem exists_collinearScaling_nontrivial (nf : ℕ) (f : Fin nf) :
    ∃ T : TargetSubgraph nf, T.CollinearScaling ∧
      ∃ ks spins colors, T.amp [(.quark f, true), (.antiquark f, false)] ks spins colors ≠ 0 := by
  refine ⟨bumpTarget nf, bumpTarget_collinearScaling nf, ![⟨1, 0, 0⟩, ⟨1, 0, 0⟩],
    Fin.cons (0 : Fin 4) (Fin.cons (0 : Fin 4) finZeroElim),
    Fin.cons (0 : Fin 3) (Fin.cons (0 : Fin 3) finZeroElim), ?_⟩
  have hpos : ∀ k : LC, 0 < (1 + (|k.minus| * 1 + ‖k.perp‖ ^ 2) / 1 ^ 2) ^ (-(3 : ℝ)) :=
    fun k => decayFactor_pos (bumpTarget nf) k 3
  simp only [bumpTarget]
  split_ifs with hc
  · exact Complex.ofReal_ne_zero.2 (Finset.prod_pos fun j _ => hpos _).ne'
  · exact absurd (by simp [Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two]) hc

end DISFact
