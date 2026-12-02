import DISFact.Regions.Hypotheses

/-!
# Chapter 7 — Subtractions: the remainder bound (P3)

Specialization of the subtraction identity to the region poset of each DIS cut graph, and the
power-suppression bound on the remainder, from H4 and H5 (multi-scale form, decision Q-RG17/D4
option 1, 2026-12-02).

Proof (one loop, `gPower ≤ 2`): the remainder is the collinear-subtracted integrand minus the
maximal-region terms ([RG.15c]), so H5 `collinear` bounds it by `2C_c (λ*/Q)^a E`; H5 `hard`
bounds it by `C_h (m/λ*)^b E`. Hence `|r| ≤ K σ · min((λ*/Q)^a, (m/λ*)^b) · E` a.e. with respect
to `cutMeasure Γ` ([P3.d]), and H4 integrates this ([P3.c], [P3.e]). Finitely many graphs, so the
exponents can be taken uniform ([P3.b]). No assumption on the shape of the region poset is needed;
the false [RG.17] `regions_oneLoop` (decision Q-RG17, 2026-12-02) has been deleted.
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}


/-- **[P3.2] Specialized subtraction identity:** `Γ = ∑_R C_R Γ + remainder`. -/
theorem disIntegrand_eq_sum_add_remainder (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ) :
    disIntegrand th ct T Γ i x Q μr =
      ∑ R : Region Γ, regionTerm th ct T Γ i x Q μr R + regionRemainder th ct T Γ i x Q μr := by
  rw [regionRemainder, Subtraction.remainder]
  simp only [regionTerm]
  abel

/-- **[P3.a]** A power scale with a larger exponent is dominated by a smaller pure power:
`(m/Q)^p log^k(Q/m) = O((m/Q)^q)` for `q < p`. -/
theorem powerScale_isBigO_of_lt {m p q : ℝ} (hm : 0 < m) (hq : q < p) (k : ℕ) :
    powerScale m p k =O[atTop] powerScale m q 0 := by
  have ht : Tendsto (fun Q : ℝ => Q / m) atTop atTop := tendsto_id.atTop_div_const hm
  have h1 : (fun Q : ℝ => Real.log (Q / m) ^ k) =O[atTop] fun Q => (Q / m) ^ (p - q) := by
    have := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.2 hq)).comp_tendsto ht).isBigO
    simpa [Function.comp_def, Real.rpow_natCast] using this
  have h2 := (isBigO_refl (fun Q : ℝ => (m / Q) ^ p) atTop).mul h1
  refine h2.congr' (Eventually.of_forall fun Q => rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with Q hQ
  have hpos : 0 < m / Q := div_pos hm hQ
  simp only [powerScale, pow_zero, mul_one]
  rw [show Q / m = (m / Q)⁻¹ by rw [inv_div], Real.inv_rpow hpos.le, ← div_eq_mul_inv,
    ← Real.rpow_sub hpos]
  ring_nf

/-- **[P3.b]** Finite sums of power-suppressed functions are power suppressed. -/
theorem sum_isBigO_powerScale {α : Type*} {m : ℝ} (hm : 0 < m) (s : Finset α) (f : α → ℝ → ℂ)
    (hf : ∀ a ∈ s, ∃ p > (0 : ℝ), ∃ k : ℕ, f a =O[atTop] powerScale m p k) :
    ∃ p > (0 : ℝ), ∃ k : ℕ, (fun Q => ∑ a ∈ s, f a Q) =O[atTop] powerScale m p k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, by simpa using isBigO_zero _ _⟩
  | insert a s ha ih =>
    obtain ⟨p₁, hp₁, k₁, h₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨p₂, hp₂, k₂, h₂⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    refine ⟨min p₁ p₂ / 2, by positivity, 0, ?_⟩
    simp only [Finset.sum_insert ha]
    refine (h₁.trans (powerScale_isBigO_of_lt hm ?_ k₁)).add
      (h₂.trans (powerScale_isBigO_of_lt hm ?_ k₂))
    · linarith [min_le_left p₁ p₂, lt_min hp₁ hp₂]
    · linarith [min_le_right p₁ p₂, lt_min hp₁ hp₂]


/-- **[P3.c] Integrating a signed pointwise bound:** if `‖f‖ ≤ K σ g` a.e. with `K ≥ 0`,
`|σ| ≤ 1` and `g` integrable, then `‖∫ f‖ ≤ K ‖∫ g‖`. (The sign `σ` is needed because nothing
fixes the sign of the H5 constants or of the accuracy weight.) -/
theorem norm_integral_le_of_signed_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} {g : α → ℝ} {K σ : ℝ} (hK : 0 ≤ K) (hσ : |σ| ≤ 1) (hg : Integrable g μ)
    (h : ∀ᵐ ℓ ∂μ, ‖f ℓ‖ ≤ K * (σ * g ℓ)) : ‖∫ ℓ, f ℓ ∂μ‖ ≤ K * ‖∫ ℓ, g ℓ ∂μ‖ := by
  calc ‖∫ ℓ, f ℓ ∂μ‖ ≤ ∫ ℓ, K * (σ * g ℓ) ∂μ :=
        norm_integral_le_of_norm_le ((hg.const_mul σ).const_mul K) h
    _ = K * (σ * ∫ ℓ, g ℓ ∂μ) := by rw [integral_const_mul, integral_const_mul]
    _ ≤ K * ‖∫ ℓ, g ℓ ∂μ‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        rw [Real.norm_eq_abs]
        calc σ * ∫ ℓ, g ℓ ∂μ ≤ |σ * ∫ ℓ, g ℓ ∂μ| := le_abs_self _
          _ = |σ| * |∫ ℓ, g ℓ ∂μ| := abs_mul _ _
          _ ≤ 1 * |∫ ℓ, g ℓ ∂μ| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
          _ = _ := one_mul _

/-- **[P3.d] Pointwise combination** of the two H5 bounds: from `n ≤ 2 C_c A E` (collinear) and
`n ≤ C_h B E` (hard), with `E ≥ 0`, get `n ≤ K σ min(A, B) E` for constants `K ≥ 0`, `|σ| ≤ 1`
depending only on `C_c, C_h`. No sign of `A, B, C_c, C_h` is assumed. -/
theorem pointwise_two (Cc Ch : ℝ) : ∃ K σ : ℝ, 0 ≤ K ∧ |σ| ≤ 1 ∧
    ∀ nr A B E : ℝ, 0 ≤ nr → 0 ≤ E → nr ≤ 2 * (Cc * A * E) → nr ≤ Ch * B * E →
      nr ≤ K * (σ * (min A B * E)) := by
  by_cases hc : Cc ≤ 0
  · refine ⟨-2 * Cc, -1, by linarith, by norm_num, fun nr A B E _ hE h1 _ => ?_⟩
    have hm : min A B * E ≤ A * E := mul_le_mul_of_nonneg_right (min_le_left A B) hE
    nlinarith
  by_cases hh : Ch ≤ 0
  · refine ⟨-Ch, -1, by linarith, by norm_num, fun nr A B E _ hE _ h2 => ?_⟩
    have hm : min A B * E ≤ B * E := mul_le_mul_of_nonneg_right (min_le_right A B) hE
    nlinarith
  push Not at hc hh
  refine ⟨2 * Cc + Ch, 1, by linarith, by norm_num, fun nr A B E hn hE h1 h2 => ?_⟩
  have hu : 0 ≤ A * E := by nlinarith
  have hv : 0 ≤ B * E := by nlinarith
  rw [one_mul, min_mul_of_nonneg _ _ hE, mul_min_of_nonneg _ _ (by linarith)]
  exact le_min (by nlinarith) (by nlinarith)

/-- **[P3.e] Remainder bound for one graph** (multi-scale H4/H5, decision Q-RG17/D4 option 1,
2026-12-02): for a DIS graph with `gPower ≤ 2`, a.e. `|r| ≤ K σ · accuracyWeight · E`, and H4
integrates this against `cutMeasure Γ`. -/
theorem remainder_isBigO_of_graph (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren)
    (hPC : ApproximatorBounds ren hLR) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (Γ : CutGraph th.nf) (hΓ : Γ ∈ disGraphs th.nf k) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ)
        =O[atTop] powerScale T.m p N := by
  obtain ⟨hint, p, hp, N, hO⟩ := hLR.envelope_bound T hT k hk i x μr hμr Γ hΓ
  obtain ⟨Cc, hCc⟩ := hPC.collinear T hT k hk i x μr hμr Γ hΓ
  obtain ⟨Ch, hCh⟩ := hPC.hard T hT k hk i x μr hμr Γ hΓ
  obtain ⟨K, σ, hK, hσ, hb⟩ := pointwise_two Cc Ch
  refine ⟨p, hp, N, IsBigO.trans ?_ hO⟩
  refine IsBigO.of_bound K ?_
  filter_upwards [hCc, hCh, hint] with Q hc hh hiQ
  refine norm_integral_le_of_signed_bound hK hσ hiQ ?_
  filter_upwards [hc, hh] with ℓ h1 h2
  refine hb _ _ _ _ (norm_nonneg _) (hLR.envelope_nonneg T i x μr Γ Q ℓ) ?_ h2
  rw [regionRemainder_eq_sub, Pi.sub_apply]
  linarith [norm_sub_le (collinearSubtracted th ren.ct T Γ i x Q μr ℓ)
    (maximalTerms th ren.ct T Γ i x Q μr ℓ), h1.1, h1.2]

/-- **[P3] Remainder bound** (one loop; decisions Q-D1, Q-D6 and Q-RG17/D4 option 1, 2026-12-02):
summed over the DIS cut graphs with `gPower = k ≤ 2`, the integral of the remainder against the
cut measure is `O((m/Q)^p log^N(Q/m))` as `Q → ∞`. -/
theorem remainder_bound (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren)
    (hPC : ApproximatorBounds ren hLR) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∑ Γ ∈ disGraphs th.nf k,
          ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ)
        =O[atTop] powerScale T.m p N :=
  sum_isBigO_powerScale T.m_pos _ _ fun Γ hΓ =>
    remainder_isBigO_of_graph ren hLR hPC T hT hk i x hμr Γ hΓ

end DISFact
