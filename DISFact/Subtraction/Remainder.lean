import DISFact.Regions.Hypotheses
import DISFact.Subtraction.RemainderAbstract

/-!
# Chapter 7 — Subtractions: the remainder bound (P3)

Specialization of the subtraction identity to the region poset of each DIS cut graph, and the
power-suppression bound on the remainder, from H4 and H5 (multi-scale form, decision Q-RG17/D4
option 1, 2026-12-02).

Proof (one loop, `gPower ≤ 2`): the remainder is the collinear-subtracted integrand minus the
maximal-region terms ([RG.15c]), so H5 `collinear` bounds it by `2C_c (λ*/Q)^a E`; H5 `hard`
bounds it by `C_h (m/λ*)^b E`. Hence `|r| ≤ K σ · min((λ*/Q)^a, (m/λ*)^b) · E` a.e. with respect
to `cutMeasure Γ` ([P3.d]), and H4 integrates this ([P3.c], [P3.e]). The argument itself is
the abstract [P3.A] (`Subtraction.RemainderAbstract`), which is free of the TODO-defs.
Finitely many graphs, so the exponents can be taken uniform ([P3.b]). No assumption on the shape
of the region poset is needed; the false [RG.17] `regions_oneLoop` (decision Q-RG17, 2026-12-02) has been deleted.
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


/-- **[P3.e] Remainder bound for one graph** (multi-scale H4/H5, decision Q-RG17/D4 option 1,
2026-12-02): for a DIS graph with `gPower ≤ 2`, a.e. `|r| ≤ K σ · accuracyWeight · E`, and H4
integrates this against `cutMeasure Γ`.

**All-orders:** `k ≤ 2` is used only to feed the H4/H5 fields; drop it once #47 lands (#53). -/
theorem remainder_isBigO_of_graph (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (hLR : LeadingRegions.InclusiveDIS ren T) (hPC : ApproximatorBounds ren T hLR)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (Γ : CutGraph th.nf) (hΓ : Γ ∈ disGraphs th.nf k) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ)
        =O[atTop] powerScale T.m p N := by
  classical
  obtain ⟨hint, p, hp, N, hO⟩ := hLR.envelope_bound k hk i x μr hμr Γ hΓ
  refine ⟨p, hp, N, ?_⟩
  have hcol := hPC.collinear k hk i x μr hμr Γ hΓ
  have hhard := hPC.hard k hk i x μr hμr Γ hΓ
  simp only [collinearSubtracted, maximalTerms, regionTerm] at hcol
  exact Subtraction.remainder_isBigO_abstract (cutMeasure Γ)
    (fun Q R' => (approx T Γ R' x Q).toAddMonoidHom) (fun Q => disIntegrand th ren.ct T Γ i x Q μr)
    (collinearScale T Γ) (hLR.envelope i x μr Γ) T.m hLR.a hLR.b _
    (hLR.envelope_nonneg i x μr Γ) hint hO hcol hhard

/-- **[P3] Remainder bound** (one loop; decisions Q-D1, Q-D6 and Q-RG17/D4 option 1, 2026-12-02):
summed over the DIS cut graphs with `gPower = k ≤ 2`, the integral of the remainder against the
cut measure is `O((m/Q)^p log^N(Q/m))` as `Q → ∞`.

**All-orders:** `k ≤ 2` only through H4/H5 (#53); the abstract [P3.A] is order-free. -/
theorem remainder_bound (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (hLR : LeadingRegions.InclusiveDIS ren T) (hPC : ApproximatorBounds ren T hLR)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∑ Γ ∈ disGraphs th.nf k,
          ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ ∂cutMeasure Γ)
        =O[atTop] powerScale T.m p N :=
  sum_isBigO_powerScale T.m_pos _ _ fun Γ hΓ =>
    remainder_isBigO_of_graph ren T hLR hPC hk i x hμr Γ hΓ

end DISFact
