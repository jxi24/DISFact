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
to `cutMeasure Γ` ([P3.d]), and H4 integrates this ([P3.c], [P3.e]). Since the decisions of the
project lead of 2026-12-04 (B21 (A), B25 option (i)) all of this is per forward graph: `r`, the
collinear-subtracted integrand and the maximal terms are summed over the cuts of the forward graph
`G` at shared loop variables, with `λ*_G` and `E_G`, and integrated against `fwdMeasure G`. The
argument itself is [I.4] `integral_isBigO_of_sub_bounds`, the difference form of the abstract
[P3.A] (`Subtraction.RemainderAbstract`).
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
  rw [regionRemainder_eq]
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


/-- **[I.4] Abstract remainder bound for a difference** (the content of [P3.A.1] without the
approximators): if `r = c − m` pointwise, `min(A, B) E` is eventually integrable with integral
`O(g)`, `c` and `m` are `≤ C A E` a.e. and `r` is `≤ C B E` a.e., then `∫ r = O(g)`. Used for P3
after the approximators moved to graph expressions (B18, S1). -/
theorem integral_isBigO_of_sub_bounds {α β : Type*} [MeasurableSpace α] {l : Filter β}
    (μ : Measure α) (r c mx : β → α → ℂ) (A B E : β → α → ℝ) (g : β → ℝ)
    (hr : ∀ Q, r Q = c Q - mx Q) (hE : ∀ Q ℓ, 0 ≤ E Q ℓ)
    (hint : ∀ᶠ Q in l, Integrable (fun ℓ => min (A Q ℓ) (B Q ℓ) * E Q ℓ) μ)
    (hO : (fun Q => ∫ ℓ, min (A Q ℓ) (B Q ℓ) * E Q ℓ ∂μ) =O[l] g)
    (hcol : ∃ C : ℝ, ∀ᶠ Q in l, ∀ᵐ ℓ ∂μ,
      ‖c Q ℓ‖ ≤ C * A Q ℓ * E Q ℓ ∧ ‖mx Q ℓ‖ ≤ C * A Q ℓ * E Q ℓ)
    (hhard : ∃ C : ℝ, ∀ᶠ Q in l, ∀ᵐ ℓ ∂μ, ‖r Q ℓ‖ ≤ C * B Q ℓ * E Q ℓ) :
    (fun Q => ∫ ℓ, r Q ℓ ∂μ) =O[l] g := by
  obtain ⟨Cc, hCc⟩ := hcol
  obtain ⟨Ch, hCh⟩ := hhard
  obtain ⟨K, σ, hK, hσ, hb⟩ := pointwise_two Cc Ch
  refine IsBigO.trans ?_ hO
  refine IsBigO.of_bound K ?_
  filter_upwards [hCc, hCh, hint] with Q hc hh hiQ
  refine norm_integral_le_of_signed_bound hK hσ hiQ ?_
  filter_upwards [hc, hh] with ℓ h1 h2
  refine hb _ _ _ _ (norm_nonneg _) (hE Q ℓ) ?_ h2
  rw [hr Q, Pi.sub_apply]
  linarith [norm_sub_le (c Q ℓ) (mx Q ℓ), h1.1, h1.2]

/-- **[P3.e] Remainder bound for one forward graph** (multi-scale H4/H5, decision Q-RG17/D4
option 1, 2026-12-02; per forward graph, decisions of the project lead, 2026-12-04, B21 (A) and
B25 option (i)): for a forward graph with `gPower ≤ 2`, the remainder summed over its cuts obeys
a.e. `|∑_s r_s| ≤ K σ · accuracyWeight(λ*_G) · E_G`, and H4 integrates this against
`fwdMeasure G`.

**All-orders:** `k ≤ 2` is used only to feed the H4/H5 fields; drop it once #47 lands (#53). -/
theorem remainder_isBigO_of_graph (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (hLR : LeadingRegions.InclusiveDIS ren T) (hPC : ApproximatorBounds ren T hLR)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (G : FGraph th.nf) (hG : G ∈ forwardGraphs th.nf k) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
          ∂fwdMeasure G)
        =O[atTop] powerScale T.m p N := by
  classical
  obtain ⟨hint, p, hp, N, hO⟩ := hLR.envelope_bound k hk i x μr hμr G hG
  refine ⟨p, hp, N, ?_⟩
  have hcol := hPC.collinear k hk i x μr hμr G hG
  have hhard := hPC.hard k hk i x μr hμr G hG
  exact integral_isBigO_of_sub_bounds (fwdMeasure G)
    (fun Q => sumCuts k G fun Γ => regionRemainder th ren.ct T Γ i x Q μr)
    (fun Q => sumCuts k G fun Γ => collinearSubtracted th ren.ct T Γ i x Q μr)
    (fun Q => sumCuts k G fun Γ => maximalTerms th ren.ct T Γ i x Q μr)
    (fun Q ℓ => (fwdCollinearScale T k G Q ℓ / Q) ^ hLR.a)
    (fun Q ℓ => (T.m / fwdCollinearScale T k G Q ℓ) ^ hLR.b) (hLR.envelope i x μr G) _
    (fun Q => by
      funext ℓ
      simp only [sumCuts, Pi.sub_apply, ← Finset.sum_sub_distrib, regionRemainder_eq_sub])
    (hLR.envelope_nonneg i x μr G) hint hO hcol hhard

/-- **[P3] Remainder bound** (one loop; decisions Q-D1, Q-D6 and Q-RG17/D4 option 1, 2026-12-02;
per forward graph, decisions of the project lead, 2026-12-04, B21 (A) and B25 option (i)):
summed over the forward graphs with `gPower = k ≤ 2`, the integral of the remainder summed over
the cuts of each is `O((m/Q)^p log^N(Q/m))` as `Q → ∞`.

**All-orders:** `k ≤ 2` only through H4/H5 (#53); the abstract [P3.A] is order-free. -/
theorem remainder_bound (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (hLR : LeadingRegions.InclusiveDIS ren T) (hPC : ApproximatorBounds ren T hLR)
    {k : ℕ} (hk : k ≤ 2) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ N : ℕ,
      (fun Q => ∑ G ∈ forwardGraphs th.nf k,
          ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ ∂fwdMeasure G)
        =O[atTop] powerScale T.m p N :=
  sum_isBigO_powerScale T.m_pos _ _ fun G hG =>
    remainder_isBigO_of_graph ren T hLR hPC hk i x hμr G hG

end DISFact
