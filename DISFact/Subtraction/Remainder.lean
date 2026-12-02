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
graphs, so the exponents can be taken uniform ([P3.b]). The proof is done in [P3.e]/[P3.f] under the
extra assumption that a one-loop graph has at most one region besides the top one: with two
minimal regions `c₁, c₂ < R_H` the hypotheses do not control `T_{c₂}Γ` (`NOTES/agent-C.md`).
-/

namespace DISFact

open Filter Asymptotics MeasureTheory Set

variable {th : QCDTheory} {D : DimReg}

/-- **[RG.17] (TODO) Regions of one-loop graphs.** For a DIS cut graph of order `n ≤ 1` the region
poset has a greatest element (the hard region) and every other region is minimal. -/
theorem regions_oneLoop {n : ℕ} (hn : n ≤ 1) (Γ : CutGraph th.nf) (hΓ : Γ ∈ disGraphs th.nf n) :
    ∃ top : Region Γ, IsTop top ∧ ∀ R : Region Γ, R ≠ top → IsMin R := by sorry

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

/-- **[P3.d] Pointwise combination, two regions** `c < R_H`: from `n ≤ 2 C_c A E` (collinear) and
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

/-- **[P3.e] Remainder bound for one graph**, under an assumption on the region poset that [RG.17]
does not provide (`NOTES/agent-C.md`): the graph has a top region and at most one other region.
Then a.e. `|r| ≤ K σ · accuracyWeight · E` and H4 integrates this. -/
theorem remainder_isBigO_of_graph (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren)
    (hPC : ApproximatorBounds ren hLR) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {n : ℕ} (hn : n ≤ 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (Γ : CutGraph th.nf) (hΓ : Γ ∈ disGraphs th.nf n)
    (hreg : ∃ top : Region Γ, IsTop top ∧ ∀ R R' : Region Γ, R ≠ top → R' ≠ top → R = R') :
    ∃ p > (0 : ℝ), ∃ k : ℕ,
      (fun Q => ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ) =O[atTop] powerScale T.m p k := by
  obtain ⟨hint, p, hp, k, hO⟩ := hLR.envelope_bound T hT n hn i x μr hμr Γ hΓ
  obtain ⟨Cc, hCc⟩ := hPC.collinear T hT n hn i x μr hμr Γ hΓ
  obtain ⟨Ch, hCh⟩ := hPC.hard T hT n hn i x μr hμr Γ hΓ
  obtain ⟨top, htop, huniq⟩ := hreg
  refine ⟨p, hp, k, IsBigO.trans ?_ hO⟩
  suffices H : ∃ K σ : ℝ, 0 ≤ K ∧ |σ| ≤ 1 ∧ ∀ᶠ Q in atTop, ∀ᵐ ℓ,
      ‖regionRemainder th ren.ct T Γ i x Q μr ℓ‖ ≤
        K * (σ * (accuracyWeight Γ T.m hLR.a hLR.b (regionScale T Γ ℓ) Q *
          hLR.envelope T i x μr Γ Q ℓ)) by
    obtain ⟨K, σ, hK, hσ, hpt⟩ := H
    refine IsBigO.of_bound K ?_
    filter_upwards [hpt, hint] with Q hQ hiQ
    exact norm_integral_le_of_signed_bound hK hσ hiQ hQ
  have hr : ∀ Q, regionRemainder th ren.ct T Γ i x Q μr =
      regionBefore th ren.ct T Γ i x Q μr top -
        approx T Γ top x Q (regionBefore th ren.ct T Γ i x Q μr top) := fun Q =>
    Subtraction.remainder_eq_of_isTop _ _ htop
  by_cases hex : ∃ R : Region Γ, ¬ IsMin R
  · -- a collinear region `c < top` and the hard region `top`
    have htopnm : ¬ IsMin top := by
      intro hmin
      obtain ⟨R, hR⟩ := hex
      exact hR fun b _ => by
        rw [le_antisymm (htop b) (hmin (htop b)), le_antisymm (htop R) (hmin (htop R))]
    obtain ⟨c, hc_ne⟩ : ∃ c, c ≠ top := by
      by_contra! h
      exact htopnm fun b _ => (h b).symm ▸ le_rfl
    have hall : ∀ R', R' = top ∨ R' = c := fun R' => by
      by_cases h : R' = top
      · exact Or.inl h
      · exact Or.inr (huniq R' c h hc_ne)
    have hcmin : IsMin c := by
      intro b hb
      rcases hall b with rfl | rfl
      · exact absurd (le_antisymm (htop c) hb) hc_ne
      · exact le_rfl
    have hct : c < top := lt_of_le_of_ne (htop c) hc_ne
    obtain ⟨K, σ, hK, hσ, hb⟩ := pointwise_two Cc Ch
    refine ⟨K, σ, hK, hσ, ?_⟩
    filter_upwards [hCc, hCh] with Q hc hh
    have hX : regionBefore th ren.ct T Γ i x Q μr top =
        regionBefore th ren.ct T Γ i x Q μr c -
          approx T Γ c x Q (regionBefore th ren.ct T Γ i x Q μr c) := by
      have h1 := Subtraction.beforeRegion_eq_of_two
        (fun R' => (approx T Γ R' x Q).toAddMonoidHom) (disIntegrand th ren.ct T Γ i x Q μr)
        htop hc_ne hall
      have h2 := Subtraction.beforeRegion_eq_of_isMin
        (fun R' => (approx T Γ R' x Q).toAddMonoidHom) (disIntegrand th ren.ct T Γ i x Q μr)
        hcmin
      simp only [regionBefore, h1, h2, LinearMap.toAddMonoidHom_coe]
    filter_upwards [hc c hcmin, hh top htopnm] with ℓ h1 h2
    rw [accuracyWeight, ite_eq_left_of_eq_true _ _ (eq_true hex)]
    refine hb _ _ _ _ (norm_nonneg _) (hLR.envelope_nonneg T i x μr Γ Q ℓ) ?_ ?_
    · rw [hr, hX, Pi.sub_apply]
      have h1' := h1.1
      rw [← Pi.sub_apply] at h1'
      have h3 := h1.2 top hct
      linarith [norm_sub_le
        ((regionBefore th ren.ct T Γ i x Q μr c -
          approx T Γ c x Q (regionBefore th ren.ct T Γ i x Q μr c)) ℓ)
        (approx T Γ top x Q (regionBefore th ren.ct T Γ i x Q μr c -
          approx T Γ c x Q (regionBefore th ren.ct T Γ i x Q μr c)) ℓ)]
    · rw [hr]; exact h2
  · -- only the collinear region `top` (tree level): `|r| ≤ C_c A E`
    push Not at hex
    refine ⟨|Cc|, SignType.sign Cc, abs_nonneg _, ?_, ?_⟩
    · rcases lt_trichotomy Cc 0 with h | h | h <;> simp [h]
    filter_upwards [hCc] with Q hc
    filter_upwards [hc top (hex top)] with ℓ h1
    rw [accuracyWeight, ite_eq_right_of_eq_false _ _ (eq_false (by push Not; exact hex)), hr]
    calc _ ≤ Cc * (regionScale T Γ ℓ / Q) ^ hLR.a * hLR.envelope T i x μr Γ Q ℓ := h1.1
      _ = _ := by rw [← mul_assoc, abs_mul_sign, mul_assoc]

/-- **[P3.f] Remainder bound, conditional form:** P3 holds as soon as every order-`n` DIS graph
has a top region and at most one other region. -/
theorem remainder_bound_of_regions (ren : MSbarScheme th D)
    (hLR : LeadingRegions.InclusiveDIS ren)
    (hPC : ApproximatorBounds ren hLR) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {n : ℕ} (hn : n ≤ 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr)
    (hreg : ∀ Γ ∈ disGraphs th.nf n,
      ∃ top : Region Γ, IsTop top ∧ ∀ R R' : Region Γ, R ≠ top → R' ≠ top → R = R') :
    ∃ p > (0 : ℝ), ∃ k : ℕ,
      (fun Q => ∑ Γ ∈ disGraphs th.nf n, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ)
        =O[atTop] powerScale T.m p k :=
  sum_isBigO_powerScale T.m_pos _ _ fun Γ hΓ =>
    remainder_isBigO_of_graph ren hLR hPC T hT hn i x hμr Γ hΓ (hreg Γ hΓ)

/-- **[P3] (TODO) Remainder bound** (one loop): summed over order-`n` DIS cut graphs, `n ≤ 1`, the
integral of the remainder is `O((m/Q)^p log^k(Q/m))` as `Q → ∞`. Reduced to [P3.f]; the missing
input is that one-loop graphs have at most one region besides the top one, which [RG.17] as
stated does not give and without which H4 + H5 do not imply the bound (`NOTES/agent-C.md`). -/
theorem remainder_bound (ren : MSbarScheme th D) (hLR : LeadingRegions.InclusiveDIS ren)
    (hPC : ApproximatorBounds ren hLR) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {n : ℕ} (hn : n ≤ 1) (i : StructFn) (x : Ioo (0 : ℝ) 1) {μr : ℝ} (hμr : 0 < μr) :
    ∃ p > (0 : ℝ), ∃ k : ℕ,
      (fun Q => ∑ Γ ∈ disGraphs th.nf n, ∫ ℓ, regionRemainder th ren.ct T Γ i x Q μr ℓ)
        =O[atTop] powerScale T.m p k := by sorry

end DISFact
