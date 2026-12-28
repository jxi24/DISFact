import DISFact.Regions.SpacelikeWitness

/-!
# [H3.t] The clause `gluon_zero` of H3 on the slices with two target gluons

Two target gluons `l₁`, `l₂` on the Wilson line and a quark leg that runs through `k⁺ = 0` on a pole line (B161, B165). The
clause gives the size `p⁻¹ e` and the difference `δ^{−M} dist^α`, `p` the small quark-momentum factor and `e` the decay in the
total momentum and the gluon minus momenta [H3.t2]. Between the two, the difference is at most
`(p⁻¹ e)^{1−θ} (δ^{−M} dist^α)^θ` for each `θ ∈ [0, 1]` [H3.t3]. A small `θ` keeps the total power of `δ` below one and
`ρ(1 − θ)` above one [H3.t4], so the plus and the minus momentum integrals of `TwoPoleRegular` converge (B165, on paper).
-/

namespace DISFact

namespace TargetSubgraph

variable {nf : ℕ} (T : TargetSubgraph nf)

/-- **[H3.t1]** A minimum is at most each geometric mean. -/
theorem min_le_rpow_mul_rpow {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min x y ≤ x ^ (1 - θ) * y ^ θ := by
  have hm : 0 ≤ min x y := le_min hx hy
  calc min x y = min x y ^ (1 - θ) * min x y ^ θ := by
        rw [← Real.rpow_add_of_nonneg hm (by linarith) h0, sub_add_cancel, Real.rpow_one]
    _ ≤ x ^ (1 - θ) * y ^ θ := mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) (by linarith))
        (Real.rpow_le_rpow hm (min_le_right _ _) h0) (Real.rpow_nonneg hm _) (Real.rpow_nonneg hx _)

variable {T} in
/-- **[H3.t2] Size and difference at once:** on the neighbourhoods [H3.d3m], with `p > 0` a lower bound of
`∏_{j ∉ S} |kⱼ⁺/P⁺|^{1−β}` and `e` an upper bound of the weights [H3.d9] times [H3.d10], the amplitude is at most
`C p⁻¹ e w_N`, and the difference of two amplitudes at most `C min(p⁻¹ e, δ^{−M} dist^α) (w_N + w_N')`. `β`, `ρ`, `M`, `C`
depend on the margin `δ₀` of the total fraction, not on `δ`. On a pole slice `e` is the same for both configurations. -/
theorem CollinearScaling.gluon_zero_min (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ₀ : ℝ, 0 < δ₀ → ∀ N : ℝ,
      ∃ β ρ M C : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 < ρ ∧ 0 ≤ M ∧ 0 ≤ C ∧ ∀ (S : Finset (Fin legs.length)) (δ p e : ℝ),
        0 < δ → 0 < p →
        (∀ ks, T.GluonSetConserving δ₀ δ legs S ks → p ≤ ∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β) →
          T.totalWeight N ks * T.gluonMinusWeight ρ S ks ≤ e →
          ‖T.amp legs ks spins colors‖ ≤ C * (p⁻¹ * e) * T.decayWeight N ks) ∧
        ∀ ks ks', T.GluonSetConserving δ₀ δ legs S ks → T.GluonSetConserving δ₀ δ legs S ks' →
          p ≤ ∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β) →
          p ≤ ∏ j ∈ Sᶜ, |(ks' j).plus / T.Pplus| ^ (1 - β) →
          T.totalWeight N ks * T.gluonMinusWeight ρ S ks ≤ e →
          T.totalWeight N ks' * T.gluonMinusWeight ρ S ks' ≤ e →
          ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
            C * min (p⁻¹ * e) (δ ^ (-M) * T.collinearDist ks ks' ^ α) *
              (T.decayWeight N ks + T.decayWeight N ks') := by
  obtain ⟨α, h0, h1, H⟩ := hT.gluon_zero
  refine ⟨α, h0, h1, fun legs spins colors δ₀ hδ₀ N => ?_⟩
  obtain ⟨β, ρ, M, C, hβ0, hβ1, hρ, hM, hC⟩ := H legs spins colors δ₀ hδ₀ N
  have hW : ∀ k : Fin legs.length → LC, 0 ≤ T.decayWeight N k := fun k =>
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _
  refine ⟨β, ρ, M, max C 0, hβ0, hβ1, hρ, hM, le_max_right _ _, fun S δ p e hδ hp => ?_⟩
  have hsize : ∀ ks, T.GluonSetConserving δ₀ δ legs S ks →
      p ≤ ∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β) →
      T.totalWeight N ks * T.gluonMinusWeight ρ S ks ≤ e →
      ‖T.amp legs ks spins colors‖ ≤ max C 0 * (p⁻¹ * e) * T.decayWeight N ks := fun ks h hk he => by
    have hV : 0 ≤ T.totalWeight N ks * T.gluonMinusWeight ρ S ks :=
      mul_nonneg (T.totalWeight_nonneg _ _) (T.gluonMinusWeight_nonneg _ _ _)
    have h2 : ‖T.amp legs ks spins colors‖ * p ≤ max C 0 * (T.decayWeight N ks * e) := by
      rw [mul_comm]
      refine (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans (((hC S δ hδ).1 ks h).trans ?_)
      rw [mul_assoc (T.decayWeight N ks)]
      exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left he (hW ks))
        (mul_nonneg (hW ks) hV) (le_max_right _ _)
    refine ((le_div_iff₀ hp).2 h2).trans_eq ?_
    rw [div_eq_mul_inv]; ring
  refine ⟨hsize, fun ks ks' h h' hk hk' he he' => ?_⟩
  have hS := add_nonneg (hW ks) (hW ks')
  have hd : 0 ≤ T.collinearDist ks ks' := Finset.sum_nonneg fun j _ => by
    have := T.Pplus_pos; have := T.m_pos; positivity
  rcases min_choice (p⁻¹ * e) (δ ^ (-M) * T.collinearDist ks ks' ^ α) with hm | hm <;> rw [hm]
  · exact (norm_sub_le _ _).trans ((add_le_add (hsize ks h hk he) (hsize ks' h' hk' he')).trans_eq (by ring))
  · refine ((hC S δ hδ).2 ks ks' h h').trans (mul_le_mul_of_nonneg_right ?_ hS)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hd _))

/-- **[H3.t3] The interpolated difference bound:**
`min(p⁻¹ e, δ^{−M} D^α) ≤ p^{−(1−θ)} e^{1−θ} δ^{−θM} D^{θα}`. -/
theorem min_size_holder_le {p e δ M D α θ : ℝ} (hp : 0 < p) (he : 0 ≤ e) (hδ : 0 < δ) (hD : 0 ≤ D)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min (p⁻¹ * e) (δ ^ (-M) * D ^ α) ≤
      p ^ (-(1 - θ)) * e ^ (1 - θ) * (δ ^ (-(θ * M)) * D ^ (θ * α)) := by
  have hp' : 0 ≤ p⁻¹ := inv_nonneg.2 hp.le
  refine (min_le_rpow_mul_rpow (mul_nonneg hp' he)
    (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hD _)) h0 h1).trans_eq ?_
  rw [Real.mul_rpow hp' he, Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hD _),
    ← Real.rpow_mul hδ.le, ← Real.rpow_mul hD, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_mul,
    mul_comm M θ, mul_comm α θ]

/-- **[H3.t4] The exponents are integrable:** for `β > 0`, `ρ > 1`, `M ≥ 0` there is `θ ∈ (0, 1)` with
`(1 − θ)(1 − β) + θM < 1`, the power of the small quark momentum in [H3.t3] for `p = δ^{1−β}`, and `ρ(1 − θ) > 1`, the
power of the gluon minus momenta. -/
theorem exists_interp_exponent {β ρ M : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hρ : 1 < ρ) (hM : 0 ≤ M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (1 - θ) * (1 - β) + θ * M < 1 ∧ 1 < ρ * (1 - θ) := by
  have hD : 0 < 2 * (M + 1) * ρ := by nlinarith
  set θ := β * (ρ - 1) / (2 * (M + 1) * ρ) with hθdef
  have hθ : 0 < θ := div_pos (mul_pos hβ (by linarith)) hD
  have he : θ * (2 * (M + 1) * ρ) = β * (ρ - 1) := div_mul_cancel₀ _ hD.ne'
  have h1 : θ * (M + 1) < β := by
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) (by linarith : (0 : ℝ) ≤ 2 * ρ)
    nlinarith
  have h2 : θ * ρ < ρ - 1 := by
    have h3 : θ * ρ ≤ θ * (2 * (M + 1) * ρ) / 2 := by nlinarith [mul_nonneg (mul_nonneg hθ.le hM) (by linarith : (0:ℝ) ≤ ρ)]
    nlinarith [mul_le_mul_of_nonneg_right hβ1 (by linarith : (0:ℝ) ≤ ρ - 1)]
  have h4 : θ * M < β := by linarith
  refine ⟨θ, hθ, ?_, ?_, by linarith⟩
  · nlinarith
  · nlinarith [mul_nonneg hθ.le (sub_nonneg.2 hβ1)]

/-- **[H3.t5] Both gluons on the left:** the legs `k`, `l₁`, `l₂` on the left and `K = k + l₁ + l₂` on the right are in
[H3.d3m] for `S = {l₁, l₂}`, if `K⁺/P⁺ ∈ [δ₀, 1 − δ₀]`, the quark legs have margin `δ`, and `|lᵢ⁺| ≤ (1 − δ) P⁺`. -/
theorem gluonSetConserving_twoLeft (a b : FieldKind nf) {δ₀ δ : ℝ} {k l₁ l₂ K : LC}
    (hp : K.plus = k.plus + l₁.plus + l₂.plus) (hm : K.minus = k.minus + l₁.minus + l₂.minus)
    (ht : K.perp = k.perp + l₁.perp + l₂.perp) (hK : δ₀ ≤ K.plus / T.Pplus) (hK' : K.plus / T.Pplus ≤ 1 - δ₀)
    (hk : δ * T.Pplus ≤ |k.plus|) (hk' : |k.plus| ≤ (1 - δ) * T.Pplus) (h1 : |l₁.plus| ≤ (1 - δ) * T.Pplus)
    (h2 : |l₂.plus| ≤ (1 - δ) * T.Pplus) (hKδ : δ * T.Pplus ≤ |K.plus|) (hKδ' : |K.plus| ≤ (1 - δ) * T.Pplus) :
    T.GluonSetConserving δ₀ δ [(a, true), (.gluon, true), (.gluon, true), (b, false)]
      ({1, 2} : Finset (Fin 4)) ![k, l₁, l₂, K] := by
  have n0 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have m1 : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have m2 : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have n3 : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  refine ⟨⟨(1 : Fin 4), m1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change Fin 4 at i
    fin_cases i <;> first | rfl | exact absurd hi n0 | exact absurd hi n3
  · simpa [Finset.sum_filter, Fin.sum_univ_four, ← hp] using hK
  · simpa [Finset.sum_filter, Fin.sum_univ_four, ← hp] using hK'
  · intro j
    change Fin 4 at j
    fin_cases j
    exacts [hk', h1, h2, hKδ']
  · intro j hj
    change Fin 4 at j
    fin_cases j
    exacts [hk, absurd m1 hj, absurd m2 hj, hKδ]
  · simp [Finset.sum_filter, Fin.sum_univ_four, hp]
  · simp [Finset.sum_filter, Fin.sum_univ_four, hm]
  · simp [Finset.sum_filter, Fin.sum_univ_four, ht]

/-- **[H3.t6] One gluon on each side:** the legs `k₁`, `l₁` on the left and `k₂`, `l₂` on the right, with
`k₁ + l₁ = k₂ + l₂`, are in [H3.d3m] for `S = {l₁, l₂}`. -/
theorem gluonSetConserving_oneEach (a b : FieldKind nf) {δ₀ δ : ℝ} {k₁ l₁ k₂ l₂ : LC}
    (hp : k₁.plus + l₁.plus = k₂.plus + l₂.plus) (hm : k₁.minus + l₁.minus = k₂.minus + l₂.minus)
    (ht : k₁.perp + l₁.perp = k₂.perp + l₂.perp) (hK : δ₀ ≤ (k₁.plus + l₁.plus) / T.Pplus)
    (hK' : (k₁.plus + l₁.plus) / T.Pplus ≤ 1 - δ₀)
    (hk : δ * T.Pplus ≤ |k₁.plus|) (hk' : |k₁.plus| ≤ (1 - δ) * T.Pplus) (h1 : |l₁.plus| ≤ (1 - δ) * T.Pplus)
    (h2 : |l₂.plus| ≤ (1 - δ) * T.Pplus) (hkδ : δ * T.Pplus ≤ |k₂.plus|) (hkδ' : |k₂.plus| ≤ (1 - δ) * T.Pplus) :
    T.GluonSetConserving δ₀ δ [(a, true), (.gluon, true), (.gluon, false), (b, false)]
      ({1, 2} : Finset (Fin 4)) ![k₁, l₁, l₂, k₂] := by
  have n0 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have m1 : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have m2 : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have n3 : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  refine ⟨⟨(1 : Fin 4), m1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change Fin 4 at i
    fin_cases i <;> first | rfl | exact absurd hi n0 | exact absurd hi n3
  · simpa [Finset.sum_filter, Fin.sum_univ_four] using hK
  · simpa [Finset.sum_filter, Fin.sum_univ_four] using hK'
  · intro j
    change Fin 4 at j
    fin_cases j
    exacts [hk', h1, h2, hkδ']
  · intro j hj
    change Fin 4 at j
    fin_cases j
    exacts [hk, absurd m1 hj, absurd m2 hj, hkδ]
  · simp [Finset.sum_filter, Fin.sum_univ_four, hp, add_comm]
  · simp [Finset.sum_filter, Fin.sum_univ_four, hm, add_comm]
  · simp [Finset.sum_filter, Fin.sum_univ_four, ht, add_comm]

/-- **[H3.t7] Both gluons on the right:** the leg `K = k + l₁ + l₂` on the left and `l₁`, `l₂`, `k` on the right are in
[H3.d3m] for `S = {l₁, l₂}`, if `K⁺/P⁺ ∈ [δ₀, 1 − δ₀]`, the quark legs have margin `δ`, and `|lᵢ⁺| ≤ (1 − δ) P⁺`. -/
theorem gluonSetConserving_twoRight (a b : FieldKind nf) {δ₀ δ : ℝ} {k l₁ l₂ K : LC}
    (hp : K.plus = k.plus + l₁.plus + l₂.plus) (hm : K.minus = k.minus + l₁.minus + l₂.minus)
    (ht : K.perp = k.perp + l₁.perp + l₂.perp) (hK : δ₀ ≤ K.plus / T.Pplus) (hK' : K.plus / T.Pplus ≤ 1 - δ₀)
    (hk : δ * T.Pplus ≤ |k.plus|) (hk' : |k.plus| ≤ (1 - δ) * T.Pplus) (h1 : |l₁.plus| ≤ (1 - δ) * T.Pplus)
    (h2 : |l₂.plus| ≤ (1 - δ) * T.Pplus) (hKδ : δ * T.Pplus ≤ |K.plus|) (hKδ' : |K.plus| ≤ (1 - δ) * T.Pplus) :
    T.GluonSetConserving δ₀ δ [(b, true), (.gluon, false), (.gluon, false), (a, false)]
      ({1, 2} : Finset (Fin 4)) ![K, l₁, l₂, k] := by
  have n0 : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have m1 : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have m2 : (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := by decide
  have n3 : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
  refine ⟨⟨(1 : Fin 4), m1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change Fin 4 at i
    fin_cases i <;> first | rfl | exact absurd hi n0 | exact absurd hi n3
  · simpa [Finset.sum_filter, Fin.sum_univ_four] using hK
  · simpa [Finset.sum_filter, Fin.sum_univ_four] using hK'
  · intro j
    change Fin 4 at j
    fin_cases j
    exacts [hKδ', h1, h2, hk']
  · intro j hj
    change Fin 4 at j
    fin_cases j
    exacts [hKδ, absurd m1 hj, absurd m2 hj, hk]
  · simp [Finset.sum_filter, Fin.sum_univ_four, hp, add_comm, add_left_comm]
  · simp [Finset.sum_filter, Fin.sum_univ_four, hm, add_comm, add_left_comm]
  · simp [Finset.sum_filter, Fin.sum_univ_four, ht, add_comm, add_left_comm]

end TargetSubgraph

end DISFact
