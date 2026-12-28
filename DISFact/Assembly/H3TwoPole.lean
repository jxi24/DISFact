import DISFact.Regions.SpacelikeWitness

/-!
# [H3.t] The clause `gluon_zero` of H3 on the slices with two target gluons

Two target gluons `l₁`, `l₂` on the Wilson line and a quark leg that runs through `k⁺ = 0` on a pole line (B161). The
clause gives the size `p⁻¹` and the difference `δ^{−M} dist^α`, `p` the small quark-momentum factor [H3.t2]; between the two,
the difference is at most `p^{−(1−θ)} δ^{−θM} dist^{θα}` for each `θ ∈ [0, 1]` [H3.t3], and a small `θ` keeps the total
power of `δ` below one [H3.t4]. So the plus momentum integrals of `TwoPoleRegular` converge at fixed decay weights. The
minus momentum integrals do not follow (B165).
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
`∏_{j ∉ S} |kⱼ⁺/P⁺|^{1−β}`, the amplitude is at most `C p⁻¹ w_N`, and the difference of two amplitudes at most
`C min(p⁻¹, δ^{−M} dist^α) (w_N + w_N')`. `β`, `M`, `C` depend on the margin `δ₀` of the total fraction, not on `δ`. -/
theorem CollinearScaling.gluon_zero_min (hT : T.CollinearScaling) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ legs spins colors, ∀ δ₀ : ℝ, 0 < δ₀ → ∀ N : ℝ,
      ∃ β M C : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ C ∧ ∀ (S : Finset (Fin legs.length)) (δ p : ℝ),
        0 < δ → 0 < p →
        (∀ ks, T.GluonSetConserving δ₀ δ legs S ks → p ≤ ∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β) →
          ‖T.amp legs ks spins colors‖ ≤ C * p⁻¹ * T.decayWeight N ks) ∧
        ∀ ks ks', T.GluonSetConserving δ₀ δ legs S ks → T.GluonSetConserving δ₀ δ legs S ks' →
          p ≤ ∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β) →
          p ≤ ∏ j ∈ Sᶜ, |(ks' j).plus / T.Pplus| ^ (1 - β) →
          ‖T.amp legs ks spins colors - T.amp legs ks' spins colors‖ ≤
            C * min p⁻¹ (δ ^ (-M) * T.collinearDist ks ks' ^ α) *
              (T.decayWeight N ks + T.decayWeight N ks') := by
  obtain ⟨α, h0, h1, H⟩ := hT.gluon_zero
  refine ⟨α, h0, h1, fun legs spins colors δ₀ hδ₀ N => ?_⟩
  obtain ⟨β, M, C, hβ0, hβ1, hM, hC⟩ := H legs spins colors δ₀ hδ₀ N
  have hW : ∀ k : Fin legs.length → LC, 0 ≤ T.decayWeight N k := fun k =>
    Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by have := T.m_pos; positivity) _
  refine ⟨β, M, max C 0, hβ0, hβ1, hM, le_max_right _ _, fun S δ p hδ hp => ?_⟩
  have hsize : ∀ ks, T.GluonSetConserving δ₀ δ legs S ks →
      p ≤ ∏ j ∈ Sᶜ, |(ks j).plus / T.Pplus| ^ (1 - β) →
      ‖T.amp legs ks spins colors‖ ≤ max C 0 * p⁻¹ * T.decayWeight N ks := fun ks h hk => by
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact (mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans
      (((hC S δ hδ).1 ks h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hW ks)))
  refine ⟨hsize, fun ks ks' h h' hk hk' => ?_⟩
  have hS := add_nonneg (hW ks) (hW ks')
  have hd : 0 ≤ T.collinearDist ks ks' := Finset.sum_nonneg fun j _ => by
    have := T.Pplus_pos; have := T.m_pos; positivity
  rcases min_choice p⁻¹ (δ ^ (-M) * T.collinearDist ks ks' ^ α) with e | e <;> rw [e]
  · exact (norm_sub_le _ _).trans ((add_le_add (hsize ks h hk) (hsize ks' h' hk')).trans_eq (by ring))
  · refine ((hC S δ hδ).2 ks ks' h h').trans (mul_le_mul_of_nonneg_right ?_ hS)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hd _))

/-- **[H3.t3] The interpolated difference bound:** `min(p⁻¹, δ^{−M} D^α) ≤ p^{−(1−θ)} δ^{−θM} D^{θα}`. -/
theorem min_size_holder_le {p δ M D α θ : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hD : 0 ≤ D) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    min p⁻¹ (δ ^ (-M) * D ^ α) ≤ p ^ (-(1 - θ)) * δ ^ (-(θ * M)) * D ^ (θ * α) := by
  refine (min_le_rpow_mul_rpow (inv_nonneg.2 hp.le)
    (mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hD _)) h0 h1).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hD _), ← Real.rpow_mul hδ.le,
    ← Real.rpow_mul hD, Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, mul_assoc, neg_mul, mul_comm M θ,
    mul_comm α θ]

/-- **[H3.t4] The exponent is integrable:** for `β > 0`, `M ≥ 0` there is `θ ∈ (0, 1)` with
`(1 − θ)(1 − β) + θM < 1`, the power of the small quark momentum in [H3.t3] for `p = δ^{1−β}`. -/
theorem exists_interp_exponent {β M : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (1 - θ) * (1 - β) + θ * M < 1 := by
  have hM1 : 0 < 2 * (M + 1) := by linarith
  have hθ : 0 < β / (2 * (M + 1)) := div_pos hβ hM1
  have he : β / (2 * (M + 1)) * (2 * (M + 1)) = β := div_mul_cancel₀ _ hM1.ne'
  refine ⟨β / (2 * (M + 1)), hθ, ?_, ?_⟩
  · rw [div_lt_one hM1]; linarith
  · nlinarith [mul_nonneg hθ.le (sub_nonneg.2 hβ1), mul_nonneg hθ.le hM]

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

end TargetSubgraph

end DISFact
