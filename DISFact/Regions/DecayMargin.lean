import DISFact.Regions.Hypotheses

/-!
# The decay clause of H3 with a margin at large momentum fraction

`TargetSubgraph.DecayMargin` is the weaker form of the clause `decay` of H3 that the project lead approved for
issue #374 (`NOTES/h3-decay-study.md`): every power `N` only for a total left plus fraction `ξ ≤ 1 − δ`, and one
power `N₀ > 3/2` uniformly up to `ξ = 1`. The proofs read the decay of a target only through this file, so the
clause of H3 can be replaced by changing [H3.m1] and [H3.m2] alone.
-/

namespace DISFact

open MeasureTheory

namespace TargetSubgraph

variable {nf : ℕ}

/-- **[H3.d11] Decay with a margin at large momentum fraction:** exponents `η ∈ (0, 1]` and `N₀ > 3/2` such
that for each leg configuration
(1) for every margin `δ > 0` and every power `N` there is `C` with `∏ⱼ |kⱼ⁺/P⁺|^{1−η} · |amp| ≤ C w_N` where the total
left plus fraction is at most `1 − δ`;
(2) there is `C` with `∏ⱼ |kⱼ⁺/P⁺|^{1−η} · |amp| ≤ C w_{N₀}` everywhere.
Transitional: the approved clause of H3 (issue #374) has `1/2 < η` in place of `0 < η`, which the present clause
`decay` does not give. -/
def DecayMargin (T : TargetSubgraph nf) : Prop :=
  ∃ η N₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 3 / 2 < N₀ ∧ ∀ (legs : List (FieldKind nf × Bool)) spins colors,
    (∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, ∀ ks,
      (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ →
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks) ∧
    ∃ C : ℝ, ∀ ks,
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N₀ ks

variable {T : TargetSubgraph nf}

/-- **[H3.m1]** The clauses [H3.b1] give the decay with a margin [H3.d11]. -/
theorem CollinearScalingBase.decayMargin (hT : T.CollinearScalingBase) : T.DecayMargin := by
  obtain ⟨η, h0, h1, H⟩ := hT.decay
  refine ⟨η, 2, h0, h1, by norm_num, fun legs spins colors => ⟨fun δ _ N => ?_, H legs spins colors 2⟩⟩
  obtain ⟨C, hC⟩ := H legs spins colors N
  exact ⟨C, fun ks _ => hC ks⟩

/-- **[H3.m2]** H3 gives the decay with a margin [H3.d11]. -/
theorem CollinearScaling.decayMargin (hT : T.CollinearScaling) : T.DecayMargin :=
  hT.toBase.decayMargin

/-- **[H3.m3] Every power at a margin:** part (1) of [H3.d11] alone, with a constant `C ≥ 0`. -/
theorem DecayMargin.margin (h : T.DecayMargin) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (legs : List (FieldKind nf × Bool)) spins colors,
      ∀ δ : ℝ, 0 < δ → ∀ N : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ks,
        (∑ j with (legs.get j).2 = true, (ks j).plus) / T.Pplus ≤ 1 - δ →
        (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks := by
  obtain ⟨η, N₀, h0, h1, -, H⟩ := h
  refine ⟨η, h0, h1, fun legs spins colors δ hδ N => ?_⟩
  obtain ⟨C, hC⟩ := (H legs spins colors).1 δ hδ N
  exact ⟨max C 0, le_max_right _ _, fun ks hk => (hC ks hk).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (T.decayWeight_nonneg' N ks))⟩

/-- **[H3.m4] One power up to `ξ = 1`:** part (2) of [H3.d11] alone, with a constant `C ≥ 0`, for every power up to
some `N₀ > 3/2`. -/
theorem DecayMargin.uniform (h : T.DecayMargin) :
    ∃ η N₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 3 / 2 < N₀ ∧ ∀ (legs : List (FieldKind nf × Bool)) spins colors,
      ∀ N : ℝ, N ≤ N₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ ks,
        (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤ C * T.decayWeight N ks := by
  obtain ⟨η, N₀, h0, h1, h2, H⟩ := h
  refine ⟨η, N₀, h0, h1, h2, fun legs spins colors N hN => ?_⟩
  obtain ⟨C, hC⟩ := (H legs spins colors).2
  refine ⟨max C 0, le_max_right _ _, fun ks => (hC ks).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (T.decayWeight_nonneg' _ ks)).trans
    (mul_le_mul_of_nonneg_left (T.decayWeight_anti hN ks) (le_max_right _ _))

/-- **[H3.d12]** The total power of decay of a two-leg amplitude at equal momenta up to `ξ = 1`: `2N₀`, with a power
`N₀ > 3/2` of [H3.m4]. -/
noncomputable def CollinearScaling.topPower (hT : T.CollinearScaling) : ℝ :=
  2 * hT.decayMargin.uniform.choose_spec.choose

/-- **[H3.m9]** The power [H3.d12] is larger than `3`. -/
theorem CollinearScaling.three_lt_topPower (hT : T.CollinearScaling) : 3 < hT.topPower := by
  have h := hT.decayMargin.uniform.choose_spec.choose_spec.2.2.1
  unfold topPower
  linarith

/-- **[H3.m10]** The uniform bound [H3.m4] with the power `N₀ = topPower / 2`. -/
theorem CollinearScaling.decay_topPower (hT : T.CollinearScaling) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ (legs : List (FieldKind nf × Bool)) spins colors, ∃ C : ℝ, 0 ≤ C ∧ ∀ ks,
      (∏ j, |(ks j).plus / T.Pplus| ^ (1 - η)) * ‖T.amp legs ks spins colors‖ ≤
        C * T.decayWeight (hT.topPower / 2) ks := by
  obtain ⟨h0, h1, -, H⟩ := hT.decayMargin.uniform.choose_spec.choose_spec
  refine ⟨_, h0, h1, fun legs spins colors => H legs spins colors _ (le_of_eq ?_)⟩
  unfold topPower
  ring

/-- **[H3.m5]** The left plus fraction of two legs, one on each side of the cut, is the fraction of the left leg. -/
theorem sum_left_two_leg (l r : FieldKind nf) (k k' : LC) :
    (∑ j with (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).2 = true,
      ((![k, k'] : Fin 2 → LC) j).plus) = k.plus := by
  simp [Finset.sum_filter, Fin.sum_univ_succ]

/-- **[H3.m6]** The margin of two legs at plus momentum at most `P₁`: `k⁺/P⁺ ≤ 1 − (1 − P₁/P⁺)`. -/
theorem two_leg_margin (T : TargetSubgraph nf) (l r : FieldKind nf) {k : LC} (k' : LC) {P₁ : ℝ} (h : k.plus ≤ P₁) :
    (∑ j with (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).2 = true,
      ((![k, k'] : Fin 2 → LC) j).plus) / T.Pplus ≤ 1 - (1 - P₁ / T.Pplus) := by
  rw [sum_left_two_leg, sub_sub_cancel]
  exact div_le_div_of_nonneg_right h T.Pplus_pos.le

/-- **[H3.m7]** The margin `1 − P₁/P⁺` is positive for `P₁ < P⁺`. -/
theorem margin_pos (T : TargetSubgraph nf) {P₁ : ℝ} (h : P₁ < T.Pplus) : 0 < 1 - P₁ / T.Pplus :=
  sub_pos.2 ((div_lt_one T.Pplus_pos).2 h)

end TargetSubgraph

/-- **[H3.m8] Integrable majorant** `(1 + |k⁻| + k_T²)^{−s}` for every total power `s > 2`. -/
theorem integrable_one_add_abs_add_sq_rpow {s : ℝ} (hs : 2 < s) :
    Integrable fun y : ℝ × EuclideanSpace ℝ (Fin 2) => (1 + |y.1| + ‖y.2‖ ^ 2) ^ (-s) := by
  have h1 : Integrable fun m : ℝ => (1 + ‖m‖) ^ (-(s / 2)) := by
    refine integrable_one_add_norm ?_
    rw [Module.finrank_self, Nat.cast_one]
    linarith
  have h2 : Integrable fun v : EuclideanSpace ℝ (Fin 2) => (1 + ‖v‖ ^ 2) ^ (-s / 2) := by
    refine integrable_rpow_neg_one_add_norm_sq ?_
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat]
    exact hs
  have hm : Measurable fun y : ℝ × EuclideanSpace ℝ (Fin 2) => (1 + |y.1| + ‖y.2‖ ^ 2) ^ (-s) := by fun_prop
  have hb : ∀ y : ℝ × EuclideanSpace ℝ (Fin 2), ‖(1 + |y.1| + ‖y.2‖ ^ 2) ^ (-s)‖ ≤
      (1 + ‖y.1‖) ^ (-(s / 2)) * (1 + ‖y.2‖ ^ 2) ^ (-s / 2) := fun y => by
    have a := abs_nonneg y.1
    have b := sq_nonneg ‖y.2‖
    have hp : 0 < 1 + |y.1| + ‖y.2‖ ^ 2 := by linarith
    have e : (1 + |y.1| + ‖y.2‖ ^ 2) ^ (-s) =
        (1 + |y.1| + ‖y.2‖ ^ 2) ^ (-(s / 2)) * (1 + |y.1| + ‖y.2‖ ^ 2) ^ (-s / 2) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), e, Real.norm_eq_abs]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
      (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg (by linarith) _)
  exact (h1.mul_prod h2).mono' hm.aestronglyMeasurable (ae_of_all _ hb)

end DISFact
