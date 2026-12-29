import DISFact.Assembly.OrderTwoLadderFubini
import DISFact.Assembly.PartnerIdentityIntegrable

/-!
# [P4.h11.c3.g] The two-leg target amplitude as a weight of the ladder

H3 (`decay`, `holder`, `support`) gives the bounds `LadderAmp` for `T.amp` at equal leg momenta.
-/

namespace DISFact

namespace OrderTwo

open MeasureTheory Set Filter Topology CtGraphs

variable {nf : ℕ}

/-- **[P4.h11.c3.g.h17a]** Decay `U^{−N}` per leg, `U = 1 + (|k²| + k_T²)/M²`, gives decay `2N` in the size of `(k⁻, k_T)`
for `k⁺ > X`. -/
theorem mul_legSize_rpow_le {X P M e A C N p : ℝ} (hX : 0 < X) (hP : 0 < P) (hm : 0 < M) (he1 : e ≤ 1) (hA0 : 0 ≤ A)
    (hC0 : 0 ≤ C) (hN : 0 ≤ N) (hp : X < p) (y : LF.Momentum)
    (h : (|p / P| ^ (1 - e)) ^ 2 * A ≤
      C * ((1 + (|LC.dot ⟨p, y.1, y.2⟩ ⟨p, y.1, y.2⟩| + ‖y.2‖ ^ 2) / M ^ 2) ^ (-N)) ^ 2) :
    A * legSize y ^ (2 * N) ≤ C / ((X / P) ^ (1 - e)) ^ 2 * (1 + M ^ 2 / (2 * X) + M ^ 2) ^ (2 * N) := by
  set c := ((X / P) ^ (1 - e)) ^ 2 with hc
  have hc0 : 0 < c := pow_pos (Real.rpow_pos_of_pos (div_pos hX hP) _) 2
  set K := 1 + M ^ 2 / (2 * X) + M ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hp0 : 0 < p := hX.trans hp
  set S := |LC.dot ⟨p, y.1, y.2⟩ ⟨p, y.1, y.2⟩| + ‖y.2‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hU1 : 1 ≤ 1 + S / M ^ 2 := le_add_of_nonneg_right (by positivity)
  set U := 1 + S / M ^ 2 with hU
  have hU0 : 0 < U := zero_lt_one.trans_le hU1
  have hdot : LC.dot ⟨p, y.1, y.2⟩ ⟨p, y.1, y.2⟩ = 2 * p * y.1 - ‖y.2‖ ^ 2 := by
    rw [LC.dot, real_inner_self_eq_norm_sq]; ring
  have h1 : 2 * X * |y.1| ≤ S := by
    have a1 : 2 * p * |y.1| = |2 * p * y.1| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * p)]
    have a2 : |2 * p * y.1| ≤ |2 * p * y.1 - ‖y.2‖ ^ 2| + ‖y.2‖ ^ 2 := by
      have := abs_add_le (2 * p * y.1 - ‖y.2‖ ^ 2) (‖y.2‖ ^ 2)
      rwa [sub_add_cancel, abs_of_nonneg (sq_nonneg ‖y.2‖)] at this
    have a3 : 2 * X * |y.1| ≤ 2 * p * |y.1| := by gcongr
    rw [hS, hdot]; linarith
  have hL : legSize y ≤ K * U := by
    have b1 : |y.1| ≤ M ^ 2 / (2 * X) * (S / M ^ 2) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg M]
    have b2 : ‖y.2‖ ^ 2 ≤ M ^ 2 * (S / M ^ 2) := by
      rw [mul_div_cancel₀ _ (by positivity)]
      rw [hS]; linarith [abs_nonneg (LC.dot ⟨p, y.1, y.2⟩ ⟨p, y.1, y.2⟩)]
    have b3 : 0 ≤ S / M ^ 2 := by positivity
    have b4 : 0 ≤ M ^ 2 / (2 * X) := by positivity
    unfold legSize
    rw [hK, hU]
    nlinarith [sq_nonneg M]
  have hcp : c ≤ (|p / P| ^ (1 - e)) ^ 2 := by
    rw [abs_of_pos (div_pos hp0 hP), hc]
    have : X / P ≤ p / P := by gcongr
    gcongr
  have hl0 : 0 ≤ legSize y := zero_le_one.trans (legSize_bounds y).1
  have hpow : (U ^ (-N)) ^ 2 * U ^ (2 * N) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le, ← Real.rpow_add hU0]
    norm_num
    rw [show -(N * 2) + 2 * N = 0 by ring, Real.rpow_zero]
  have hA : c * A ≤ C * (U ^ (-N)) ^ 2 := (mul_le_mul_of_nonneg_right hcp hA0).trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
  calc A * legSize y ^ (2 * N) * c = (c * A) * legSize y ^ (2 * N) := by ring
    _ ≤ (C * (U ^ (-N)) ^ 2) * (K * U) ^ (2 * N) := by gcongr
    _ = C * K ^ (2 * N) * ((U ^ (-N)) ^ 2 * U ^ (2 * N)) := by rw [Real.mul_rpow hK0.le hU0.le]; ring
    _ = C * K ^ (2 * N) := by rw [hpow, mul_one]

/-- **[P4.h11.c3.g.h17]** The two-leg amplitude at `![k, k]`, `k = (p⁺, m, k_T)`, is a weight of the
ladder [P4.h11.c3.g.d2]. -/
theorem ladderAmp_of_H3 {T : TargetSubgraph nf} (hT : T.CollinearScaling) {X : ℝ} (hX : 0 < X)
    (l r : FieldKind nf)
    (spins : (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length) →
      (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
    (colors : (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length) →
      (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx) :
    LadderAmp hT.topPower X T.Pplus fun p y =>
      T.amp [(l, true), (r, false)] ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] spins colors := by
  have hP := T.Pplus_pos
  have hks : ∀ (k : LC) (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length),
      (![k, k] : Fin 2 → LC) j = k := by
    intro k j; fin_cases j <;> rfl
  refine ⟨hT.three_lt_topPower, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨-, h1, h2⟩ := hz
    have ht0 : 0 < z.2 / T.Pplus := div_pos (hX.trans h1) hP
    have ht1 : z.2 / T.Pplus < 1 := (div_lt_one hP).2 h2
    set t0 := z.2 / T.Pplus with ht0def
    set δ := min t0 (1 - t0) / 2 with hδdef
    have hδ : 0 < δ := half_pos (lt_min ht0 (by linarith))
    have hδ1 : δ < t0 := by have := min_le_left t0 (1 - t0); rw [hδdef]; linarith
    have hδ2 : t0 < 1 - δ := by have := min_le_right t0 (1 - t0); rw [hδdef]; linarith
    refine continuousAt_amp_of_holder hT [(l, true), (r, false)] _ _
      (fun y : LF.Momentum × ℝ => ![(⟨y.2, y.1.1, y.1.2⟩ : LC), ⟨y.2, y.1.1, y.1.2⟩]) z ?_ hδ ?_
    · have hd : Continuous (fun y : LF.Momentum × ℝ =>
          T.collinearDist (legs := [(l, true), (r, false)])
            ![(⟨y.2, y.1.1, y.1.2⟩ : LC), ⟨y.2, y.1.1, y.1.2⟩]
            ![(⟨z.2, z.1.1, z.1.2⟩ : LC), ⟨z.2, z.1.1, z.1.2⟩]) := by
        simp only [TargetSubgraph.collinearDist, hks, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, List.length_cons, List.length_nil]
        fun_prop
      have h0 : T.collinearDist (legs := [(l, true), (r, false)])
          ![(⟨z.2, z.1.1, z.1.2⟩ : LC), ⟨z.2, z.1.1, z.1.2⟩]
          ![(⟨z.2, z.1.1, z.1.2⟩ : LC), ⟨z.2, z.1.1, z.1.2⟩] = 0 := by
        simp [TargetSubgraph.collinearDist]
      have := hd.tendsto z
      rwa [h0] at this
    · have hc : Continuous fun y : LF.Momentum × ℝ => y.2 / T.Pplus := by fun_prop
      filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds hδ1 hδ2)] with y hy
      exact interiorConserving_two_leg_handbag T l r _ hy.1.le hy.2.le
        ((div_pos_iff_of_pos_right hP).1 (hδ.trans hy.1))
  · intro p hp y
    by_contra hne
    have := hT.leg_support _ _ spins colors hne ⟨0, by simp⟩
    rw [hks] at this
    exact absurd ((le_abs_self p).trans this) (not_le.2 hp)
  · intro P₁ hP₁ N
    obtain ⟨e, -, he1, hdec⟩ := hT.decayMargin.margin
    obtain ⟨C, hC0, hC⟩ := hdec [(l, true), (r, false)] spins colors _ (T.margin_pos hP₁) (N / 2)
    refine ⟨C / ((X / T.Pplus) ^ (1 - e)) ^ 2 * (1 + T.m ^ 2 / (2 * X) + T.m ^ 2) ^ (N : ℝ),
      by have := T.m_pos; positivity, fun p hp hp1 y => ?_⟩
    have h := hC ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] (T.two_leg_margin l r _ hp1)
    simp only [TargetSubgraph.decayWeight, hks, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, List.length_cons, List.length_nil] at h
    have h' := mul_legSize_rpow_le hX hP T.m_pos he1 (norm_nonneg _) hC0 (by positivity) hp y h
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.rpow_natCast] at h'
  · obtain ⟨e, -, he1, hdec⟩ := hT.decay_topPower
    obtain ⟨C, hC0, hC⟩ := hdec [(l, true), (r, false)] spins colors
    refine ⟨C / ((X / T.Pplus) ^ (1 - e)) ^ 2 * (1 + T.m ^ 2 / (2 * X) + T.m ^ 2) ^ hT.topPower,
      by have := T.m_pos; positivity, fun p hp y => ?_⟩
    have h := hC ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩]
    simp only [TargetSubgraph.decayWeight, hks, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, List.length_cons, List.length_nil] at h
    have h' := mul_legSize_rpow_le hX hP T.m_pos he1 (norm_nonneg _) hC0
      (by linarith [hT.three_lt_topPower]) hp y h
    rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h'

end OrderTwo

end DISFact
