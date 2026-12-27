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

/-- **[P4.h11.c3.g.h17]** The two-leg amplitude at `![k, k]`, `k = (p⁺, m, k_T)`, is a weight of the
ladder [P4.h11.c3.g.d2]. -/
theorem ladderAmp_of_H3 {T : TargetSubgraph nf} (hT : T.CollinearScaling) {X : ℝ} (hX : 0 < X)
    (l r : FieldKind nf)
    (spins : (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length) →
      (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
    (colors : (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length) →
      (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx) :
    LadderAmp X T.Pplus fun p y =>
      T.amp [(l, true), (r, false)] ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] spins colors := by
  have hP := T.Pplus_pos
  have hks : ∀ (k : LC) (j : Fin ([(l, true), (r, false)] : List (FieldKind nf × Bool)).length),
      (![k, k] : Fin 2 → LC) j = k := by
    intro k j; fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_⟩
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
  · intro N
    obtain ⟨e, -, he1, hdec⟩ := hT.decay
    obtain ⟨C, hC⟩ := hdec [(l, true), (r, false)] spins colors N
    have hm := T.m_pos
    set c := ((X / T.Pplus) ^ (1 - e)) ^ 2 with hc
    have hc0 : 0 < c := pow_pos (Real.rpow_pos_of_pos (div_pos hX hP) _) 2
    set K := 1 + T.m ^ 2 / (2 * X) + T.m ^ 2 with hK
    refine ⟨max C 0 / c * K ^ N, by positivity, fun p hp y => ?_⟩
    have hp0 : 0 < p := hX.trans hp
    have h := hC ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩]
    simp only [TargetSubgraph.decayWeight, hks, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, List.length_cons, List.length_nil] at h
    set A := ‖T.amp [(l, true), (r, false)] ![(⟨p, y.1, y.2⟩ : LC), ⟨p, y.1, y.2⟩] spins colors‖
    set S := |LC.dot ⟨p, y.1, y.2⟩ ⟨p, y.1, y.2⟩| + ‖y.2‖ ^ 2 with hS
    have hS0 : 0 ≤ S := by positivity
    have hU1 : 1 ≤ 1 + S / T.m ^ 2 := by have : 0 ≤ S / T.m ^ 2 := by positivity
                                         linarith
    set U := 1 + S / T.m ^ 2 with hU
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
      have b1 : |y.1| ≤ T.m ^ 2 / (2 * X) * (S / T.m ^ 2) := by
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg T.m]
      have b2 : ‖y.2‖ ^ 2 ≤ T.m ^ 2 * (S / T.m ^ 2) := by
        rw [mul_div_cancel₀ _ (by positivity)]
        rw [hS]; linarith [abs_nonneg (LC.dot ⟨p, y.1, y.2⟩ ⟨p, y.1, y.2⟩)]
      have b3 : 0 ≤ S / T.m ^ 2 := by positivity
      have b4 : 0 ≤ T.m ^ 2 / (2 * X) := by positivity
      unfold legSize
      rw [hK, hU]
      nlinarith [sq_nonneg T.m]
    have hpow : (U ^ (-(N : ℝ))) ^ 2 * U ^ N ≤ 1 := by
      rw [Real.rpow_neg hU0.le, Real.rpow_natCast]
      have : 1 ≤ U ^ N := one_le_pow₀ hU1
      rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      nlinarith
    have hcp : c ≤ (|p / T.Pplus| ^ (1 - e)) ^ 2 := by
      rw [abs_of_pos (div_pos hp0 hP), hc]
      have : X / T.Pplus ≤ p / T.Pplus := by gcongr
      gcongr
    have hA : c * A ≤ max C 0 * (U ^ (-(N : ℝ))) ^ 2 :=
      (mul_le_mul_of_nonneg_right hcp (norm_nonneg _)).trans
        (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    have hA0 : 0 ≤ A := norm_nonneg _
    have hl0 : 0 ≤ legSize y := zero_le_one.trans (legSize_bounds y).1
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    calc A * legSize y ^ N * c = (c * A) * legSize y ^ N := by ring
      _ ≤ (max C 0 * (U ^ (-(N : ℝ))) ^ 2) * (K * U) ^ N := by gcongr
      _ = max C 0 * K ^ N * ((U ^ (-(N : ℝ))) ^ 2 * U ^ N) := by rw [mul_pow]; ring
      _ ≤ max C 0 * K ^ N * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := mul_one _

end OrderTwo

end DISFact
