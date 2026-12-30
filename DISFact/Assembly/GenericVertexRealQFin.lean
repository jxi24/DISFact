import DISFact.Assembly.GenericVertexRealQEps

/-!
# [P5.G.r.11] `EpsSmall` for the real vertex cut of a general target density

The growth for `δ ≤ |ε| ≤ r` ([P5.G.r.11.2], [P5.G.r.11.3]) and the decay on `Re ε = -δ` ([P5.G.r.7.6]) give `EpsSmall`. For a target the hypotheses are
H3 (`CollinearScaling`) and the two regularity conditions `EdgeRegular`, `MinusExpandable`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.DR _root_.DISFact.CatEarsResidue NonVacuityPdf

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M a : ℝ}

/-- **[P5.G.r.11.1]** The continued integral depends only on the values on `[x, 1)`. -/
theorem endC_congr {ε : ℂ} {Φ Ψ : ℝ → ℂ} {x : ℝ} (h : ∀ ξ, x ≤ ξ → Φ ξ = Ψ ξ) : endC ε Φ x = endC ε Ψ x := by
  unfold endC
  rw [h x le_rfl, setIntegral_congr_fun measurableSet_Ioo fun ξ hξ => by beta_reduce; rw [h ξ hξ.1.le]]

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.11.2] The region terms grow at most like `Q²`** for `δ ≤ |ε| ≤ r`. -/
theorem region_grow_gen (hG : GenDens G α M) (hP : GenPlus G a) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ),
    ∀ δ > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℝ) (ε : ℂ), 1 ≤ Q → δ ≤ ‖ε‖ → ‖ε‖ ≤ r → ‖genVT G e i x Q ε + genVU G e i x ε‖ ≤ C * Q ^ 2 := by
  obtain ⟨r1, hr1, N, hN, hNb⟩ := bdd_near (analyticAt_genNorm (virtC e)).continuousAt
  obtain ⟨r2, hr2, S, hS, hSb⟩ := bdd_near analyticAt_sinInt.1.continuousAt
  have cG : ContinuousAt (fun ε : ℂ => Gamma (ε + 1) * Gamma (1 - ε)) 0 :=
    (ContinuousAt.comp_of_eq analyticAt_Gamma_one.continuousAt (f := fun ε : ℂ => ε + 1) (by fun_prop) (by simp)).mul
      (ContinuousAt.comp_of_eq analyticAt_Gamma_one.continuousAt (f := fun ε : ℂ => 1 - ε) (by fun_prop) (by simp))
  obtain ⟨r3, hr3, Γ₀, hΓ, hΓb⟩ := bdd_near cG
  obtain ⟨r4, hr4, β, hβ, hβ1, C, hC, hU⟩ := treeU_reg hG hP hx hx1
  obtain ⟨E, hE, hEb⟩ := endC_bound hx hx1 hβ hβ1 hC
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∫ y in Ioo (0 : ℝ) 1, ladBy y := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := hY ▸ setIntegral_nonneg measurableSet_Ioo fun y hy => ladBy_nonneg hy
  refine ⟨min (min (min r1 r2) (min r3 r4)) (min (β / 2) (1 / 8)), by positivity, fun δ hδ => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 + 1 / δ := ⟨_, rfl⟩
  have d1 : 1 ≤ d := by rw [hd]; linarith [show 0 < 1 / δ by positivity]
  refine ⟨N * S * 1 * (1 / x * (E * (6 * Y * d) * d)) + N * S * 1 * (2 * (Γ₀ * d) * 2 * (E * 1 * d)), by positivity, fun Q ε hQ hε hεr => ?_⟩
  have e1 : ‖ε‖ ≤ r1 := hεr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have e2 : ‖ε‖ ≤ r2 := hεr.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have e3 : ‖ε‖ ≤ r3 := hεr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e4 : ‖ε‖ ≤ r4 := hεr.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e5 : ‖ε‖ ≤ β / 2 := hεr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e6 : ‖ε‖ ≤ 1 / 8 := hεr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have e0 : 0 < ‖ε‖ := hδ.trans_le hε
  have hε0 : ε ≠ 0 := norm_pos_iff.1 e0
  have hr : |ε.re| ≤ 1 / 8 := (abs_re_le_norm ε).trans e6
  obtain ⟨re1, re2⟩ := abs_le.1 hr
  have hi : 1 / ‖ε‖ ≤ 1 / δ := one_div_le_one_div_of_le hδ hε
  have hid : 1 + 1 / ‖ε‖ ≤ d := by rw [hd]; linarith
  have hF : ‖ladN e ε * (2 / Gamma (1 - ε)) * (-(regCoef i x) / 4)‖ ≤ N * S * 1 := by
    rw [← real_norm e (by linarith : ‖ε‖ ≤ 1 / 4), norm_mul, norm_mul]
    have h1 : ‖(-(regCoef i x) / 4 : ℂ)‖ ≤ 1 := by
      have := (cA_bounds i hx hx1 (Q := 1) one_pos).2.1
      rw [norm_div, norm_neg, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]; linarith
    exact mul_le_mul (mul_le_mul (hNb ε e1) (hSb ε e2) (norm_nonneg _) hN) h1 (norm_nonneg _) (by positivity)
  have hB : ‖betaIntegral (1 - ε) (1 - ε)‖ ≤ Y := by
    rw [← (endJ_integrable (by linarith : ‖ε‖ ≤ 1 / 4)).2.1, hY]
    exact norm_integral_le_of_norm_le integrable_ladBy ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => norm_ypow_le (hr.trans (by norm_num)) hy)
  obtain ⟨B, hBe⟩ : ∃ B, B = betaIntegral (1 - ε) (1 - ε) := ⟨_, rfl⟩
  have xn : ‖(2 * x : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_ofNat]; linarith
  -- the hard part
  have hT : ‖endC ε (fun ξ => treeF G ξ * hardH ε x ξ) x‖ ≤ E * (6 * Y * d) * d := by
    have h0 := hU 0 (by rw [norm_zero]; exact hr4.le)
    have hc : endC ε (fun ξ => treeF G ξ * hardH ε x ξ) x =
        endC ε (fun ξ => treeU G x 0 ξ * ((2 * x * (1 + ε) * B + 2 * x * ((1 - 2 * ε) * B * ε⁻¹)) * (ξ : ℂ)⁻¹ + -(2 * ε * B))) x := by
      refine endC_congr fun ξ hξ => ?_
      have ξC : (ξ : ℂ) ≠ 0 := by exact_mod_cast (hx.trans_le hξ).ne'
      have h1 : treeU G x 0 ξ = treeF G ξ := by unfold treeU treeF; simp
      rw [h1]
      unfold hardH
      rw [← hBe]
      field_simp
      ring
    rw [hc]
    rw [← hBe] at hB
    have hP' : ‖(2 * x * (1 + ε) * B + 2 * x * ((1 - 2 * ε) * B * ε⁻¹) : ℂ)‖ ≤ 6 * Y * d := by
      have n1 : ‖(1 + ε : ℂ)‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have n2 : ‖(1 - 2 * ε : ℂ)‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith)
      have n3 : ‖(ε⁻¹ : ℂ)‖ ≤ 1 / δ := by rw [norm_inv, ← one_div]; exact hi
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul _ B, norm_mul _ (1 + ε), norm_mul (2 * x : ℂ) ((1 - 2 * ε) * B * ε⁻¹), norm_mul _ (ε⁻¹), norm_mul _ B]
      calc _ ≤ 2 * (5 / 4) * Y + 2 * (5 / 4 * Y * (1 / δ)) := by gcongr
        _ ≤ 6 * Y * (1 + 1 / δ) := by nlinarith [show 0 ≤ Y * (1 / δ) by positivity]
        _ = _ := by rw [hd]
    have hP'' : ‖(-(2 * ε * B) : ℂ)‖ ≤ 6 * Y * d := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_ofNat]
      calc _ ≤ 2 * (1 / 8) * Y := by gcongr
        _ ≤ 6 * Y * 1 := by linarith
        _ ≤ _ := by gcongr
    exact (hEb _ _ _ _ ε h0.1 h0.2 hP' hP'' hε0 e5).trans (mul_le_mul_of_nonneg_left hid (by positivity))
  -- the endpoint part
  have hV : ‖endC ε (fun ξ => (ξ : ℂ)⁻¹ * treeU G x ε ξ) x‖ ≤ E * 1 * d := by
    have h0 := hU ε e4
    rw [endC_congr (Ψ := fun ξ => treeU G x ε ξ * (1 * (ξ : ℂ)⁻¹ + 0)) fun ξ _ => by ring]
    exact (hEb _ _ _ _ ε h0.1 h0.2 (by rw [norm_one]) (by rw [norm_zero]; norm_num) hε0 e5).trans (mul_le_mul_of_nonneg_left hid (by positivity))
  have hQx : 1 ≤ Q ^ 2 / x := by rw [le_div_iff₀ hx]; nlinarith
  have hp1 : ‖((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)‖ ≤ 1 / x * Q ^ 2 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
    refine ((Real.rpow_le_rpow_of_exponent_le hQx (by linarith : -ε.re ≤ 1)).trans_eq (Real.rpow_one _)).trans (le_of_eq (by ring))
  have hp2 : ‖(2 : ℂ) ^ (-ε)‖ ≤ 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -ε.re ≤ 1)).trans_eq (Real.rpow_one _)
  have hp3 : ‖Gamma ε * Gamma (1 - ε)‖ ≤ Γ₀ * d := by
    have h1 : Gamma ε * Gamma (1 - ε) = Gamma (ε + 1) * Gamma (1 - ε) * ε⁻¹ := by rw [Gamma_add_one ε hε0]; field_simp
    rw [h1, norm_mul, norm_inv, ← one_div]
    exact mul_le_mul (hΓb ε e3) (hi.trans (by rw [hd]; linarith)) (by positivity) hΓ
  have V1 : ‖genVT G e i x Q ε‖ ≤ N * S * 1 * (1 / x * Q ^ 2 * (E * (6 * Y * d) * d)) := by
    unfold genVT
    rw [norm_mul, norm_mul (((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε))]
    exact mul_le_mul hF (mul_le_mul hp1 hT (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
  have V2 : ‖genVU G e i x ε‖ ≤ N * S * 1 * (2 * (Γ₀ * d) * 2 * (E * 1 * d)) := by
    unfold genVU
    rw [norm_mul, norm_mul (-_), norm_neg, norm_mul _ ((2 : ℂ) ^ (-ε)), norm_mul (2 * x : ℂ)]
    exact mul_le_mul hF (mul_le_mul (mul_le_mul (mul_le_mul xn hp3 (norm_nonneg _) (by norm_num)) hp2 (norm_nonneg _) (by positivity)) hV (norm_nonneg _)
      (by positivity)) (by positivity) (by positivity)
  have Q2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
  have V3 : N * S * 1 * (2 * (Γ₀ * d) * 2 * (E * 1 * d)) ≤ N * S * 1 * (2 * (Γ₀ * d) * 2 * (E * 1 * d)) * Q ^ 2 := le_mul_of_one_le_right (by positivity) Q2
  refine (norm_add_le _ _).trans ((add_le_add V1 (V2.trans V3)).trans (le_of_eq (by ring)))

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.11.3] The real vertex cut minus its region terms grows at most like one power of `Q`** for `δ ≤ |ε| ≤ r`. -/
theorem genVtxDR_grow (hG : GenDens G α M) (hP : GenPlus G a) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ k : ℕ,
    ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ (Q : ℝ) (ε : ℂ), 2 ≤ Q → δ ≤ ‖ε‖ → ‖ε‖ ≤ r → ‖genVtxDR G e i x Q ε‖ ≤ C * Q ^ k := by
  obtain ⟨r1, hr1, N, hN, hNb⟩ := bdd_near (analyticAt_genNorm (virtC e)).continuousAt
  obtain ⟨r2, hr2, S, hS, hSb⟩ := bdd_near analyticAt_sinInt.1.continuousAt
  obtain ⟨r3, hr3, hreg⟩ := region_grow_gen hG hP e i hx hx1
  obtain ⟨C, k, hC, hI⟩ := realInt_grow_gen hG (half_pos hx) 32
  have hg := (genExp_mem hG).1
  refine ⟨min (min r1 r2) (min r3 (min (genExp α M / 8) (1 / 8))), by positivity, 2 * (k + 1), fun δ hδ => ?_⟩
  obtain ⟨C', hC', hreg⟩ := hreg δ hδ
  refine ⟨N * (S * (1 / δ) + 1) * C * (1 / x) ^ (k + 1) + C', fun Q ε hQ hε hεr => ?_⟩
  have e1 : ‖ε‖ ≤ r1 := hεr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ‖ε‖ ≤ r2 := hεr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ‖ε‖ ≤ r3 := hεr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ‖ε‖ ≤ genExp α M / 8 := hεr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e5 : ‖ε‖ ≤ 1 / 8 := hεr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr := abs_le.1 ((abs_re_le_norm ε).trans e5)
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  obtain ⟨n1, n2, q1, q2, -, -, -⟩ := kin_large hx hx1 hQ
  have q0 : 0 < nq x Q := by linarith
  have qQ : nq x Q ≤ 1 / x * Q ^ 2 := by
    rw [q2, div_mul_eq_mul_div, le_div_iff₀ hx]; nlinarith
  have hA : ‖cA i x Q / (1 - ε)‖ ≤ 32 := by
    have : 1 / 2 ≤ ‖(1 - ε : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ε
      rw [norm_one] at this; linarith
    have := (cA_bounds i hx hx1 hQ0).1
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have hB : ‖4 * cB i x Q ε‖ ≤ 32 := by
    have h1 := cB_small i hx hx1 hQ0 e5
    have h2 : 8 / Q ^ 2 ≤ 8 := div_le_self (by norm_num) (one_le_pow₀ hQ1)
    rw [norm_mul, Complex.norm_ofNat]; linarith
  obtain ⟨j1, j2⟩ := hI (nx x Q) (nq x Q) _ _ ε n1 (by linarith) q1 hA hB e4
  have hqp : ‖(nq x Q : ℂ) ^ (-ε)‖ ≤ nq x Q := by
    rw [norm_cpow_eq_rpow_re_of_pos q0, neg_re]
    exact (Real.rpow_le_rpow_of_exponent_le q1 (by linarith : -ε.re ≤ 1)).trans_eq (Real.rpow_one _)
  have hi : 1 / ‖ε‖ ≤ 1 / δ := one_div_le_one_div_of_le hδ hε
  have hcoef : ‖-((nq x Q : ℂ) ^ (-ε) / ε) * sinInt ε‖ ≤ nq x Q * (1 / δ) * S := by
    rw [norm_mul, norm_neg, norm_div, div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul hqp hi (by positivity) q0.le) (hSb ε e2) (norm_nonneg _) (by positivity)
  have hqk : nq x Q ^ (k + 1) ≤ (1 / x) ^ (k + 1) * Q ^ (2 * (k + 1)) := by
    refine (pow_le_pow_left₀ q0.le qQ _).trans_eq ?_
    rw [mul_pow, ← pow_mul]
  have hex : ‖genNorm (virtC e) ε * (-((nq x Q : ℂ) ^ (-ε) / ε) * sinInt ε *
      realRes G (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) (4 * cB i x Q ε) ε) (nx x Q) (nq x Q) ε +
      realRest G (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) (4 * cB i x Q ε) ε) (nx x Q) (nq x Q) ε)‖ ≤
      N * (S * (1 / δ) + 1) * C * (1 / x) ^ (k + 1) * Q ^ (2 * (k + 1)) := by
    rw [norm_mul]
    have h1 : C * nq x Q ^ k ≤ C * nq x Q ^ (k + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 (Nat.le_succ k)) hC
    calc _ ≤ N * (nq x Q * (1 / δ) * S * (C * nq x Q ^ k) + C * nq x Q ^ (k + 1)) := by
          refine mul_le_mul (hNb ε e1) ((norm_add_le _ _).trans (add_le_add ?_ (j2.trans h1))) (norm_nonneg _) hN
          rw [norm_mul]
          exact mul_le_mul hcoef j1 (norm_nonneg _) (by positivity)
      _ = N * (S * (1 / δ) + 1) * C * nq x Q ^ (k + 1) := by ring
      _ ≤ N * (S * (1 / δ) + 1) * C * ((1 / x) ^ (k + 1) * Q ^ (2 * (k + 1))) := mul_le_mul_of_nonneg_left hqk (by positivity)
      _ = _ := by ring
  have hr' := (hreg Q ε hQ1 hε e3).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega : 2 ≤ 2 * (k + 1))) hC')
  unfold genVtxDR
  refine (norm_sub_le _ _).trans ((add_le_add hex hr').trans (le_of_eq (by ring)))

/-- **[P5.G.r.11.4] The real vertex cut minus its region terms is `EpsSmall` for a general density.** -/
theorem epsSmall_genVtxDR (hG : GenDens G α M) (hP : GenPlus G a) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    EpsSmall (genVtxDR G e i x) := by
  obtain ⟨r1, hr1, k, h1⟩ := genVtxDR_grow hG hP e i hx hx1
  obtain ⟨r2, hr2, p, hp, h2⟩ := genVtxDR_decay hG hP e i hx hx1
  refine ⟨min r1 r2, lt_min hr1 hr2, k, p, hp, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · obtain ⟨C, hC⟩ := h1 δ hδ
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with Q hQ ε a b
    rw [Real.rpow_natCast]
    exact hC Q ε hQ a (b.trans (min_le_left _ _))
  · obtain ⟨C, hC⟩ := h2 δ hδ
    exact ⟨C, hC.mono fun Q h ε a b => h ε a (b.trans (min_le_right _ _))⟩

/-- **[P5.G.r.11.5] `EpsSmall` for a target with H3 and the two regularity conditions**, for each component of the pair amplitude of a target leg.
No further condition is used. -/
theorem epsSmall_genVtxDR_target {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) (b : Bool)
    (s : (j : Fin (TargetSubgraph.pairLegsOf f b).length) → ((TargetSubgraph.pairLegsOf f b).get j).1.spinIdx)
    (c : (j : Fin (TargetSubgraph.pairLegsOf f b).length) → ((TargetSubgraph.pairLegsOf f b).get j).1.colorIdx)
    (hT : T.CollinearScaling) (hE : T.EdgeRegular) (hM : T.MinusExpandable) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    EpsSmall (genVtxDR (pairDens T f b s c) e i x) := by
  obtain ⟨α, M, hG⟩ := genDens_of_target T f b s c hT hE hM
  obtain ⟨a, hP⟩ := genPlus_of_target T f b s c hT
  exact epsSmall_genVtxDR hG hP e i hx hx1

end DISFact.NonVac
