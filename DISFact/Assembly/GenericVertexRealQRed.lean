import DISFact.Assembly.GenericVertexRealQReg

/-!
# [P5.G.r.8] The general definitions reduce to those of the example

For the density `edgeDens` of the example, the region terms [P5.G.r.7.d5], [P5.G.r.7.d6] and the difference [P5.G.r.7.d7] are `vtxT`, `vtxUR` and `vtxDR`
on `Re ε < 0` near `0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.DR _root_.DISFact.CatEarsResidue NonVacuityPdf

/-- **[P5.G.r.8.1]** The hard region term of the example. -/
theorem genVT_edge (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ ≤ 1 / 4) :
    genVT (edgeDens nf f) e i x Q ε = vtxT e i x Q ε := by
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ z, (bW z : ℂ) := ⟨_, rfl⟩
  have hF : ∀ ξ, treeF (edgeDens nf f) ξ = gk ξ * b := fun ξ => by
    unfold treeF
    simp only [edgeDens_weight, ofReal_mul]
    rw [integral_const_mul, hb]
  have hH : ContinuousOn (hardH ε x) (Icc x 1) := by
    unfold hardH
    refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) fun ξ hξ => ?_) (by fun_prop)
    exact_mod_cast (hx.trans_le hξ.1).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have mH : Measurable (hardH ε x) := by unfold hardH; fun_prop
  have m1 : Measurable fun ξ => treeF (edgeDens nf f) ξ * hardH ε x ξ := by
    simp only [hF]; exact ((measurable_ofReal.comp gk_props.2.2).mul_const _).mul mH
  have p1 : ∀ ξ ∈ Ioo x 1, ‖treeF (edgeDens nf f) ξ * hardH ε x ξ‖ ≤ 6 * ‖b‖ * B := fun ξ hξ => by
    rw [hF, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (gk_props.1 ξ).1]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (gk_props.1 ξ).2 (norm_nonneg _)) (hB ξ ⟨hξ.1.le, hξ.2.le⟩) (norm_nonneg _) (by positivity)
  have key : endC ε (fun ξ => treeF (edgeDens nf f) ξ * hardH ε x ξ) x = b * limH x ε := by
    rw [endC_eq (δ := -ε.re) (by ring) (by linarith) hx hx1 m1 p1]
    unfold endS limH
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_add_left_eq_self (μ := volume) ((Ioo x 1).indicator _) x]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    beta_reduce
    by_cases h : k ∈ Ioo (0 : ℝ) 1 ∧ x + k < 1
    swap
    · have h1 : x + k ∉ Ioo x 1 := fun h' => h ⟨⟨by linarith [h'.1], by linarith [h'.2]⟩, h'.2⟩
      rw [indicator_of_notMem h1]
      by_cases h2 : k ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem h2]
        have h3 : gk (x + k) = 0 := by
          have : 1 ≤ x + k := not_lt.1 fun h' => h ⟨h2, h'⟩
          unfold gk
          split_ifs with h4
          · rw [le_antisymm h4.2 this]; norm_num
          · rfl
        rw [h3]; simp
      · rw [indicator_of_notMem h2]
    · obtain ⟨hk, hk1⟩ := h
      rw [indicator_of_mem hk, indicator_of_mem (show x + k ∈ Ioo x 1 from ⟨by linarith [hk.1], hk1⟩), hF, beta_neg hε hε1, add_sub_cancel_left]
      unfold hardH
      ring
  unfold genVT
  rw [key, ← limH_eq e i hx hx1 hQ hε hε1, hb]

/-- **[P5.G.r.8.2]** The endpoint region term of the example. -/
theorem genVU_edge (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ ≤ 1 / 4) :
    genVU (edgeDens nf f) e i x ε = vtxUR e i x ε := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε1)
  have g1 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have xC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hw : ∀ z, NonVacuityPdf.wG z = 6 * bW z := fun z => by
    unfold NonVacuityPdf.wG bW edgeProf
    rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
  obtain ⟨i1, i2⟩ := integral_realF (X := x) hx hx1 hε (by linarith)
  have pt : ∀ k ∈ Ioo (0 : ℝ) 1, x + k < 1 → ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), realF x ε (x + k, z) = x * (2 : ℂ) ^ (-ε) *
      ((bW z : ℂ) * ((gk (x + k) : ℂ) * (k : ℂ) ^ (-ε - 1) * (((x + k : ℝ) : ℂ)⁻¹ * (limA x z k : ℂ) ^ (-ε)))) := fun k hk hk1 z => by
    unfold realF
    dsimp only
    have hw := hw z
    have hp0 : 0 < x + k := by linarith [hk.1]
    have kC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.1.ne'
    have pC : ((x + k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    rw [indicator_of_mem (show x + k ∈ Ioo x 1 from ⟨by linarith [hk.1], hk1⟩)]
    unfold wW wP
    rw [hw]
    by_cases hu : z.1 < 0
    swap
    · have hb : bW z = 0 := by
        unfold bW edgeProf spacelikeCutoff
        rw [max_eq_left (by linarith [not_lt.1 hu]), min_eq_right zero_le_one]; simp
      rw [hb]; simp
    have ha : 0 < limA x z k := by
      have : 0 < ‖z.2‖ ^ 2 - 2 * (x + k) * z.1 := by nlinarith [mul_pos hp0 (neg_pos.2 hu), sq_nonneg ‖z.2‖]
      unfold limA; positivity
    have e1 : gk (x + k) = 6 * (1 - (x + k)) ^ 2 := by unfold gk; rw [ite_eq_left ⟨hp0, hk1.le⟩]
    have e2 : wV x (x / (x + k)) z = 2 * ((x + k) * limA x z k) := by unfold wV limA; field_simp
    have e3 : 1 - x / (x + k) = k * (x + k)⁻¹ := by field_simp; ring
    rw [e1, e2, e3, ofReal_mul 2, mul_cpow_ofReal_nonneg zero_le_two (by positivity), ofReal_mul (x + k), mul_cpow_ofReal_nonneg hp0.le ha.le,
      ofReal_mul k, mul_cpow_ofReal_nonneg hk.1.le (by positivity), ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hp0.le]; exact Real.pi_pos.ne),
      ← cpow_neg, show (-1 - ε : ℂ) = -ε - 1 by ring, show (-(-ε - 1) : ℂ) = ε + 1 by ring, cpow_add _ _ pC, cpow_one, cpow_neg ((x + k : ℝ) : ℂ) ε]
    have hc : ((x + k : ℝ) : ℂ) ^ ε ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun h => pC h.1
    obtain ⟨c, hcc⟩ : ∃ c, c = ((x + k : ℝ) : ℂ) ^ ε := ⟨_, rfl⟩
    rw [← hcc] at hc ⊢
    obtain ⟨P, hP⟩ : ∃ P, P = x + k := ⟨_, rfl⟩
    rw [← hP] at pC ⊢
    push_cast
    field_simp

  -- size and measurability of the inner integral
  have hb2 : ∀ ξ ∈ Ioo x 1, ‖treeU (edgeDens nf f) x ε ξ‖ ≤ ∫ z, 6 * (1 + 2 / x) * bD z := fun ξ hξ => by
    refine norm_integral_le_of_norm_le (integrable_bD.const_mul _) (Eventually.of_forall fun z => ?_)
    have hD : 0 ≤ bD z := by unfold bD; positivity
    rw [edgeDens_weight]
    by_cases hz : z.1 < 0
    swap
    · rw [bW_zero (not_lt.1 hz)]; simp; positivity
    obtain ⟨-, h2⟩ := limA_bound (δ := -ε.re) hx hx1 (by linarith) (by linarith) hz (k := ξ - x) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ (ε := ε) (by ring)
    have e1 : limA x z (ξ - x) = genA x z ξ := by unfold limA genA; rw [add_sub_cancel]
    rw [e1] at h2
    obtain ⟨b0, -, b3, -⟩ := bW_bounds z
    have h4 : 1 + |z.1| + ‖z.2‖ ^ 2 ≤ Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2) := by
      rw [← Real.exp_add]; linarith [Real.add_one_le_exp (|z.1| + ‖z.2‖ ^ 2)]
    have h5 : 1 ≤ 1 + |z.1| + ‖z.2‖ ^ 2 := by linarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (mul_nonneg (gk_props.1 ξ).1 b0)]
    calc _ ≤ 6 * bW z * ((1 + 2 / x) * (Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (gk_props.1 ξ).2 b0) (h2.trans ?_) (norm_nonneg _) (by positivity)
          have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 / x by positivity)
          nlinarith
      _ = 6 * (1 + 2 / x) * (bW z * (Real.exp |z.1| * Real.exp (‖z.2‖ ^ 2))) := by ring
      _ ≤ _ := by gcongr
  have mU : Measurable (treeU (edgeDens nf f) x ε) := by
    have m : Measurable fun w : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => edgeDens nf f w.1 w.2.1 w.2.2 * (genA x w.2 w.1 : ℂ) ^ (-ε) := by
      simp only [edgeDens_weight]
      refine (measurable_ofReal.comp ((gk_props.2.2.comp measurable_fst).mul (bW_integrable.1.comp measurable_snd))).mul
        ((measurable_ofReal.comp (?_ : Measurable fun w : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => genA x w.2 w.1)).pow_const _)
      unfold genA; fun_prop
    exact (m.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have B0 : 0 ≤ ∫ z, 6 * (1 + 2 / x) * bD z := integral_nonneg fun z => by unfold bD; positivity
  have p2 : ∀ ξ ∈ Ioo x 1, ‖(ξ : ℂ)⁻¹ * treeU (edgeDens nf f) x ε ξ‖ ≤ x⁻¹ * ∫ z, 6 * (1 + 2 / x) * bD z := fun ξ hξ => by
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (by linarith [hξ.1])]
    exact mul_le_mul (inv_anti₀ hx hξ.1.le) (hb2 ξ hξ) (norm_nonneg _) (by positivity)
  have key : ∫ y, realF x ε y = x * (2 : ℂ) ^ (-ε) * endC ε (fun ξ => (ξ : ℂ)⁻¹ * treeU (edgeDens nf f) x ε ξ) x := by
    have m2 : Measurable fun ξ : ℝ => (ξ : ℂ)⁻¹ * treeU (edgeDens nf f) x ε ξ := measurable_ofReal.inv.mul mU
    rw [endC_eq (δ := -ε.re) (by ring) (by linarith) hx hx1 m2 p2]
    rw [Measure.volume_eq_prod] at i1 ⊢
    rw [integral_prod _ i1]
    unfold endS
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    by_cases h : ξ ∈ Ioo x 1
    swap
    · rw [indicator_of_notMem h]
      unfold realF
      simp only [indicator_of_notMem h, integral_zero]
    rw [indicator_of_mem h]
    unfold treeU
    rw [show ∀ a b c d : ℂ, a * (b * (c * d)) = a * b * c * d from fun a b c d => by ring, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    have h1 := pt (ξ - x) ⟨by linarith [h.1], by linarith [h.2]⟩ (by linarith [h.2]) z
    have e1 : limA x z (ξ - x) = genA x z ξ := by unfold limA genA; rw [add_sub_cancel]
    rw [e1, add_sub_cancel] at h1
    rw [h1, edgeDens_weight, ofReal_mul]
    ring
  unfold genVU vtxUR
  rw [← i2, key]
  field_simp
  ring

/-- **[P5.G.r.8.3] The general difference is `vtxDR` for the example** on `Re ε < 0`, `|ε| < 1/8`. -/
theorem genVtxDR_edge (nf : ℕ) (f : Fin nf) (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1 / 8) :
    genVtxDR (edgeDens nf f) e i x Q ε = vtxDR nf f e i x Q ε := by
  have hne : ε ≠ 1 := fun h => by rw [h, norm_one] at hε1; norm_num at hε1
  have hP1 : (edgeQuarkTarget nf f).Pplus = 1 := rfl
  have hm : (edgeQuarkTarget nf f).m = 1 := rfl
  have p1 : -(photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).plus = nx x Q := by simp [photonMom, nx, hP1, hm]
  have p2 : (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q).minus = nq x Q := by simp [photonMom, nq, nx, hP1, hm]
  have p3 : (edgeQuarkTarget nf f).P.plus = 1 := by simp [TargetSubgraph.P, hP1]
  have p4 : (edgeQuarkTarget nf f).P.minus = 1 / 2 := by simp [TargetSubgraph.P, hP1, hm]
  obtain ⟨w1, w2⟩ := photon_edge nf f i x (Q := Q) hne
  have hex := real_final_form nf f e i hx hQ hε1
  dsimp only at hex
  have w1' : (photonSplit (4 - 2 * ε) (edgeQuarkTarget nf f).P (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i).1 =
    cA i x Q / (1 - ε) := w1
  have w2' : (photonSplit (4 - 2 * ε) (edgeQuarkTarget nf f).P (photonMom (edgeQuarkTarget nf f).Pplus (edgeQuarkTarget nf f).m x Q) Q i).2 =
    4 * cB i x Q ε := w2
  rw [w1', w2', p1, p2, p3, p4] at hex
  unfold genVtxDR vtxDR
  rw [hex, genVT_edge nf f e i hx hx1 hQ hε (by linarith), genVU_edge nf f e i hx hx1 hε (by linarith)]

end DISFact.NonVac
