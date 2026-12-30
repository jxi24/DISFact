import DISFact.Assembly.GenericVertexRealQMom

/-!
# [P5.G.r.7] The real vertex cut minus its region terms for a general target density

The hard region term uses only the tree density `f₀(ξ) = ∫ G dk⁻ d²k_T` ([P5.G.r.7.d1]). The endpoint term `T_{T,x}` needs `∫ G (genA)^{-ε}`,
with `genA = x |k²| / (2ξ²)`: the virtuality of the leg is the scale of the collinear gluon ([P5.G.r.7.d2]). It is not a function of `f₀`.
Both integrals over `ξ` are continued to a neighbourhood of `ε = 0` by one subtraction at `ξ = x` ([P5.G.r.7.d3]). The density is in units of the
target, `P⁺ = 1` and `m = 1`, as in [P5.G.a.d7].
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M a : ℝ}

/-- **[P5.G.r.7.d1]** The tree density `f₀(ξ)`: the integral of the density over `k⁻` and `k_T`. -/
noncomputable def treeF (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : ℝ) : ℂ := ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), G ξ z.1 z.2

/-- **[P5.G.r.7.d2]** The density with the power `-ε` of the endpoint scale, integrated over `k⁻` and `k_T`. -/
noncomputable def treeU (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x : ℝ) (ε : ℂ) (ξ : ℝ) : ℂ :=
  ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε)

/-- **[P5.G.r.7.d3]** The integral `∫_x^1 (ξ - x)^{-1-ε} Φ(ξ) dξ`, continued to a neighbourhood of `ε = 0`. -/
noncomputable def endC (ε : ℂ) (Φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (∫ ξ in Ioo x 1, ((ξ - x : ℝ) : ℂ) ^ (-ε - 1) * (Φ ξ - Φ x)) + Φ x * (((1 - x : ℝ) : ℂ) ^ (-ε) / (-ε))

/-- **[P5.G.r.7.d4]** The hard kernel of the real cut at plus fraction `ξ`, without the weight `(ξ - x)^{-1-ε}`. -/
noncomputable def hardH (ε : ℂ) (x ξ : ℝ) : ℂ :=
  (ξ : ℂ)⁻¹ * ((2 * (1 + ε) * x - 2 * ε * ξ) * betaIntegral (1 - ε) (1 - ε) - 2 * x * (-(1 - 2 * ε) * betaIntegral (1 - ε) (1 - ε) / ε))

/-- **[P5.G.r.7.d5]** The region term `T_{T}` of the real vertex cut for a general density (`vtxT` for the example). -/
noncomputable def genVT (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * (2 / Gamma (1 - ε)) * (-(regCoef i x) / 4) * (((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * endC ε (fun ξ => treeF G ξ * hardH ε x ξ) x)

/-- **[P5.G.r.7.d6]** The region term `T_{T,x}` of the real vertex cut for a general density (`vtxUR` for the example). -/
noncomputable def genVU (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (e : ℝ) (i : StructFn) (x : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * (2 / Gamma (1 - ε)) * (-(regCoef i x) / 4) *
    (-(2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε)) * endC ε (fun ξ => (ξ : ℂ)⁻¹ * treeU G x ε ξ) x)

/-- **[P5.G.r.7.d7] The exact real vertex cut minus its region terms for a general density** (`vtxDR` for the example). -/
noncomputable def genVtxDR (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  genNorm (virtC e) ε * (-((nq x Q : ℂ) ^ (-ε) / ε) * sinInt ε *
      realRes G (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) (4 * cB i x Q ε) ε) (nx x Q) (nq x Q) ε +
    realRest G (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) (4 * cB i x Q ε) ε) (nx x Q) (nq x Q) ε) -
  (genVT G e i x Q ε + genVU G e i x ε)

/-- **[P5.G.r.7.1]** For `Re ε < 0` the continued integral is the integral. -/
theorem endC_eq {ε : ℂ} {δ B x : ℝ} {Φ : ℝ → ℂ} (hεδ : ε.re = -δ) (hδ : 0 < δ) (hx : 0 < x) (hx1 : x < 1) (hm : Measurable Φ)
    (hB : ∀ ξ ∈ Ioo x 1, ‖Φ ξ‖ ≤ B) : endC ε Φ x = endS ε Φ x := by
  have hε0 : -ε ≠ 0 := fun h => by
    have := congrArg re h
    rw [neg_re, hεδ, zero_re] at this; linarith
  have i1 := (endS_split (r := (1 - x) / 2) hεδ hδ hm hB (by linarith) hx.le (by linarith)).1
  have i2 := (endS_split (r := (1 - x) / 2) hεδ hδ (measurable_const (a := Φ x)) (fun _ _ => le_refl ‖Φ x‖) (by linarith) hx.le (by linarith)).1
  have e : ∫ ξ in Ioo x 1, ((ξ - x : ℝ) : ℂ) ^ (-ε - 1) = ((1 - x : ℝ) : ℂ) ^ (-ε) / (-ε) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1.le,
      intervalIntegral.integral_comp_sub_right (fun k : ℝ => (k : ℂ) ^ (-ε - 1)) x, integral_cpow (.inl (by simp [hεδ, hδ])), sub_self, sub_add_cancel,
      ofReal_zero, zero_cpow hε0, sub_zero]
  unfold endC endS
  simp only [mul_sub]
  rw [integral_sub i1 i2, integral_mul_const, e]
  ring

/-- **[P5.G.r.7.2]** `B(-ε, 1-ε)` in terms of `B(1-ε, 1-ε)`. -/
theorem beta_neg {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ ≤ 1 / 4) :
    betaIntegral (-ε) (1 - ε) = -(1 - 2 * ε) * betaIntegral (1 - ε) (1 - ε) / ε := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε1)
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε
  have h12 : (1 - 2 * ε : ℂ) ≠ 0 := fun h => by
    have : ε = 1 / 2 := by linear_combination -h / 2
    rw [this] at hε1; norm_num at hε1
  have hq : 0 < (1 - ε).re := by simp; linarith
  have hp : 0 < (-ε).re := by simpa using hε
  obtain ⟨B, hB⟩ : ∃ B, B = betaIntegral (1 - ε) (1 - ε) := ⟨_, rfl⟩
  have b1 : Gamma (1 - ε) ^ 2 = (1 - 2 * ε) * Gamma (1 - 2 * ε) * B := by
    have h := Gamma_mul_Gamma_eq_betaIntegral hq hq
    rw [show (1 - ε + (1 - ε) : ℂ) = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ h12, ← hB] at h
    rw [pow_two, h]
  have g2 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h := Gamma_mul_Gamma_eq_betaIntegral hp hq
  rw [show (-ε + (1 - ε) : ℂ) = 1 - 2 * ε by ring] at h
  have h3 : Gamma (1 - ε) = -ε * Gamma (-ε) := by rw [show 1 - ε = -ε + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 hε0)]
  have h4 : Gamma (1 - 2 * ε) * (ε * betaIntegral (-ε) (1 - ε)) = Gamma (1 - 2 * ε) * (-(1 - 2 * ε) * B) := by
    rw [mul_left_comm, ← h]
    have h5 : ε * Gamma (-ε) = -Gamma (1 - ε) := by rw [h3]; ring
    linear_combination Gamma (1 - ε) * h5 - b1
  have h6 := mul_left_cancel₀ g2 h4
  rw [← hB, eq_div_iff hε0]; linear_combination h6

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.7.3] The limit of the metric mode splits into the hard part and the endpoint part**, both bounded on `Re ε = -δ`. -/
theorem genLim_split (hG : GenDens G α M) {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε : ℂ, ‖ε‖ ≤ 1 / 4 → ε.re = -δ → ‖endC ε (fun ξ => treeF G ξ * hardH ε x ξ) x‖ ≤ C ∧ ‖endC ε (fun ξ => (ξ : ℂ)⁻¹ * treeU G x ε ξ) x‖ ≤ C ∧
      endC ε (fun ξ => treeF G ξ * hardH ε x ξ) x = endS ε (fun ξ => treeF G ξ * hardH ε x ξ) x ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 → genLim G x h ε = endC ε (fun ξ => treeF G ξ * hardH ε x ξ) x -
        2 * x * (Gamma ε * Gamma (1 - ε)) * (h : ℂ) ^ (-ε) * endC ε (fun ξ => (ξ : ℂ)⁻¹ * treeU G x ε ξ) x := by
  obtain ⟨s, hs2, hd⟩ := hG.dec
  obtain ⟨Cd, hCd, hdec⟩ := hd x hx
  obtain ⟨Cp, hCp, k2⟩ := genPhi_bound hG hx hx1 hδ hδ1 hCd hdec
  obtain ⟨B, hB, hBc⟩ := line_const hδ hδ1
  have iw := integrable_zW0 hs2
  have iw0 : 0 ≤ ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) := integral_nonneg fun z => by
    have : 0 ≤ zW z := by linarith [(zW_ge z).1]
    positivity
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) := ⟨_, rfl⟩
  rw [← hI] at iw0
  have hU : ∀ (ε : ℂ), ε.re = -δ → ∀ (ξ : ℝ), x ≤ ξ → ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), ‖G ξ z.1 z.2‖ ≤ Cd * zW z ^ (-s) ∧
      ‖G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε)‖ ≤ Cd * (1 + 1 / x) * zW z ^ (-s) ∧
      ∀ h : ℝ, 0 < h → G ξ z.1 z.2 * ((h * genA x z ξ : ℝ) : ℂ) ^ (-ε) = (h : ℂ) ^ (-ε) * (G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε)) := fun ε hεδ ξ hξ z => by
    obtain ⟨w1, w2, w3⟩ := zW_ge z
    have hd := hdec ξ z (by linarith)
    obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
    rw [← hw] at w1 w2 w3 hd ⊢
    have w0 : 0 < w := by linarith
    have ws : 0 < w ^ (-s) := Real.rpow_pos_of_pos w0 _
    have ξ0 : 0 < ξ := by linarith
    refine ⟨(le_mul_of_one_le_left (norm_nonneg _) w1).trans hd, ?_⟩
    by_cases hne : G ξ z.1 z.2 = 0
    · rw [hne]; simp only [zero_mul, mul_zero, norm_zero]; exact ⟨by positivity, fun _ _ => trivial⟩
    have ξ1 : ξ < 1 := by by_contra hc; exact hne (hG.edge _ _ _ (not_lt.1 hc))
    have V0 : 0 < ‖z.2‖ ^ 2 - 2 * ξ * z.1 := by by_contra hc; exact hne (hG.space _ _ _ ξ0 (by linarith))
    have a0 : 0 < genA x z ξ := by unfold genA; positivity
    have a1 : genA x z ξ ≤ 1 / x * (2 * w) := by
      unfold genA
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx]
      have p1 : ‖z.2‖ ^ 2 - 2 * ξ * z.1 ≤ 4 * w := by
        have h1 : -(ξ * z.1) ≤ w := by
          have h2 := neg_le_abs (ξ * z.1)
          rw [abs_mul, abs_of_pos ξ0] at h2
          nlinarith [abs_nonneg z.1]
        linarith
      have p2 : x * x ≤ ξ ^ 2 := by nlinarith
      calc x * (‖z.2‖ ^ 2 - 2 * ξ * z.1) * x = x * x * (‖z.2‖ ^ 2 - 2 * ξ * z.1) := by ring
        _ ≤ ξ ^ 2 * (4 * w) := mul_le_mul p2 p1 V0.le (by positivity)
        _ = _ := by ring
    refine ⟨?_, fun h h0 => ?_⟩
    · have a2 : genA x z ξ ^ δ ≤ w * (1 + 1 / x) := by
        have b1 : genA x z ξ ^ δ ≤ (1 / x * (2 * w)) ^ δ := Real.rpow_le_rpow a0.le a1 hδ.le
        have b2 : (1 / x * (2 * w)) ^ δ = (1 / x) ^ δ * (2 ^ δ * w ^ δ) := by rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) w0.le]
        have b3 : (1 / x) ^ δ ≤ (1 / x) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hx]; linarith) hδ1
        have b4 : (2 : ℝ) ^ δ ≤ 2 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        have b5 : w ^ δ ≤ w := (Real.rpow_le_rpow_of_exponent_le w1 (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)
        have b6 : (1 / x) ^ (1 / 4 : ℝ) * 2 ^ (1 / 4 : ℝ) ≤ 1 + 1 / x := by
          rw [← Real.mul_rpow (by positivity) (by norm_num)]
          have c1 : 1 ≤ 1 / x * 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ hx]; linarith
          have c2 : (1 / x * 2) ^ (1 / 4 : ℝ) ≤ (1 / x * 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le c1 (by norm_num)
          refine c2.trans ?_
          rw [← Real.sqrt_eq_rpow]
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          nlinarith [sq_nonneg (1 / x), show 0 < 1 / x by positivity]
        calc _ ≤ (1 / x) ^ (1 / 4 : ℝ) * (2 ^ (1 / 4 : ℝ) * w) := by rw [b2] at b1; refine b1.trans ?_; gcongr
          _ = w * ((1 / x) ^ (1 / 4 : ℝ) * 2 ^ (1 / 4 : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left b6 w0.le
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos a0, neg_re, hεδ, neg_neg]
      calc _ ≤ ‖G ξ z.1 z.2‖ * (w * (1 + 1 / x)) := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
        _ = w * ‖G ξ z.1 z.2‖ * (1 + 1 / x) := by ring
        _ ≤ Cd * w ^ (-s) * (1 + 1 / x) := mul_le_mul_of_nonneg_right hd (by positivity)
        _ = _ := by ring
    · rw [ofReal_mul, mul_cpow_ofReal_nonneg h0.le a0.le]; ring
  have mG : Measurable fun w : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => G w.1 w.2.1 w.2.2 := hG.meas
  have mA : Measurable fun w : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => genA x w.2 w.1 := by unfold genA; fun_prop
  have mGU : ∀ ε : ℂ, Measurable fun w : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => G w.1 w.2.1 w.2.2 * (genA x w.2 w.1 : ℂ) ^ (-ε) := fun ε =>
    mG.mul ((measurable_ofReal.comp mA).pow_const _)
  have mF : Measurable (treeF G) := (mG.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have mU : ∀ ε : ℂ, Measurable (treeU G x ε) := fun ε => ((mGU ε).stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have mξ : ∀ ξ : ℝ, Measurable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (ξ, z) := fun ξ => measurable_const.prodMk measurable_id
  have bF : ∀ ξ : ℝ, x ≤ ξ → Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => G ξ z.1 z.2) ∧ ‖treeF G ξ‖ ≤ Cd * I := fun ξ hξ => by
    have hb := fun z => (hU ((-δ : ℝ) : ℂ) (ofReal_re _) ξ hξ z).1
    refine ⟨(iw.const_mul Cd).mono' (mG.comp (mξ ξ)).aestronglyMeasurable (Eventually.of_forall hb), ?_⟩
    rw [hI, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (iw.const_mul Cd) (Eventually.of_forall hb)
  have bU : ∀ ε : ℂ, ε.re = -δ → ∀ ξ : ℝ, x ≤ ξ → Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε)) ∧
      ‖treeU G x ε ξ‖ ≤ Cd * (1 + 1 / x) * I := fun ε hε ξ hξ => by
    have hb := fun z => (hU ε hε ξ hξ z).2.1
    refine ⟨(iw.const_mul _).mono' ((mGU ε).comp (mξ ξ)).aestronglyMeasurable (Eventually.of_forall hb), ?_⟩
    rw [hI, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (iw.const_mul _) (Eventually.of_forall hb)
  obtain ⟨B1, hB1⟩ : ∃ B1, B1 = Cd * I * (x⁻¹ * (4 * B + 2 * B)) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B2, B2 = x⁻¹ * (Cd * (1 + 1 / x) * I) := ⟨_, rfl⟩
  have B10 : 0 ≤ B1 := by rw [hB1]; positivity
  have B20 : 0 ≤ B2 := by rw [hB2]; positivity
  refine ⟨B1 / δ + B2 / δ, by positivity, fun ε hε hεδ => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hBc ε hεδ
  have hneg : ε.re < 0 := by linarith
  have hH : ∀ ξ : ℝ, hardH ε x ξ = (ξ : ℂ)⁻¹ * ((2 * (1 + ε) * x - 2 * ε * ξ) * betaIntegral (1 - ε) (1 - ε) - 2 * x * betaIntegral (-ε) (1 - ε)) := fun ξ => by
    unfold hardH; rw [beta_neg hneg hε]
  have xn : ‖(2 * x : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_ofNat]; linarith
  have inv : ∀ ξ ∈ Ioo x 1, ‖(ξ : ℂ)⁻¹‖ ≤ x⁻¹ := fun ξ hξ => by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (by linarith [hξ.1])]; exact inv_anti₀ hx hξ.1.le
  have p1 : ∀ ξ ∈ Ioo x 1, ‖treeF G ξ * hardH ε x ξ‖ ≤ B1 := fun ξ hξ => by
    have h1 : ‖(2 * (1 + ε) * x - 2 * ε * ξ : ℂ)‖ ≤ 4 := by
      have e1 : (2 * (1 + ε) * x - 2 * ε * ξ : ℂ) = 2 * x * (1 + ε) - 2 * ξ * ε := by ring
      have e2 : ‖(1 + ε : ℂ)‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have e3 : ‖(2 * ξ : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hξ.1]), Complex.norm_ofNat]; linarith [hξ.2]
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul _ (1 + ε), norm_mul _ ε]
      have := mul_le_mul xn e2 (norm_nonneg _) (by norm_num)
      have := mul_le_mul e3 hε (norm_nonneg _) (by norm_num)
      linarith
    rw [norm_mul, hH, norm_mul, hB1]
    refine mul_le_mul (bF ξ hξ.1.le).2 (mul_le_mul (inv ξ hξ) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    rw [norm_mul _ (betaIntegral _ _), norm_mul (2 * x : ℂ)]
    exact add_le_add (mul_le_mul h1 c1 (norm_nonneg _) (by norm_num)) (mul_le_mul xn c2 (norm_nonneg _) (by norm_num))
  have p2 : ∀ ξ ∈ Ioo x 1, ‖(ξ : ℂ)⁻¹ * treeU G x ε ξ‖ ≤ B2 := fun ξ hξ => by
    rw [norm_mul, hB2]; exact mul_le_mul (inv ξ hξ) (bU ε hεδ ξ hξ.1.le).2 (norm_nonneg _) (by positivity)
  have m1 : Measurable fun ξ => treeF G ξ * hardH ε x ξ := mF.mul (by unfold hardH; fun_prop)
  have m2 : Measurable fun ξ : ℝ => (ξ : ℂ)⁻¹ * treeU G x ε ξ := measurable_ofReal.inv.mul (mU ε)
  have s1 := endS_split (r := (1 - x) / 2) hεδ hδ m1 p1 (by linarith) hx.le (by linarith)
  have s2 := endS_split (r := (1 - x) / 2) hεδ hδ m2 p2 (by linarith) hx.le (by linarith)
  rw [endC_eq hεδ hδ hx hx1 m1 p1, endC_eq hεδ hδ hx hx1 m2 p2]
  refine ⟨s1.2.1.trans (by linarith [show 0 ≤ B2 / δ by positivity]), s2.2.1.trans (by linarith [show 0 ≤ B1 / δ by positivity]), rfl, fun h h0 h1 => ?_⟩
  -- the inner integral over `(k⁻, k_T)`
  have hin : ∀ ξ ∈ Ioo x 1, ∫ z, genPhi G x h ε z ξ = treeF G ξ * hardH ε x ξ - 2 * x * (Gamma ε * Gamma (1 - ε)) * (h : ℂ) ^ (-ε) * ((ξ : ℂ)⁻¹ * treeU G x ε ξ) :=
    fun ξ hξ => by
      have e : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), genPhi G x h ε z ξ = G ξ z.1 z.2 * hardH ε x ξ -
          2 * x * (Gamma ε * Gamma (1 - ε)) * (h : ℂ) ^ (-ε) * (ξ : ℂ)⁻¹ * (G ξ z.1 z.2 * (genA x z ξ : ℂ) ^ (-ε)) := fun z => by
        have h3 := (hU ε hεδ ξ hξ.1.le z).2.2 h h0
        unfold genPhi sB0
        rw [hH]
        linear_combination (-(ξ : ℂ)⁻¹ * 2 * x * (Gamma ε * Gamma (1 - ε))) * h3
      simp only [e]
      rw [integral_sub ((bF ξ hξ.1.le).1.mul_const _) ((bU ε hεδ ξ hξ.1.le).1.const_mul _), integral_mul_const, integral_const_mul]
      unfold treeF treeU
      ring
  -- exchange of the integrals
  have iξ : IntegrableOn (fun ξ : ℝ => ‖((ξ - x : ℝ) : ℂ) ^ (-ε - 1)‖) (Ioo x 1) := by
    have := (endS_split (Φ := fun _ => 1) (B := 1) (r := (1 - x) / 2) hεδ hδ measurable_const (fun _ _ => by rw [norm_one]) (by linarith) hx.le (by linarith)).1
    simp only [mul_one] at this
    exact this.norm
  have m0 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((w.2 - x : ℝ) : ℂ) ^ (-ε - 1) * genPhi G x h ε w.1 w.2 := by
    have n1 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => G w.2 w.1.1 w.1.2 :=
      hG.meas.comp (f := fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (w.2, w.1.1, w.1.2)) (by fun_prop)
    have n2 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => genA x w.1 w.2 := by unfold genA; fun_prop
    have n3 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((h * genA x w.1 w.2 : ℝ) : ℂ) ^ (-ε) :=
      (measurable_ofReal.comp (n2.const_mul h)).pow_const _
    have n4 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (w.2 : ℂ) := measurable_ofReal.comp measurable_snd
    have n5 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((w.2 - x : ℝ) : ℂ) ^ (-ε - 1) :=
      (measurable_ofReal.comp (measurable_snd.sub_const x)).pow_const _
    unfold genPhi sB0
    exact n5.mul (n1.mul (n4.inv.mul (((measurable_const.sub (n4.const_mul _)).mul_const _).sub
      ((measurable_const.add (n3.const_mul _)).const_mul _))))
  have iF : Integrable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((w.2 - x : ℝ) : ℂ) ^ (-ε - 1) * genPhi G x h ε w.1 w.2)
      ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Ioo x 1))) := by
    refine ((iw.const_mul Cp).mul_prod iξ).mono' m0.aestronglyMeasurable ?_
    have hae : ∀ᵐ w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ ∂((volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Ioo x 1))), w.2 ∈ Ioo x 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    refine hae.mono fun w hw => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (k2 h ε w.1 w.2 h0 h1 hε hεδ (by linarith [hw.1])) (norm_nonneg _)
  unfold genLim endS
  rw [integral_integral_swap iF, ← integral_const_mul, ← integral_sub s1.1 (s2.1.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun ξ hξ => ?_
  beta_reduce
  rw [integral_const_mul, hin ξ hξ]
  ring

/-- **[P5.G.r.7.4]** The real cut splits into the metric mode and the momenta mode, for a general density. -/
theorem real_modes_gen (hG : GenDens G α M) {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (A B : ℂ) {ε : ℂ} (hneg : ε.re < 0) (hε : ‖ε‖ < genExp α M / 8) :
    -((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum 1 (1 / 2) x q A B ε) x q ε + realRest G (realNum 1 (1 / 2) x q A B ε) x q ε =
      (-((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum 1 (1 / 2) x q A 0 ε) x q ε + realRest G (realNum 1 (1 / 2) x q A 0 ε) x q ε) +
      (-((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum 1 (1 / 2) x q 0 B ε) x q ε + realRest G (realNum 1 (1 / 2) x q 0 B ε) x q ε) := by
  have h := fun A B : ℂ => real_unsub_gen hG hx hq (contDiff_realNum (Pp := 1) (Pm := 1 / 2) (x := x) (qm := q) A B ε) hneg hε
  rw [← (h A B).2, ← (h A 0).2, ← (h 0 B).2, ← integral_add (h A 0).1 (h 0 B).1]
  have hc : ∀ i, realCoef A B ε i = realCoef A 0 ε i + realCoef 0 B ε i := fun i => by fin_cases i <;> simp [realCoef]
  have hn : ∀ v, realNum 1 (1 / 2) x q A B ε v = realNum 1 (1 / 2) x q A 0 ε v + realNum 1 (1 / 2) x q 0 B ε v := fun v => by
    unfold realNum; simp only [hc, add_mul, Finset.sum_add_distrib]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  beta_reduce
  unfold polA
  rw [hn]; ring

/-- **[P5.G.r.7.5]** The limit of the metric mode minus the region terms, for any values of the two parts. -/
theorem region_diff_gen (e : ℝ) (i : StructFn) {x Q q : ℝ} (hq : 0 < q) (cA' : ℂ) {ε HH UU VT VU : ℂ} (hε1 : ‖ε‖ ≤ 1 / 4)
    (hT : VT = ladN e ε * (2 / Gamma (1 - ε)) * (-(regCoef i x) / 4) * (((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * HH))
    (hU : VU = ladN e ε * (2 / Gamma (1 - ε)) * (-(regCoef i x) / 4) * (-(2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε)) * UU))
    (Z : ℂ) (hZ : Z = HH - 2 * x * (Gamma ε * Gamma (1 - ε)) * ((q⁻¹ : ℝ) : ℂ) ^ (-ε) * UU) :
    genNorm (virtC e) ε * ((4 : ℂ) ^ ε * sinInt ε * (metC0 (cA' / (1 - ε)) ε q * Z)) - (VT + VU) =
      genNorm (virtC e) ε * sinInt ε * (-(cA' - regCoef i x) / 4) * (((2 * q : ℝ) : ℂ) ^ (-ε) * HH -
        2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * UU) +
      genNorm (virtC e) ε * sinInt ε * (-(regCoef i x) / 4) * ((((2 * q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)) * HH) := by
  have h1 : (1 - ε : ℂ) ≠ 0 := fun h => by
    have : ε = 1 := by linear_combination -h
    rw [this, norm_one] at hε1; norm_num at hε1
  have h4 : (4 : ℂ) ^ ε * (4 : ℂ) ^ (-ε) = 1 := by rw [← cpow_add _ _ (by norm_num), add_neg_cancel, cpow_zero]
  have h2 : ((2 * q : ℝ) : ℂ) ^ (-ε) * ((q⁻¹ : ℝ) : ℂ) ^ (-ε) = (2 : ℂ) ^ (-ε) := by
    rw [← mul_cpow_ofReal_nonneg (by positivity) (by positivity), ← ofReal_mul, mul_inv_cancel_right₀ hq.ne']; norm_num
  rw [hT, hU, ← real_norm e hε1, hZ]
  unfold metC0
  rw [div_mul_cancel₀ _ h1]
  obtain ⟨P, hP⟩ : ∃ P, P = ((2 * q : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ((q⁻¹ : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = (4 : ℂ) ^ ε := ⟨_, rfl⟩
  obtain ⟨S', hS'⟩ : ∃ S', S' = (4 : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = Gamma ε * Gamma (1 - ε) := ⟨_, rfl⟩
  rw [← hP, ← hR] at h2
  rw [← hS, ← hS'] at h4
  rw [← hP, ← hR, ← hS, ← hS', ← hG, ← h2]
  linear_combination (genNorm (virtC e) ε * sinInt ε * (-cA' / 4) * P * (HH - 2 * x * G * R * UU)) * h4

set_option maxHeartbeats 3200000 in
/-- **[P5.G.r.7.6] The exact real vertex cut minus its region terms falls like a power of `Q` for a general target density**, on every line
`Re ε = -δ` near `0`. The power does not depend on `δ`. This is the decay half of `EpsSmall`. -/
theorem genVtxDR_decay (hG : GenDens G α M) (hP : GenPlus G a) (e : ℝ) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ∃ r > (0 : ℝ), ∃ p > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ C : ℝ,
      ∀ᶠ Q in atTop, ∀ ε : ℂ, ε.re = -δ → ‖ε‖ ≤ r → ‖genVtxDR G e i x Q ε‖ ≤ C * Q ^ (-p) := by
  obtain ⟨r1, hr1, N, hN, hNb⟩ := bdd_near (analyticAt_genNorm (virtC e)).continuousAt
  obtain ⟨r2, hr2, S, hS, hSb⟩ := bdd_near analyticAt_sinInt.1.continuousAt
  obtain ⟨p, hp, hmet⟩ := metric_near_gen hG hP hx hx1 1 (1 / 2)
  have hg := (genExp_mem hG).1
  refine ⟨min (min r1 r2) (min (1 / 16) (min (p / 2) (genExp α M / 16))), by positivity, min p 1 / 2, by positivity, fun δ hδ => ?_⟩
  by_cases hδ1 : δ ≤ min (1 / 16) (p / 2)
  swap
  · refine ⟨0, Eventually.of_forall fun Q ε h1 h2 => absurd (le_min ?_ ?_) hδ1⟩
    all_goals
      have h3 := (abs_le.1 (abs_re_le_norm ε)).1
      have h4 := h2.trans (min_le_right _ _)
    · have := h4.trans (min_le_left _ _); linarith
    · have := h4.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hδp : δ ≤ p / 2 := hδ1.trans (min_le_right _ _)
  replace hδ1 : δ ≤ 1 / 16 := hδ1.trans (min_le_left _ _)
  obtain ⟨C1, hC1, k1⟩ := hmet δ hδ (by linarith)
  obtain ⟨C2, hC2, k2⟩ := mom_bound_gen hG hx hδ (by linarith)
  obtain ⟨C3, hC3, k3⟩ := genLim_split hG hx hx1 hδ (by linarith)
  obtain ⟨C4, hC4, k4⟩ := line_const hδ (by linarith)
  obtain ⟨K, hK⟩ : ∃ K, K = N * (S * (2 * C1)) + N * (C2 * 32) + N * S * 1 * (C3 + 2 * C4 * 2 * C3) + N * S * 1 * (1 / δ * C3) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K * (2 / x), ?_⟩
  filter_upwards [eventually_ge_atTop (2 / x)] with Q hQ ε hεδ hεr
  have hxi : 2 ≤ 2 / x := by rw [le_div_iff₀ hx]; linarith
  have hQ2' : 2 ≤ Q := hxi.trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  have e1 : ‖ε‖ ≤ r1 := hεr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ‖ε‖ ≤ r2 := hεr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ‖ε‖ ≤ 1 / 16 := hεr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e5 : ‖ε‖ < genExp α M / 8 := by
    have := hεr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); linarith
  have e4 : ‖ε‖ ≤ 1 / 4 := by linarith
  have hneg : ε.re < 0 := by linarith
  have hne : ε ≠ 1 := fun h => by rw [h, norm_one] at e3; norm_num at e3
  obtain ⟨n1, n2, q1, q2, n3, q3, -⟩ := kin_large hx hx1 hQ2'
  have q0 : 0 < nq x Q := by linarith
  have n0 : 0 < nx x Q := by linarith
  have hQ2 : 0 < Q ^ 2 := by positivity
  unfold genVtxDR
  rw [real_modes_gen hG n0 q0 _ _ hneg e5]
  obtain ⟨EA, hEA⟩ : ∃ EA, EA = -((nq x Q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) 0 ε)
    (nx x Q) (nq x Q) ε + realRest G (realNum 1 (1 / 2) (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) 0 ε) (nx x Q) (nq x Q) ε := ⟨_, rfl⟩
  obtain ⟨EB, hEB⟩ : ∃ EB, EB = -((nq x Q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum 1 (1 / 2) (nx x Q) (nq x Q) 0 (4 * cB i x Q ε) ε)
    (nx x Q) (nq x Q) ε + realRest G (realNum 1 (1 / 2) (nx x Q) (nq x Q) 0 (4 * cB i x Q ε) ε) (nx x Q) (nq x Q) ε := ⟨_, rfl⟩
  rw [← hEA, ← hEB]
  obtain ⟨a1, a2, a3⟩ := cA_bounds i hx hx1 hQ0
  have qi : x - nx x Q ≤ (nq x Q)⁻¹ := by
    have h1 : (nq x Q)⁻¹ = 2 * nx x Q / Q ^ 2 := by rw [q2]; field_simp
    rw [(nx_rel hx hQ0).1, h1]
    refine div_le_div_of_nonneg_right ?_ hQ2.le
    nlinarith [mul_pos hx n0]
  have hA : ‖cA i x Q / (1 - ε)‖ ≤ 2 := by
    have : 1 / 2 ≤ ‖(1 - ε : ℂ)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ε
      rw [norm_one] at this; linarith
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have g1 := k1 (nx x Q) (nq x Q) (cA i x Q / (1 - ε)) ε (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact qi) n1 (by linarith) q1 e5 hεδ
  have g2 := k2 (nx x Q) (nq x Q) (4 * cB i x Q ε) ε n1 (by linarith) q1 e5 hεδ
  rw [← hEA] at g1
  rw [← hEB] at g2
  obtain ⟨l1, l2, -, l3⟩ := k3 ε e4 hεδ
  have l4 := l3 (nq x Q)⁻¹ (inv_pos.2 q0) (inv_le_one_of_one_le₀ q1)
  obtain ⟨-, -, g4⟩ := k4 ε hεδ
  have hreg := region_diff_gen e i q0 (cA i x Q) e4 (show genVT G e i x Q ε = _ from rfl) (show genVU G e i x ε = _ from rfl) _ l4
  obtain ⟨HH, hHH⟩ : ∃ HH, HH = endC ε (fun ξ => treeF G ξ * hardH ε x ξ) x := ⟨_, rfl⟩
  obtain ⟨UU, hUU⟩ : ∃ UU, UU = endC ε (fun ξ => (ξ : ℂ)⁻¹ * treeU G x ε ξ) x := ⟨_, rfl⟩
  obtain ⟨VT, hVT⟩ : ∃ VT, VT = genVT G e i x Q ε := ⟨_, rfl⟩
  obtain ⟨VU, hVU⟩ : ∃ VU, VU = genVU G e i x ε := ⟨_, rfl⟩
  rw [← hHH, ← hUU, ← hVT, ← hVU] at hreg
  rw [← hHH] at l1
  rw [← hUU] at l2
  rw [← hVT, ← hVU]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (4 : ℂ) ^ ε * sinInt ε * (metC0 (cA i x Q / (1 - ε)) ε (nq x Q) * genLim G x (nq x Q)⁻¹ ε) := ⟨_, rfl⟩
  rw [← hZ] at g1 hreg
  -- sizes
  obtain ⟨P, hP⟩ : ∃ P, P = (2 * nq x Q) ^ δ := ⟨_, rfl⟩
  have P1 : 1 ≤ P := by rw [hP]; exact Real.one_le_rpow (by linarith) hδ.le
  have hi : 1 / Q ^ 2 ≤ 1 / Q := one_div_le_one_div_of_le hQ0 (by nlinarith)
  have qi0 : 0 < 1 / Q := by positivity
  have hNε := hNb ε e1
  have hSε := hSb ε e2
  rw [← hP] at g1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (nq x Q)⁻¹ ^ p := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  rw [← hY] at g1
  have t1 : ‖genNorm (virtC e) ε * (EA - Z)‖ ≤ N * (S * (2 * C1)) * (P * Y) := by
    rw [norm_mul]
    calc _ ≤ N * (S * (2 * C1 * P * Y)) := by
          refine mul_le_mul hNε (g1.trans ?_) (norm_nonneg _) hN
          gcongr
      _ = _ := by ring
  have t2 : ‖genNorm (virtC e) ε * EB‖ ≤ N * (C2 * 32) * (P * (1 / Q)) := by
    have hB : ‖4 * cB i x Q ε‖ ≤ 32 * (1 / Q) := by
      rw [norm_mul, Complex.norm_ofNat]
      have := cB_small i hx hx1 hQ0 (show ‖ε‖ ≤ 1 / 8 by linarith)
      rw [div_eq_mul_one_div] at this
      linarith
    have hqq : nq x Q * (2 * nq x Q) ^ (δ - 1) ≤ P := by
      rw [Real.rpow_sub_one (by positivity), ← hP, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have qq0 : 0 ≤ nq x Q * (2 * nq x Q) ^ (δ - 1) := by positivity
    rw [norm_mul]
    calc _ ≤ N * (C2 * (32 * (1 / Q)) * P) := by
          refine mul_le_mul hNε (g2.trans ?_) (norm_nonneg _) hN
          rw [mul_assoc _ (nq x Q)]
          gcongr
      _ = _ := by ring
  have hbH : ‖HH‖ ≤ C3 := l1
  have n4 : ‖((2 * nq x Q : ℝ) : ℂ) ^ (-ε)‖ = P := by rw [norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, hεδ, neg_neg, hP]
  have hNS : ‖genNorm (virtC e) ε * sinInt ε‖ ≤ N * S := by rw [norm_mul]; exact mul_le_mul hNε hSε (norm_nonneg _) hN
  have two : ‖(2 : ℂ) ^ (-ε)‖ ≤ 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re, hεδ, neg_neg]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)
  have t3 : ‖genNorm (virtC e) ε * sinInt ε * (-(cA i x Q - regCoef i x) / 4) * (((2 * nq x Q : ℝ) : ℂ) ^ (-ε) * (HH) -
      2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * UU)‖ ≤ N * S * 1 * (C3 + 2 * C4 * 2 * C3) * (P * (1 / Q)) := by
    have m1 : ‖(-(cA i x Q - regCoef i x) / 4 : ℂ)‖ ≤ 1 / Q := by
      rw [norm_div, norm_neg, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
      have : 4 / Q ^ 2 = 4 * (1 / Q ^ 2) := by ring
      linarith
    have m2 : ‖(2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * UU : ℂ)‖ ≤ 2 * C4 * 2 * C3 := by
      have : ‖(2 * x : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_ofNat]; linarith
      rw [norm_mul, norm_mul, norm_mul (2 * x : ℂ)]
      gcongr
    have m3 : ‖((2 * nq x Q : ℝ) : ℂ) ^ (-ε) * (HH) - 2 * x * (Gamma ε * Gamma (1 - ε)) * (2 : ℂ) ^ (-ε) * UU‖ ≤
        P * (C3 + 2 * C4 * 2 * C3) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul (((2 * nq x Q : ℝ) : ℂ) ^ (-ε)), n4, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_left hbH (by linarith)) (m2.trans ?_)
      exact le_mul_of_one_le_left (by positivity) P1
    rw [norm_mul, norm_mul]
    calc _ ≤ N * S * (1 / Q) * (P * (C3 + 2 * C4 * 2 * C3)) :=
          mul_le_mul (mul_le_mul hNS m1 (norm_nonneg _) (by positivity)) m3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t4 : ‖genNorm (virtC e) ε * sinInt ε * (-(regCoef i x) / 4) * ((((2 * nq x Q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)) *
      (HH))‖ ≤ N * S * 1 * (1 / δ * (C3)) * (P * (1 / Q)) := by
    have m1 : ‖(-(regCoef i x) / 4 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_neg, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]; linarith
    have qx : 0 < Q ^ 2 / x := by positivity
    have r0 : 0 < x / nx x Q := by positivity
    have er : 2 * nq x Q = Q ^ 2 / x * (x / nx x Q) := by rw [q2]; field_simp
    have m2 : ‖((2 * nq x Q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)‖ ≤ P * (1 / δ * (1 / Q)) := by
      have h1 := cpow_sub_one_le r0 (w := -ε) (by rw [neg_re, hεδ, neg_neg]; exact hδ) (by rw [neg_re, hεδ, neg_neg]; linarith)
      have h2 : |x / nx x Q - 1| ≤ 1 / Q := by
        have h3 := (nx_rel hx hQ0).1
        have h4 : x / nx x Q - 1 = x * nx x Q * (1 / Q ^ 2) := by
          have : x / nx x Q - 1 = (x - nx x Q) / nx x Q := by field_simp
          rw [this, h3]; field_simp
        rw [h4, abs_of_pos (by positivity)]
        have : x * nx x Q ≤ 1 := by nlinarith
        exact (mul_le_of_le_one_left (by positivity) this).trans hi
      have h5 : ((2 * nq x Q : ℝ) : ℂ) ^ (-ε) - ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) = ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * (((x / nx x Q : ℝ) : ℂ) ^ (-ε) - 1) := by
        rw [er, ofReal_mul (Q ^ 2 / x), mul_cpow_ofReal_nonneg qx.le r0.le]; ring
      have h6 : ‖((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε)‖ ≤ P := by
        rw [norm_cpow_eq_rpow_re_of_pos qx, neg_re, hεδ, neg_neg, hP]
        refine Real.rpow_le_rpow qx.le ?_ hδ.le
        rw [er]; exact le_mul_of_one_le_right qx.le (by rw [one_le_div n0]; exact n2)
      rw [h5, norm_mul]
      refine mul_le_mul h6 (h1.trans ?_) (norm_nonneg _) (by linarith)
      rw [neg_re, hεδ, neg_neg, norm_neg]
      exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hδ.le) h2 (abs_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, norm_mul (_ - _)]
    calc _ ≤ N * S * 1 * (P * (1 / δ * (1 / Q)) * (C3)) :=
          mul_le_mul (mul_le_mul hNS m1 (norm_nonneg _) (by positivity)) (mul_le_mul m2 hbH (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  -- the sum
  have hsum : genNorm (virtC e) ε * (EA + EB) - (VT + VU) =
      genNorm (virtC e) ε * (EA - Z) + genNorm (virtC e) ε * EB + (genNorm (virtC e) ε * Z - (VT + VU)) := by ring
  have hPQ : P * (1 / Q) ≤ 2 / x * Q ^ (-(1 / 2 : ℝ)) := by
    have h1 : 2 * nq x Q ≤ 2 / x * Q ^ 2 := by
      have : 2 / x * Q ^ 2 = 2 / x * nx x Q * (2 * nq x Q) := by rw [q2]; ring
      rw [this]
      refine le_mul_of_one_le_left (by linarith) ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hx]; linarith
    have h2 : P ≤ 2 / x * Q ^ (1 / 2 : ℝ) := by
      calc P ≤ (2 / x * Q ^ 2) ^ δ := by rw [hP]; exact Real.rpow_le_rpow (by linarith) h1 hδ.le
        _ = (2 / x) ^ δ * Q ^ (2 * δ) := by rw [Real.mul_rpow (by positivity) hQ2.le, ← Real.rpow_two, ← Real.rpow_mul hQ0.le]
        _ ≤ _ := by
          refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)) (by positivity) (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)
    have h3 : Q ^ (1 / 2 : ℝ) * (1 / Q) = Q ^ (-(1 / 2 : ℝ)) := by
      rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub_one hQ0.ne', mul_one_div]
    calc _ ≤ 2 / x * Q ^ (1 / 2 : ℝ) * (1 / Q) := mul_le_mul_of_nonneg_right h2 qi0.le
      _ = _ := by rw [mul_assoc, h3]
  have hpw : Q ^ (-(1 / 2 : ℝ)) ≤ Q ^ (-(min p 1 / 2)) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [min_le_right p 1])
  have hPY : P * Y ≤ 2 / x * Q ^ (-(min p 1 / 2)) := by
    have qQ : Q ≤ nq x Q := by
      have h1 : Q ^ 2 ≤ 2 * nq x Q := by rw [q2]; nlinarith
      nlinarith
    have h1 : P ≤ 2 * nq x Q ^ (p / 2) := by
      rw [hP, Real.mul_rpow (by norm_num) q0.le]
      refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le q1 hδp) (by positivity) (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)
    have h2 : nq x Q ^ (p / 2) * Y = nq x Q ^ (-(p / 2)) := by
      rw [hY, Real.inv_rpow q0.le, ← Real.rpow_neg q0.le, ← Real.rpow_add q0]; congr 1; ring
    have h3 : nq x Q ^ (-(p / 2)) ≤ Q ^ (-(min p 1 / 2)) :=
      (Real.rpow_le_rpow_of_nonpos hQ0 qQ (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [min_le_left p 1]))
    calc _ ≤ 2 * nq x Q ^ (p / 2) * Y := mul_le_mul_of_nonneg_right h1 Y0
      _ = 2 * nq x Q ^ (-(p / 2)) := by rw [mul_assoc, h2]
      _ ≤ _ := mul_le_mul hxi h3 (by positivity) (by positivity)
  rw [hsum, hreg]
  have hs := (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) ((norm_add_le _ _).trans (add_le_add t3 t4))))
  refine hs.trans ?_
  have hPQ' := hPQ.trans (mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ 2 / x))
  calc _ = N * (S * (2 * C1)) * (P * Y) + (N * (C2 * 32) + N * S * 1 * (C3 + 2 * C4 * 2 * C3) + N * S * 1 * (1 / δ * C3)) * (P * (1 / Q)) := by ring
    _ ≤ N * (S * (2 * C1)) * (2 / x * Q ^ (-(min p 1 / 2))) + (N * (C2 * 32) + N * S * 1 * (C3 + 2 * C4 * 2 * C3) + N * S * 1 * (1 / δ * C3)) *
        (2 / x * Q ^ (-(min p 1 / 2))) := add_le_add (mul_le_mul_of_nonneg_left hPY (by positivity)) (mul_le_mul_of_nonneg_left hPQ' (by positivity))
    _ = _ := by rw [hK]; ring

/-- **[P5.G.r.7.7] The decay half of `EpsSmall` for a target with H3 and the two regularity conditions**, for each component of the pair amplitude
of a target leg. No further condition is used. -/
theorem genVtxDR_decay_target {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) (b : Bool)
    (s : (j : Fin (TargetSubgraph.pairLegsOf f b).length) → ((TargetSubgraph.pairLegsOf f b).get j).1.spinIdx)
    (c : (j : Fin (TargetSubgraph.pairLegsOf f b).length) → ((TargetSubgraph.pairLegsOf f b).get j).1.colorIdx) (hT : T.CollinearScaling) (hE : T.EdgeRegular) (hM : T.MinusExpandable) (e : ℝ) (i : StructFn)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : ∃ r > (0 : ℝ), ∃ p > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ C : ℝ,
      ∀ᶠ Q in atTop, ∀ ε : ℂ, ε.re = -δ → ‖ε‖ ≤ r → ‖genVtxDR (pairDens T f b s c) e i x Q ε‖ ≤ C * Q ^ (-p) := by
  obtain ⟨α, M, hG⟩ := genDens_of_target T f b s c hT hE hM
  obtain ⟨a, hP⟩ := genPlus_of_target T f b s c hT
  exact genVtxDR_decay hG hP e i hx hx1

end DISFact.NonVac
