import DISFact.Assembly.NonVacuityVertexRealAmp
import DISFact.Assembly.NonVacuityLimit

/-!
# [P5.V.1.X7.8] The limit `η → 0` of the real cut and its jet pole

At `η = 0` the integrand is `(2X)^{-1-ε} (y(1-y))^{-ε} σ^{-1-ε} (sin θ)^{-2ε}` times the amplitude `A(σ)` [P5.V.1.X7.d21]. For
`Re ε < 0` the limit is `-(q⁻)^{-ε}/ε · Θ(ε) · R(ε)` plus the integral with `A(σ) - A(0)`. `R` is the integral of `A(0)`, and all
three functions `Θ`, `R` and the rest are analytic at `ε = 0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.DR

/-! ### The weights -/

/-- **[P5.V.1.X7.d22]** The weight in `k⁺`. -/
noncomputable def polX (x : ℝ) (ε : ℂ) (p : LF.Momentum) : ℂ :=
  if 0 < p.1 - x then ((2 * (p.1 - x) : ℝ) : ℂ) ^ (-ε - 1) else 0

/-- **[P5.V.1.X7.d23]** The weight in `σ`, cut off at `q⁻`. -/
noncomputable def polS (qm : ℝ) (ε : ℂ) (σ : ℝ) : ℂ := (Ioo (0 : ℝ) qm).indicator (fun σ : ℝ => (σ : ℂ) ^ (-ε - 1)) σ

/-- **[P5.V.1.X7.d24]** The full weight. -/
noncomputable def polW (x qm : ℝ) (ε : ℂ) (v : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℂ :=
  polX x ε v.1 * (((v.2.1 * (1 - v.2.1) : ℝ) : ℂ) ^ (-ε) * (polS qm ε v.2.2.1 * ((Real.sin v.2.2.2 : ℝ) : ℂ) ^ (-2 * ε)))

/-- **[P5.V.1.X7.d25]** The angular integral `Θ(ε) = ∫₀^π (sin θ)^{-2ε} dθ`. -/
noncomputable def sinInt (ε : ℂ) : ℂ := ∫ θ in Ioo (0 : ℝ) Real.pi, ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε)

/-- **[P5.V.1.X7.d26]** The integral `R(ε)` of the amplitude at `s = 0`, over `(k⁺, k_T)` and `y`. -/
noncomputable def realRes (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm : ℝ) (ε : ℂ) : ℂ :=
  ∫ q : LF.Momentum × ℝ, polX x ε q.1 * (((q.2 * (1 - q.2) : ℝ) : ℂ) ^ (-ε) * polA G n x qm q.1 q.2 0 0)
    ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1)))

/-- **[P5.V.1.X7.d27]** The rest: the integral with the amplitude at `s = 0` subtracted. -/
noncomputable def realRest (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm : ℝ) (ε : ℂ) : ℂ :=
  ∫ v, polW x qm ε v * (polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 - polA G n x qm v.1 v.2.1 0 0) ∂polMu

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L L' x qm : ℝ} {n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ}

/-- **[P5.V.1.X7.8a]** Almost everywhere `0 < y < 1`, `σ > 0`, `0 < θ < π`. -/
theorem polMu_ae : ∀ᵐ v ∂polMu, v.2.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < v.2.2.1 ∧ v.2.2.2 ∈ Ioo (0 : ℝ) Real.pi := by
  have h1 : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod ((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioo (0 : ℝ) Real.pi)))), z.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < z.2.1 ∧ z.2.2 ∈ Ioo (0 : ℝ) Real.pi := by
    refine (Measure.quasiMeasurePreserving_fst.ae (p := fun y : ℝ => y ∈ Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo)).and ?_
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun z : ℝ × ℝ => 0 < z.1 ∧ z.2 ∈ Ioo (0 : ℝ) Real.pi) ?_
    exact (Measure.quasiMeasurePreserving_fst.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (p := fun θ : ℝ => θ ∈ Ioo (0 : ℝ) Real.pi) (ae_restrict_mem measurableSet_Ioo))
  exact Measure.quasiMeasurePreserving_snd.ae (p := fun z : ℝ × (ℝ × ℝ) => z.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < z.2.1 ∧
    z.2.2 ∈ Ioo (0 : ℝ) Real.pi) h1

/-- **[P5.V.1.X7.8b]** The angular weight below an integrable bound. -/
theorem sin_pow_bound : Integrable (fun θ : ℝ => ladBy (θ / Real.pi)) (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
    ∀ ε : ℂ, |ε.re| ≤ 1 / 8 → ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ‖((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε)‖ ≤ ladBy (θ / Real.pi) := by
  have hpi := Real.pi_pos
  constructor
  · have h := integrable_ladBy
    have h1 : IntervalIntegrable ladBy volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h
    have h2 := h1.comp_mul_right (c := Real.pi⁻¹)
    rw [zero_div, one_div, inv_inv] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hpi.le).1 h2
  · intro ε hε θ hθ
    have hs := Real.sin_pos_of_mem_Ioo hθ
    obtain ⟨y, hy⟩ : ∃ y, y = θ / Real.pi := ⟨_, rfl⟩
    have hθy : θ = y * Real.pi := by rw [hy]; field_simp
    have y0 : 0 < y := by rw [hy]; exact div_pos hθ.1 hpi
    have y1 : y < 1 := by rw [hy, div_lt_one hpi]; exact hθ.2
    have hsy : y * (1 - y) ≤ Real.sin θ := by
      rcases le_total y (1 / 2) with h | h
      · have := Real.mul_le_sin (x := θ) hθ.1.le (by rw [hθy]; nlinarith)
        have e : 2 / Real.pi * θ = 2 * y := by rw [hθy]; field_simp
        nlinarith
      · have := Real.mul_le_sin (x := Real.pi - θ) (by linarith [hθ.2]) (by rw [hθy]; nlinarith)
        rw [Real.sin_pi_sub] at this
        have e : 2 / Real.pi * (Real.pi - θ) = 2 * (1 - y) := by rw [hθy]; field_simp
        nlinarith
    obtain ⟨h1, h2⟩ := abs_le.1 hε
    rw [← hy, norm_cpow_eq_rpow_re_of_pos hs, ladBy]
    have e : (-2 * ε).re = -2 * ε.re := by simp
    rw [e]
    calc Real.sin θ ^ (-2 * ε.re) ≤ Real.sin θ ^ (-(1 / 4) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hs (Real.sin_le_one θ) (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (mul_pos y0 (by linarith)) hsy (by norm_num)

/-- **[P5.V.1.X7.8c]** The weight in `k⁺` below an integrable bound, on the physical region at `σ = 0`. -/
theorem polX_bound {ε : ℂ} (hε : |ε.re| ≤ 1 / 8) {p : LF.Momentum} (hX : 0 < p.1 - x) (h1 : p.1 < 1) (hx : 0 < x)
    (h2 : polU x qm p 0 < 0) : ‖polX x ε p‖ ≤ outDom x qm (9 / 8) p := by
  obtain ⟨e1, e2⟩ := abs_le.1 hε
  have h3 := ((genSupp_iff hX h1 0).2 h2).2
  rw [mul_zero, zero_add] at h3
  unfold polX outDom
  rw [ite_eq_left hX, ite_eq_left ⟨⟨hX, h1⟩, h3⟩, norm_cpow_eq_rpow_re_of_pos (by positivity)]
  have e : (-ε - 1).re = -ε.re - 1 := by simp
  rw [e]
  calc (2 * (p.1 - x)) ^ (-ε.re - 1) ≤ (p.1 - x) ^ (-ε.re - 1) :=
        Real.rpow_le_rpow_of_nonpos hX (by linarith) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hX (by linarith) (by linarith)

/-- **[P5.V.1.X7.8s]** -/
theorem outDom_nonneg (s : ℝ) (p : LF.Momentum) : 0 ≤ outDom x qm s p := by
  unfold outDom; split_ifs with h
  · exact Real.rpow_nonneg h.1.1.le _
  · exact le_rfl

/-- **[P5.V.1.X7.8t]** -/
theorem ladBy_nonneg {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ ladBy y :=
  Real.rpow_nonneg (mul_nonneg hy.1.le (sub_pos.2 hy.2).le) _

/-- **[P5.V.1.X7.8d]** Measurability of the amplitude in all variables. -/
theorem measurable_polA (hG : StruckDens G M L) (hn : Continuous n) :
    Measurable (fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => G v.1.1 (polU x qm v.1 v.2.2.1) v.1.2) ∧
    Measurable (fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => polPt x v.1 v.2.1 v.2.2.1 v.2.2.2) ∧
    Measurable (fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  have m1 : Measurable fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => G v.1.1 (polU x qm v.1 v.2.2.1) v.1.2 := by
    unfold polU
    exact hG.meas.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (v.1.1, (2 * (v.1.1 - x) * v.2.2.1 + ‖v.1.2‖ ^ 2) /
      (2 * (v.1.1 - x)) - qm, v.1.2)) (by fun_prop)
  have m2 : Measurable fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => polPt x v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    unfold polPt genPt lcm'; fun_prop
  refine ⟨m1, m2, m1.mul (Measurable.mul (Measurable.inv ?_) (hn.measurable.comp m2))⟩
  exact measurable_ofReal.comp ((contDiff_realS (x := x) (qm := qm)).continuous.measurable.comp m2)

/-- **[P5.V.1.X7.8e]** Measurability of the weights. -/
theorem measurable_polW (ε : ℂ) : Measurable (polX x ε) ∧ Measurable (polS qm ε) ∧ Measurable (polW x qm ε) := by
  have m1 : Measurable (polX x ε) :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have m2 : Measurable (polS qm ε) := Measurable.indicator (by fun_prop) measurableSet_Ioo
  refine ⟨m1, m2, ?_⟩
  unfold polW
  exact (m1.comp measurable_fst).mul (Measurable.mul (by fun_prop) ((m2.comp (by fun_prop)).mul (by fun_prop)))

/-- **[P5.V.1.X7.8f]** The power of `σ` below its bounds. -/
theorem polS_bound (hq : 0 < qm) {ε : ℂ} (hε : |ε.re| ≤ 1 / 8) (σ : ℝ) :
    ‖polS qm ε σ‖ * Real.sqrt σ ≤ (Ioo (0 : ℝ) qm).indicator (fun σ => (1 + qm) * σ ^ (-(5 / 8) : ℝ)) σ := by
  obtain ⟨e1, e2⟩ := abs_le.1 hε
  unfold polS
  by_cases h : σ ∈ Ioo (0 : ℝ) qm
  swap
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero, zero_mul]
  rw [indicator_of_mem h, indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos h.1, Real.sqrt_eq_rpow, ← Real.rpow_add h.1]
  have e : (-ε - 1).re + 1 / 2 = (1 / 8 - ε.re) + -(5 / 8) := by simp; ring
  rw [e, Real.rpow_add h.1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h.1.le _)
  rcases le_total σ 1 with h1 | h1
  · exact (Real.rpow_le_one h.1.le h1 (by linarith)).trans (by linarith)
  · refine (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 1 / 8 - ε.re ≤ 1)).trans ?_
    rw [Real.rpow_one]; linarith [h.2]

/-- **[P5.V.1.X7.8g]** The integrable bounds are products. -/
theorem integrable_polB (hq : 0 < qm) (C : ℝ) {g : ℝ → ℝ} (hg : Integrable g (volume.restrict (Ioi (0 : ℝ)))) :
    Integrable (fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => C * (outDom x qm (9 / 8) v.1 * (ladBy v.2.1 * (g v.2.2.1 *
      ladBy (v.2.2.2 / Real.pi))))) polMu :=
  ((integrable_outDom hq (by norm_num)).mul_prod (integrable_ladBy.mul_prod (hg.mul_prod sin_pow_bound.1))).const_mul C

/-- **[P5.V.1.X7.8h]** A power of `σ` on `(0, q⁻)` is integrable. -/
theorem integrable_sigma (hq : 0 < qm) (c : ℝ) {a : ℝ} (ha : -1 < a) :
    Integrable ((Ioo (0 : ℝ) qm).indicator fun σ => c * σ ^ a) (volume.restrict (Ioi (0 : ℝ))) :=
  ((integrable_indicator_iff measurableSet_Ioo).2
    (((intervalIntegral.integrableOn_Ioo_rpow_iff hq).2 ha).const_mul _)).integrableOn

/-- **[P5.V.1.X7.8i]** At `σ = 0` the amplitude does not depend on `θ`. -/
theorem polA_zero_theta (p : LF.Momentum) (y θ : ℝ) : polA G n x qm p y 0 θ = polA G n x qm p y 0 0 := by
  unfold polA polPt; simp

/-- **[P5.V.1.X7.8j]** Outside the physical region at `σ = 0` the amplitude vanishes for all `σ ≥ 0`. -/
theorem polA_zero (hG : StruckDens G M L) {p : LF.Momentum} (hX : 0 < p.1 - x) (h : ¬ (p.1 < 1 ∧ polU x qm p 0 < 0)) {σ : ℝ}
    (hσ : 0 ≤ σ) (y θ : ℝ) : polA G n x qm p y σ θ = 0 := by
  unfold polA
  rw [polG_zero hG, zero_mul]
  rintro ⟨h1, h2⟩
  rw [polU_eq hX] at h2
  exact h ⟨h1, by linarith⟩

/-! ### Analyticity -/

/-- **[P5.V.1.X7.8k]** `Θ` is analytic at `0`, with `Θ(0) = π`. -/
theorem analyticAt_sinInt : AnalyticAt ℂ sinInt 0 ∧ sinInt 0 = Real.pi := by
  constructor
  · refine DominatedHolo.analyticAt (B := fun θ => ladBy (θ / Real.pi)) (r := 1 / 8) ⟨by norm_num, sin_pow_bound.1, fun ε _ =>
      (by fun_prop : Measurable fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε)).aestronglyMeasurable, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have h2 : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo hθ).ne'
      exact (((differentiable_const (-2 : ℂ)).mul differentiable_id).const_cpow (.inl h2)).differentiableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ ε hε
      exact sin_pow_bound.2 ε ((abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hε).le) θ hθ
  · unfold sinInt
    simp [Real.pi_pos.le]

/-- **[P5.V.1.X7.8l]** The weights are holomorphic in `ε`. -/
theorem polX_diff (p : LF.Momentum) : Differentiable ℂ fun ε => polX x ε p := by
  unfold polX
  split_ifs with h
  · exact (differentiable_id.neg.sub_const 1).const_cpow (.inl (by exact_mod_cast (by positivity : 2 * (p.1 - x) ≠ 0)))
  · exact differentiable_const _

/-- **[P5.V.1.X7.8u]** -/
theorem polS_diff (σ : ℝ) : Differentiable ℂ fun ε => polS qm ε σ := by
  unfold polS
  by_cases h : σ ∈ Ioo (0 : ℝ) qm
  · simp only [indicator_of_mem h]
    exact (differentiable_id.neg.sub_const 1).const_cpow (.inl (by exact_mod_cast h.1.ne'))
  · simp only [indicator_of_notMem h]
    exact differentiable_const _

/-- **[P5.V.1.X7.8v]** -/
theorem ypow_diff {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : Differentiable ℂ fun ε : ℂ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) :=
  differentiable_id.neg.const_cpow (.inl (by exact_mod_cast (mul_pos hy.1 (sub_pos.2 hy.2)).ne'))

/-- **[P5.V.1.X7.8m] `R` is analytic at `ε = 0`.** -/
theorem realRes_holo (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm) (hn : Continuous n) :
    ∃ B, DominatedHolo ((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))) (fun ε q => polX x ε q.1 *
      (((q.2 * (1 - q.2) : ℝ) : ℂ) ^ (-ε) * polA G n x qm q.1 q.2 0 0)) B (1 / 8) := by
  obtain ⟨C, hC, hb⟩ := polA_bound (x := x) (qm := qm) hG hL hx hq hn
  have hae : ∀ᵐ q : LF.Momentum × ℝ ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioo (0 : ℝ) 1))), q.2 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (p := fun y : ℝ => y ∈ Ioo (0 : ℝ) 1) (ae_restrict_mem measurableSet_Ioo)
  refine ⟨fun q => C * (outDom x qm (9 / 8) q.1 * ladBy q.2), by norm_num,
    ((integrable_outDom hq (by norm_num)).mul_prod integrable_ladBy).const_mul C, fun ε _ => ?_, ?_, ?_⟩
  · refine Measurable.aestronglyMeasurable (((measurable_polW (qm := qm) ε).1.comp measurable_fst).mul (Measurable.mul (by fun_prop) ?_))
    exact (measurable_polA (x := x) (qm := qm) hG hn).2.2.comp (f := fun q : LF.Momentum × ℝ => (q.1, (q.2, ((0 : ℝ), (0 : ℝ)))))
      (by fun_prop)
  · filter_upwards [hae] with q hy
    exact ((polX_diff q.1).mul ((ypow_diff hy).mul_const _)).differentiableOn
  · filter_upwards [hae] with q hy ε hε
    have hε' : |ε.re| ≤ 1 / 8 := (abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hε).le
    have h0 : 0 ≤ C * (outDom x qm (9 / 8) q.1 * ladBy q.2) := mul_nonneg hC (mul_nonneg (outDom_nonneg _ _) (ladBy_nonneg hy))
    by_cases hX : 0 < q.1.1 - x
    swap
    · unfold polX; rw [ite_eq_right hX, zero_mul, norm_zero]; exact h0
    by_cases h : q.1.1 < 1 ∧ polU x qm q.1 0 < 0
    swap
    · rw [polA_zero hG hX h le_rfl, mul_zero, mul_zero, norm_zero]; exact h0
    have hA := hb q.1 q.2 0 0 0 hX hy le_rfl
    rw [ofReal_zero, zero_mul, add_zero] at hA
    rw [norm_mul, norm_mul]
    calc _ ≤ outDom x qm (9 / 8) q.1 * (ladBy q.2 * C) := mul_le_mul (polX_bound hε' hX h.1 hx h.2)
          (mul_le_mul (norm_ypow_le (hε'.trans (by norm_num)) hy) hA (norm_nonneg _) (ladBy_nonneg hy)) (by positivity)
          (outDom_nonneg _ _)
      _ = _ := by ring

/-- **[P5.V.1.X7.8n] The rest is analytic at `ε = 0`.** -/
theorem realRest_holo (hG : StruckDens G M L) (hG' : QuadDens G L') (hL' : 0 ≤ L') (hx : 0 < x) (hq : 0 < qm)
    (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) :
    ∃ B, DominatedHolo polMu (fun ε v => polW x qm ε v * (polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 -
      polA G n x qm v.1 v.2.1 0 0)) B (1 / 8) := by
  obtain ⟨C, hC, hb⟩ := polA_sub hG hG' hL' hx hq hn
  have m1 := (measurable_polA (x := x) (qm := qm) hG hn.continuous).2.2
  refine ⟨fun v => C * (outDom x qm (9 / 8) v.1 * (ladBy v.2.1 * ((Ioo (0 : ℝ) qm).indicator (fun σ => (1 + qm) *
    σ ^ (-(5 / 8) : ℝ)) v.2.2.1 * ladBy (v.2.2.2 / Real.pi)))), by norm_num,
    integrable_polB hq C (integrable_sigma hq _ (by norm_num)), fun ε _ => ?_, ?_, ?_⟩
  · refine Measurable.aestronglyMeasurable ((measurable_polW ε).2.2.mul (m1.sub ?_))
    exact m1.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (v.1, (v.2.1, ((0 : ℝ), (0 : ℝ))))) (by fun_prop)
  · filter_upwards [polMu_ae] with v hv
    have h2 : ((Real.sin v.2.2.2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo hv.2.2).ne'
    unfold polW
    exact (((polX_diff v.1).mul ((ypow_diff hv.1).mul ((polS_diff v.2.2.1).mul
      (((differentiable_const (-2 : ℂ)).mul differentiable_id).const_cpow (.inl h2))))).mul_const _).differentiableOn
  · filter_upwards [polMu_ae] with v hv ε hε
    obtain ⟨hy, hσ, hθ⟩ := hv
    have hε' : |ε.re| ≤ 1 / 8 := (abs_re_le_norm ε).trans (mem_ball_zero_iff.1 hε).le
    have hθ' : v.2.2.2 / Real.pi ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
    have b0 : 0 ≤ (Ioo (0 : ℝ) qm).indicator (fun σ => (1 + qm) * σ ^ (-(5 / 8) : ℝ)) v.2.2.1 :=
      le_trans (by positivity) (polS_bound hq hε' v.2.2.1)
    have b1 := ladBy_nonneg hy
    have b2 := ladBy_nonneg hθ'
    have b3 := outDom_nonneg (x := x) (qm := qm) (9 / 8) v.1
    have h0 : 0 ≤ C * (outDom x qm (9 / 8) v.1 * (ladBy v.2.1 * ((Ioo (0 : ℝ) qm).indicator (fun σ => (1 + qm) *
        σ ^ (-(5 / 8) : ℝ)) v.2.2.1 * ladBy (v.2.2.2 / Real.pi)))) := by positivity
    by_cases hX : 0 < v.1.1 - x
    swap
    · unfold polW polX; rw [ite_eq_right hX, zero_mul, zero_mul, norm_zero]; exact h0
    by_cases h : v.1.1 < 1 ∧ polU x qm v.1 0 < 0
    swap
    · rw [polA_zero hG hX h le_rfl, polA_zero hG hX h hσ.le, sub_zero, mul_zero, norm_zero]; exact h0
    by_cases hq' : v.2.2.1 ∈ Ioo (0 : ℝ) qm
    swap
    · unfold polW polS; rw [indicator_of_notMem hq', zero_mul, mul_zero, mul_zero, zero_mul, norm_zero]; exact h0
    have hA := hb v.1 v.2.1 v.2.2.1 v.2.2.2 hX hy hσ.le hq'.2.le
    rw [polA_zero_theta] at hA
    unfold polW
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have c1 := polX_bound hε' hX h.1 hx h.2
    have c2 := norm_ypow_le (hε'.trans (by norm_num)) hy
    have c3 := sin_pow_bound.2 ε hε' _ hθ
    have c4 := polS_bound hq hε' v.2.2.1
    calc _ ≤ ‖polX x ε v.1‖ * (‖((v.2.1 * (1 - v.2.1) : ℝ) : ℂ) ^ (-ε)‖ * (‖polS qm ε v.2.2.1‖ *
          ‖((Real.sin v.2.2.2 : ℝ) : ℂ) ^ (-2 * ε)‖)) * (C * Real.sqrt v.2.2.1) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = C * (‖polX x ε v.1‖ * (‖((v.2.1 * (1 - v.2.1) : ℝ) : ℂ) ^ (-ε)‖ * ((‖polS qm ε v.2.2.1‖ * Real.sqrt v.2.2.1) *
          ‖((Real.sin v.2.2.2 : ℝ) : ℂ) ^ (-2 * ε)‖))) := by ring
      _ ≤ _ := by gcongr

/-! ### The pole -/

/-- **[P5.V.1.X7.8o]** The integral over `σ` at `Re ε < 0`. -/
theorem integral_polS (hq : 0 < qm) {ε : ℂ} (hε : ε.re < 0) :
    ∫ σ in Ioi (0 : ℝ), polS qm ε σ = -((qm : ℂ) ^ (-ε) / ε) := by
  have hε0 : ε ≠ 0 := fun e => by simp [e] at hε
  unfold polS
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hq.le, integral_cpow (.inl (by simp; linarith)), sub_add_cancel, ofReal_zero,
    zero_cpow (neg_ne_zero.2 hε0), sub_zero, div_neg]

/-- **[P5.V.1.X7.8p] The jet pole:** the integral of the amplitude at `s = 0` with the full weight factorizes. -/
theorem integral_pole (hq : 0 < qm) {ε : ℂ} (hε : ε.re < 0) :
    ∫ v, polW x qm ε v * polA G n x qm v.1 v.2.1 0 0 ∂polMu = -((qm : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G n x qm ε := by
  have h := (measurePreserving_prodAssoc (volume : Measure LF.Momentum) (volume.restrict (Ioo (0 : ℝ) 1))
    ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) Real.pi)))).integral_comp'
      (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 0 0)
  unfold polMu
  rw [← h]
  have e : ∀ z : (LF.Momentum × ℝ) × (ℝ × ℝ), polW x qm ε (MeasurableEquiv.prodAssoc z) *
      polA G n x qm (MeasurableEquiv.prodAssoc z).1 (MeasurableEquiv.prodAssoc z).2.1 0 0 =
      (polX x ε z.1.1 * (((z.1.2 * (1 - z.1.2) : ℝ) : ℂ) ^ (-ε) * polA G n x qm z.1.1 z.1.2 0 0)) *
        (polS qm ε z.2.1 * ((Real.sin z.2.2 : ℝ) : ℂ) ^ (-2 * ε)) := fun z => by
    change polW x qm ε (z.1.1, (z.1.2, z.2)) * polA G n x qm z.1.1 z.1.2 0 0 = _
    unfold polW; ring
  simp only [e]
  rw [integral_prod_mul (fun q : LF.Momentum × ℝ => polX x ε q.1 * (((q.2 * (1 - q.2) : ℝ) : ℂ) ^ (-ε) *
      polA G n x qm q.1 q.2 0 0)) (fun z : ℝ × ℝ => polS qm ε z.1 * ((Real.sin z.2 : ℝ) : ℂ) ^ (-2 * ε)),
    integral_prod_mul (fun σ : ℝ => polS qm ε σ) (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε)), integral_polS hq hε]
  unfold realRes sinInt
  ring

/-! ### The limit `η → 0` -/

/-- **[P5.V.1.X7.d28]** The integrand at `i0 = η` in the variables `p`, `y`, `σ`, `θ`. -/
noncomputable def polF (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (x qm η : ℝ) (ε : ℂ)
    (v : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℂ :=
  polW x qm ε v * ((((2 * (v.1.1 - x) * v.2.2.1 : ℝ) : ℂ) * (((2 * (v.1.1 - x) * v.2.2.1 : ℝ) : ℂ) - η * I)⁻¹) *
    (G v.1.1 (polU x qm v.1 v.2.2.1) v.1.2 * (((realS x qm (polPt x v.1 v.2.1 v.2.2.1 v.2.2.2) : ℂ) + η * I)⁻¹ *
      n (polPt x v.1 v.2.1 v.2.2.1 v.2.2.2))))

/-- **[P5.V.1.X7.8q]** The integral over `(p, y, r, w)` in the new variables. -/
theorem integral_genF_pol (hG : StruckDens G M L) (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) {η : ℝ} (hη : 0 < η) (ε : ℂ) :
    ∫ v, genF G (realKer x qm η n) x qm ε v ∂ladMu = ∫ v, polF G n x qm η ε v ∂polMu := by
  have hK := (contDiff_realKer (x := x) (qm := qm) hη hn).continuous.measurable
  have hF : Measurable fun q : LF.Momentum × (ℝ × (ℝ × ℝ)) => ((q.2.1 * (1 - q.2.1) : ℝ) : ℂ) ^ (-ε) *
      ((q.2.2.1 : ℂ) ^ (-2 * ε) * genH G (realKer x qm η n) x qm q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (measurable_genH hG hK))
  refine (integral_polPhi x hF).trans ?_
  have hS : MeasurableSet {v : LF.Momentum × (ℝ × (ℝ × ℝ)) | 0 < v.1.1 - x} := measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [polMu_ae] with v hv
  obtain ⟨hy, hσ, hθ⟩ := hv
  by_cases hX : 0 < v.1.1 - x
  swap
  · rw [indicator_of_notMem (by exact hX)]
    unfold polF polW polX
    rw [ite_eq_right hX, zero_mul, zero_mul]
  rw [indicator_of_mem (by exact hX)]
  obtain ⟨X, hXd⟩ : ∃ X, X = v.1.1 - x := ⟨_, rfl⟩
  have hX0 : 0 < X := by rwa [hXd]
  have hs : 0 < 2 * X * v.2.2.1 := by positivity
  have hsin := Real.sin_pos_of_mem_Ioo hθ
  have e0 : (Real.sqrt (2 * X * v.2.2.1) * Real.cos v.2.2.2) ^ 2 + (Real.sqrt (2 * X * v.2.2.1) * Real.sin v.2.2.2) ^ 2 =
      2 * X * v.2.2.1 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hs.le]
    linear_combination (2 * X * v.2.2.1) * Real.cos_sq_add_sin_sq v.2.2.2
  have eH : genH G (realKer x qm η n) x qm v.1 v.2.1 (Real.sqrt (2 * X * v.2.2.1) * Real.sin v.2.2.2)
      (Real.sqrt (2 * X * v.2.2.1) * Real.cos v.2.2.2) = G v.1.1 (polU x qm v.1 v.2.2.1) v.1.2 *
        realKer x qm η n (polPt x v.1 v.2.1 v.2.2.1 v.2.2.2) := by
    unfold genH polU polPt
    rw [e0, ← hXd]
  simp only [polPhi]
  rw [← hXd, eH]
  by_cases hq' : v.2.2.1 < qm
  swap
  · have hz : ¬ (v.1.1 < 1 ∧ polU x qm v.1 v.2.2.1 < 0) := by
      rintro ⟨-, h2⟩
      have h3 : 0 ≤ polU x qm v.1 0 + qm := by unfold polU; rw [sub_add_cancel]; exact div_nonneg (by positivity) (by linarith)
      rw [polU_eq hX] at h2
      linarith [not_lt.1 hq']
    unfold polF
    rw [polG_zero hG hz]
    simp
  have hpow : ((Real.sqrt (2 * X * v.2.2.1) * Real.sin v.2.2.2 : ℝ) : ℂ) ^ (-2 * ε) =
      ((2 * X : ℝ) : ℂ) ^ (-ε) * (v.2.2.1 : ℂ) ^ (-ε) * ((Real.sin v.2.2.2 : ℝ) : ℂ) ^ (-2 * ε) := by
    have hr0 : 0 < Real.sqrt (2 * X * v.2.2.1) := Real.sqrt_pos.2 hs
    rw [ofReal_mul (Real.sqrt _), mul_cpow_ofReal_nonneg hr0.le hsin.le]
    congr 1
    have h2 : (Real.sqrt (2 * X * v.2.2.1) : ℂ) ^ (-2 * ε) = ((2 * X * v.2.2.1 : ℝ) : ℂ) ^ (-ε) := by
      conv_rhs => rw [← Real.mul_self_sqrt hs.le]
      rw [ofReal_mul, mul_cpow_ofReal_nonneg hr0.le hr0.le, ← cpow_add _ _ (by exact_mod_cast hr0.ne')]
      congr 1; ring
    rw [h2, ofReal_mul (2 * X), mul_cpow_ofReal_nonneg (by positivity) hσ.le]
  have h2X : ((2 * X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * X ≠ 0)
  have hσc : (v.2.2.1 : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have p1 : ((2 * X : ℝ) : ℂ) ^ (-ε) = ((2 * X : ℝ) : ℂ) ^ (-ε - 1) * ((2 * X : ℝ) : ℂ) := by
    rw [cpow_sub _ _ h2X, cpow_one, div_mul_cancel₀ _ h2X]
  have p2 : (v.2.2.1 : ℂ) ^ (-ε) = (v.2.2.1 : ℂ) ^ (-ε - 1) * (v.2.2.1 : ℂ) := by
    rw [cpow_sub _ _ hσc, cpow_one, div_mul_cancel₀ _ hσc]
  have h5 : (polPt x v.1 v.2.1 v.2.2.1 v.2.2.2).2.2.2.2 = 2 * X * v.2.2.1 := by rw [hXd]; rfl
  unfold polF polW polX polS
  rw [ite_eq_left hX, indicator_of_mem (⟨hσ, hq'⟩ : v.2.2.1 ∈ Ioo (0 : ℝ) qm), hpow, p1, p2, realKer, h5, ← hXd,
    ofReal_mul (2 * X) v.2.2.1]
  ring

/-- **[P5.V.1.X7.8r]** The regulated propagator of the struck line below its value at `η = 0`. -/
theorem jet_reg {s : ℝ} (hs : 0 < s) : (∀ η : ℝ, ‖(s : ℂ) * ((s : ℂ) - η * I)⁻¹‖ ≤ 1) ∧
    Tendsto (fun η : ℝ => (s : ℂ) * ((s : ℂ) - η * I)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  constructor
  · intro η
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (reg_inv_bound s η hs.ne').2 (abs_nonneg _)).trans ?_
    rw [mul_inv_cancel₀ (abs_pos.2 hs.ne').ne']
  · have := (tendsto_reg_inv hs.ne').2.const_mul (s : ℂ)
    rwa [mul_inv_cancel₀ hsc] at this

/-- **[P5.V.1.X7.8] The limit `η → 0⁺` of the real cut** at `-1/8 ≤ Re ε < 0`: the jet pole `-1/ε` times explicit analytic functions,
plus the analytic rest. -/
theorem tendsto_real (hG : StruckDens G M L) (hL : 0 ≤ L) (hx : 0 < x) (hq : 0 < qm)
    (hn : ContDiff ℝ (↑(⊤ : ℕ∞)) n) {ε : ℂ} (hε : ε.re < 0) (hε' : |ε.re| < 1 / 8) :
    Tendsto (fun η : ℝ => ∫ v, genF G (realKer x qm η n) x qm ε v ∂ladMu) (𝓝[>] 0)
      (𝓝 (-((qm : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G n x qm ε + realRest G n x qm ε)) := by
  obtain ⟨C, hC, hb⟩ := polA_bound (x := x) (qm := qm) hG hL hx hq hn.continuous
  obtain ⟨m1, m2, m3⟩ := measurable_polA (x := x) (qm := qm) hG hn.continuous
  obtain ⟨w1, w2, w3⟩ := measurable_polW (x := x) (qm := qm) ε
  have hmS : Measurable fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => realS x qm (polPt x v.1 v.2.1 v.2.2.1 v.2.2.2) :=
    (contDiff_realS (x := x) (qm := qm)).continuous.measurable.comp m2
  -- the common bound
  let B : LF.Momentum × (ℝ × (ℝ × ℝ)) → ℝ := fun v => C * (outDom x qm (9 / 8) v.1 * (ladBy v.2.1 *
    ((Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 * ladBy (v.2.2.2 / Real.pi))))
  have hB : Integrable B polMu := integrable_polB hq C (integrable_sigma hq 1 (by linarith))
  have hW : ∀ v : LF.Momentum × (ℝ × (ℝ × ℝ)), v.2.1 ∈ Ioo (0 : ℝ) 1 → 0 < v.2.2.1 → v.2.2.2 ∈ Ioo (0 : ℝ) Real.pi → ∀ z : ℂ,
      (0 < v.1.1 - x → ‖z‖ ≤ C) → (0 < v.1.1 - x → ¬ (v.1.1 < 1 ∧ polU x qm v.1 0 < 0) → z = 0) → ‖polW x qm ε v * z‖ ≤ B v := by
    intro v hy hσ hθ z hz hz0
    have hθ' : v.2.2.2 / Real.pi ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hθ.1 Real.pi_pos, (div_lt_one Real.pi_pos).2 hθ.2⟩
    have c4 : ‖polS qm ε v.2.2.1‖ = (Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 := by
      unfold polS
      by_cases h : v.2.2.1 ∈ Ioo (0 : ℝ) qm
      · rw [indicator_of_mem h, indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos h.1, one_mul]; simp
      · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero]
    have b1 := ladBy_nonneg hy
    have b2 := ladBy_nonneg hθ'
    have b3 := outDom_nonneg (x := x) (qm := qm) (9 / 8) v.1
    have b0 : 0 ≤ (Ioo (0 : ℝ) qm).indicator (fun σ => 1 * σ ^ (-ε.re - 1)) v.2.2.1 := c4 ▸ norm_nonneg _
    have h0 : 0 ≤ B v := by simp only [B]; positivity
    by_cases hX : 0 < v.1.1 - x
    swap
    · unfold polW polX; rw [ite_eq_right hX, zero_mul, zero_mul, norm_zero]; exact h0
    by_cases h : v.1.1 < 1 ∧ polU x qm v.1 0 < 0
    swap
    · rw [hz0 hX h, mul_zero, norm_zero]; exact h0
    unfold polW
    rw [norm_mul, norm_mul, norm_mul, norm_mul, c4, mul_comm]
    exact mul_le_mul (hz hX) (mul_le_mul (polX_bound hε'.le hX h.1 hx h.2) (mul_le_mul (norm_ypow_le (hε'.le.trans (by norm_num)) hy)
      (mul_le_mul_of_nonneg_left (sin_pow_bound.2 ε hε'.le _ hθ) b0) (by positivity) b1) (by positivity) b3) (by positivity) hC
  -- the limit
  have hlim : Tendsto (fun η : ℝ => ∫ v, polF G n x qm η ε v ∂polMu) (𝓝[>] 0)
      (𝓝 (∫ v, polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 ∂polMu)) := by
    refine tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall fun η => ?_)
      (Eventually.of_forall fun η => ?_) hB ?_
    · refine Measurable.aestronglyMeasurable (w3.mul (Measurable.mul (by fun_prop) (m1.mul (Measurable.mul ?_
        (hn.continuous.measurable.comp m2)))))
      exact ((measurable_ofReal.comp hmS).add_const _).inv
    · filter_upwards [polMu_ae] with v hv
      obtain ⟨hy, hσ, hθ⟩ := hv
      refine hW v hy hσ hθ _ (fun hX => ?_) (fun hX h => ?_)
      · rw [norm_mul]
        exact (mul_le_mul ((jet_reg (by positivity)).1 η) (hb v.1 v.2.1 v.2.2.1 v.2.2.2 η hX hy hσ.le) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul C)
      · rw [polG_zero hG, zero_mul, mul_zero]
        rintro ⟨h1, h2⟩
        rw [polU_eq hX] at h2
        exact h ⟨h1, by linarith⟩
    · filter_upwards [polMu_ae] with v hv
      obtain ⟨hy, hσ, hθ⟩ := hv
      unfold polF
      by_cases hX : 0 < v.1.1 - x
      swap
      · have hz : polW x qm ε v = 0 := by unfold polW polX; rw [ite_eq_right hX, zero_mul]
        simp only [hz, zero_mul]; exact tendsto_const_nhds
      refine Tendsto.const_mul _ ?_
      unfold polA
      by_cases h : v.1.1 < 1 ∧ polU x qm v.1 v.2.2.1 < 0
      swap
      · rw [polG_zero hG h]; simp only [zero_mul, mul_zero]; exact tendsto_const_nhds
      obtain ⟨-, -, n3⟩ := polPt_mem hx hq hX h.1 hy hσ.le v.2.2.2 h.2
      have t1 := (jet_reg (by positivity : 0 < 2 * (v.1.1 - x) * v.2.2.1)).2
      have t2 := ((tendsto_reg_inv n3).1.mul_const (n (polPt x v.1 v.2.1 v.2.2.1 v.2.2.2))).const_mul
        (G v.1.1 (polU x qm v.1 v.2.2.1) v.1.2)
      simpa only [one_mul] using t1.mul t2
  -- the split
  have hA0 : ∀ v : LF.Momentum × (ℝ × (ℝ × ℝ)), v.2.1 ∈ Ioo (0 : ℝ) 1 → 0 < v.2.2.1 → 0 < v.1.1 - x → ∀ σ θ, 0 ≤ σ →
      ‖polA G n x qm v.1 v.2.1 σ θ‖ ≤ C := fun v hy _ hX σ θ hσ => by
    have := hb v.1 v.2.1 σ θ 0 hX hy hσ
    rwa [ofReal_zero, zero_mul, add_zero] at this
  have i1 : Integrable (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2) polMu := by
    refine hB.mono' (w3.mul m3).aestronglyMeasurable ?_
    filter_upwards [polMu_ae] with v hv
    exact hW v hv.1 hv.2.1 hv.2.2 _ (fun hX => hA0 v hv.1 hv.2.1 hX _ _ hv.2.1.le) (fun hX h => polA_zero hG hX h hv.2.1.le _ _)
  have i2 : Integrable (fun v => polW x qm ε v * polA G n x qm v.1 v.2.1 0 0) polMu := by
    refine hB.mono' (w3.mul (m3.comp (f := fun v : LF.Momentum × (ℝ × (ℝ × ℝ)) => (v.1, (v.2.1, ((0 : ℝ), (0 : ℝ)))))
      (by fun_prop))).aestronglyMeasurable ?_
    filter_upwards [polMu_ae] with v hv
    exact hW v hv.1 hv.2.1 hv.2.2 _ (fun hX => hA0 v hv.1 hv.2.1 hX _ _ le_rfl) (fun hX h => polA_zero hG hX h le_rfl _ _)
  have hsplit : ∫ v, polW x qm ε v * polA G n x qm v.1 v.2.1 v.2.2.1 v.2.2.2 ∂polMu =
      -((qm : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G n x qm ε + realRest G n x qm ε := by
    rw [← integral_pole hq hε, realRest, ← integral_add i2]
    · exact integral_congr_ae (Eventually.of_forall fun v => by ring)
    · exact (i1.sub i2).congr (Eventually.of_forall fun v => by simp only [Pi.sub_apply]; ring)
  rw [← hsplit]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (integral_genF_pol hG hn hη ε).symm

end DISFact.NonVac
