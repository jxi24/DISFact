import DISFact.Assembly.NonVacuityStruckInner
import DISFact.Assembly.WitnessStruckEdgeInt
import Mathlib.Analysis.MellinTransform

/-!
# [P5.V.1.S1] The integral over the target leg, the limit `η → 0⁺` and the continuation in `ε`

`outH p K` is the integrand over the target leg `p = (k⁺, k_T)` at virtuality `K`, with `k⁻ = (K + k_T²)/(2X) - q⁻` and
`X = k⁺ - x`. `outPsi K = ∫ outH p K dp` is bounded, `0` for large `K`, and `outPsi K - outPsi 0 = O(K^{1/2})`. So the
`η → 0⁺` limit for `Re ε < 0` is the Mellin integral `∫ K^{-1-ε} outPsi(K) dK`, with one simple pole at `ε = 0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Asymptotics

/-- **[P5.V.1.S1.d16] Conditions on the target density** `G k⁺ k⁻ k_T` (`P⁺ = 1`): bounded, Lipschitz in `k⁻`, `0` for
`k⁺ ≥ 1` and for `k⁻ ≥ 0`, and [P5.V.1.S1.d3] at every `(k⁺, k_T)`. -/
structure StruckDens (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (M L : ℝ) : Prop where
  meas : Measurable fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => G q.1 q.2.1 q.2.2
  bdd : ∀ kp u v, ‖G kp u v‖ ≤ M
  lip : ∀ kp u u' v, ‖G kp u v - G kp u' v‖ ≤ L * |u - u'|
  edge : ∀ kp u v, 1 ≤ kp → G kp u v = 0
  minus : ∀ kp u v, 0 ≤ u → G kp u v = 0
  slice : ∀ kp v, SliceReg fun u => G kp u v

/-- **[P5.V.1.S1.d17]** The integrand over the target leg at virtuality `K`. -/
noncomputable def outH (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x qm : ℝ) (α β : ℂ) (p : LF.Momentum) (K : ℝ) : ℂ :=
  if 0 < p.1 - x then ((p.1 - x)⁻¹ : ℝ) * (G p.1 ((K + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) - qm) p.2 *
    (α * ((K + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) : ℝ) + β * (p.1 - x : ℝ))) else 0

/-- **[P5.V.1.S1.d18]** The integral over the target leg at virtuality `K`. -/
noncomputable def outPsi (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x qm : ℝ) (α β : ℂ) (K : ℝ) : ℂ :=
  ∫ p : LF.Momentum, outH G x qm α β p K

/-- **[P5.V.1.S1.d19]** The region of the target leg: `0 < X < 1 - x`, `k_T² < 2 X q⁻`, with weight `X^{-s}`. -/
noncomputable def outDom (x qm s : ℝ) (p : LF.Momentum) : ℝ :=
  if (0 < p.1 - x ∧ p.1 < 1) ∧ ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm then (p.1 - x) ^ (-s) else 0

/-- **[P5.V.1.S1.g1]** The weight is measurable. -/
theorem measurable_outDom (x qm s : ℝ) : Measurable (outDom x qm s) := by
  unfold outDom
  have h1 : MeasurableSet {p : LF.Momentum | 0 < p.1 - x} := measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {p : LF.Momentum | p.1 < 1} := measurableSet_lt (by fun_prop) measurable_const
  have h3 : MeasurableSet {p : LF.Momentum | ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  exact Measurable.ite ((h1.inter h2).inter h3) (by fun_prop) measurable_const

/-- **[P5.V.1.S1.g2] The weight is integrable for `s < 2`**: the `k_T` area is `∝ X`. -/
theorem integrable_outDom {x qm s : ℝ} (hqm : 0 < qm) (hs : s < 2) : Integrable (outDom x qm s) := by
  have hm := (measurable_outDom x qm s).aestronglyMeasurable (μ := (volume : Measure ℝ).prod
    (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  have hv : ∀ R : ℝ, 0 ≤ R → volume.real {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < R} = Real.pi * R := by
    intro R hR
    have e : {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < R} = Metric.ball 0 (Real.sqrt R) := by
      ext v
      rw [mem_ball_zero_iff, mem_ofPred_eq, Real.lt_sqrt (norm_nonneg _)]
    rw [e, Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hR]
    simp [mul_comm, Real.pi_pos.le]
  have hfin : ∀ R : ℝ, volume {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < R} < ⊤ := by
    intro R
    have hs : {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < R} ⊆ Metric.closedBall 0 (|R| + 1) := by
      intro v hv
      have hv' : ‖v‖ ^ 2 < R := hv
      rw [mem_closedBall_zero_iff]
      nlinarith [le_abs_self R, norm_nonneg v, abs_nonneg R]
    exact lt_of_le_of_lt (measure_mono hs) measure_closedBall_lt_top
  have hsl : ∀ kp : ℝ, (fun v => outDom x qm s (kp, v)) =
      {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < 2 * (kp - x) * qm}.indicator
        fun _ => (Ioo x 1).indicator (fun kp => (kp - x) ^ (-s)) kp := by
    intro kp
    funext v
    by_cases h1 : ‖v‖ ^ 2 < 2 * (kp - x) * qm <;> by_cases h2 : 0 < kp - x ∧ kp < 1
    · simp [outDom, h1, h2, indicator, sub_pos.1 h2.1]
    · have h2' : ¬ (x < kp ∧ kp < 1) := fun h => h2 ⟨sub_pos.2 h.1, h.2⟩
      simp only [outDom, h1, h2, and_true, ite_false, indicator, mem_ofPred_eq, ite_true, mem_Ioo, h2']
    · simp [outDom, h1, indicator]
    · simp [outDom, h1, indicator]
  have hms : ∀ R : ℝ, MeasurableSet {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < R} := fun R =>
    measurableSet_lt (by fun_prop) measurable_const
  refine (integrable_prod_iff hm).2 ⟨Eventually.of_forall fun kp => ?_, ?_⟩
  · rw [hsl]
    exact (integrable_indicator_iff (hms _)).2 (integrableOn_const (hfin _).ne)
  · have e : (fun kp : ℝ => ∫ v, ‖outDom x qm s (kp, v)‖) =
        (Ioo x 1).indicator fun kp => 2 * Real.pi * qm * (kp - x) ^ (1 - s) := by
      funext kp
      have e1 : (fun v => ‖outDom x qm s (kp, v)‖) =
          {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < 2 * (kp - x) * qm}.indicator
            fun _ => ‖(Ioo x 1).indicator (fun kp => (kp - x) ^ (-s)) kp‖ := by
        funext v
        rw [show outDom x qm s (kp, v) = _ from congrFun (hsl kp) v, norm_indicator_eq_indicator_norm]
      rw [e1, integral_indicator (hms _), setIntegral_const]
      by_cases h : kp ∈ Ioo x 1
      · have hX : 0 < kp - x := sub_pos.2 h.1
        rw [indicator_of_mem h, indicator_of_mem h, hv _ (by positivity), smul_eq_mul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hX _), show (1 - s) = 1 + -s by ring, Real.rpow_add hX, Real.rpow_one]
        ring
      · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero, smul_zero]
    rw [e, integrable_indicator_iff measurableSet_Ioo]
    refine Integrable.const_mul ?_ _
    rcases le_or_gt 1 x with hx | hx
    · rw [Ioo_eq_empty (not_lt.2 hx)]; simp
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (1 - s)) volume 0 (1 - x) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 := h1.comp_sub_right x
    rw [zero_add, sub_add_cancel] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).1 h2

section Psi

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L x qm : ℝ} {α β : ℂ}

/-- **[P5.V.1.S1.g3]** The integrand is jointly measurable. -/
theorem measurable_outH (hG : StruckDens G M L) (x qm : ℝ) (α β : ℂ) :
    Measurable fun q : LF.Momentum × ℝ => outH G x qm α β q.1 q.2 := by
  unfold outH
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const
  have h1 : Measurable fun q : LF.Momentum × ℝ =>
      G q.1.1 ((q.2 + ‖q.1.2‖ ^ 2) / (2 * (q.1.1 - x)) - qm) q.1.2 :=
    hG.meas.comp (f := fun q : LF.Momentum × ℝ => (q.1.1, (q.2 + ‖q.1.2‖ ^ 2) / (2 * (q.1.1 - x)) - qm, q.1.2))
      (by fun_prop)
  exact (measurable_ofReal.comp (by fun_prop)).mul (h1.mul (((measurable_ofReal.comp (by fun_prop)).const_mul α).add
    ((measurable_ofReal.comp (by fun_prop)).const_mul β)))

/-- **[P5.V.1.S1.g4]** Outside the region the integrand is `0`, `K ≥ 0`. -/
theorem outH_zero (hG : StruckDens G M L) {p : LF.Momentum} {K : ℝ} (_hK : 0 ≤ K)
    (h : ¬ ((0 < p.1 - x ∧ p.1 < 1) ∧ K + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm)) : outH G x qm α β p K = 0 := by
  unfold outH
  split_ifs with h0
  · by_cases h1 : p.1 < 1
    · have h2 : 2 * (p.1 - x) * qm ≤ K + ‖p.2‖ ^ 2 := not_lt.1 fun h3 => h ⟨⟨h0, h1⟩, h3⟩
      rw [hG.minus _ _ _ (sub_nonneg.2 ((le_div_iff₀ (by positivity)).2 (by linarith)))]
      simp
    · rw [hG.edge _ _ _ (not_lt.1 h1)]; simp
  · rfl

/-- **[P5.V.1.S1.g5]** The bound of the integrand. -/
theorem norm_outH_le (hG : StruckDens G M L) (hqm : 0 < qm) {K : ℝ} (hK : 0 ≤ K) (p : LF.Momentum) :
    ‖outH G x qm α β p K‖ ≤ M * (‖α‖ * qm + ‖β‖ * |1 - x|) * outDom x qm 1 p := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hG.bdd 0 0 0)
  have h00 : 0 ≤ outDom x qm 1 p := by
    unfold outDom; split_ifs with h
    · exact Real.rpow_nonneg h.1.1.le _
    · exact le_rfl
  by_cases h : (0 < p.1 - x ∧ p.1 < 1) ∧ K + ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm
  · obtain ⟨⟨h0, h1⟩, h2⟩ := h
    have hd : outDom x qm 1 p = (p.1 - x)⁻¹ := by
      unfold outDom; rw [ite_eq_left ⟨⟨h0, h1⟩, by linarith⟩, Real.rpow_neg_one]
    have hu0 : 0 ≤ (K + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) := by positivity
    have hu : (K + ‖p.2‖ ^ 2) / (2 * (p.1 - x)) ≤ qm := (div_le_iff₀ (by positivity)).2 (by linarith)
    unfold outH
    rw [ite_eq_left h0, hd, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), mul_comm]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (hG.bdd _ _ _) ?_ (norm_nonneg _) hM) (inv_pos.2 h0).le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h0]
      exact mul_le_mul_of_nonneg_left ((by linarith : p.1 - x ≤ 1 - x).trans (le_abs_self _)) (norm_nonneg _)
  · rw [outH_zero hG hK h, norm_zero]
    positivity

/-- **[P5.V.1.S1.g6]** The Hölder bound in `K` at `0`. -/
theorem norm_outH_sub_le (hG : StruckDens G M L) (hL : 0 ≤ L) (hqm : 0 < qm) : ∃ C, 0 ≤ C ∧ ∀ K, 0 < K → ∀ p : LF.Momentum,
    ‖outH G x qm α β p K - outH G x qm α β p 0‖ ≤ C * K ^ (1 / 2 : ℝ) * outDom x qm (3 / 2) p := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hG.bdd 0 0 0)
  set C₁ := M * (‖α‖ * qm + ‖β‖ * |1 - x|) with hC₁
  set C₂ := M * ‖α‖ + L * (‖α‖ * qm + ‖β‖ * |1 - x|) with hC₂
  have h1 : 0 ≤ C₁ := by positivity
  have h2 : 0 ≤ C₂ := by positivity
  refine ⟨2 * C₁ + C₂, by positivity, fun K hK p => ?_⟩
  by_cases h : (0 < p.1 - x ∧ p.1 < 1) ∧ ‖p.2‖ ^ 2 < 2 * (p.1 - x) * qm
  swap
  · have hd : outDom x qm (3 / 2) p = 0 := by unfold outDom; exact ite_eq_right h
    rw [outH_zero hG hK.le fun h' => h ⟨h'.1, by linarith [h'.2]⟩, outH_zero hG le_rfl fun h' => h ⟨h'.1, by
      linarith [h'.2]⟩, hd]
    simp
  have h' := h
  obtain ⟨⟨h0, h3⟩, h4⟩ := h
  have hd1 : outDom x qm 1 p = (p.1 - x)⁻¹ := by unfold outDom; rw [ite_eq_left h', Real.rpow_neg_one]
  have hd : outDom x qm (3 / 2) p = (p.1 - x)⁻¹ * (p.1 - x) ^ (-(1 / 2) : ℝ) := by
    unfold outDom
    rw [ite_eq_left h', ← Real.rpow_neg_one, ← Real.rpow_add h0]; norm_num
  obtain ⟨X, hX⟩ : ∃ X, X = p.1 - x := ⟨_, rfl⟩
  rw [← hX] at hd1 hd h0 h4
  have hXw : X ≤ |1 - x| := (by rw [hX]; linarith : X ≤ 1 - x).trans (le_abs_self _)
  -- trivial bound
  have b1 : ‖outH G x qm α β p K - outH G x qm α β p 0‖ ≤ X⁻¹ * (2 * C₁) := by
    have e1 := norm_outH_le (x := x) (α := α) (β := β) hG hqm hK.le p
    have e2 := norm_outH_le (x := x) (α := α) (β := β) hG hqm le_rfl p
    rw [hd1] at e1 e2
    refine (norm_sub_le _ _).trans ((add_le_add e1 e2).trans_eq ?_)
    ring
  -- Lipschitz bound
  have b2 : ‖outH G x qm α β p K - outH G x qm α β p 0‖ ≤ X⁻¹ * (C₂ * (K / X)) := by
    unfold outH
    rw [← hX, ite_eq_left h0, ite_eq_left h0, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h0).le
    set u := (K + ‖p.2‖ ^ 2) / (2 * X) with hu
    set u₀ := (0 + ‖p.2‖ ^ 2) / (2 * X) with hu₀
    have hd' : u - u₀ = K / (2 * X) := by rw [hu, hu₀]; ring
    have hdp : 0 ≤ K / (2 * X) := by positivity
    have hu0 : 0 ≤ u₀ := by positivity
    have hu1 : u₀ ≤ qm := (div_le_iff₀ (by positivity)).2 (by linarith)
    have e : G p.1 (u - qm) p.2 * (α * (u : ℝ) + β * (X : ℝ)) - G p.1 (u₀ - qm) p.2 * (α * (u₀ : ℝ) + β * (X : ℝ)) =
        G p.1 (u - qm) p.2 * (α * ((u - u₀ : ℝ) : ℂ)) +
          (G p.1 (u - qm) p.2 - G p.1 (u₀ - qm) p.2) * (α * (u₀ : ℝ) + β * (X : ℝ)) := by
      push_cast; ring
    rw [e]
    have l1 := hG.lip p.1 (u - qm) (u₀ - qm) p.2
    rw [sub_sub_sub_cancel_right, hd', abs_of_nonneg hdp] at l1
    have l2 : ‖α * (u₀ : ℝ) + β * (X : ℝ)‖ ≤ ‖α‖ * qm + ‖β‖ * |1 - x| := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
        exact mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)
      · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos h0]
        exact mul_le_mul_of_nonneg_left hXw (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, hd', abs_of_nonneg hdp]
    have l3 := mul_le_mul_of_nonneg_right (hG.bdd p.1 (u - qm) p.2) (mul_nonneg (norm_nonneg α) hdp)
    have l4 := mul_le_mul l1 l2 (norm_nonneg _) (mul_nonneg hL hdp)
    have l5 : K / (2 * X) ≤ K / X := div_le_div_of_nonneg_left hK.le h0 (by linarith)
    calc _ ≤ M * (‖α‖ * (K / (2 * X))) + L * (K / (2 * X)) * (‖α‖ * qm + ‖β‖ * |1 - x|) := add_le_add l3 l4
      _ = C₂ * (K / (2 * X)) := by rw [hC₂]; ring
      _ ≤ C₂ * (K / X) := mul_le_mul_of_nonneg_left l5 h2
  have hr : K ^ (1 / 2 : ℝ) * X ^ (-(1 / 2) : ℝ) = (K / X) ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow hK.le h0.le, Real.rpow_neg h0.le, ← div_eq_mul_inv]
  have hgoal : (2 * C₁ + C₂) * K ^ (1 / 2 : ℝ) * outDom x qm (3 / 2) p = X⁻¹ * ((2 * C₁ + C₂) * (K / X) ^ (1 / 2 : ℝ)) := by
    rw [hd, ← hr]; ring
  rw [hgoal]
  have hT : 0 < K / X := by positivity
  rcases le_total (K / X) 1 with h5 | h5
  · refine b2.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h0).le)
    have : K / X ≤ (K / X) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (K / X)]
      exact Real.rpow_le_rpow_of_exponent_ge hT h5 (by norm_num)
    exact mul_le_mul (by linarith) this hT.le (by positivity)
  · refine b1.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 h0).le)
    have : 1 ≤ (K / X) ^ (1 / 2 : ℝ) := Real.one_le_rpow h5 (by norm_num)
    nlinarith

/-- **[P5.V.1.S1.g7]** The integrand over the target leg is integrable, `K ≥ 0`. -/
theorem integrable_outH (hG : StruckDens G M L) (hqm : 0 < qm) {K : ℝ} (hK : 0 ≤ K) :
    Integrable fun p => outH G x qm α β p K :=
  ((integrable_outDom hqm (by norm_num)).const_mul _).mono'
    (((measurable_outH hG x qm α β).comp (f := fun p : LF.Momentum => (p, K)) (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall (norm_outH_le hG hqm hK))

/-- **[P5.V.1.S1.g8] Properties of the virtuality density:** measurable, bounded, bounded support, Hölder at `0`. -/
theorem outPsi_props (hG : StruckDens G M L) (hL : 0 ≤ L) (hqm : 0 < qm) :
    AEStronglyMeasurable (outPsi G x qm α β) ∧ (∃ C, ∀ K, 0 ≤ K → ‖outPsi G x qm α β K‖ ≤ C) ∧
      (∀ K, 2 * |1 - x| * qm ≤ K → outPsi G x qm α β K = 0) ∧
      ∃ C, 0 ≤ C ∧ ∀ K, 0 < K → ‖outPsi G x qm α β K - outPsi G x qm α β 0‖ ≤ C * K ^ (1 / 2 : ℝ) := by
  refine ⟨?_, ⟨_, fun K hK => norm_integral_le_of_norm_le ((integrable_outDom hqm (by norm_num)).const_mul _)
    (Eventually.of_forall (norm_outH_le hG hqm hK))⟩, fun K hK => ?_, ?_⟩
  · have h := (measurable_outH hG x qm α β).comp (measurable_swap (α := ℝ) (β := LF.Momentum))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure LF.Momentum))).aestronglyMeasurable
  · unfold outPsi
    refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
    refine outH_zero hG (le_trans (by positivity) hK) fun h => ?_
    have h1 : p.1 - x ≤ |1 - x| := (by linarith [h.1.2] : p.1 - x ≤ 1 - x).trans (le_abs_self _)
    nlinarith [h.2, sq_nonneg ‖p.2‖]
  · obtain ⟨C, hC, h⟩ := norm_outH_sub_le (x := x) (α := α) (β := β) hG hL hqm
    refine ⟨C * ∫ p, outDom x qm (3 / 2) p, mul_nonneg hC (integral_nonneg fun p => ?_), fun K hK => ?_⟩
    · unfold outDom; dsimp only [Pi.zero_apply]; split_ifs with h
      · exact Real.rpow_nonneg h.1.1.le _
      · exact le_rfl
    · unfold outPsi
      rw [← integral_sub (integrable_outH hG hqm hK.le) (integrable_outH hG hqm le_rfl)]
      refine (norm_integral_le_of_norm_le ((integrable_outDom hqm (by norm_num)).const_mul _)
        (Eventually.of_forall (h K hK))).trans_eq ?_
      rw [integral_const_mul]; ring

end Psi

end DISFact.NonVac
