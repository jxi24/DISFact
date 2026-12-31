import DISFact.Assembly.NonVacuityStruckOuter

/-!
# [P5.V.1.S1] The limit `η → 0⁺` and the meromorphic continuation of the virtuality integral
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory Asymptotics

/-- **[P5.V.1.S1.g9]** `∫₀ᴮ K^{-ε-1} dK = -B^{-ε}/ε` for `Re ε < 0`. -/
theorem integral_cpow_Ioo {B : ℝ} (hB : 0 < B) {ε : ℂ} (hε : ε.re < 0) :
    IntegrableOn (fun K : ℝ => (K : ℂ) ^ (-ε - 1)) (Ioo 0 B) ∧
      ∫ K in Ioo (0 : ℝ) B, (K : ℂ) ^ (-ε - 1) = -((B : ℂ) ^ (-ε) / ε) := by
  have h0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hr : -1 < (-ε - 1).re := by simp; linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).1 (intervalIntegral.intervalIntegrable_cpow' hr), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le, integral_cpow (.inl hr), sub_add_cancel,
    ofReal_zero, zero_cpow (neg_ne_zero.2 h0), sub_zero, div_neg]

/-- **[P5.V.1.S1.g10] Continuation:** for a bounded `F` with `F = 0` beyond `B` and `F(K) - F(0) = O(K^{1/2})`, the Mellin
integral at `-ε` is `-F(0) B^{-ε}/ε` plus a function that is analytic for `Re ε < 1/2`. -/
theorem mellin_pole {F : ℝ → ℂ} (hm : AEStronglyMeasurable F) {B C C' : ℝ} (hB : 0 < B) (hb : ∀ K, 0 ≤ K → ‖F K‖ ≤ C)
    (hz : ∀ K, B ≤ K → F K = 0) (hh : ∀ K, 0 < K → ‖F K - F 0‖ ≤ C' * K ^ (1 / 2 : ℝ)) :
    ∃ H : ℂ → ℂ, (∀ ε : ℂ, ε.re < 1 / 2 → AnalyticAt ℂ H ε) ∧
      ∀ ε : ℂ, ε.re < 0 → MellinConvergent F (-ε) ∧ mellin F (-ε) = -(F 0 * (B : ℂ) ^ (-ε) / ε) + H ε := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 le_rfl)
  set F₁ : ℝ → ℂ := fun K => F K - (Ioo 0 B).indicator (fun _ => F 0) K with hF₁
  have hm₁ : AEStronglyMeasurable F₁ := hm.sub (aestronglyMeasurable_const.indicator measurableSet_Ioo)
  have hz₁ : ∀ K, B ≤ K → F₁ K = 0 := fun K hK => by
    simp only [hF₁]; rw [hz K hK, indicator_of_notMem fun h : K ∈ Ioo 0 B => (not_lt.2 hK) h.2, sub_zero]
  have hi₁ : IntegrableOn F₁ (Ioi 0) := by
    have h1 : IntegrableOn ((Ioo (0 : ℝ) B).indicator fun _ => 2 * C) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).integrableOn
    refine Integrable.mono' h1 hm₁.restrict ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun K hK => ?_))
    have hK0 : (0 : ℝ) < K := hK
    by_cases h : K < B
    · rw [indicator_of_mem (show K ∈ Ioo 0 B from ⟨hK0, h⟩)]
      simp only [hF₁]
      rw [indicator_of_mem (show K ∈ Ioo 0 B from ⟨hK0, h⟩)]
      exact (norm_sub_le _ _).trans (by linarith [hb K hK0.le, hb 0 le_rfl])
    · rw [hz₁ K (not_lt.1 h), norm_zero, indicator_of_notMem fun h' : K ∈ Ioo 0 B => h h'.2]
  have hd : ∀ s : ℂ, -(1 / 2) < s.re → DifferentiableAt ℂ (mellin F₁) s := by
    intro s hs
    refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := -(1 / 2)) hi₁.locallyIntegrableOn ?_ (by linarith) ?_ hs
    · refine IsBigO.of_bound 0 ?_
      filter_upwards [eventually_ge_atTop B] with K hK
      rw [hz₁ K hK]; simp
    · refine IsBigO.of_bound C' ?_
      filter_upwards [Ioo_mem_nhdsGT hB] with K hK
      simp only [hF₁]
      rw [indicator_of_mem hK, neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hK.1.le _)]
      exact hh K hK.1
  refine ⟨fun ε => mellin F₁ (-ε), fun ε hε => ?_, fun ε hε => ?_⟩
  · have hopen : IsOpen {z : ℂ | z.re < 1 / 2} := isOpen_lt continuous_re continuous_const
    refine DifferentiableOn.analyticAt (s := {z : ℂ | z.re < 1 / 2}) (fun z hz => ?_) (hopen.mem_nhds hε)
    have hz' : z.re < 1 / 2 := hz
    exact ((hd (-z) (by rw [neg_re]; linarith)).comp z differentiableAt_id.neg).differentiableWithinAt
  · obtain ⟨j1, j2⟩ := integral_cpow_Ioo hB hε
    have e2 : ∀ K : ℝ, (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K =
        (Ioo 0 B).indicator (fun K : ℝ => (K : ℂ) ^ (-ε - 1) * F 0) K := fun K => by
      by_cases h : K ∈ Ioo 0 B
      · rw [indicator_of_mem h, indicator_of_mem h, smul_eq_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
    have i2 : IntegrableOn (fun K : ℝ => (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K) (Ioi 0) := by
      simp only [e2]
      exact ((integrable_indicator_iff measurableSet_Ioo).2 (j1.mul_const _)).integrableOn
    have i1 : IntegrableOn (fun K : ℝ => (K : ℂ) ^ (-ε - 1) • F₁ K) (Ioi 0) := by
      have h := mellinConvergent_of_isBigO_rpow (f := F₁) (a := (-ε).re + 1) (b := -(1 / 2)) (s := -ε)
        hi₁.locallyIntegrableOn ?_ (by linarith) ?_ (by rw [neg_re]; linarith)
      · exact h
      · refine IsBigO.of_bound 0 ?_
        filter_upwards [eventually_ge_atTop B] with K hK
        rw [hz₁ K hK]; simp
      · refine IsBigO.of_bound C' ?_
        filter_upwards [Ioo_mem_nhdsGT hB] with K hK
        simp only [hF₁]
        rw [indicator_of_mem hK, neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hK.1.le _)]
        exact hh K hK.1
    have e0 : ∀ K : ℝ, (K : ℂ) ^ (-ε - 1) • F₁ K + (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K =
        (K : ℂ) ^ (-ε - 1) • F K := fun K => by simp only [hF₁, smul_eq_mul]; ring
    refine ⟨(i1.add i2).congr (Eventually.of_forall e0), ?_⟩
    have e : mellin F (-ε) = ∫ K in Ioi (0 : ℝ), ((K : ℂ) ^ (-ε - 1) • F₁ K +
        (K : ℂ) ^ (-ε - 1) • (Ioo 0 B).indicator (fun _ => F 0) K) := by
      unfold mellin
      refine integral_congr_ae (Eventually.of_forall fun K => ?_)
      simp only [hF₁, smul_eq_mul]; ring
    rw [e, integral_add i1 i2]
    simp only [e2]
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self, integral_mul_const, j2]
    unfold mellin
    ring

section Limit

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L x qm : ℝ} {α β : ℂ}

/-- **[P5.V.1.S1.g11]** The kernel is at most `K^{-1-Re ε}`. -/
theorem norm_virtKer_le (ε : ℂ) (η : ℝ) {K : ℝ} (hK : 0 < K) :
    ‖(K : ℂ) ^ (-ε) * virtKer η K‖ ≤ ‖(K : ℂ) ^ (-ε - 1)‖ := by
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [cpow_sub _ _ hKc, cpow_one, norm_mul, norm_div]
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold virtKer
  rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hK, abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hK]
  nlinarith [sq_nonneg η]

/-- **[P5.V.1.S1.g12] The limit `η → 0⁺` of the integral over the target leg** for `Re ε < 0`: the Mellin integral of
[P5.V.1.S1.d18] at `-ε`. -/
theorem tendsto_outer (hG : StruckDens G M L) (hL : 0 ≤ L) (hqm : 0 < qm) {ε : ℂ} (hε : ε.re < 0) (N : ℂ) :
    Tendsto (fun η : ℝ => ∫ p : LF.Momentum, if 0 < p.1 - x then N / (p.1 - x : ℝ) *
        radInt (fun u => G p.1 u p.2) (p.1 - x) (‖p.2‖ ^ 2) qm η α β ε else 0) (𝓝[>] 0)
      (𝓝 (N * mellin (outPsi G x qm α β) (-ε))) := by
  obtain ⟨p1, ⟨C, hC⟩, p3, -⟩ := outPsi_props (x := x) (α := α) (β := β) hG hL hqm
  set B := 2 * |1 - x| * qm + 1 with hBd
  have hB : 0 < B := by positivity
  have hBz : ∀ K, B ≤ K → outPsi G x qm α β K = 0 := fun K hK => p3 K (by linarith)
  have hHz : ∀ p K, B ≤ K → outH G x qm α β p K = 0 := fun p K hK => by
    refine outH_zero hG (hB.le.trans hK) fun h => ?_
    have h1 : p.1 - x ≤ |1 - x| := (by linarith [h.1.2] : p.1 - x ≤ 1 - x).trans (le_abs_self _)
    nlinarith [h.2, sq_nonneg ‖p.2‖]
  obtain ⟨j1, -⟩ := integral_cpow_Ioo hB hε
  set kB : ℝ → ℝ := (Ioo 0 B).indicator fun K : ℝ => ‖(K : ℂ) ^ (-ε - 1)‖ with hkB
  have hkI : IntegrableOn kB (Ioi 0) := ((integrable_indicator_iff measurableSet_Ioo).2 j1.norm).integrableOn
  have hpow : ∀ z : ℂ, Measurable fun K : ℝ => (K : ℂ) ^ z := fun z => measurable_ofReal.pow_const z
  have hker : ∀ η, Measurable (virtKer η) := fun η => by unfold virtKer; fun_prop
  -- the order of the integrals
  have hswap : ∀ η : ℝ, (∫ p : LF.Momentum, if 0 < p.1 - x then N / (p.1 - x : ℝ) *
      radInt (fun u => G p.1 u p.2) (p.1 - x) (‖p.2‖ ^ 2) qm η α β ε else 0) =
      N * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * virtKer η K * outPsi G x qm α β K := by
    intro η
    have e1 : ∀ p : LF.Momentum, (if 0 < p.1 - x then N / (p.1 - x : ℝ) *
        radInt (fun u => G p.1 u p.2) (p.1 - x) (‖p.2‖ ^ 2) qm η α β ε else 0) =
        N * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * virtKer η K * outH G x qm α β p K := by
      intro p
      split_ifs with h
      · unfold radInt
        rw [div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        rw [div_eq_inv_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun K => ?_)
        simp only [outH, h, ite_true, virtDens]
        push_cast
        ring
      · simp [outH, h]
    simp only [e1]
    rw [integral_const_mul]
    congr 1
    have hint : Integrable (Function.uncurry fun (p : LF.Momentum) (K : ℝ) => (K : ℂ) ^ (-ε) * virtKer η K * outH G x qm α β p K)
        ((volume : Measure LF.Momentum).prod (volume.restrict (Ioi 0))) := by
      have h1 := ((integrable_outDom (x := x) hqm (s := 1) (by norm_num)).const_mul
        (M * (‖α‖ * qm + ‖β‖ * |1 - x|))).mul_prod hkI
      refine h1.mono' ?_ ?_
      · exact ((((hpow _).comp measurable_snd).mul ((hker η).comp measurable_snd)).mul
          (measurable_outH hG x qm α β)).aestronglyMeasurable
      · have hae : ∀ᵐ q : LF.Momentum × ℝ ∂((volume : Measure LF.Momentum).prod (volume.restrict (Ioi 0))), 0 < q.2 :=
          Measure.quasiMeasurePreserving_snd.ae (p := fun K : ℝ => 0 < K) (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hae] with q hq
        simp only [Function.uncurry]
        rw [norm_mul, mul_comm]
        by_cases h : q.2 < B
        · rw [hkB, indicator_of_mem (show q.2 ∈ Ioo 0 B from ⟨hq, h⟩)]
          exact mul_le_mul (norm_outH_le hG hqm hq.le q.1) (norm_virtKer_le ε η hq) (norm_nonneg _)
            ((norm_nonneg _).trans (norm_outH_le hG hqm hq.le q.1))
        · rw [hHz _ _ (not_lt.1 h), hkB, indicator_of_notMem fun h' : q.2 ∈ Ioo 0 B => h h'.2]; simp
    rw [integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun K => ?_)
    simp only [outPsi]
    rw [integral_const_mul]
  simp only [hswap]
  refine Tendsto.const_mul N ?_
  unfold mellin
  refine tendsto_integral_filter_of_dominated_convergence (fun K => kB K * C) ?_ ?_ (hkI.mul_const C) ?_
  · exact Eventually.of_forall fun η => (((hpow _).mul (hker η)).aestronglyMeasurable).mul p1.restrict
  · refine Eventually.of_forall fun η => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun K hK => ?_)
    have hK0 : (0 : ℝ) < K := hK
    by_cases h : K < B
    · rw [norm_mul, hkB, indicator_of_mem (show K ∈ Ioo 0 B from ⟨hK0, h⟩)]
      exact mul_le_mul (norm_virtKer_le ε η hK0) (hC K hK0.le) (norm_nonneg _) (norm_nonneg _)
    · rw [hBz K (not_lt.1 h), hkB, indicator_of_notMem fun h' : K ∈ Ioo 0 B => h h'.2]; simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun K hK => ?_)
    have hK0 : (0 : ℝ) < K := hK
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
    have h1 : Tendsto (fun η : ℝ => virtKer η K) (𝓝[>] 0) (𝓝 ((K : ℂ)⁻¹)) := by
      have h2 : ContinuousAt (fun η : ℝ => virtKer η K) 0 := by
        unfold virtKer
        have h4 : K ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by positivity
        exact continuous_ofReal.continuousAt.comp (ContinuousAt.div continuousAt_const
          (continuousAt_const.add (continuousAt_id.pow 2)) h4)
      have h3 : virtKer 0 K = (K : ℂ)⁻¹ := by unfold virtKer; push_cast; field_simp; simp
      rw [← h3]
      exact h2.tendsto.mono_left nhdsWithin_le_nhds
    rw [cpow_sub _ _ hKc, cpow_one, smul_eq_mul, div_eq_mul_inv]
    exact (h1.const_mul _).mul_const _

end Limit

end DISFact.NonVac
