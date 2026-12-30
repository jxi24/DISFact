import DISFact.Assembly.NonVacuityVertexVirtReal

/-!
# [P5.V.1.X6] The two pole coefficients of the exact virtual vertex cut in closed form

At `η → 0` the scaleless tadpole of the first region drops out for `Re ε < 0`. In it a UV pole and a jet pole cancel. Adding it to
both coefficients gives the jet coefficient on the collinear configuration `l = y K` and the UV coefficient as the Born integrand.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

set_option maxHeartbeats 1600000

/-- **[P5.V.1.X6.d44]** The numerator at the jet pole, `l = y K`; `Km = k_T²/(2K⁺)`, `Kp = K⁺`. -/
noncomputable def jetNum (A B : ℂ) (Pp Pm X qm Kp Km T y : ℝ) : ℂ := T * (1 - y) * ((A - B * Pp * Pm) * qm - X * (A * Km / Kp + B * Pm ^ 2))

/-- **[P5.V.1.X6.h70]** The two parts of the numerator at the jet pole. The sum is the full numerator at `l = y K`, `ε = 0`. -/
theorem jet_num (A B : ℂ) (Pp Pm X qm Km y : ℝ) {p : ℝ} (hp : p ≠ 0) (hK : p - X ≠ 0) :
    virtNL A B Pp Pm X qm 0 p p⁻¹ Km (2 * (p - X) * Km) y ((y * (2 * (p - X) * Km) : ℝ) : ℂ) +
        ((p⁻¹ / 2 * ((1 - y) * (2 * (p - X) * Km - 2 * p * (Km - qm)) + y * (2 * X * qm)) : ℝ) : ℂ) *
          virtWL A B Pp Pm X qm 0 p p⁻¹ Km (2 * (p - X) * Km) y =
      jetNum A B Pp Pm X qm (p - X) Km (2 * (p - X) * Km) y ∧
    virtF A B 0 Pp Pm p (Km - qm) (p - X) Km (2 * (p - X) * Km) ((p - X) * y) ((y * (2 * (p - X) * Km) : ℝ) : ℂ)
        ((y ^ 2 * (2 * (p - X) * Km) : ℝ) : ℂ) ((y * Km : ℝ) : ℂ) = jetNum A B Pp Pm X qm (p - X) Km (2 * (p - X) * Km) y := by
  have h1 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  have h2 : (p : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hK
  constructor
  · unfold virtNL virtWL virtQ virtW virtG virtF virtF2 jetNum
    push_cast
    field_simp
    ring
  · unfold virtF jetNum
    push_cast
    field_simp
    ring

/-- **[P5.V.1.X6.h71]** The UV numerators at `ε = 0` add up to a linear function of `y`. -/
theorem uv_num (A B : ℂ) (Pp Pm X qm Km : ℝ) {p : ℝ} (hp : p ≠ 0) (hK : p - X ≠ 0) (hX : X ≠ 0) :
    ∃ c0 c1 : ℂ, c0 + c1 / 2 = (A * Km + B * Pm ^ 2 * (p - X)) / (4 * (p - X)) ∧ ∀ y : ℝ,
      ((y * p⁻¹ / 2 : ℝ) : ℂ) * (((2 * (p - X) * Km : ℝ) : ℂ) / 2 * virtNL2 A B Pp Pm X qm 0 p p⁻¹ Km (2 * (p - X) * Km) y) +
        ((X / (p - X) : ℝ) : ℂ) * (((y * p⁻¹ / 2 : ℝ) : ℂ) * (((2 * (p - X) * Km : ℝ) : ℂ) / 2 *
            virtNH2 A B Pp Pm X qm 0 p p⁻¹ Km (2 * (p - X) * Km) y) -
          ((p⁻¹ / (4 * X) : ℝ) : ℂ) * virtWH A B Pp Pm X qm 0 p p⁻¹ Km (2 * (p - X) * Km) y) +
        ((p⁻¹ / (4 * (p - X)) : ℝ) : ℂ) * virtWL A B Pp Pm X qm 0 p p⁻¹ Km (2 * (p - X) * Km) y = c0 + c1 * y := by
  have h1 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  have h2 : (p : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hK
  have h3 : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX
  refine ⟨(2 * A * (p - X) ^ 2 * Km - 2 * A * (p - X) * Km * p + A * (p - X) * p * qm + A * Km * p ^ 2 -
      2 * B * (p - X) ^ 2 * Km * Pm * Pp + B * (p - X) * Km * Pm * Pp * p - B * (p - X) * Pm * Pp * p * qm) / (2 * (p - X) * p ^ 2),
    -(4 * A * (p - X) ^ 2 * Km - 4 * A * (p - X) * Km * p + 2 * A * (p - X) * p * qm + A * Km * p ^ 2 -
      4 * B * (p - X) ^ 2 * Km * Pm * Pp + 2 * B * (p - X) * Km * Pm * Pp * p - B * (p - X) * Pm ^ 2 * p ^ 2 -
      2 * B * (p - X) * Pm * Pp * p * qm) / (2 * (p - X) * p ^ 2), ?_, fun y => ?_⟩
  · field_simp
    ring
  · unfold virtNL2 virtNH2 virtWH virtWL virtQ2 virtQ virtW virtG virtF virtF2
    push_cast
    field_simp
    ring

/-- **[P5.V.1.X6.h72]** Integral of a linear function. -/
theorem integral_linear (c0 c1 : ℂ) : ∫ y in Ioo (0 : ℝ) 1, (c0 + c1 * (y : ℂ)) = c0 + c1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h : ∀ y : ℝ, HasDerivAt (fun y : ℝ => c0 * (y : ℂ) + c1 * ((y : ℂ) ^ 2 / 2)) (c0 + c1 * (y : ℂ)) y := fun y => by
    have e := (((hasDerivAt_id (y : ℂ)).const_mul c0).add ((((hasDerivAt_id (y : ℂ)).pow 2).div_const 2).const_mul c1)).comp_ofReal
    refine (e.congr_deriv ?_)
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y) ((by fun_prop : Continuous fun y : ℝ => c0 + c1 * (y : ℂ)).intervalIntegrable _ _)]
  simp; ring

variable (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ)

/-- **[P5.V.1.X6.d45]** The scaleless tadpole of the first region. -/
noncomputable def famW (ε : ℂ) (m : LF.Momentum) (y : ℝ) : ℂ :=
  vDens G X qm m * (((m.1⁻¹ / (4 * (m.1 - X)) : ℝ) : ℂ) * virtWL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y)

/-- **[P5.V.1.X6.d46] The jet coefficient:** density times the numerator at `l = y K` over `2 K⁺ (-S²)`, with
`-S² = (1 - y) κ + y Q²`, `κ = -k²`, `Q² = 2 X q⁻`. The real cut must have the same coefficient at `K² = 0`. -/
noncomputable def virtJet (m : LF.Momentum) (y : ℝ) : ℂ :=
  vDens G X qm m * jetNum A B Pp Pm X qm (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y /
    ((2 * (m.1 - X) * ((1 - y) * vKap X qm m + y * (2 * X * qm)) : ℝ) : ℂ)

variable {G X qm} {M L : ℝ}

/-- **[P5.V.1.X6.9a] The jet pole:** the coefficient [P5.V.1.X6.d34] with the tadpole is [P5.V.1.X6.d46]. -/
theorem famJ_add_famW (hG : StruckDens G M L) (hX : 0 < X) (hq : 0 < qm) (m : LF.Momentum) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    famJ G A B Pp Pm X qm 0 m y + famW G A B Pp Pm X qm 0 m y = virtJet G A B Pp Pm X qm m y := by
  rcases vDens_supp hG hX hq m with ⟨h, -, -⟩ | ⟨hd, -⟩
  swap
  · unfold famJ famW virtJet; rw [hd]; simp
  obtain ⟨d1, -, -⟩ := h.BL hy (τ := 0) ⟨le_rfl, zero_lt_one⟩
  obtain ⟨hp, -, -, -, -, -, ha, -, -, -⟩ := h.facts
  have hK := h.K0
  have hy0 := hy.1
  have hB0 := lt_of_lt_of_le (show 0 < 2 * X ^ 2 * (qm - ‖m.2‖ ^ 2 / (2 * (m.1 - X))) by positivity) d1
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = ‖m.2‖ ^ 2 / (2 * (m.1 - X)) := ⟨_, rfl⟩
  have hT : ‖m.2‖ ^ 2 = 2 * (m.1 - X) * Km := by rw [hKm]; field_simp
  have n := (jet_num A B Pp Pm X qm Km y hp.ne' hK.ne').1
  have hbr : virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 =
      (1 - y) * (2 * (m.1 - X) * Km - 2 * m.1 * (Km - qm)) + y * (2 * X * qm) := by
    unfold virtBL vKap; rw [← hKm, hT]; ring
  have hbr2 : (1 - y) * vKap X qm m + y * (2 * X * qm) = virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 := by
    unfold virtBL; ring
  unfold famJ famW virtJet
  rw [hbr2, ← hKm, hT]
  rw [← hbr] at n
  have hb0 : virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 ≠ 0 := hB0.ne'
  generalize virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 = br at n hb0 ⊢
  rw [← n]
  generalize virtNL A B Pp Pm X qm 0 m.1 m.1⁻¹ Km (2 * (m.1 - X) * Km) y ((y * (2 * (m.1 - X) * Km) : ℝ) : ℂ) = N1
  generalize virtWL A B Pp Pm X qm 0 m.1 m.1⁻¹ Km (2 * (m.1 - X) * Km) y = N2
  have h1 : (m.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have h2 : (m.1 : ℂ) - X ≠ 0 := by rw [← ofReal_sub]; exact ofReal_ne_zero.2 hK.ne'
  have h3 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
  have h4 : (br : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0
  rw [sub_zero, cpow_neg_one, cpow_neg_one]
  push_cast
  field_simp
  ring

/-- **[P5.V.1.X6.9b] The UV pole:** at fixed `(k⁺, k_T)` the coefficient [P5.V.1.X6.d37] with the tadpole, integrated over `y`, is
`1/4` of the Born integrand. -/
theorem integral_famU_add_famW (hG : StruckDens G M L) (hX : 0 < X) (hq : 0 < qm) (m : LF.Momentum) (τ : ℝ) :
    ∫ y in Ioo (0 : ℝ) 1, (famU G A B Pp Pm X qm 0 m y τ + famW G A B Pp Pm X qm 0 m y) =
      vDens G X qm m * ((A * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) : ℝ) + B * Pm ^ 2 * (m.1 - X)) / (4 * (m.1 - X))) := by
  rcases vDens_supp hG hX hq m with ⟨h, -, -⟩ | ⟨hd, -⟩
  swap
  · unfold famU famW; rw [hd]; simp
  have hp := h.facts.1
  have hK := h.K0
  obtain ⟨Km, hKm⟩ : ∃ Km, Km = ‖m.2‖ ^ 2 / (2 * (m.1 - X)) := ⟨_, rfl⟩
  have hT : ‖m.2‖ ^ 2 = 2 * (m.1 - X) * Km := by rw [hKm]; field_simp
  obtain ⟨c0, c1, hc, hy⟩ := uv_num A B Pp Pm X qm Km hp.ne' hK.ne' hX.ne'
  rw [← hKm, ← hc, ← integral_linear, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  beta_reduce
  rw [← hy y]
  unfold famU famW
  rw [← hKm, hT, neg_zero, cpow_zero, cpow_zero, cpow_zero, mul_one, mul_one, mul_one]
  ring

/-- **[P5.V.1.X6.h73]** The tadpole is a dominated holomorphic family. -/
theorem dominated_famW (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) :
    Integrable (fun q : LF.Momentum × ℝ => famW G A B Pp Pm X qm 0 q.1 q.2) virtMu2 := by
  obtain ⟨N, hN0, hN⟩ := exists_numBound A B Pp Pm X qm
  have hae2 : ∀ᵐ q ∂virtMu2, q.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure LF.Momentum))).ae (ae_restrict_mem measurableSet_Ioo)
  have hi : Integrable (fun q : LF.Momentum × ℝ => outDom X qm (13 / 8) q.1 * virtOm (15 / 16) q.2) virtMu2 :=
    (integrable_outDom hq (by norm_num)).mul_prod (integrable_virtOm (by norm_num))
  obtain ⟨mg, -, -, m3, -, -, -, -, -⟩ := measurable_parts hG A B Pp Pm X qm 0
  have hms : Measurable fun q : LF.Momentum × (ℝ × ℝ) => famW G A B Pp Pm X qm 0 q.1 q.2.1 := by
    have hset : MeasurableSet {q : LF.Momentum × (ℝ × ℝ) | 0 < q.1.1 - X} := measurableSet_lt measurable_const (by fun_prop)
    have mv : Measurable fun q : LF.Momentum × (ℝ × ℝ) => vDens G X qm q.1 := Measurable.ite hset mg measurable_const
    have b1 : Measurable fun q : LF.Momentum × (ℝ × ℝ) => ((q.1.1⁻¹ / (4 * (q.1.1 - X)) : ℝ) : ℂ) := by fun_prop
    exact mv.mul (b1.mul m3)
  refine (hi.const_mul (L * qm * (X⁻¹ * N))).mono' ((hms.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const) : Measurable fun q : LF.Momentum × ℝ => (q.1, (q.2, (0 : ℝ))))).aestronglyMeasurable)
    (hae2.mono fun q hy => ?_)
  obtain ⟨m, y⟩ := q
  dsimp only at hy ⊢
  rcases vDens_supp hG hX hq m with ⟨h, ho, hd⟩ | ⟨hd, ho⟩
  swap
  · unfold famW; rw [hd, ho]; simp
  obtain ⟨-, -, a3, -⟩ := hN 0 (by simp) h y (Ioo_subset_Icc_self hy) 0 (by rw [abs_zero]; linarith)
  obtain ⟨hp, hX1, -, hi2, -, -, ha, -, -, -⟩ := h.facts
  have hK := h.K0
  have hT0 := h.T0
  have i0 : 0 < m.1⁻¹ := inv_pos.2 hp
  have k0 : 0 < (m.1 - X)⁻¹ := inv_pos.2 hK
  have hK1 : m.1 - X ≤ 1 := by linarith [h.p1]
  have r1 : ‖((m.1⁻¹ / (4 * (m.1 - X)) : ℝ) : ℂ)‖ ≤ X⁻¹ * (m.1 - X) ^ (-(13 / 8) : ℝ) := by
    rw [norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_inv]
    refine mul_le_mul hi2.le ?_ (by positivity) (inv_pos.2 hX).le
    have : (m.1 - X)⁻¹ ≤ (m.1 - X) ^ (-(13 / 8) : ℝ) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hK hK1 (by norm_num)
    linarith
  have hd' : ‖vDens G X qm m‖ ≤ L * qm := hd.trans (mul_le_mul_of_nonneg_left (by
    have : 0 ≤ ‖m.2‖ ^ 2 / (2 * (m.1 - X)) := by positivity
    linarith) hL)
  have e := norm_mul_le_of hd' (norm_mul_le_of r1 a3)
  have o1 := one_le_virtOm hy (show (0 : ℝ) ≤ 15 / 16 by norm_num)
  have kp := Real.rpow_nonneg hK.le (-(13 / 8))
  rw [ho]
  refine e.trans ((le_mul_of_one_le_right (by positivity) o1).trans_eq (by ring))

/-- **[P5.V.1.X6.9] The two pole coefficients.** The integral of the jet coefficient minus that of the UV coefficient is the integral
of [P5.V.1.X6.d46] minus `1/4` of the Born integral. -/
theorem integral_poles (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) :
    -(∫ q, famJ G A B Pp Pm X qm 0 q.1 q.2 ∂virtMu2) + ∫ q, famU G A B Pp Pm X qm 0 q.1 q.2.1 q.2.2 ∂virtMu3 =
      -(∫ q, virtJet G A B Pp Pm X qm q.1 q.2 ∂virtMu2) +
        ∫ m : LF.Momentum, vDens G X qm m * ((A * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) : ℝ) + B * Pm ^ 2 * (m.1 - X)) / (4 * (m.1 - X))) := by
  have hb : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 8) := Metric.mem_ball_self (by norm_num)
  obtain ⟨⟨bJ, dJ⟩, -, -, -⟩ := dominated_fams hG hL hX hq A B Pp Pm
  have iJ := dJ.integrable hb
  have iW := dominated_famW A B Pp Pm hG hL hX hq
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hae2 : ∀ᵐ q ∂virtMu2, q.2 ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure LF.Momentum))).ae (ae_restrict_mem measurableSet_Ioo)
  have iU : Integrable (fun q : LF.Momentum × ℝ => famU G A B Pp Pm X qm 0 q.1 q.2 (1 / 2)) virtMu2 := by
    obtain ⟨C, hC⟩ := famU_bound hG hL hX hq A B Pp Pm
    have hi : Integrable (fun q : LF.Momentum × ℝ => outDom X qm (13 / 8) q.1 * virtOm (15 / 16) q.2) virtMu2 :=
      (integrable_outDom hq (by norm_num)).mul_prod (integrable_virtOm (by norm_num))
    refine (hi.const_mul (C * virtOm (15 / 16) (1 / 2))).mono' (((measurable_fams hG A B Pp Pm X qm 0).2.2.2.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const) :
        Measurable fun q : LF.Momentum × ℝ => (q.1, (q.2, (1 / 2 : ℝ))))).aestronglyMeasurable) (hae2.mono fun q hy => ?_)
    refine (hC 0 (by simp) (q.1, (q.2, 1 / 2)) hy hh).trans_eq ?_
    unfold virtWt; ring
  have e1 : ∫ q, famU G A B Pp Pm X qm 0 q.1 q.2.1 q.2.2 ∂virtMu3 = ∫ q, famU G A B Pp Pm X qm 0 q.1 q.2 (1 / 2) ∂virtMu2 := by
    have h := (integral_jet_mul iU (ε := -1) (by simp)).2
    rw [show -(1 / (-1 : ℂ)) = 1 by norm_num, one_mul] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [famU, neg_zero, cpow_zero, mul_one, show (-1 - -1 : ℂ) = 0 by ring]
  have e2 : (∫ q, famJ G A B Pp Pm X qm 0 q.1 q.2 ∂virtMu2) + ∫ q, famW G A B Pp Pm X qm 0 q.1 q.2 ∂virtMu2 =
      ∫ q, virtJet G A B Pp Pm X qm q.1 q.2 ∂virtMu2 := by
    rw [← integral_add iJ iW]
    exact integral_congr_ae (hae2.mono fun q hy => famJ_add_famW A B Pp Pm hG hX hq q.1 hy)
  have e3 : (∫ q, famU G A B Pp Pm X qm 0 q.1 q.2 (1 / 2) ∂virtMu2) + ∫ q, famW G A B Pp Pm X qm 0 q.1 q.2 ∂virtMu2 =
      ∫ m : LF.Momentum, vDens G X qm m * ((A * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) : ℝ) + B * Pm ^ 2 * (m.1 - X)) / (4 * (m.1 - X))) := by
    rw [← integral_add iU iW]
    have hi : Integrable (fun q : LF.Momentum × ℝ => famU G A B Pp Pm X qm 0 q.1 q.2 (1 / 2) + famW G A B Pp Pm X qm 0 q.1 q.2) virtMu2 :=
      iU.add iW
    unfold virtMu2 at hi ⊢
    rw [integral_prod _ hi]
    exact integral_congr_ae (Eventually.of_forall fun m => integral_famU_add_famW A B Pp Pm hG hX hq m (1 / 2))
  rw [e1]
  linear_combination -e2 + e3

end DISFact.NonVac
