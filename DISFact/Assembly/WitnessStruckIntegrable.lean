import DISFact.Assembly.WitnessStruckKernel
import DISFact.DimReg.UVSubtraction
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrability of the summed struck-line cuts [P5.V.d2] (B99 (A))

* `integrableOn_struckSum`: near the collinear point the sum of the three cuts [`struckSum`] is integrable in
  `(l⁻, l_T)`, for `Γ` and for `T_{T}Γ`, when `Φ` is constant in `P⁺` on the support (the spacelike witness).
* `integrableOn_struckRegion`: for `T_{T}Γ` (`P̂_T = 0`) the full sum over `0 < l⁻ < q⁻` and all `l_T`, each virtual
  cut with its ray subtraction [G.35s.d9], is integrable: collinear, soft, `l⁻ → 0`, `l⁻ → q⁻` and UV corners.
-/

namespace DISFact

namespace LF

open Complex MeasureTheory Set Filter Topology

/-! ### The collinear region -/

/-- **[P5.V.d2] Collinear region** of the struck line: `0 < l⁻ < P⁻` and `P⁺_real − P⁺_on ≤ e`. -/
def struckDisc (e Pm : ℝ) (PT : EuclideanSpace ℝ (Fin 2)) : Set Momentum :=
  {z | 0 < z.1 ∧ z.1 < Pm ∧ ‖struckRel Pm z.1 PT z.2‖ ^ 2 ≤ 2 * e * (z.1 * (Pm - z.1)) / Pm}

/-- **[P5.V.d2]** The collinear region is measurable. -/
theorem measurableSet_struckDisc (e Pm : ℝ) (PT : EuclideanSpace ℝ (Fin 2)) : MeasurableSet (struckDisc e Pm PT) := by
  have h : MeasurableSet {z : Momentum | ‖struckRel Pm z.1 PT z.2‖ ^ 2 ≤
      2 * e * (z.1 * (Pm - z.1)) / Pm} := by
    unfold struckRel
    exact measurableSet_le (f := fun z : Momentum => ‖z.2 - (z.1 / Pm) • PT‖ ^ 2)
      (g := fun z : Momentum => 2 * e * (z.1 * (Pm - z.1)) / Pm) (by fun_prop) (by fun_prop)
  have h1 : MeasurableSet {z : Momentum | 0 < z.1} := measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {z : Momentum | z.1 < Pm} := measurableSet_lt measurable_fst measurable_const
  exact h1.inter (h2.inter h)

/-- **[P5.V.d2]** `P⁺_real − P⁺_on ≤ e` in the collinear region. -/
theorem struckPlusReal_sub_le {e Pm : ℝ} {PT : EuclideanSpace ℝ (Fin 2)} {z : Momentum} (hz : z ∈ struckDisc e Pm PT) :
    struckPlusReal Pm z.1 PT z.2 - ‖PT‖ ^ 2 / (2 * Pm) ≤ e := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hP : 0 < Pm := h0.trans h1
  have h3 : 0 < Pm - z.1 := sub_pos.mpr h1
  rw [struckPlusReal_sub h0.ne' h3.ne' hP.ne']
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- **[P5.V.d2]** `1/(l⁻ (P⁻ − l⁻))` is integrable on the collinear region: the area in `l_T` is
`2π e l⁻ (P⁻ − l⁻)/P⁻`. -/
theorem integrableOn_struckDisc {e Pm : ℝ} (he : 0 < e) (hP : 0 < Pm) (PT : EuclideanSpace ℝ (Fin 2)) :
    IntegrableOn (fun z : Momentum => (z.1 * (Pm - z.1))⁻¹) (struckDisc e Pm PT) := by
  have hm := measurableSet_struckDisc e Pm PT
  rw [← integrable_indicator_iff hm]
  have hmeas : Measurable ((struckDisc e Pm PT).indicator
      fun z : Momentum => (z.1 * (Pm - z.1))⁻¹) := by
    refine Measurable.indicator ?_ hm
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, Measure.volume_eq_prod,
    lintegral_prod _ hmeas.enorm.aemeasurable]
  have hslice : ∀ x : ℝ, ∫⁻ y : (EuclideanSpace ℝ (Fin 2)), ‖(struckDisc e Pm PT).indicator
      (fun z : Momentum => (z.1 * (Pm - z.1))⁻¹) (x, y)‖ₑ ≤
      (Ioo 0 Pm).indicator (fun _ => ENNReal.ofReal (2 * e / Pm * Real.pi)) x := by
    intro x
    by_cases hx : x ∈ Ioo 0 Pm
    · have hx1 : 0 < Pm - x := sub_pos.mpr hx.2
      have hx0 : 0 < x := hx.1
      set r := Real.sqrt (2 * e * (x * (Pm - x)) / Pm) with hr
      have hr2 : r ^ 2 = 2 * e * (x * (Pm - x)) / Pm := Real.sq_sqrt (by positivity)
      rw [indicator_of_mem hx]
      have h1 : ∀ y : (EuclideanSpace ℝ (Fin 2)), ‖(struckDisc e Pm PT).indicator
          (fun z : Momentum => (z.1 * (Pm - z.1))⁻¹) (x, y)‖ₑ ≤
          (Metric.closedBall ((x / Pm) • PT) r).indicator
            (fun _ => ENNReal.ofReal (x * (Pm - x))⁻¹) y := by
        intro y
        by_cases hy : (x, y) ∈ struckDisc e Pm PT
        · have hb : y ∈ Metric.closedBall ((x / Pm) • PT) r := by
            rw [mem_closedBall_iff_norm]
            exact Real.le_sqrt_of_sq_le hy.2.2
          rw [indicator_of_mem hy, indicator_of_mem hb, Real.enorm_of_nonneg (by positivity)]
        · rw [indicator_of_notMem hy, enorm_zero]
          exact zero_le
      refine (lintegral_mono h1).trans (le_of_eq ?_)
      rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet,
        EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← hr,
        hr2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    · rw [indicator_of_notMem hx]
      refine le_of_eq ((lintegral_congr fun y => ?_).trans lintegral_zero)
      have hy : (x, y) ∉ struckDisc e Pm PT := fun h => hx ⟨h.1, h.2.1⟩
      rw [indicator_of_notMem hy, enorm_zero]
  refine (lintegral_mono hslice).trans_lt ?_
  rw [lintegral_indicator_const measurableSet_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

/-- **[P5.V.d2]** Almost every point of the momentum space is off the collinear line. -/
theorem ae_struckRel_ne_zero (Pm : ℝ) (PT : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ z : Momentum, struckRel Pm z.1 PT z.2 ≠ 0 := by
  have hm : MeasurableSet {z : Momentum | struckRel Pm z.1 PT z.2 ≠ 0} := by
    unfold struckRel
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hm]
  refine Eventually.of_forall fun x => ?_
  have h0 : ∀ᵐ y : (EuclideanSpace ℝ (Fin 2)), y ≠ (x / Pm) • PT := compl_mem_ae_iff.mpr (measure_singleton _)
  exact h0.mono fun y hy h => hy (sub_eq_zero.mp h)

/-- **[P5.V.d2] The three cuts of the struck line are integrable together** on the collinear region, for the
exact graph and for the region term `T_{T}`: `Φ` may depend on `(l⁻, l_T)`, takes the same values at `P⁺_real` and
`P⁺_on`, and its `l⁺` coefficient at `P⁺_on` is bounded. Each cut alone has a `1/δ²`. -/
theorem integrableOn_struckSum {e Pm : ℝ} (he : 0 < e) (hP : 0 < Pm) (PT : EuclideanSpace ℝ (Fin 2))
    (a b : Momentum → ℝ → ℂ) {B : ℝ}
    (hbm : Measurable fun z => b z (‖PT‖ ^ 2 / (2 * Pm)))
    (hB : ∀ z, ‖b z (‖PT‖ ^ 2 / (2 * Pm))‖ ≤ B)
    (ha : ∀ z ∈ struckDisc e Pm PT,
      a z (struckPlusReal Pm z.1 PT z.2) = a z (‖PT‖ ^ 2 / (2 * Pm)))
    (hb : ∀ z ∈ struckDisc e Pm PT,
      b z (struckPlusReal Pm z.1 PT z.2) = b z (‖PT‖ ^ 2 / (2 * Pm))) :
    IntegrableOn (fun z : Momentum => struckSum (a z) (b z) Pm z.1 PT z.2) (struckDisc e Pm PT) := by
  have hm := measurableSet_struckDisc e Pm PT
  have h1 : IntegrableOn (fun z : Momentum =>
      (Real.pi ^ 2 / (2 * Pm * (z.1 * (Pm - z.1))) : ℝ) * b z (‖PT‖ ^ 2 / (2 * Pm)))
      (struckDisc e Pm PT) := by
    refine Integrable.mono' ((integrableOn_struckDisc he hP PT).const_mul
      (Real.pi ^ 2 / (2 * Pm) * B)) ?_ ?_
    · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ hbm)
      exact measurable_ofReal.comp (by fun_prop)
    · filter_upwards [ae_restrict_mem hm] with z hz
      have h2 : 0 < z.1 * (Pm - z.1) := mul_pos hz.1 (sub_pos.mpr hz.2.1)
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hB z) (by positivity)).trans (le_of_eq ?_)
      field_simp
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae (ae_struckRel_ne_zero Pm PT)] with z hz hd
  exact (struckSum_eq_of_const (a z) (b z) hz.1 hz.2.1 hd (ha z hz) (hb z hz)).symm

/-! ### The ray subtraction of the virtual cuts at `P_T = 0` -/

/-- **[P5.V.d2]** The ray subtraction [G.35s.d9] of `F(v) = c + (A + B(v))/v²`. -/
theorem uvSubtractionRay_of_form {F : (EuclideanSpace ℝ (Fin 2)) → ℂ} {c A : ℂ} (B : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ)
    (hF : ∀ v ≠ 0, F v = c + (A + B v) / ((‖v‖ : ℂ) ^ 2)) (Fbar : ℂ → ℝ → ℂ) (μ : ℝ) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) :
    uvSubtractionRay F Fbar μ v = c + B v / ((‖v‖ : ℂ) ^ 2) +
      A / ((‖v‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2) - (Real.pi : ℂ) * uvCompensator Fbar * uvBump μ (‖v‖ ^ 2) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  set w := ‖v‖⁻¹ • v with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hray : ∀ lam : ℝ, 0 < lam → F (lam • w) =
      c + (A + lam * B w) / ((lam : ℂ) ^ 2) := by
    intro lam hl
    have h0 : lam • w ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_smul, hw1, mul_one, Real.norm_of_nonneg hl.le]
      exact hl.ne'
    rw [hF _ h0, map_smul, norm_smul, hw1, mul_one, Real.norm_of_nonneg hl.le, real_smul]
  have hinv : Tendsto (fun lam : ℝ => ((lam⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝 0) (𝓝 0) := by
      have := continuous_ofReal.tendsto (0 : ℝ)
      rwa [ofReal_zero] at this
    exact h0.comp tendsto_inv_atTop_zero
  have h1 : rayLead F w = c := by
    refine Tendsto.limUnder_eq ?_
    have h : Tendsto (fun lam : ℝ => c + (A * ((lam⁻¹ : ℝ) : ℂ) ^ 2 + B w * ((lam⁻¹ : ℝ) : ℂ)))
        atTop (𝓝 (c + (A * 0 ^ 2 + B w * 0))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul (hinv.pow 2)).add
        (tendsto_const_nhds.mul hinv))
    rw [show c + (A * 0 ^ 2 + B w * 0) = c by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hl
    have : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    rw [hray lam hl]
    push_cast
    field_simp
  have h2 : rayLin F w = B w := by
    refine Tendsto.limUnder_eq ?_
    have h : Tendsto (fun lam : ℝ => B w + A * ((lam⁻¹ : ℝ) : ℂ)) atTop (𝓝 (B w + A * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hl
    have : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    rw [hray lam hl, h1]
    push_cast
    field_simp
    ring
  have h3 : rayLog F w = A := by
    refine Tendsto.limUnder_eq ?_
    refine (tendsto_const_nhds (x := A)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hl
    have : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.ne'
    rw [hray lam hl, h1, h2]
    field_simp
    ring
  have hB : B w / (‖v‖ : ℂ) = B v / ((‖v‖ : ℂ) ^ 2) := by
    have hnc : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn
    rw [hw, map_smul, real_smul]
    push_cast
    field_simp
  rw [uvSubtractionRay, ← hw, h1, h2, h3, hB]

/-! ### Bounds in `l_T` -/

/-- **[P5.V.d2]** The common bound in `l_T`: `1/(|v| (v² + μ²))`. -/
noncomputable def rayBound (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ := (‖v‖ * (‖v‖ ^ 2 + μ ^ 2))⁻¹

/-- **[P5.V.d2]** The common bound is integrable over the transverse plane. -/
theorem integrable_rayBound {μ : ℝ} (hμ : 0 < μ) : Integrable (rayBound μ) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (f := fun y : ℝ => (y * (y ^ 2 + μ ^ 2))⁻¹)).mpr ?_
  · exact h
  have h1 : Integrable fun y : ℝ => (μ ^ 2)⁻¹ * (1 + (μ⁻¹ * y) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hμ.ne')).const_mul _
  refine h1.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy' : (0 : ℝ) < y := hy
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  have : 0 < y ^ 2 + μ ^ 2 := by positivity
  field_simp
  ring

/-- **[P5.V.d2]** `1/√(x (P − x))` is integrable on `(0, P)`. -/
theorem integrableOn_inv_sqrt_mul {P : ℝ} (hP : 0 < P) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (x * (P - x)))⁻¹) (Ioo 0 P) := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 P :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun x : ℝ => (P - x) ^ (-(1 / 2) : ℝ)) volume 0 P := by
    have := (h1.comp_sub_left P).symm
    simpa using this
  have h3 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hP.le).mp (h1.add h2)).const_mul
    (Real.sqrt P)⁻¹
  refine Integrable.mono' h3 (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < P - x := sub_pos.mpr hx.2
  rw [Real.norm_of_nonneg (by positivity), Real.sqrt_mul hx0.le]
  simp only [Real.rpow_neg hx0.le, Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow]
  have s1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have s2 : 0 < Real.sqrt (P - x) := Real.sqrt_pos.mpr hy0
  have s3 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hle : Real.sqrt P ≤ Real.sqrt x + Real.sqrt (P - x) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le, mul_pos s1 s2]
  have e : (Real.sqrt P)⁻¹ * ((Real.sqrt x)⁻¹ + (Real.sqrt (P - x))⁻¹) =
      (Real.sqrt x * Real.sqrt (P - x))⁻¹ * ((Real.sqrt x + Real.sqrt (P - x)) / Real.sqrt P) := by
    field_simp
    ring
  rw [e]
  exact le_mul_of_one_le_right (by positivity) ((one_le_div s3).mpr hle)

/-- **[P5.V.d2]** The bump of [G.35s.d9] is below the common bound. -/
theorem norm_uvBump_le_rayBound {μ : ℝ} (hμ : 0 < μ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖uvBump μ (‖v‖ ^ 2)‖ ≤ μ * rayBound μ v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [uvBump, norm_real, Real.norm_of_nonneg (by positivity), rayBound, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h1 : μ * ‖v‖ ≤ ‖v‖ ^ 2 + μ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - μ)]
  have h2 : 0 < ‖v‖ ^ 2 + μ ^ 2 := by positivity
  calc μ ^ 2 * (‖v‖ * (‖v‖ ^ 2 + μ ^ 2)) = μ * (μ * ‖v‖) * (‖v‖ ^ 2 + μ ^ 2) := by ring
    _ ≤ μ * (‖v‖ ^ 2 + μ ^ 2) * (‖v‖ ^ 2 + μ ^ 2) := by gcongr
    _ = 1 * (μ * (‖v‖ ^ 2 + μ ^ 2) ^ 2) := by ring
    _ ≤ Real.pi * (μ * (‖v‖ ^ 2 + μ ^ 2) ^ 2) := by gcongr
    _ = _ := by ring

/-! ### The region term `T_{T}` of the struck line -/

/-- **[P5.V.d2]** Virtual cut of the region term at `P̂ = (0, q⁻, 0_T)`, loop left of the cut, minus its ray
subtraction [G.35s.d9], as [GE.14r] takes it: `Φ p l = χ p (A₀ + B₀·l_T + b₀ l)`. -/
noncomputable def struckRegionLeft (χ : ℝ → ℂ) (A₀ b₀ : ℂ) (B₀ : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ) (Pm μ : ℝ)
    (Fbar : ℂ → ℝ → ℂ) (lm : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let F : (EuclideanSpace ℝ (Fin 2)) → ℂ := fun w => limUnder (𝓝[>] 0)
    (struckLeftK (fun p => χ p * (A₀ + B₀ w)) (fun p => χ p * b₀) Pm lm 0 w)
  F v - uvSubtractionRay F Fbar μ v

/-- **[P5.V.d2]** As `struckRegionLeft`, loop right of the cut. -/
noncomputable def struckRegionRight (χ : ℝ → ℂ) (A₀ b₀ : ℂ) (B₀ : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ) (Pm μ : ℝ)
    (Fbar : ℂ → ℝ → ℂ) (lm : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let F : (EuclideanSpace ℝ (Fin 2)) → ℂ := fun w => limUnder (𝓝[>] 0)
    (struckRightK (fun p => χ p * (A₀ + B₀ w)) (fun p => χ p * b₀) Pm lm 0 w)
  F v - uvSubtractionRay F Fbar μ v

/-- **[P5.V.d2]** At `P_T = 0` the relative momentum is `l_T`. -/
theorem struckRel_zero (Pm lm : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : struckRel Pm lm 0 v = v := by simp [struckRel]

/-- **[P5.V.d2]** What the ray subtraction leaves of a virtual cut of the region term. -/
theorem struckRegionLeft_eq (χ : ℝ → ℂ) (A₀ b₀ : ℂ) (B₀ : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ) {Pm μ lm : ℝ}
    (Fbar : ℂ → ℝ → ℂ) (h0 : 0 < lm) (h1 : lm < Pm) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    struckRegionLeft χ A₀ b₀ B₀ Pm μ Fbar lm v =
      -((Real.pi ^ 2 / Pm ^ 2 : ℝ) * (χ 0 * A₀)) *
          (1 / (‖v‖ : ℂ) ^ 2 - 1 / ((‖v‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2)) +
        (Real.pi : ℂ) * uvCompensator Fbar * uvBump μ (‖v‖ ^ 2) := by
  have h2 : 0 < Pm - lm := sub_pos.mpr h1
  set K : ℂ := ((Real.pi ^ 2 / Pm ^ 2 : ℝ) : ℂ) with hK
  have hF : ∀ w : (EuclideanSpace ℝ (Fin 2)), w ≠ 0 → limUnder (𝓝[>] 0)
      (struckLeftK (fun p => χ p * (A₀ + B₀ w)) (fun p => χ p * b₀) Pm lm 0 w) =
      K * χ 0 * b₀ / (2 * (Pm - lm)) +
        (-(K * (χ 0 * A₀)) + (-(K * χ 0) • B₀) w) / ((‖w‖ : ℂ) ^ 2) := by
    intro w hw
    have hwn : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have c2 : (Pm : ℂ) - lm ≠ 0 := by exact_mod_cast h2.ne'
    rw [(tendsto_struckLeftK _ _ h0 h1 (by rwa [struckRel_zero])).limUnder_eq, struckRel_zero, ← hK]
    simp only [struckLoopPlus, norm_zero, zero_sub, norm_neg, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  simp only [struckRegionLeft]
  rw [uvSubtractionRay_of_form _ hF Fbar μ hv, hF v hv]
  ring

/-- **[P5.V.d2]** As `struckRegionLeft_eq`, loop right of the cut. -/
theorem struckRegionRight_eq (χ : ℝ → ℂ) (A₀ b₀ : ℂ) (B₀ : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ) {Pm μ lm : ℝ}
    (Fbar : ℂ → ℝ → ℂ) (h0 : 0 < lm) (h1 : lm < Pm) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    struckRegionRight χ A₀ b₀ B₀ Pm μ Fbar lm v =
      -((Real.pi ^ 2 / Pm ^ 2 : ℝ) * (χ 0 * A₀)) *
          (1 / (‖v‖ : ℂ) ^ 2 - 1 / ((‖v‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2)) +
        (Real.pi : ℂ) * uvCompensator Fbar * uvBump μ (‖v‖ ^ 2) := by
  set K : ℂ := ((Real.pi ^ 2 / Pm ^ 2 : ℝ) : ℂ) with hK
  have hF : ∀ w : (EuclideanSpace ℝ (Fin 2)), w ≠ 0 → limUnder (𝓝[>] 0)
      (struckRightK (fun p => χ p * (A₀ + B₀ w)) (fun p => χ p * b₀) Pm lm 0 w) =
      -(K * χ 0 * b₀ / (2 * lm)) +
        (-(K * (χ 0 * A₀)) + (-(K * χ 0) • B₀) w) / ((‖w‖ : ℂ) ^ 2) := by
    intro w hw
    have hwn : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have c0 : (lm : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    rw [(tendsto_struckRightK _ _ h0 h1 (by rwa [struckRel_zero])).limUnder_eq, struckRel_zero, ← hK]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  simp only [struckRegionRight]
  rw [uvSubtractionRay_of_form _ hF Fbar μ hv, hF v hv]
  ring

/-- **[P5.V.d2] The region term `T_{T}` of the struck-line graph, all three cuts**, at fixed outer variables: the
real cut and the two virtual cuts with their ray subtractions. `A₀ = α₀ + α₁ l⁻`. -/
noncomputable def struckRegion (χ : ℝ → ℂ) (α₀ α₁ b₀ : ℂ) (B₀ : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ) (Pm μ : ℝ)
    (FL FR : ℝ → ℂ → ℝ → ℂ) (z : Momentum) : ℂ :=
  struckRealK (fun p => χ p * (α₀ + α₁ * z.1 + B₀ z.2)) (fun p => χ p * b₀) Pm z.1 0 z.2 +
    struckRegionLeft χ (α₀ + α₁ * z.1) b₀ B₀ Pm μ (FL z.1) z.1 z.2 +
    struckRegionRight χ (α₀ + α₁ * z.1) b₀ B₀ Pm μ (FR z.1) z.1 z.2

set_option maxHeartbeats 1600000 in
/-- **[P5.V.d2] The region term `T_{T}` of the struck line is integrable**, its three cuts together, over
`0 < l⁻ < q⁻` and all `l_T`. `χ` is the target amplitude as a function of `P̂⁺ = k̂⁺ + q⁺`: constant up to the
end `e = 1 − x` of the support and `0` beyond it (the spacelike witness). The compensators are only assumed
integrable in `l⁻`. Corners: `l_T → 0` (real against virtual), `l⁻ → 0`, `l⁻ → q⁻` (area of the
support of the real cut), `l_T → ∞` (ray subtraction). -/
theorem integrableOn_struckRegion {e Pm μ : ℝ} (he : 0 < e) (hP : 0 < Pm) (hμ : 0 < μ)
    (χ : ℝ → ℂ) (hχ1 : ∀ p, 0 ≤ p → p ≤ e → χ p = χ 0) (hχ2 : ∀ p, e < p → χ p = 0)
    (α₀ α₁ b₀ : ℂ) (B₀ : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℂ) (FL FR : ℝ → ℂ → ℝ → ℂ)
    (hC : IntegrableOn (fun lm => uvCompensator (FL lm) + uvCompensator (FR lm)) (Ioo 0 Pm)) :
    IntegrableOn (struckRegion χ α₀ α₁ b₀ B₀ Pm μ FL FR) (Ioo 0 Pm ×ˢ univ) := by
  classical
  set K : ℝ := Real.pi ^ 2 / Pm ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set D := struckDisc e Pm 0 with hD
  have hDm : MeasurableSet D := measurableSet_struckDisc e Pm 0
  let Cz : ℝ → ℂ := fun lm => uvCompensator (FL lm) + uvCompensator (FR lm)
  let α : ℝ → ℂ := fun lm => α₀ + α₁ * lm
  -- closed form of the sum
  let G₁ : Momentum → ℂ := D.indicator fun z =>
    2 * K * χ 0 * (B₀ z.2) / ((‖z.2‖ : ℂ) ^ 2) + K * χ 0 * b₀ / z.1 +
      2 * K * χ 0 * α z.1 / ((‖z.2‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2)
  let G₂ : Momentum → ℂ := Dᶜ.indicator fun z =>
    -(2 * K * χ 0 * α z.1) * (1 / (‖z.2‖ : ℂ) ^ 2 - 1 / ((‖z.2‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2))
  let G₃ : Momentum → ℂ := fun z => Cz z.1 * ((Real.pi : ℂ) * uvBump μ (‖z.2‖ ^ 2))
  have hSm : MeasurableSet (Ioo (0 : ℝ) Pm ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2)))) := measurableSet_Ioo.prod .univ
  have hz0 : ∀ᵐ z : Momentum, z.2 ≠ 0 := by
    have := ae_struckRel_ne_zero 1 0
    exact this.mono fun z hz => by rwa [struckRel_zero] at hz
  have hdisc : ∀ z : Momentum, z.1 ∈ Ioo 0 Pm →
      (z ∈ D ↔ ‖z.2‖ ^ 2 ≤ 2 * e * (z.1 * (Pm - z.1)) / Pm) := by
    intro z hz
    simp only [hD, struckDisc, mem_ofPred_eq, struckRel_zero]
    exact ⟨fun h => h.2.2, fun h => ⟨hz.1, hz.2, h⟩⟩
  have hform : ∀ z : Momentum, z.1 ∈ Ioo 0 Pm → z.2 ≠ 0 →
      struckRegion χ α₀ α₁ b₀ B₀ Pm μ FL FR z = G₁ z + G₂ z + G₃ z := by
    intro z hz hv
    have h0 : 0 < z.1 := hz.1
    have h2 : 0 < Pm - z.1 := sub_pos.mpr hz.2
    have hvn : (‖z.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    have c0 : (z.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    have hpl : struckPlusReal Pm z.1 0 z.2 = Pm / (2 * z.1 * (Pm - z.1)) * ‖z.2‖ ^ 2 := by
      have := struckPlusReal_sub h0.ne' h2.ne' hP.ne' 0 z.2
      rwa [struckRel_zero, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at this
    rw [struckRegion, struckRegionLeft_eq χ _ b₀ B₀ _ hz.1 hz.2 hv,
      struckRegionRight_eq χ _ b₀ B₀ _ hz.1 hz.2 hv, struckRealK_eq _ _ hz.1 hz.2, struckRel_zero,
      ← hK]
    have hG3 : G₃ z = (Real.pi : ℂ) * uvCompensator (FL z.1) * uvBump μ (‖z.2‖ ^ 2) +
        (Real.pi : ℂ) * uvCompensator (FR z.1) * uvBump μ (‖z.2‖ ^ 2) := by
      simp only [G₃, Cz]; ring
    by_cases hmem : z ∈ D
    · have hle : struckPlusReal Pm z.1 0 z.2 ≤ e := by
        have := struckPlusReal_sub_le hmem
        rwa [norm_zero, zero_pow two_ne_zero, zero_div, sub_zero] at this
      have hχ : χ (struckPlusReal Pm z.1 0 z.2) = χ 0 :=
        hχ1 _ (by rw [hpl]; positivity) hle
      have g1 : G₁ z = _ := indicator_of_mem hmem _
      have g2 : G₂ z = 0 := indicator_of_notMem (fun h : z ∈ Dᶜ => h hmem) _
      rw [g1, g2, hG3, hχ]
      simp only [α]
      have e1 : (K : ℂ) * (2 * (χ 0 * (α₀ + α₁ * z.1 + B₀ z.2) +
          χ 0 * b₀ * ((‖z.2‖ ^ 2 / (2 * z.1) : ℝ) : ℂ))) / ((‖z.2‖ ^ 2 : ℝ) : ℂ) =
          2 * K * χ 0 * (α₀ + α₁ * z.1) / (‖z.2‖ : ℂ) ^ 2 +
            2 * K * χ 0 * (B₀ z.2) / ((‖z.2‖ : ℂ) ^ 2) + K * χ 0 * b₀ / z.1 := by
        push_cast
        field_simp
      rw [e1]
      ring
    · have hlt : e < struckPlusReal Pm z.1 0 z.2 := by
        rw [hdisc z hz, not_le, div_lt_iff₀ hP] at hmem
        rw [hpl, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        linarith
      have g1 : G₁ z = 0 := indicator_of_notMem hmem _
      have g2 : G₂ z = _ := indicator_of_mem (show z ∈ Dᶜ from hmem) _
      rw [g1, g2, hG3, hχ2 _ hlt]
      simp only [α, zero_mul, add_zero, mul_zero, zero_div]
      ring
  -- bounds
  set A₁ : ℝ := ‖α₀‖ + ‖α₁‖ * Pm with hA₁
  have hα : ∀ x ∈ Ioo 0 Pm, ‖α x‖ ≤ A₁ := by
    intro x hx
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hx.1.le]
    exact mul_le_mul_of_nonneg_left hx.2.le (norm_nonneg _)
  have hA0 : 0 ≤ A₁ := by positivity
  set X : ℝ := ‖χ 0‖ with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  set M : ℝ := e * Pm / 2 with hM
  have hvM : ∀ z ∈ D, ‖z.2‖ ^ 2 ≤ M := by
    intro z hz
    have h3 := hz.2.2
    rw [struckRel_zero] at h3
    refine h3.trans ?_
    rw [div_le_iff₀ hP, hM]
    nlinarith [sq_nonneg (z.1 - Pm / 2), he]
  have hrb : ∀ v : (EuclideanSpace ℝ (Fin 2)), v ≠ 0 → 0 < rayBound μ v := fun v hv => by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv
    unfold rayBound; positivity
  have b1 : IntegrableOn G₁ (Ioo 0 Pm ×ˢ univ) := by
    have i1 : Integrable (D.indicator fun z : Momentum => (z.1 * (Pm - z.1))⁻¹) :=
      (integrable_indicator_iff hDm).mpr (integrableOn_struckDisc he hP 0)
    have i2 : IntegrableOn (fun z : Momentum => (1 : ℝ) * rayBound μ z.2) (Ioo 0 Pm ×ˢ univ) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (integrableOn_const (by simp))
        (integrable_rayBound hμ)
    refine Integrable.mono' ((i1.integrableOn.const_mul (K * X * ‖b₀‖ * Pm)).add
      (i2.const_mul (2 * K * X * ‖B₀‖ * (M + μ ^ 2) + 2 * K * X * A₁ * (M + 1)))) ?_ ?_
    · refine (Measurable.indicator ?_ hDm).aestronglyMeasurable
      have hBm : Measurable fun z : Momentum => B₀ z.2 := B₀.continuous.measurable.comp measurable_snd
      have hn : Measurable fun z : Momentum => ((‖z.2‖ : ℝ) : ℂ) :=
        measurable_ofReal.comp measurable_snd.norm
      have h1 : Measurable fun z : Momentum => (z.1 : ℂ) := measurable_ofReal.comp measurable_fst
      exact (((hBm.const_mul _).div (hn.pow_const 2)).add (measurable_const.div h1)).add
        (((measurable_const.add (h1.const_mul _)).const_mul _).div ((hn.pow_const 2).add_const _))
    · filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hz0] with z hz hv
      have hz1 : z.1 ∈ Ioo 0 Pm := hz.1
      have h0 : 0 < z.1 := hz1.1
      have h2 : 0 < Pm - z.1 := sub_pos.mpr hz1.2
      have hn : 0 < ‖z.2‖ := norm_pos_iff.mpr hv
      have hr := hrb z.2 hv
      by_cases hmem : z ∈ D
      · have g1 : G₁ z = _ := indicator_of_mem hmem _
        simp only [Pi.add_apply]
        rw [g1, indicator_of_mem hmem]
        have hM' := hvM z hmem
        have t1 : ‖2 * (K : ℂ) * χ 0 * (B₀ z.2) / ((‖z.2‖ : ℂ) ^ 2)‖ ≤
            2 * K * X * ‖B₀‖ * (M + μ ^ 2) * rayBound μ z.2 := by
          have hd : ‖(‖z.2‖ : ℂ) ^ 2‖ = ‖z.2‖ ^ 2 := by
            rw [norm_pow, norm_real, norm_norm]
          rw [norm_div, hd, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
            Real.norm_of_nonneg hK0.le, div_le_iff₀ (by positivity)]
          have hB := B₀.le_opNorm z.2
          have hr1 : ‖z.2‖ ≤ (M + μ ^ 2) * rayBound μ z.2 * ‖z.2‖ ^ 2 := by
            have : (M + μ ^ 2) * rayBound μ z.2 * ‖z.2‖ ^ 2 =
                ‖z.2‖ * ((M + μ ^ 2) / (‖z.2‖ ^ 2 + μ ^ 2)) := by
              rw [rayBound]; field_simp
            rw [this]
            exact le_mul_of_one_le_right hn.le ((one_le_div (by positivity)).mpr (by linarith))
          calc 2 * K * ‖χ 0‖ * ‖B₀ z.2‖ ≤ 2 * K * X * (‖B₀‖ * ‖z.2‖) := by gcongr
            _ ≤ 2 * K * X * (‖B₀‖ * ((M + μ ^ 2) * rayBound μ z.2 * ‖z.2‖ ^ 2)) := by gcongr
            _ = _ := by ring
        have t2 : ‖(K : ℂ) * χ 0 * b₀ / z.1‖ ≤ K * X * ‖b₀‖ * Pm * (z.1 * (Pm - z.1))⁻¹ := by
          rw [norm_div, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hK0.le,
            Real.norm_of_nonneg h0.le, ← hX, div_eq_mul_inv, mul_assoc (K * X * ‖b₀‖)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          have : z.1⁻¹ * (z.1 * (Pm - z.1)) = Pm - z.1 := by field_simp
          rw [this]; linarith
        have t3 : ‖2 * (K : ℂ) * χ 0 * α z.1 / ((‖z.2‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2)‖ ≤
            2 * K * X * A₁ * (M + 1) * rayBound μ z.2 := by
          have hd : ‖(‖z.2‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2‖ = ‖z.2‖ ^ 2 + μ ^ 2 := by
            rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, norm_real,
              Real.norm_of_nonneg (by positivity)]
          rw [norm_div, hd, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
            Real.norm_of_nonneg hK0.le, div_le_iff₀ (by positivity)]
          have hr1 : 1 ≤ (M + 1) * rayBound μ z.2 * (‖z.2‖ ^ 2 + μ ^ 2) := by
            have : (M + 1) * rayBound μ z.2 * (‖z.2‖ ^ 2 + μ ^ 2) = (M + 1) / ‖z.2‖ := by
              rw [rayBound]; field_simp
            rw [this, one_le_div hn]
            nlinarith [sq_nonneg (‖z.2‖ - 1)]
          calc 2 * K * ‖χ 0‖ * ‖α z.1‖ ≤ 2 * K * X * A₁ * 1 := by
                rw [mul_one]; gcongr; exact hα _ hz1
            _ ≤ 2 * K * X * A₁ * ((M + 1) * rayBound μ z.2 * (‖z.2‖ ^ 2 + μ ^ 2)) := by gcongr
            _ = _ := by ring
        refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2))
          t3).trans (le_of_eq ?_))
        ring
      · have g1 : G₁ z = 0 := indicator_of_notMem hmem _
        simp only [Pi.add_apply]
        rw [g1, indicator_of_notMem hmem, norm_zero]
        have hM0 : 0 < M := by positivity
        positivity
  have b2 : IntegrableOn G₂ (Ioo 0 Pm ×ˢ univ) := by
    have i2 : IntegrableOn (fun z : Momentum =>
        (Real.sqrt (z.1 * (Pm - z.1)))⁻¹ * rayBound μ z.2) (Ioo 0 Pm ×ˢ univ) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact Integrable.mul_prod (integrableOn_inv_sqrt_mul hP) (integrable_rayBound hμ)
    refine Integrable.mono' (i2.const_mul (2 * K * X * A₁ * μ ^ 2 * Real.sqrt (Pm / (2 * e)))) ?_ ?_
    · refine (Measurable.indicator ?_ hDm.compl).aestronglyMeasurable
      have hn : Measurable fun z : Momentum => ((‖z.2‖ : ℝ) : ℂ) :=
        measurable_ofReal.comp measurable_snd.norm
      have h1 : Measurable fun z : Momentum => (z.1 : ℂ) := measurable_ofReal.comp measurable_fst
      exact (((measurable_const.add (h1.const_mul _)).const_mul _).neg).mul
        ((measurable_const.div (hn.pow_const 2)).sub
          (measurable_const.div ((hn.pow_const 2).add_const _)))
    · filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hz0] with z hz hv
      have hz1 : z.1 ∈ Ioo 0 Pm := hz.1
      have h0 : 0 < z.1 := hz1.1
      have h2 : 0 < Pm - z.1 := sub_pos.mpr hz1.2
      have hn : 0 < ‖z.2‖ := norm_pos_iff.mpr hv
      have hr := hrb z.2 hv
      by_cases hmem : z ∈ D
      · have g2 : G₂ z = 0 := indicator_of_notMem (fun h : z ∈ Dᶜ => h hmem) _
        rw [g2, norm_zero]
        positivity
      · have g2 : G₂ z = _ := indicator_of_mem (show z ∈ Dᶜ from hmem) _
        rw [g2]
        have hvn : (‖z.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn.ne'
        have e1 : (1 / (‖z.2‖ : ℂ) ^ 2 - 1 / ((‖z.2‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2)) =
            ((μ ^ 2 * (rayBound μ z.2 * ‖z.2‖⁻¹) : ℝ) : ℂ) := by
          have e2 : 1 / ‖z.2‖ ^ 2 - 1 / (‖z.2‖ ^ 2 + μ ^ 2) =
              μ ^ 2 * (rayBound μ z.2 * ‖z.2‖⁻¹) := by
            rw [rayBound]; field_simp; ring
          rw [← e2]; push_cast; ring
        rw [e1, norm_mul, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
          norm_real, Real.norm_of_nonneg hK0.le, Real.norm_of_nonneg (by positivity), ← hX]
        have hs : ‖z.2‖⁻¹ ≤ Real.sqrt (Pm / (2 * e)) * (Real.sqrt (z.1 * (Pm - z.1)))⁻¹ := by
          rw [hdisc z hz1, not_le] at hmem
          rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
          refine Real.le_sqrt_of_sq_le ?_
          rw [inv_pow]
          have e3 : Pm / (2 * e) * (z.1 * (Pm - z.1))⁻¹ =
              (2 * e * (z.1 * (Pm - z.1)) / Pm)⁻¹ := by field_simp
          rw [e3]
          exact inv_anti₀ (by positivity) hmem.le
        calc 2 * K * X * ‖α z.1‖ * (μ ^ 2 * (rayBound μ z.2 * ‖z.2‖⁻¹))
            ≤ 2 * K * X * A₁ * (μ ^ 2 * (rayBound μ z.2 *
                (Real.sqrt (Pm / (2 * e)) * (Real.sqrt (z.1 * (Pm - z.1)))⁻¹))) := by
              gcongr
              exact hα _ hz1
          _ = _ := by ring
  have b3 : IntegrableOn G₃ (Ioo 0 Pm ×ˢ univ) := by
    have hb : Integrable fun v : (EuclideanSpace ℝ (Fin 2)) => (Real.pi : ℂ) * uvBump μ (‖v‖ ^ 2) := by
      refine Integrable.mono' ((integrable_rayBound hμ).const_mul (Real.pi * μ)) ?_ ?_
      · refine Measurable.aestronglyMeasurable (Measurable.const_mul ?_ _)
        unfold uvBump
        exact measurable_ofReal.comp (by fun_prop)
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))] with v hv
        rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left (norm_uvBump_le_rayBound hμ hv) Real.pi_pos.le
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact Integrable.mul_prod hC hb
  refine ((b1.add b2).add b3).congr ?_
  filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae hz0] with z hz hv
  exact (hform z hz.1 hv).symm

end LF

end DISFact
