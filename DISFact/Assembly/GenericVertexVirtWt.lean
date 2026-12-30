import DISFact.Assembly.GenericVertexVirtKer
import DISFact.Assembly.GenericVertexReal

/-!
# [P5.G.v] Integrals over the target leg with a singularity at `k² = 0`

In the variables `z = (k⁻, k_T)` the virtuality `κ = -k²` falls at least like `-2 X k⁻` at fixed `k_T`. So `κ^{-3/4}` is integrable
over `k⁻` with a bound that does not depend on `q⁻`, for any support of the density in `k⁻`. The rest of the integral converges by
the decay of H3, `2 N₀ > 3`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology
open scoped ENNReal

set_option maxHeartbeats 1600000

/-- **[P5.G.v.d6]** The singular weight `1 + κ^{-3/4}` on `κ > 0`. -/
noncomputable def gU (κ : ℝ) : ℝ := if 0 < κ then 1 + κ ^ (-(3 / 4) : ℝ) else 1

/-- **[P5.G.v.d7]** The part of the weight near `κ = 0`. -/
noncomputable def gSing (t : ℝ) : ℝ := (Ioo (0 : ℝ) 1).indicator (fun t => t ^ (-(3 / 4) : ℝ)) t

/-- **[P5.G.v.d8]** The integrable decay weight `S^{-5/2}`. -/
noncomputable def gW (z : LF.Momentum) : ℝ := gS z.1 (‖z.2‖ ^ 2) ^ (-(5 / 2) : ℝ)

/-- **[P5.G.v.d9]** The virtuality of the exact target leg in the variables `z = (k⁻, k_T)`. -/
noncomputable def gKz (X q : ℝ) (z : LF.Momentum) : ℝ := gKap X q (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q)

/-- **[P5.G.v.d10]** The edge weight: small `K⁻`, where `k⁺` is close to `P⁺`. -/
noncomputable def gH (q : ℝ) (z : LF.Momentum) : ℝ := if 0 < z.1 + q ∧ z.1 + q < q / 2 ∧ ‖z.2‖ ^ 2 ≤ 2 * (z.1 + q) then q / (z.1 + q) else 0

/-- **[P5.G.v.8]** The weights are measurable. -/
theorem gWeights_meas : Measurable gU ∧ Measurable gSing ∧ Measurable gW ∧ (∀ X q, Measurable (gKz X q)) ∧ ∀ q, Measurable (gH q) := by
  refine ⟨?_, ?_, ?_, fun X q => ?_, fun q => ?_⟩
  · unfold gU
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  · unfold gSing
    exact Measurable.indicator (by fun_prop) measurableSet_Ioo
  · unfold gW gS; fun_prop
  · unfold gKz gKap; fun_prop
  · unfold gH
    have m1 : Measurable fun z : LF.Momentum => z.1 + q := by fun_prop
    have m2 : Measurable fun z : LF.Momentum => ‖z.2‖ ^ 2 := by fun_prop
    have m3 : Measurable fun z : LF.Momentum => 2 * (z.1 + q) := by fun_prop
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    have t1 : MeasurableSet {z : LF.Momentum | 0 < z.1 + q} := measurableSet_lt measurable_const m1
    have t2 : MeasurableSet {z : LF.Momentum | z.1 + q < q / 2} := measurableSet_lt m1 measurable_const
    exact t1.inter (t2.inter (measurableSet_le m2 m3))

/-- **[P5.G.v.9]** The weights are nonnegative; `1 ≤ gU ≤ 2 + gSing`. -/
theorem gWeights_nonneg : (∀ t, 1 ≤ gU t ∧ gU t ≤ 2 + gSing t) ∧ (∀ t, 0 ≤ gSing t) ∧ (∀ z, 0 ≤ gW z) ∧ ∀ q z, 0 < q → 0 ≤ gH q z := by
  have h0 : ∀ t, 0 ≤ gSing t := fun t => by
    unfold gSing
    exact indicator_nonneg (fun s (hs : s ∈ Ioo (0 : ℝ) 1) => Real.rpow_nonneg hs.1.le _) t
  refine ⟨fun t => ?_, h0, fun z => by unfold gW gS; positivity, fun q z hq => ?_⟩
  · have := h0 t
    unfold gU
    split_ifs with h
    · refine ⟨by linarith [Real.rpow_nonneg h.le (-(3 / 4) : ℝ)], ?_⟩
      rcases lt_or_ge t 1 with h1 | h1
      · unfold gSing; rw [indicator_of_mem (show t ∈ Ioo (0 : ℝ) 1 from ⟨h, h1⟩)]; linarith
      · linarith [Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-(3 / 4) : ℝ) ≤ 0)]
    · exact ⟨le_rfl, by linarith⟩
  · unfold gH; split_ifs with h
    · exact div_nonneg hq.le h.1.le
    · exact le_rfl

/-- **[P5.G.v.10]** `κ^{-3/4}` is integrable near `0`. -/
theorem lintegral_gSing : ∫⁻ t, ENNReal.ofReal (gSing t) < ∞ := by
  have h : Integrable gSing := by
    unfold gSing
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)
  have := h.2
  rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall gWeights_nonneg.2.1)] at this

/-- **[P5.G.v.11] The singularity at `κ = 0` in one variable:** if `κ` falls with slope at least `a`, the integral of `κ^{-3/4}` near
`κ = 0` is at most a constant over `a`. -/
theorem lintegral_sing_comp {f f' : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s) {a : ℝ} (ha : 0 < a)
    (hd : ∀ u ∈ s, HasDerivWithinAt f (f' u) s u) (hf : ∀ u ∈ s, f' u ≤ -a) (hi : InjOn f s) :
    ∫⁻ u in s, ENNReal.ofReal (gSing (f u)) ≤ (ENNReal.ofReal a)⁻¹ * ∫⁻ t, ENNReal.ofReal (gSing t) := by
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hs hd hi (fun t => ENNReal.ofReal (gSing t))
  have h2 : ENNReal.ofReal a * ∫⁻ u in s, ENNReal.ofReal (gSing (f u)) ≤ ∫⁻ t, ENNReal.ofReal (gSing t) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc _ ≤ ∫⁻ u in s, ENNReal.ofReal |f' u| * ENNReal.ofReal (gSing (f u)) := by
          refine setLIntegral_mono' hs fun u hu => ?_
          gcongr
          have := hf u hu
          rw [abs_of_nonpos (by linarith)]; linarith
      _ = _ := h1.symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have a0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl a0) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h2

/-- **[P5.G.v.12]** The decay weight against its two factors. -/
theorem gW_le (z : LF.Momentum) : gW z ≤ (1 + ‖z.2‖ ^ 2) ^ (-(5 / 2) : ℝ) ∧
    gW z ≤ (1 + ‖z.1‖) ^ (-(5 / 4) : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-(5 / 4) : ℝ) := by
  have h1 : 1 + ‖z.2‖ ^ 2 ≤ gS z.1 (‖z.2‖ ^ 2) := by unfold gS; linarith [abs_nonneg z.1]
  have h2 : 1 + ‖z.1‖ ≤ gS z.1 (‖z.2‖ ^ 2) := by unfold gS; rw [Real.norm_eq_abs]; nlinarith [sq_nonneg ‖z.2‖]
  have p1 : 0 < 1 + ‖z.2‖ ^ 2 := by positivity
  have p2 : 0 < 1 + ‖z.1‖ := by positivity
  refine ⟨Real.rpow_le_rpow_of_nonpos p1 h1 (by norm_num), ?_⟩
  unfold gW
  rw [show (-(5 / 2) : ℝ) = -(5 / 4) + -(5 / 4) by norm_num, Real.rpow_add (p1.trans_le h1)]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos p2 h2 (by norm_num)) (Real.rpow_le_rpow_of_nonpos p1 h1 (by norm_num))
    (Real.rpow_nonneg (p1.trans_le h1).le _) (by positivity)

/-- **[P5.G.v.13] The integral of the decay weight with the singular factor** is bounded by a constant that depends only on the slope. -/
theorem lintegral_gW_gU {a : ℝ} (ha : 0 < a) : ∃ E : ℝ≥0∞, E ≠ ∞ ∧ ∀ (s : Set ℝ) (κ : LF.Momentum → ℝ), MeasurableSet s → Measurable κ →
    (∀ v, ∃ f' : ℝ → ℝ, (∀ u ∈ s, HasDerivWithinAt (fun u => κ (u, v)) (f' u) s u) ∧ (∀ u ∈ s, f' u ≤ -a) ∧ InjOn (fun u => κ (u, v)) s) →
      ∫⁻ z in s ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 2))), ENNReal.ofReal (gW z * gU (κ z)) ≤ E := by
  obtain ⟨mU, mS, mW, -, -⟩ := gWeights_meas
  obtain ⟨nU, nS, nW, -⟩ := gWeights_nonneg
  have i1 : Integrable fun u : ℝ => (1 + ‖u‖) ^ (-(5 / 4) : ℝ) := integrable_one_add_norm (by simp; norm_num)
  have i2 : Integrable fun v : EuclideanSpace ℝ (Fin 2) => (1 + ‖v‖ ^ 2) ^ (-(5 / 4) : ℝ) := by
    have := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (μ := volume) (r := 5 / 2) (by simp; norm_num)
    refine this.congr (Eventually.of_forall fun v => ?_); norm_num
  have i3 : Integrable fun v : EuclideanSpace ℝ (Fin 2) => (1 + ‖v‖ ^ 2) ^ (-(5 / 2) : ℝ) := by
    have := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (μ := volume) (r := 5) (by simp; norm_num)
    refine this.congr (Eventually.of_forall fun v => ?_); norm_num
  have i4 : Integrable gW := by
    refine (i1.mul_prod i2).mono' mW.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (nW z)]; exact (gW_le z).2
  have fin : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}, Integrable g μ → ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≠ ∞ :=
    fun hg => (hg.lintegral_lt_top).ne
  refine ⟨2 * (∫⁻ z, ENNReal.ofReal (gW z)) + (∫⁻ v : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(5 / 2) : ℝ))) *
    ((ENNReal.ofReal a)⁻¹ * ∫⁻ t, ENNReal.ofReal (gSing t)), ?_, fun s κ hs hκ hd => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (fin i4), ENNReal.mul_ne_top (fin i3)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 ha).ne') lintegral_gSing.ne)⟩
  · have pt : ∀ z, ENNReal.ofReal (gW z * gU (κ z)) ≤ 2 * ENNReal.ofReal (gW z) +
        ENNReal.ofReal ((1 + ‖z.2‖ ^ 2) ^ (-(5 / 2) : ℝ)) * ENNReal.ofReal (gSing (κ z)) := fun z => by
      have h1 : gW z * gU (κ z) ≤ 2 * gW z + (1 + ‖z.2‖ ^ 2) ^ (-(5 / 2) : ℝ) * gSing (κ z) := by
        have := mul_le_mul_of_nonneg_left (nU (κ z)).2 (nW z)
        have := mul_le_mul_of_nonneg_right (gW_le z).1 (nS (κ z))
        linarith
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (nW z)) (mul_nonneg (by positivity) (nS _)), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_mul (by positivity)]
      simp
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    refine add_le_add (mul_le_mul_right (setLIntegral_le_lintegral _ _) _) ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ (by fun_prop)]
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_mono fun v => ?_
    dsimp only
    rw [lintegral_const_mul _ (by fun_prop)]
    obtain ⟨f', h1, h2, h3⟩ := hd v
    gcongr
    exact lintegral_sing_comp hs ha h1 h2 h3

/-- **[P5.G.v.14] The edge weight:** its integral is at most `π q²`. -/
theorem lintegral_gH {q : ℝ} (hq : 0 < q) : ∫⁻ z, ENNReal.ofReal (gH q z) ≤ ENNReal.ofReal (Real.pi * q ^ 2) := by
  have mH := gWeights_meas.2.2.2.2 q
  rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
  have pt : ∀ u : ℝ, ∫⁻ v : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (gH q (u, v)) ≤
      (Ioo (-q) (q / 2 - q)).indicator (fun _ => ENNReal.ofReal (2 * Real.pi * q)) u := fun u => by
    by_cases hu : u ∈ Ioo (-q) (q / 2 - q)
    · have h0 : 0 < u + q := by linarith [hu.1]
      rw [indicator_of_mem hu]
      have h1 : ∀ v : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (gH q (u, v)) ≤
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * (u + q)))).indicator (fun _ => ENNReal.ofReal (q / (u + q))) v :=
        fun v => by
        unfold gH; dsimp only
        split_ifs with h
        · rw [indicator_of_mem (mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le h.2.2))]
        · simp
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const, EuclideanSpace.volume_closedBall_fin_two,
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      field_simp
    · rw [indicator_of_notMem hu]
      refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun v => ?_))
      unfold gH; dsimp only
      rw [ite_eq_right fun h => hu ⟨by linarith [h.1], by linarith [h.2.1]⟩]; simp
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- **[P5.G.v.15]** The slope of the exact virtuality in `k⁻` at fixed `k_T`. -/
theorem gKz_slope {X q : ℝ} (hX : 0 < X) (hq : 0 < q) (v : EuclideanSpace ℝ (Fin 2)) : ∃ f' : ℝ → ℝ,
    (∀ u ∈ Ioi (-q), HasDerivWithinAt (fun u => gKz X q (u, v)) (f' u) (Ioi (-q)) u) ∧ (∀ u ∈ Ioi (-q), f' u ≤ -(2 * X)) ∧
      InjOn (fun u => gKz X q (u, v)) (Ioi (-q)) := by
  have e : ∀ u ∈ Ioi (-q), gKz X q (u, v) = -2 * X * u + ‖v‖ ^ 2 * q / (u + q) := fun u hu => by
    have h0 : u + q ≠ 0 := by have := mem_Ioi.1 hu; linarith
    unfold gKz gKap; dsimp only; field_simp; ring
  refine ⟨fun u => -2 * X + -(‖v‖ ^ 2 * q) / (u + q) ^ 2, fun u hu => ?_, fun u hu => ?_, fun u hu w hw h => ?_⟩
  · have h0 : u + q ≠ 0 := by have := mem_Ioi.1 hu; linarith
    have d1 : HasDerivAt (fun u : ℝ => -2 * X * u + ‖v‖ ^ 2 * q / (u + q)) (-2 * X + -(‖v‖ ^ 2 * q) / (u + q) ^ 2) u := by
      have a1 := (hasDerivAt_id u).const_mul (-2 * X)
      have a2 := ((hasDerivAt_id u).add_const q).fun_inv h0 |>.const_mul (‖v‖ ^ 2 * q)
      refine (a1.add a2).congr_deriv ?_
      simp only [id_eq]; ring
    exact d1.hasDerivWithinAt.congr e (e u hu)
  · have : 0 ≤ ‖v‖ ^ 2 * q / (u + q) ^ 2 := by positivity
    dsimp only; rw [neg_div]; linarith
  · have h0 : 0 < u + q := by have := mem_Ioi.1 hu; linarith
    have h1 : 0 < w + q := by have := mem_Ioi.1 hw; linarith
    dsimp only at h
    rw [e u hu, e w hw] at h
    have h2 : (w - u) * (2 * X + ‖v‖ ^ 2 * q / ((u + q) * (w + q))) = 0 := by
      have : ‖v‖ ^ 2 * q / (u + q) - ‖v‖ ^ 2 * q / (w + q) = (w - u) * (‖v‖ ^ 2 * q / ((u + q) * (w + q))) := by field_simp; ring
      linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · have : 0 ≤ ‖v‖ ^ 2 * q / ((u + q) * (w + q)) := by positivity
      linarith

/-- **[P5.G.v.d11]** The total weight: decay times the singular factors of the exact leg and of the region at `k⁺ = x`. -/
noncomputable def gB (x X q : ℝ) (z : LF.Momentum) : ℝ :=
  (if 0 < z.1 + q then gW z * gU (gKz X q z) else 0) + gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1)

/-- **[P5.G.v.16] The bound of an integral over the target leg by a pointwise bound,** uniform in `q⁻`. -/
theorem gB_integral {d : ℝ} (hd : 0 < d) : ∃ E : ℝ, 0 ≤ E ∧ ∀ (x X q B B' : ℝ) (F : LF.Momentum → ℂ), d ≤ x → d ≤ X → 0 < q → 0 ≤ B → 0 ≤ B' →
    Measurable F → (∀ z, ‖F z‖ ≤ B * gB x X q z + B' * gH q z) → Integrable F ∧ ‖∫ z, F z‖ ≤ E * (B + B' * q ^ 2) := by
  obtain ⟨mU, -, mW, mK, mH⟩ := gWeights_meas
  obtain ⟨nU, -, nW, nH⟩ := gWeights_nonneg
  obtain ⟨E, hE, h⟩ := lintegral_gW_gU (a := 2 * d) (by positivity)
  refine ⟨2 * E.toReal + Real.pi, by positivity, fun x X q B B' F hx hX hq hB hB' hF hb => ?_⟩
  have hx0 : 0 < x := by linarith
  have hX0 : 0 < X := by linarith
  have nP : ∀ z t, 0 ≤ gW z * gU t := fun z t => mul_nonneg (nW z) (by linarith [(nU t).1])
  have mP : Measurable fun z : LF.Momentum => ‖z.2‖ ^ 2 - 2 * x * z.1 := by fun_prop
  have mKz := mK X q
  have mHq := mH q
  have b1 : ∫⁻ z : LF.Momentum, ENNReal.ofReal (if 0 < z.1 + q then gW z * gU (gKz X q z) else 0) ≤ E := by
    refine le_trans (le_of_eq ?_) (h (Ioi (-q)) (gKz X q) measurableSet_Ioi (mK X q) fun v => ?_)
    · rw [← lintegral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
      refine lintegral_congr fun z => ?_
      by_cases hz : 0 < z.1 + q
      · rw [ite_eq_left hz, indicator_of_mem (show z ∈ Ioi (-q) ×ˢ univ from ⟨by simp only [mem_Ioi]; linarith, trivial⟩)]
      · rw [ite_eq_right hz, indicator_of_notMem (fun hh => hz (by have := mem_Ioi.1 hh.1; linarith)), ENNReal.ofReal_zero]
    · obtain ⟨f', g1, g2, g3⟩ := gKz_slope hX0 hq v
      exact ⟨f', g1, fun u hu => (g2 u hu).trans (by linarith), g3⟩
  have b2 : ∫⁻ z : LF.Momentum, ENNReal.ofReal (gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1)) ≤ E := by
    have := h univ (fun z => ‖z.2‖ ^ 2 - 2 * x * z.1) MeasurableSet.univ mP fun v => ⟨fun _ => -(2 * x), fun u _ => HasDerivAt.hasDerivWithinAt ?_, fun u _ => by linarith,
      fun u _ w _ h => ?_⟩
    · rwa [univ_prod_univ, Measure.restrict_univ] at this
    · have := ((hasDerivAt_id u).const_mul (2 * x)).const_sub (‖v‖ ^ 2)
      simpa using this
    · dsimp only at h
      have h1 : 2 * x * (u - w) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2 <;> linarith
  have b3 := lintegral_gH hq
  have mB : Measurable fun z : LF.Momentum => if 0 < z.1 + q then gW z * gU (gKz X q z) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have n1 : ∀ z : LF.Momentum, 0 ≤ if 0 < z.1 + q then gW z * gU (gKz X q z) else 0 := fun z => by
    split_ifs
    · exact nP _ _
    · exact le_rfl
  have tot : ∫⁻ z, ‖F z‖ₑ ≤ ENNReal.ofReal B * (E + E) + ENNReal.ofReal B' * ENNReal.ofReal (Real.pi * q ^ 2) := by
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal B * (ENNReal.ofReal (if 0 < z.1 + q then gW z * gU (gKz X q z) else 0) +
          ENNReal.ofReal (gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1))) + ENNReal.ofReal B' * ENNReal.ofReal (gH q z)) := by
          refine lintegral_mono fun z => ?_
          rw [← ofReal_norm, ← ENNReal.ofReal_add (n1 z) (nP _ _), ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hB',
            ← ENNReal.ofReal_add (mul_nonneg hB (add_nonneg (n1 z) (nP _ _))) (mul_nonneg hB' (nH q z hq))]
          exact ENNReal.ofReal_le_ofReal (hb z)
      _ = ENNReal.ofReal B * ((∫⁻ z : LF.Momentum, ENNReal.ofReal (if 0 < z.1 + q then gW z * gU (gKz X q z) else 0)) +
          ∫⁻ z : LF.Momentum, ENNReal.ofReal (gW z * gU (‖z.2‖ ^ 2 - 2 * x * z.1))) + ENNReal.ofReal B' * ∫⁻ z, ENNReal.ofReal (gH q z) := by
          rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
            lintegral_const_mul _ (by fun_prop)]
      _ ≤ _ := by gcongr
  have etot : ENNReal.ofReal B * (E + E) + ENNReal.ofReal B' * ENNReal.ofReal (Real.pi * q ^ 2) =
      ENNReal.ofReal (B * (2 * E.toReal) + B' * (Real.pi * q ^ 2)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hB', two_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal hE]
  rw [etot] at tot
  refine ⟨⟨hF.aestronglyMeasurable, tot.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  have h1 := (eNorm_integral_le_lintegral_eNorm F).trans tot
  rw [← ofReal_norm] at h1
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1).trans ?_
  have : 0 ≤ Real.pi * B := by positivity
  have : 0 ≤ 2 * E.toReal * (B' * q ^ 2) := by positivity
  nlinarith

end DISFact.NonVac
