import DISFact.Assembly.NonVacuityVertexBoundRealTot

/-!
# [P5.V.1.X11] The metric mode of the exact real cut minus the region terms, on `Re ε = -δ`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE NonVacuityPdf

/-- **[P5.V.1.X11.d23]** The endpoint part at fixed `(k⁻, k_T)`. -/
noncomputable def limV (x : ℝ) (ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ k in Ioo (0 : ℝ) 1, (bW z : ℂ) * ((gk (x + k) : ℂ) * (k : ℂ) ^ (-ε - 1) * (((x + k : ℝ) : ℂ)⁻¹ * (limA x z k : ℂ) ^ (-ε)))

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X11.23]** The limit is integrable over `(k⁻, k_T)` and splits into the two parts, which are bounded on `Re ε = -δ`. -/
theorem lim_total {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℂ, ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
    ‖limH x ε‖ ≤ C ∧ ‖limU x ε‖ ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → Integrable (limZ x h ε) ∧
      ∫ z, limZ x h ε z = (∫ z, (bW z : ℂ)) * limH x ε - 2 * x * (Gamma ε * Gamma (1 - ε)) * (h : ℂ) ^ (-ε) * limU x ε := by
  obtain ⟨B, hB, hBc⟩ := line_const hδ hδ1
  have hexp : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2) := by
    rw [Measure.volume_eq_prod]; exact NonVacuityZero.integrable_exp_abs.mul_prod NonVacuityZero.integrable_gauss
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2) := ⟨_, rfl⟩
  have I0 : 0 ≤ I := hI ▸ integral_nonneg fun z => by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = 6 * x⁻¹ * (1 + 2 / x) * (1 / δ) * (Nat.factorial 1 * Real.exp 1) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have mg : Measurable fun k : ℝ => gk (x + k) := gk_props.2.2.comp (by fun_prop)
  refine ⟨6 * (x⁻¹ * (4 * B + 2 * B)) * (1 / δ) + c * I, by positivity, fun ε hε hεδ => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hBc ε hεδ
  -- the hard part
  let Fh : ℝ → ℂ := fun k => (gk (x + k) : ℂ) * (((x + k : ℝ) : ℂ)⁻¹ *
    ((2 * (1 + ε) * x - 2 * ε * (x + k : ℝ)) * betaIntegral (1 - ε) (1 - ε) - 2 * x * betaIntegral (-ε) (1 - ε)))
  have mh : Measurable Fh := by simp only [Fh]; fun_prop
  have bh : ∀ k ∈ Ioo (0 : ℝ) 1, ‖Fh k‖ ≤ 6 * (x⁻¹ * (4 * B + 2 * B)) := fun k hk => by
    have hp0 : 0 < x + k := by linarith [hk.1]
    have hp2 : x + k ≤ 2 := by linarith [hk.2]
    have g1 := gk_props.1 (x + k)
    have e1 : ‖(1 + ε : ℂ)‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have c1 : ‖2 * (1 + ε) * (x : ℂ) - 2 * ε * ((x + k : ℝ) : ℂ)‖ ≤ 4 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hp0.le, Complex.norm_ofNat]
      nlinarith [norm_nonneg ε, norm_nonneg (1 + ε)]
    have c3 : ‖(2 * x : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_ofNat]; linarith
    simp only [Fh]
    rw [norm_mul, norm_mul, norm_inv, norm_real, norm_real, Real.norm_of_nonneg g1.1, Real.norm_of_nonneg hp0.le]
    refine mul_le_mul g1.2 (mul_le_mul (inv_anti₀ hx (by linarith [hk.1])) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      (by positivity)) (by positivity) (by norm_num)
    · rw [norm_mul]; exact mul_le_mul c1 b1 (norm_nonneg _) (by norm_num)
    · rw [norm_mul]; exact mul_le_mul c3 b2 (norm_nonneg _) (by norm_num)
  obtain ⟨h1, h2⟩ := lim_integrable (x := x) hδ hεδ mh bh
  have eH : limH x ε = ∫ k in Ioo (0 : ℝ) 1, (k : ℂ) ^ (-ε - 1) * Fh k := by
    unfold limH
    refine setIntegral_congr_fun measurableSet_Ioo fun k _ => ?_
    simp only [Fh]; ring
  -- the endpoint part
  let Fv : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ → ℂ := fun z k => (gk (x + k) : ℂ) * (((x + k : ℝ) : ℂ)⁻¹ * (limA x z k : ℂ) ^ (-ε))
  have mA := (measurable_lim x 1 ε).1
  have mv : ∀ z, Measurable (Fv z) := fun z => by
    have m2 : Measurable fun k : ℝ => limA x z k := by unfold limA; fun_prop
    simp only [Fv]; fun_prop
  have bv : ∀ z : ℝ × EuclideanSpace ℝ (Fin 2), z.1 < 0 → ∀ k ∈ Ioo (0 : ℝ) 1, ‖Fv z k‖ ≤ 6 * x⁻¹ * (1 + 2 / x) * (1 + |z.1| + ‖z.2‖ ^ 2) :=
    fun z hz k hk => by
      have hp0 : 0 < x + k := by linarith [hk.1]
      have g1 := gk_props.1 (x + k)
      have a1 := (limA_bound hx hx1 hδ hδ1 hz hk hεδ).2
      have W1 : 1 ≤ 1 + |z.1| + ‖z.2‖ ^ 2 := by linarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
      simp only [Fv]
      rw [norm_mul, norm_mul, norm_inv, norm_real, norm_real, Real.norm_of_nonneg g1.1, Real.norm_of_nonneg hp0.le]
      calc _ ≤ 6 * (x⁻¹ * (1 + 2 / x * (1 + |z.1| + ‖z.2‖ ^ 2))) :=
            mul_le_mul g1.2 (mul_le_mul (inv_anti₀ hx (by linarith [hk.1])) a1 (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
        _ = 6 * x⁻¹ * (1 + 2 / x * (1 + |z.1| + ‖z.2‖ ^ 2)) := by ring
        _ ≤ 6 * x⁻¹ * ((1 + |z.1| + ‖z.2‖ ^ 2) + 2 / x * (1 + |z.1| + ‖z.2‖ ^ 2)) := by gcongr
        _ = _ := by ring
  have eV : ∀ z, limV x ε z = (bW z : ℂ) * ∫ k in Ioo (0 : ℝ) 1, (k : ℂ) ^ (-ε - 1) * Fv z k := fun z => by
    unfold limV
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun k _ => ?_
    simp only [Fv]; ring
  have nV : ∀ z, ‖limV x ε z‖ ≤ c * (Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2)) := fun z => by
    rcases le_or_gt 0 z.1 with hz | hz
    · rw [eV, bW_zero hz]; simp; positivity
    · obtain ⟨p0, -, p2⟩ := bW_div hz
      have w := weight_exp 1 z
      rw [pow_one] at w
      have h3 := (lim_integrable (x := x) hδ hεδ (mv z) (bv z hz)).2
      rw [eV, norm_mul, norm_real, Real.norm_of_nonneg p0]
      calc _ ≤ Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) * (6 * x⁻¹ * (1 + 2 / x) * (1 + |z.1| + ‖z.2‖ ^ 2) * (1 / δ)) :=
            mul_le_mul p2 h3 (norm_nonneg _) (Real.exp_pos _).le
        _ = 6 * x⁻¹ * (1 + 2 / x) * (1 / δ) * ((1 + |z.1| + ‖z.2‖ ^ 2) * Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2))) := by ring
        _ ≤ 6 * x⁻¹ * (1 + 2 / x) * (1 / δ) * (Nat.factorial 1 * Real.exp 1 * (Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left w (by positivity)
        _ = _ := by rw [hc]; ring
  have mV : AEStronglyMeasurable (limV x ε) := by
    have mb : Measurable bW := bW_integrable.1
    have m3 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (bW w.1 : ℂ) * ((gk (x + w.2) : ℂ) * (w.2 : ℂ) ^ (-ε - 1) *
        (((x + w.2 : ℝ) : ℂ)⁻¹ * (limA x w.1 w.2 : ℂ) ^ (-ε))) := by
      have m4 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => gk (x + w.2) := mg.comp measurable_snd
      have m5 : Measurable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => bW w.1 := mb.comp measurable_fst
      fun_prop
    exact (m3.stronglyMeasurable.integral_prod_right (ν := (volume : Measure ℝ).restrict (Ioo 0 1))).aestronglyMeasurable
  have iV : Integrable (limV x ε) := (hexp.const_mul c).mono' mV (Eventually.of_forall nV)
  have ib : Integrable bW := by simpa using bW_integrable.2 (g := fun _ => 1) (C := 1) measurable_const (by simp)
  have eU : limU x ε = ∫ z, limV x ε z := rfl
  refine ⟨?_, ?_, fun h h0 hh => ?_⟩
  · rw [eH]; exact h2.trans (le_add_of_nonneg_right (by positivity))
  · rw [eU]
    refine (norm_integral_le_of_norm_le (hexp.const_mul c) (Eventually.of_forall nV)).trans ?_
    rw [integral_const_mul, ← hI]; exact le_add_of_nonneg_left (by positivity)
  · have key : limZ x h ε = fun z => (bW z : ℂ) * limH x ε - 2 * x * (Gamma ε * Gamma (1 - ε)) * (h : ℂ) ^ (-ε) * limV x ε z := by
      funext z
      rcases le_or_gt 0 z.1 with hz | hz
      · rw [eV, bW_zero hz]; unfold limZ; rw [bW_zero hz]; simp
      · obtain ⟨v1, -⟩ := lim_integrable (x := x) hδ hεδ (mv z) (bv z hz)
        rw [eV, eH, mul_left_comm _ (bW z : ℂ), ← mul_sub, ← integral_const_mul, ← integral_sub h1 (v1.const_mul _)]
        unfold limZ
        rw [integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun k hk => ?_
        have ha := (limA_bound hx hx1 hδ hδ1 hz hk hεδ).1
        simp only [Fh, Fv]
        unfold sB0
        rw [ofReal_mul h, mul_cpow_ofReal_nonneg h0.le ha.le]
        ring
    rw [key, eU]
    have i1 : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (bW z : ℂ) := ib.ofReal
    have i2 : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (bW z : ℂ) * limH x ε := i1.mul_const _
    have i3 : Integrable fun z : ℝ × EuclideanSpace ℝ (Fin 2) => 2 * x * (Gamma ε * Gamma (1 - ε)) * (h : ℂ) ^ (-ε) * limV x ε z := iV.const_mul _
    refine ⟨i2.sub i3, ?_⟩
    rw [integral_sub i2 i3, integral_mul_const, integral_const_mul]

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.24]** The metric mode integrated over `(k⁻, k_T)` is its limit up to `O((2q⁻)^δ (q⁻)^{-1/2})`. -/
theorem metric_near (nf : ℕ) (f : Fin nf) {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (Pp Pm : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x' q : ℝ) (A ε : ℂ), 1 ≤ q → |x' - x| ≤ q⁻¹ → x / 2 ≤ x' → x' ≤ 1 → ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
      ‖(-((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes (edgeDens nf f) (realNum Pp Pm x' q A 0 ε) x' q ε +
        realRest (edgeDens nf f) (realNum Pp Pm x' q A 0 ε) x' q ε) - (4 : ℂ) ^ ε * sinInt ε * (metC0 A ε q * ∫ z, limZ x q⁻¹ ε z)‖ ≤
        ‖sinInt ε‖ * (‖A‖ * C * (2 * q) ^ δ * Real.sqrt q⁻¹) := by
  have hδ1' : δ ≤ 1 / 4 := by linarith
  obtain ⟨C, hC, h1⟩ := metI_near hx hx1 hδ hδ1'
  obtain ⟨D, hD, h2⟩ := lim_total hx hx1 hδ hδ1'
  have idom := integrable_domZ hδ
  have d0 : 0 ≤ ∫ z, domZ δ z := integral_nonneg fun z => by unfold domZ; positivity
  refine ⟨C * ∫ z, domZ δ z, by positivity, fun x' q A ε hq hxx hx' hx1' hε hεδ => ?_⟩
  have q0 : 0 < q := by linarith
  have hr : -(1 / 4) ≤ ε.re ∧ ε.re ≤ 1 / 4 := abs_le.1 ((abs_re_le_norm ε).trans hε)
  have hneg : ε.re < 0 := by linarith
  obtain ⟨m1, m2⟩ := real_metric_var nf f (x := x') (by linarith) q0 Pp Pm A hneg (by rw [hεδ, abs_neg, abs_of_pos hδ]; exact hδ1)
  have hs0 : (4 : ℂ) ^ ε * sinInt ε ≠ 0 := by
    refine mul_ne_zero (by simp [cpow_eq_zero_iff]) fun h => ?_
    have h3 := sinInt_val hε
    rw [h, zero_mul] at h3
    have g : Gamma (1 / 2 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have g' : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    exact mul_ne_zero g' g h3.symm
  have m3 : Integrable fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => metI x' q A ε w.1 w.2 := by
    refine (m1.const_mul ((4 : ℂ) ^ ε * sinInt ε)⁻¹).congr (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [inv_mul_cancel_left₀ hs0]
  rw [Measure.volume_eq_prod (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ] at m3
  obtain ⟨l1, -⟩ := (h2 ε hε hεδ).2.2 q⁻¹ (inv_pos.2 q0) (inv_le_one_of_one_le₀ hq)
  have hae : ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin 2), 0 < ‖z.2‖ ^ 2 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.quasiMeasurePreserving_snd.ae (p := fun v : EuclideanSpace ℝ (Fin 2) => v ≠ 0) (Measure.ae_ne volume 0)).mono fun z hz => ?_
    have := norm_pos_iff.2 hz
    positivity
  have key : ‖(∫ z, ∫ K, metI x' q A ε z K) - metC0 A ε q * ∫ z, limZ x q⁻¹ ε z‖ ≤ ‖A‖ * C * (2 * q) ^ δ * Real.sqrt q⁻¹ * ∫ z, domZ δ z := by
    rw [← integral_const_mul, ← integral_sub m3.integral_prod_left (l1.const_mul _), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (idom.const_mul _) ?_
    filter_upwards [hae, m3.prod_right_ae] with z hz hz'
    exact h1 x' q A ε z hq hxx hx' hx1' hε hεδ hz hz'
  rw [m2, ← mul_sub, norm_mul, norm_mul]
  have e4 : ‖(4 : ℂ) ^ ε‖ ≤ 1 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hneg.le
  calc _ ≤ 1 * ‖sinInt ε‖ * (‖A‖ * C * (2 * q) ^ δ * Real.sqrt q⁻¹ * ∫ z, domZ δ z) :=
        mul_le_mul (mul_le_mul_of_nonneg_right e4 (norm_nonneg _)) key (norm_nonneg _) (by positivity)
    _ = _ := by ring

end DISFact.NonVac
