import DISFact.Renorm.MSbar
import DISFact.DimReg.EndpointBetaGen

namespace DISFact.PartonicEval

open Complex MeasureTheory Set Filter Topology Asymptotics

/-- **[G.37.E38a]** An integrable majorant for the subtracted endpoint kernels. -/
private theorem expansionMajorant : IntervalIntegrable
    (fun z : ℝ => (1 - z) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
  have h : IntervalIntegrable (fun z : ℝ => z ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff one_pos]
    norm_num
  simpa using h.symm.comp_sub_left 1

/-- **[G.37.E38b]** The continued coefficient is the endpoint pole plus the
ordinary integral of the subtracted profile. -/
theorem partonicExpansion_delta (r : ℂ → ℝ → ℂ) (ε : ℂ) (hε : ‖ε‖ ≤ 1 / 4)
    (h0 : ε ≠ 0) (hr : ContinuousOn (r ε) (Icc 0 1)) (M : ℝ) (hM : 0 ≤ M)
    (hr1 : ∀ z ∈ Ioo (0 : ℝ) 1, ‖r ε z - r ε 1‖ ≤ M * (1 - z)) :
    DR.endpointDR (fun e z => (1 - (z : ℂ)) ^ (-1 - e) * r e z) 1 ε =
      -r ε 1 / ε + ∫ z in (0 : ℝ)..1, (1 - (z : ℂ)) ^ (-1 - ε) * (r ε z - r ε 1) := by
  let g := DR.betaGen 1 0 0 (-1) ε
  let s := fun z : ℝ => (1 - (z : ℂ)) ^ (-1 - ε) * (r ε z - r ε 1)
  have hre : ε.re ≤ 1 / 4 := (abs_le.mp ((abs_re_le_norm ε).trans hε)).2
  have hd : ε ∈ DR.betaGenDomain 1 0 0 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hg : ∀ z : ℝ, g z = (1 - (z : ℂ)) ^ (-1 - ε) := by
    intro z
    simp [g, DR.betaGen, DR.affExp, sub_eq_add_neg, add_comm]
  have hscont : ContinuousOn s (Ioo 0 1) := by
    apply ContinuousOn.mul _ ((hr.mono Ioo_subset_Icc_self).sub continuousOn_const)
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const.sub continuous_ofReal.continuousAt).cpow continuousAt_const
    change (1 : ℂ) - z ∈ slitPlane
    rw [show (1 : ℂ) - z = ((1 - z : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.mpr (sub_pos.mpr hz.2)
  have hs : ∀ z ∈ Ioo (0 : ℝ) 1, ‖s z‖ ≤ M * (1 - z) ^ (-(1 / 2) : ℝ) := by
    intro z hz
    have ht : 0 < 1 - z := sub_pos.mpr hz.2
    simp only [s, norm_mul, show (1 : ℂ) - z = ((1 - z : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos ht, sub_re, neg_re, one_re]
    calc
      _ ≤ (1 - z) ^ (-1 - ε.re) * (M * (1 - z)) :=
        mul_le_mul_of_nonneg_left (hr1 z hz) (Real.rpow_nonneg ht.le _)
      _ = M * (1 - z) ^ (-ε.re) := by
        rw [show -ε.re = (-1 - ε.re) + 1 by ring, Real.rpow_add ht, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht (by linarith [hz.1]) (by linarith)) hM
  have hsi : IntervalIntegrable s volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    have hmaj := expansionMajorant
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hmaj
    exact (hmaj.const_mul M).mono' (hscont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hs))
  have hlo : s =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
    apply IsBigO.of_bound (M * (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ))
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    simp only [norm_one, mul_one]
    refine (hs z ⟨hz.1, by linarith [hz.2]⟩).trans
      (mul_le_mul_of_nonneg_left ?_ hM)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hz.2]) (by norm_num)
  have hhi : (fun y : ℝ => s (1 - y)) =O[𝓝[>] (0 : ℝ)]
      fun y => y ^ (-(1 / 2) : ℝ) := by
    apply IsBigO.of_bound M
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _)]
    simpa only [sub_sub_cancel] using hs (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  let D : DR.EndpointData s 1 :=
    ⟨one_pos, hscont, ⟨[], 0, by simpa [DR.powerSum] using hlo⟩, by norm_num,
      ⟨[], -(1 / 2), by simpa [DR.powerSum] using hhi⟩, by norm_num⟩
  have hW : ∃ e, 0 < (DR.affExp 1 0 e).re ∧ 0 < (DR.affExp 0 (-1) e).re :=
    ⟨-1, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hδ : DR.endpointDR (DR.betaGen 1 0 0 (-1)) 1 ε = (-ε)⁻¹ := by
    have hn : -ε ≠ 0 := neg_ne_zero.mpr h0
    have hG : Gamma (-ε) ≠ 0 := by
      intro h
      have hp : 0 < (-ε + 1).re := by simp; linarith
      exact Gamma_ne_zero_of_re_pos hp (by rw [Gamma_add_one _ hn, h, mul_zero])
    rw [DR.endpointDR_betaGen hW hd (by simp [DR.affExp]) (by simpa [DR.affExp] using hn)]
    simp only [DR.affExp, zero_mul, add_zero, neg_one_mul, zero_add, Complex.Gamma_one, one_mul]
    rw [add_comm (1 : ℂ), Complex.Gamma_add_one _ hn]
    field_simp
  unfold DR.endpointDR at hδ ⊢
  rw [DR.endpointRegAny_congr (h := fun z => r ε 1 * g z + s z)
      (fun z _ => by dsimp only; rw [hg]; dsimp [s]; ring),
    DR.endpointRegAny_add ((DR.betaGenData 1 0 0 (-1) hd).smul _) D,
    DR.endpointRegAny_smul (DR.betaGenData 1 0 0 (-1) hd), hδ,
    DR.endpointRegAny_eq D, DR.endpointReg_eq_integral D (by norm_num) hsi]
  simp [s, div_eq_mul_inv, mul_comm]

/-- **[G.37.E38c]** Bound powers of the endpoint logarithm by a quarter power
of the distance to the endpoint. -/
private theorem endpoint_log_bound (k : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |Real.log t| ^ k ≤ (4 ^ k * (k.factorial : ℝ)) * t ^ (-(1 / 4) : ℝ) := by
  have hu : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.le ht1)
  have h := Real.pow_div_factorial_le_exp (div_nonneg hu (by norm_num : (0 : ℝ) ≤ 4)) k
  rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at h
  rw [abs_of_nonpos (neg_nonneg.mp hu), Real.rpow_def_of_pos ht]
  convert h using 1 <;> ring_nf

/-- **[G.37.E38d]** The Taylor remainder of the exponential at the endpoint
has an integrable majorant uniform for `‖ε‖ ≤ 1/4`. -/
private theorem endpoint_exp_remainder (k : ℕ) (ε : ℂ) (hε : ‖ε‖ ≤ 1 / 4)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖exp (-ε * (Real.log t : ℂ)) -
        ∑ n ∈ Finset.range k, (-ε * (Real.log t : ℂ)) ^ n / n.factorial‖ ≤
      (4 ^ k * (k.factorial : ℝ) * ‖ε‖ ^ k) * t ^ (-(1 / 2) : ℝ) := by
  have hu : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.le ht1)
  have hlog : |Real.log t| = -Real.log t := abs_of_nonpos (neg_nonneg.mp hu)
  have hexp : Real.exp (‖ε‖ * |Real.log t|) ≤ t ^ (-(1 / 4) : ℝ) := by
    rw [Real.rpow_def_of_pos ht, hlog]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hε hu]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ k).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  calc
    _ ≤ (‖ε‖ ^ k * ((4 ^ k * (k.factorial : ℝ)) * t ^ (-(1 / 4) : ℝ))) *
        t ^ (-(1 / 4) : ℝ) := by
          gcongr
          exact endpoint_log_bound k ht ht1
    _ = _ := by
      rw [show (-(1 / 2) : ℝ) = -(1 / 4) + -(1 / 4) by norm_num, Real.rpow_add ht]
      ring

/-- **[G.37.E38e]** A bounded weight can be integrated against the Taylor
remainder on any subinterval of the coefficient-function domain. -/
private theorem endpoint_integral_remainder (k : ℕ) (ε : ℂ) (hε : ‖ε‖ ≤ 1 / 4)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (w : ℝ → ℂ) (hw : ContinuousOn w (Ioo a b)) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ Ioo a b, ‖w z‖ ≤ M) :
    ‖(∫ z in a..b, w z * exp (-ε * (Real.log (1 - z) : ℂ))) -
      (∫ z in a..b, w z * ∑ n ∈ Finset.range k,
        (-ε * (Real.log (1 - z) : ℂ)) ^ n / n.factorial)‖ ≤
      (M * (4 ^ k * (k.factorial : ℝ)) *
        (∫ z in (0 : ℝ)..1, (1 - z) ^ (-(1 / 2) : ℝ))) * ‖ε‖ ^ k := by
  let u := fun z : ℝ => -ε * (Real.log (1 - z) : ℂ)
  let T := fun z => ∑ n ∈ Finset.range k, u z ^ n / n.factorial
  let m := fun z : ℝ => (1 - z) ^ (-(1 / 2) : ℝ)
  let A : ℝ := 4 ^ k * k.factorial * ‖ε‖ ^ k
  have hsub : Ioo a b ⊆ Ioo 0 1 := fun _ hz => ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩
  have hm : IntegrableOn m (Ioo 0 1) := by
    simpa only [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo, m] using expansionMajorant
  have huc : ContinuousOn u (Ioo a b) := by
    intro z hz
    exact (continuousAt_const.mul (continuous_ofReal.continuousAt.comp
      ((continuousAt_const.sub continuousAt_id).log (sub_ne_zero.mpr (hsub hz).2.ne'))
      )).continuousWithinAt
  have hTc : ContinuousOn T (Ioo a b) := by
    exact continuousOn_finsetSum _ (fun n _ => (huc.pow n).div_const _)
  have hEc : ContinuousOn (fun z => exp (u z)) (Ioo a b) := continuous_exp.comp_continuousOn huc
  have he : ∀ z ∈ Ioo a b, ‖w z * exp (u z)‖ ≤ M * m z := by
    intro z hz
    have hz' := hsub hz
    have ht := sub_pos.mpr hz'.2
    have ht1 : 1 - z ≤ 1 := by linarith [hz'.1]
    have hlog := Real.log_nonpos ht.le ht1
    have hexp : ‖exp (u z)‖ ≤ m z := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [u, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hlog,
        m, Real.rpow_def_of_pos ht]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hε (neg_nonneg.mpr hlog), norm_nonneg ε]
    rw [norm_mul]
    gcongr
    exact hbound z hz
  have hd : ∀ z ∈ Ioo a b, ‖w z * exp (u z) - w z * T z‖ ≤ (M * A) * m z := by
    intro z hz
    rw [← mul_sub, norm_mul, mul_assoc]
    refine mul_le_mul (hbound z hz) ?_ (norm_nonneg _) hM
    exact endpoint_exp_remainder k ε hε (sub_pos.mpr (hsub hz).2) (by linarith [(hsub hz).1])
  have integrable {F : ℝ → ℂ} {B : ℝ} (hF : ContinuousOn F (Ioo a b))
      (hB : ∀ z ∈ Ioo a b, ‖F z‖ ≤ B * m z) : IntegrableOn F (Ioo a b) :=
    ((hm.mono_set hsub).const_mul B).mono' (hF.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hB))
  have hEi := integrable (hw.mul hEc) he
  have hDi := integrable ((hw.mul hEc).sub (hw.mul hTc)) hd
  have hTi : IntegrableOn (fun z => w z * T z) (Ioo a b) := by
    convert hEi.sub hDi using 1
    funext z
    ring
  change ‖(∫ z in a..b, w z * exp (u z)) - (∫ z in a..b, w z * T z)‖ ≤ _
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_sub hEi hTi,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hm0 : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] m :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun z hz =>
      Real.rpow_nonneg (sub_nonneg.mpr hz.2.le) _)
  calc
    _ ≤ ∫ z in Ioo a b, (M * A) * m z :=
      norm_integral_le_of_norm_le ((hm.mono_set hsub).const_mul _)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hd))
    _ ≤ ∫ z in Ioo (0 : ℝ) 1, (M * A) * m z := by
      apply setIntegral_mono_set (hm.const_mul _) _ hsub.eventuallyLE
      filter_upwards [hm0] with z hz
      exact mul_nonneg (by dsimp [A]; positivity) hz
    _ = _ := by rw [integral_const_mul]; dsimp [A, m]; ring

/-- **[G.37.E37]** For `r(ε,z) = 1 − z`, the finite endpoint contribution
to the Mellin pairing is `f(x)/(1−ε)`. The pole coefficient is zero because `r(ε,1) = 0`. -/
theorem partonicExpansion_endpoint_defect (ε : ℂ) (hε : ε.re < 1)
    (f : ℝ → ℂ) (x : ℝ) :
    let p : ℂ → ℝ → ℂ := fun e z => (1 - (z : ℂ)) ^ (-1 - e) * (1 - (z : ℂ))
    conv ⟨DR.endpointDR p 1 ε, p ε, 0⟩ f x - conv ⟨0, p ε, 0⟩ f x = f x / (1 - ε) := by
  let p : ℂ → ℝ → ℂ := fun e z => (1 - (z : ℂ)) ^ (-1 - e) * (1 - (z : ℂ))
  change conv ⟨DR.endpointDR p 1 ε, p ε, 0⟩ f x - conv ⟨0, p ε, 0⟩ f x = _
  have hr : 0 < (1 - ε).re := by simpa using sub_pos.mpr hε
  have hn : 1 - ε ≠ 0 := by
    intro h
    simp [h] at hr
  have hG := Complex.Gamma_ne_zero_of_re_pos hr
  have hW : ∃ e, 0 < (DR.affExp 1 0 e).re ∧ 0 < (DR.affExp 1 (-1) e).re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hdom : ε ∈ DR.betaGenDomain 1 0 1 (-1) := by
    refine ⟨by norm_num [DR.affExp], ?_⟩
    simpa [DR.affExp, sub_eq_add_neg] using (show -1 < (1 - ε).re by linarith)
  have hprofile : Set.EqOn (p ε) (DR.betaGen 1 0 1 (-1) ε) (Set.Ioo 0 1) := by
    intro z hz
    have hz' : (1 - (z : ℂ)) ≠ 0 := by
      exact sub_ne_zero.mpr (by exact_mod_cast hz.2.ne')
    simp only [p, DR.betaGen, DR.affExp, zero_mul, add_zero, sub_self, Complex.cpow_zero, one_mul,
      neg_one_mul]
    rw [show 1 + -ε - 1 = (-1 - ε) + 1 by ring, Complex.cpow_add _ _ hz',
      Complex.cpow_one]
  have hδ : DR.endpointDR p 1 ε = (1 - ε)⁻¹ := by
    unfold DR.endpointDR
    rw [DR.endpointRegAny_congr hprofile, ← DR.endpointDR, DR.endpointDR_betaGen hW hdom
      (by simp [DR.affExp]) (by simpa [DR.affExp, sub_eq_add_neg] using hn)]
    simp only [DR.affExp, zero_mul, add_zero, neg_one_mul, Complex.Gamma_one, one_mul]
    rw [show 1 + (1 + -ε) = (1 - ε) + 1 by ring, Complex.Gamma_add_one _ hn]
    rw [show 1 + -ε = 1 - ε by ring]
    field_simp
  simp only [conv, hδ, zero_mul, zero_add]
  rw [div_eq_mul_inv]
  ring

end DISFact.PartonicEval
