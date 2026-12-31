import DISFact.Assembly.NonVacuityVertexBoundRealAmp

/-!
# [P5.V.1.X11] The endpoint integral, and a calculus for errors `O(√h)`

`∫₀¹ (y(1-y))^{-ε} / (y + a) dy` at `Re ε < 0`: hard part (`a = 0`) plus endpoint part `∝ a^{-ε}`, with error `O(√a)`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X11.h12]** Powers near `1`: `|b^w - 1| ≤ |b - 1| |w| / Re w` for `b > 0`, `0 < Re w ≤ 1`. -/
theorem cpow_sub_one_le {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) (hw1 : w.re ≤ 1) : ‖(b : ℂ) ^ w - 1‖ ≤ ‖w‖ / w.re * |b - 1| := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have key : ∀ {c d : ℝ}, 0 < c → c ≤ d → ‖(d : ℂ) ^ w - (c : ℂ) ^ w‖ ≤ ‖w‖ / w.re * (d ^ w.re - c ^ w.re) := fun {c d} hc hcd => by
    have h1 : ∫ t in c..d, (t : ℂ) ^ (w - 1) = ((d : ℂ) ^ w - (c : ℂ) ^ w) / w := by
      rw [integral_cpow (.inl (by simp; linarith)), sub_add_cancel]
    have h2 : ∫ t in c..d, t ^ (w.re - 1) = (d ^ w.re - c ^ w.re) / w.re := by
      rw [integral_rpow (.inl (by linarith)), sub_add_cancel]
    have h3 : ‖∫ t in c..d, (t : ℂ) ^ (w - 1)‖ ≤ ∫ t in c..d, t ^ (w.re - 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hcd (Eventually.of_forall fun t ht => ?_)
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      rw [norm_cpow_eq_rpow_re_of_pos (hc.trans ht.1)]; simp
    rw [h1, h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hw0)] at h3
    exact h3.trans (le_of_eq (by ring))
  have e : ∀ {c : ℝ}, 0 < c → (1 ≤ c → c ^ w.re ≤ c) ∧ (c ≤ 1 → c ≤ c ^ w.re) := fun {c} hc =>
    ⟨fun h => (Real.rpow_le_rpow_of_exponent_le h hw1).trans_eq (Real.rpow_one c),
      fun h => (Real.rpow_one c).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hc h hw1)⟩
  have hn : 0 ≤ ‖w‖ / w.re := by positivity
  rcases le_total 1 b with h | h
  · have := key one_pos h
    rw [ofReal_one, one_cpow, Real.one_rpow] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hn)
    rw [abs_of_nonneg (by linarith)]; linarith [(e hb).1 h]
  · have := key hb h
    rw [ofReal_one, one_cpow, Real.one_rpow, norm_sub_rev] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hn)
    rw [abs_of_nonpos (by linarith)]; linarith [(e hb).2 h]

/-- **[P5.V.1.X11.h13]** The Mellin integral `∫₀^∞ y^{-1-ε} a / (y + a) dy = -Γ(ε) Γ(1-ε) a^{-ε}` for `-1 < Re ε < 0`. -/
theorem mellin_end {a : ℝ} (ha : 0 < a) {ε : ℂ} (hε : ε.re < 0) (hε1 : -1 < ε.re) :
    IntegrableOn (fun y : ℝ => (a : ℂ) * ((y : ℂ) ^ (-ε - 1) * ((y + a : ℝ) : ℂ)⁻¹)) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), (a : ℂ) * ((y : ℂ) ^ (-ε - 1) * ((y + a : ℝ) : ℂ)⁻¹) = -(Gamma ε * Gamma (1 - ε)) * (a : ℂ) ^ (-ε) := by
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε
  have hp : 0 < (-ε).re := by simpa using hε
  have hq : 0 < (1 + ε).re := by simp; linarith
  obtain ⟨b1, b2⟩ := DISFact.DR.beta_Ioi hp hq
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  let F : ℝ → ℂ := fun y => (a : ℂ) * ((y : ℂ) ^ (-ε - 1) * ((y + a : ℝ) : ℂ)⁻¹)
  have hF : ∀ v ∈ Ioi (0 : ℝ), F (a * v) = (a : ℂ) ^ (-ε - 1) * ((v : ℂ) ^ (-ε - 1) * ((1 + v : ℝ) : ℂ) ^ (-(-ε + (1 + ε)))) := fun v hv => by
    have hv0 : (0 : ℝ) < v := hv
    have h1 : ((1 + v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + v).ne'
    simp only [F]
    rw [show -(-ε + (1 + ε)) = (-1 : ℂ) by ring, cpow_neg_one, ofReal_mul, mul_cpow_ofReal_nonneg ha.le hv0.le,
      show ((a * v + a : ℝ) : ℂ) = a * ((1 + v : ℝ) : ℂ) by push_cast; ring]
    field_simp
  have hi : IntegrableOn (fun v => F (a * v)) (Ioi 0) :=
    IntegrableOn.congr_fun (b1.const_mul ((a : ℂ) ^ (-ε - 1))) (fun v hv => (hF v hv).symm) measurableSet_Ioi
  have hi2 : IntegrableOn F (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff F 0 ha).1 hi
    rwa [mul_zero] at this
  refine ⟨hi2, ?_⟩
  have h1 := integral_comp_mul_left_Ioi F 0 ha
  rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi hF, integral_const_mul, b2] at h1
  have h2 : betaIntegral (-ε) (1 + ε) = -(Gamma ε * Gamma (1 - ε)) := by
    have h := Gamma_mul_Gamma_eq_betaIntegral hp hq
    rw [show -ε + (1 + ε) = 1 by ring, Gamma_one, one_mul] at h
    rw [← h, show 1 + ε = ε + 1 by ring, Gamma_add_one _ hε0, show 1 - ε = -ε + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 hε0)]
    ring
  rw [h2, real_smul] at h1
  have h3 : (a : ℂ) ^ (-ε) = (a : ℂ) ^ (-ε - 1) * a := by rw [cpow_sub _ _ ha0, cpow_one]; field_simp
  change ∫ y in Ioi (0 : ℝ), F y = _
  have h4 : ∫ y in Ioi (0 : ℝ), F y = a * (((a⁻¹ : ℝ) : ℂ) * ∫ y in Ioi (0 : ℝ), F y) := by push_cast; field_simp
  rw [h4, ← h1, h3]; ring

/-- **[P5.V.1.X11.d2]** The endpoint integral. -/
noncomputable def endJ (ε : ℂ) (a : ℝ) : ℂ := ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ((y + a : ℝ) : ℂ)⁻¹

/-- **[P5.V.1.X11.h14]** Powers of `y (1 - y)`. -/
theorem ypow_split {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (w : ℂ) : ((y * (1 - y) : ℝ) : ℂ) ^ w = (y : ℂ) ^ w * ((1 - y : ℝ) : ℂ) ^ w := by
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hy.1.le (sub_pos.2 hy.2).le]

/-- **[P5.V.1.X11.10] The endpoint integral by regions:** hard part plus endpoint part, error at most `(2 + 1/δ)(a + √a)` on `Re ε = -δ`. -/
theorem endJ_regions {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ ≤ 1 / 4) {a : ℝ} (ha : 0 < a) :
    ‖endJ ε a - betaIntegral (-ε) (1 - ε) - Gamma ε * Gamma (1 - ε) * (a : ℂ) ^ (-ε)‖ ≤ (2 + 1 / (-ε.re)) * (a + Real.sqrt a) := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε1)
  have hp : 0 < (-ε).re := by simpa using hε
  have hq : 0 < (1 - ε).re := by simp; linarith
  obtain ⟨m1, m2⟩ := mellin_end ha hε (by linarith)
  have b0 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-ε - 1) * ((1 - y : ℝ) : ℂ) ^ (-ε)) (Ioo 0 1) := by
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (betaIntegral_convergent hp hq)
    refine h.congr_fun (fun y _ => ?_) measurableSet_Ioo
    beta_reduce
    rw [show (1 - ε - 1 : ℂ) = -ε by ring]; push_cast; rfl
  have b1 : betaIntegral (-ε) (1 - ε) = ∫ y in Ioo (0 : ℝ) 1, (y : ℂ) ^ (-ε - 1) * ((1 - y : ℝ) : ℂ) ^ (-ε) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
    beta_reduce
    rw [show (1 - ε - 1 : ℂ) = -ε by ring]; push_cast; rfl
  have hU : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi one_pos).symm
  have hdis : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := Set.disjoint_left.2 fun y h1 h2 => absurd h1.2 (not_lt.2 h2)
  let F : ℝ → ℂ := fun y => (a : ℂ) * ((y : ℂ) ^ (-ε - 1) * ((y + a : ℝ) : ℂ)⁻¹)
  have m3 : IntegrableOn F (Ioo 0 1) := m1.mono_set (by rw [hU]; exact subset_union_left)
  have m4 : IntegrableOn F (Ici 1) := m1.mono_set (by rw [hU]; exact subset_union_right)
  let R : ℝ → ℂ := fun y => F y * (1 - ((1 - y : ℝ) : ℂ) ^ (-ε))
  -- the first remainder
  have hRb : ∀ y ∈ Ioo (0 : ℝ) 1, ‖R y‖ ≤ 1 / (4 * -ε.re) * Real.sqrt a * y ^ (-(1 / 2) : ℝ) := fun y hy => by
    have hy1 : 0 < 1 - y := sub_pos.2 hy.2
    have c1 : ‖(1 : ℂ) - ((1 - y : ℝ) : ℂ) ^ (-ε)‖ ≤ 1 / (4 * -ε.re) * y := by
      rw [norm_sub_rev]
      refine (cpow_sub_one_le hy1 hp (by rw [neg_re]; linarith)).trans ?_
      rw [norm_neg, neg_re, show 1 - y - 1 = -y by ring, abs_neg, abs_of_pos hy.1]
      refine mul_le_mul_of_nonneg_right ?_ hy.1.le
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have c2 : ‖F y‖ = a * (y ^ (-ε.re - 1) * (y + a)⁻¹) := by
      simp only [F]
      rw [norm_mul, norm_mul, norm_inv, norm_real, norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (add_pos hy.1 ha).le,
        norm_cpow_eq_rpow_re_of_pos hy.1]; simp
    have sa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
    have sy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy.1
    have c3 : (y + a)⁻¹ ≤ (Real.sqrt y)⁻¹ * (Real.sqrt a)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hy.1.le, sq_nonneg (Real.sqrt y - Real.sqrt a)]
    have c4 : y ^ (-ε.re - 1) * y ≤ 1 := by
      have : y ^ (-ε.re - 1) * y = y ^ (-ε.re) := by rw [Real.rpow_sub_one hy.1.ne', div_mul_cancel₀ _ hy.1.ne']
      rw [this]; exact Real.rpow_le_one hy.1.le hy.2.le (by linarith)
    have c5 : y ^ (-(1 / 2) : ℝ) = (Real.sqrt y)⁻¹ := by rw [Real.rpow_neg hy.1.le, Real.sqrt_eq_rpow]
    have c6 : a * (Real.sqrt a)⁻¹ = Real.sqrt a := by rw [← div_eq_mul_inv, Real.div_sqrt]
    have hd : 0 < 1 / (4 * -ε.re) := by have : 0 < -ε.re := by linarith
                                        positivity
    simp only [R]
    rw [norm_mul, c2, c5]
    have y0 := hy.1
    calc _ ≤ a * (y ^ (-ε.re - 1) * ((Real.sqrt y)⁻¹ * (Real.sqrt a)⁻¹)) * (1 / (4 * -ε.re) * y) := by gcongr
      _ = 1 / (4 * -ε.re) * (a * (Real.sqrt a)⁻¹) * (Real.sqrt y)⁻¹ * (y ^ (-ε.re - 1) * y) := by ring
      _ ≤ 1 / (4 * -ε.re) * (a * (Real.sqrt a)⁻¹) * (Real.sqrt y)⁻¹ * 1 := by gcongr
      _ = _ := by rw [c6, mul_one]
  have hyi : IntegrableOn (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) (Ioo 0 1) := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)
  have hyv : ∫ y in Ioo (0 : ℝ) 1, y ^ (-(1 / 2) : ℝ) = 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by norm_num))]; norm_num
  have hR1 : ‖∫ y in Ioo (0 : ℝ) 1, R y‖ ≤ 1 / (2 * -ε.re) * Real.sqrt a := by
    refine (norm_integral_le_of_norm_le (hyi.const_mul (1 / (4 * -ε.re) * Real.sqrt a)) ((ae_restrict_mem measurableSet_Ioo).mono hRb)).trans
      (le_of_eq ?_)
    rw [integral_const_mul, hyv]; have : -ε.re ≠ 0 := by linarith
    field_simp; ring
  -- the second remainder
  have hR2 : ‖∫ y in Ici (1 : ℝ), F y‖ ≤ 2 * a := by
    have hi := integrableOn_Ioi_rpow_of_lt (a := -(7 / 4)) (by norm_num) one_pos
    have hv := integral_Ioi_rpow_of_lt (a := -(7 / 4)) (by norm_num) one_pos
    rw [integral_Ici_eq_integral_Ioi]
    refine (norm_integral_le_of_norm_le (hi.const_mul a) ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)).trans ?_
    · have hy1 : (1 : ℝ) < y := hy
      have y0 : 0 < y := by linarith
      simp only [F]
      rw [norm_mul, norm_mul, norm_inv, norm_real, norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (add_pos y0 ha).le,
        norm_cpow_eq_rpow_re_of_pos y0]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      calc _ ≤ y ^ (-(3 / 4) : ℝ) * y⁻¹ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hy1.le (by simp; linarith))
            (inv_anti₀ y0 (by linarith)) (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_neg_one y, ← Real.rpow_add y0]; norm_num
    · rw [integral_const_mul, hv]; norm_num; linarith
  -- assembly
  have e1 : endJ ε a - betaIntegral (-ε) (1 - ε) = -∫ y in Ioo (0 : ℝ) 1, (F y - R y) := by
    have hFR : IntegrableOn (fun y => F y - R y) (Ioo 0 1) := by
      refine m3.sub (Integrable.mono' (hyi.const_mul (1 / (4 * -ε.re) * Real.sqrt a)) ?_ ((ae_restrict_mem measurableSet_Ioo).mono hRb))
      exact Measurable.aestronglyMeasurable (by simp only [R, F]; fun_prop)
    have : endJ ε a = ∫ y in Ioo (0 : ℝ) 1, ((y : ℂ) ^ (-ε - 1) * ((1 - y : ℝ) : ℂ) ^ (-ε) - (F y - R y)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have y0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
      have ya : ((y + a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos hy.1 ha).ne'
      simp only [R, F]
      rw [ypow_split hy, cpow_sub _ _ y0, cpow_one]
      field_simp
      push_cast
      ring
    rw [this, integral_sub b0 hFR, b1]; ring
  have e2 : ∫ y in Ioo (0 : ℝ) 1, (F y - R y) = (∫ y in Ioo (0 : ℝ) 1, F y) - ∫ y in Ioo (0 : ℝ) 1, R y :=
    integral_sub m3 (Integrable.mono' (hyi.const_mul (1 / (4 * -ε.re) * Real.sqrt a))
      (Measurable.aestronglyMeasurable (by simp only [R, F]; fun_prop)) ((ae_restrict_mem measurableSet_Ioo).mono hRb))
  have e3 : (∫ y in Ioo (0 : ℝ) 1, F y) + ∫ y in Ici (1 : ℝ), F y = -(Gamma ε * Gamma (1 - ε)) * (a : ℂ) ^ (-ε) := by
    rw [← m2, hU, setIntegral_union hdis measurableSet_Ici m3 m4]
  have e4 : endJ ε a - betaIntegral (-ε) (1 - ε) - Gamma ε * Gamma (1 - ε) * (a : ℂ) ^ (-ε) =
      (∫ y in Ici (1 : ℝ), F y) + ∫ y in Ioo (0 : ℝ) 1, R y := by
    rw [e1, e2]; linear_combination -e3
  rw [e4]
  have hd : 0 < -ε.re := by linarith
  have sa := Real.sqrt_nonneg a
  have h5 : 1 / (2 * -ε.re) ≤ 1 / (-ε.re) := div_le_div_of_nonneg_left zero_le_one hd (by linarith)
  calc _ ≤ 2 * a + 1 / (2 * -ε.re) * Real.sqrt a := (norm_add_le _ _).trans (add_le_add hR2 hR1)
    _ ≤ 2 * a + 1 / (-ε.re) * Real.sqrt a := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (div_nonneg zero_le_one hd.le) ha.le]

/-! ### Errors of order `√h` -/

/-- **[P5.V.1.X11.d3]** `f` equals `g` up to `√h` times a power of the weight `w`, on the set `S`, and `g` is at most a power of `w`. -/
def Nr {ι : Type*} (S : Set ι) (h w : ι → ℝ) (f g : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ i ∈ S, ‖g i‖ ≤ C * w i ^ n ∧ ‖f i - g i‖ ≤ C * w i ^ n * Real.sqrt (h i)

namespace Nr

variable {ι : Type*} {S : Set ι} {h w : ι → ℝ} {f g f' g' : ι → ℂ}

/-- **[P5.V.1.X11.h15]** An unchanged bounded function. -/
theorem same {C : ℝ} {n : ℕ} (hC : 0 ≤ C) (hw : ∀ i ∈ S, 1 ≤ w i) (hf : ∀ i ∈ S, ‖f i‖ ≤ C * w i ^ n) : Nr S h w f f :=
  ⟨C, n, hC, fun i hi => ⟨hf i hi, by
    have := hw i hi
    rw [sub_self, norm_zero]; positivity⟩⟩

/-- **[P5.V.1.X11.h16]** The function itself is bounded, if `h ≤ 1`. -/
theorem bound (hw : ∀ i ∈ S, 1 ≤ w i) (hh : ∀ i ∈ S, h i ≤ 1) (H : Nr S h w f g) :
    ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ i ∈ S, ‖f i‖ ≤ C * w i ^ n := by
  obtain ⟨C, n, hC, H⟩ := H
  refine ⟨2 * C, n, by positivity, fun i hi => ?_⟩
  obtain ⟨a, b⟩ := H i hi
  have h1 := hw i hi
  have h2 : Real.sqrt (h i) ≤ 1 := Real.sqrt_le_one.2 (hh i hi)
  have h3 : C * w i ^ n * Real.sqrt (h i) ≤ C * w i ^ n * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
  have := norm_sub_norm_le (f i) (g i)
  linarith

/-- **[P5.V.1.X11.h17]** Sums. -/
theorem add (hw : ∀ i ∈ S, 1 ≤ w i) (H : Nr S h w f g) (H' : Nr S h w f' g') :
    Nr S h w (fun i => f i + f' i) fun i => g i + g' i := by
  obtain ⟨C, n, hC, H⟩ := H
  obtain ⟨D, m, hD, H'⟩ := H'
  refine ⟨C + D, n + m, by positivity, fun i hi => ?_⟩
  obtain ⟨a, b⟩ := H i hi
  obtain ⟨a', b'⟩ := H' i hi
  have s0 := Real.sqrt_nonneg (h i)
  have m1 := pow_mono_bound hC (hw i hi) le_rfl (Nat.le_add_right n m)
  have m2 := pow_mono_bound hD (hw i hi) le_rfl (Nat.le_add_left m n)
  have c1 := mul_le_mul_of_nonneg_right m1 s0
  have c2 := mul_le_mul_of_nonneg_right m2 s0
  refine ⟨(norm_add_le _ _).trans (by linarith), ?_⟩
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

/-- **[P5.V.1.X11.h18]** Products. -/
theorem mul (hw : ∀ i ∈ S, 1 ≤ w i) (hh : ∀ i ∈ S, h i ≤ 1) (H : Nr S h w f g) (H' : Nr S h w f' g') :
    Nr S h w (fun i => f i * f' i) fun i => g i * g' i := by
  obtain ⟨E, l, hE, B⟩ := H.bound hw hh
  obtain ⟨C, n, hC, H⟩ := H
  obtain ⟨D, m, hD, H'⟩ := H'
  refine ⟨C * D + E * D, n + m + l, by positivity, fun i hi => ?_⟩
  obtain ⟨a, b⟩ := H i hi
  obtain ⟨a', b'⟩ := H' i hi
  have w1 := hw i hi
  have w0 : 0 < w i := by linarith
  have s0 := Real.sqrt_nonneg (h i)
  have p1 : C * D * w i ^ (n + m) ≤ C * D * w i ^ (n + m + l) := pow_mono_bound (by positivity) w1 le_rfl (by omega)
  have p2 : E * D * w i ^ (l + m) ≤ E * D * w i ^ (n + m + l) := pow_mono_bound (by positivity) w1 le_rfl (by omega)
  have p3 : 0 ≤ E * D * w i ^ (n + m + l) := by positivity
  constructor
  · rw [norm_mul]
    calc _ ≤ C * w i ^ n * (D * w i ^ m) := mul_le_mul a a' (norm_nonneg _) (by positivity)
      _ = C * D * w i ^ (n + m) := by ring
      _ ≤ _ := by linarith
  · rw [show f i * f' i - g i * g' i = (f i - g i) * g' i + f i * (f' i - g' i) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ C * w i ^ n * Real.sqrt (h i) * (D * w i ^ m) + E * w i ^ l * (D * w i ^ m * Real.sqrt (h i)) :=
          add_le_add (mul_le_mul b a' (norm_nonneg _) (by positivity)) (mul_le_mul (B i hi) b' (norm_nonneg _) (by positivity))
      _ = (C * D * w i ^ (n + m) + E * D * w i ^ (l + m)) * Real.sqrt (h i) := by ring
      _ ≤ (C * D * w i ^ (n + m + l) + E * D * w i ^ (n + m + l)) * Real.sqrt (h i) := by gcongr
      _ = _ := by ring

/-- **[P5.V.1.X11.h19]** Inverses of functions bounded away from `0`. -/
theorem inv (hw : ∀ i ∈ S, 1 ≤ w i) {c : ℝ} (hc : 0 < c) (h1 : ∀ i ∈ S, c ≤ ‖f i‖) (h2 : ∀ i ∈ S, c ≤ ‖g i‖) (H : Nr S h w f g) :
    Nr S h w (fun i => (f i)⁻¹) fun i => (g i)⁻¹ := by
  obtain ⟨C, n, hC, H⟩ := H
  refine ⟨c⁻¹ + C * (c⁻¹ * c⁻¹), n, by positivity, fun i hi => ?_⟩
  obtain ⟨-, b⟩ := H i hi
  have w1 := hw i hi
  have f0 : f i ≠ 0 := norm_pos_iff.1 (hc.trans_le (h1 i hi))
  have g0 : g i ≠ 0 := norm_pos_iff.1 (hc.trans_le (h2 i hi))
  have i1 : ‖(f i)⁻¹‖ ≤ c⁻¹ := by rw [norm_inv]; exact inv_anti₀ hc (h1 i hi)
  have i2 : ‖(g i)⁻¹‖ ≤ c⁻¹ := by rw [norm_inv]; exact inv_anti₀ hc (h2 i hi)
  have p1 : 1 ≤ w i ^ n := one_le_pow₀ w1
  have ci : 0 < c⁻¹ := by positivity
  constructor
  · refine i2.trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg ci.le ci.le)]
  · rw [show (f i)⁻¹ - (g i)⁻¹ = -(f i - g i) * ((f i)⁻¹ * (g i)⁻¹) by field_simp; ring, norm_mul, norm_neg, norm_mul]
    calc _ ≤ C * w i ^ n * Real.sqrt (h i) * (c⁻¹ * c⁻¹) := by gcongr
      _ = C * (c⁻¹ * c⁻¹) * w i ^ n * Real.sqrt (h i) := by ring
      _ ≤ _ := by gcongr; linarith

/-- **[P5.V.1.X11.h20]** Square roots: if the squares are close and the sum is bounded away from `0`. -/
theorem sqrt (hw : ∀ i ∈ S, 1 ≤ w i) {c C : ℝ} {n : ℕ} (hc : 0 < c) (h1 : ∀ i ∈ S, c ≤ ‖f i + g i‖) (hC : 0 ≤ C)
    (h2 : ∀ i ∈ S, ‖g i‖ ≤ C * w i ^ n) (H : Nr S h w (fun i => f i ^ 2) fun i => g i ^ 2) : Nr S h w f g := by
  obtain ⟨D, m, hD, H⟩ := H
  refine ⟨C + D * c⁻¹, n + m, by positivity, fun i hi => ?_⟩
  have w1 := hw i hi
  have b := (H i hi).2
  have s0 := Real.sqrt_nonneg (h i)
  have m1 := pow_mono_bound hC w1 le_rfl (Nat.le_add_right n m)
  have m2 := pow_mono_bound (C := D * c⁻¹) (by positivity) w1 le_rfl (Nat.le_add_left m n)
  have p : 0 ≤ C * w i ^ (n + m) := by positivity
  have p' : 0 ≤ D * c⁻¹ * w i ^ (n + m) := by positivity
  refine ⟨(h2 i hi).trans (by linarith), ?_⟩
  have hpos := hc.trans_le (h1 i hi)
  have e : ‖f i - g i‖ = ‖f i ^ 2 - g i ^ 2‖ * ‖f i + g i‖⁻¹ := by
    rw [show f i ^ 2 - g i ^ 2 = (f i - g i) * (f i + g i) by ring, norm_mul]; field_simp
  rw [e]
  calc _ ≤ D * w i ^ m * Real.sqrt (h i) * c⁻¹ := mul_le_mul b (inv_anti₀ hc (h1 i hi)) (by positivity) (by positivity)
    _ = D * c⁻¹ * w i ^ m * Real.sqrt (h i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) s0

end Nr

end DISFact.NonVac
