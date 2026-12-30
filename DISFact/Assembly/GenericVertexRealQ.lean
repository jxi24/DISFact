import DISFact.Assembly.GenericVertexReal
import DISFact.Assembly.NonVacuityVertexBoundRealAll

/-!
# [P5.G.r.1] Vertex real cut at large `Q` for a general target density: the shift of the plus fraction and the crude bound

For a general density the plus fraction of the exact cut starts at `x_N + O((|k⁻| + k_T²)/q⁻)` and not at `x`. On the line
`Re ε = -δ` the shift of the end point costs only the Hölder continuity of the density near `k⁺ = x`, an interior point
([P5.G.r.1.3]). There H3 `holder` gives a constant ([P5.G.r.1.4]). Nothing is needed about the growth of this constant at `k⁺ → 1`.

The `y` integral of the metric mode is bounded uniformly in all variables ([P5.G.r.2.2]), also at `k² → 0` and at `|k²| ~ Q²`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-! ### The shift of the end point -/

/-- **[P5.G.r.1.1]** Lipschitz bound of the weight away from its end point. -/
theorem cpow_line_lip {ε : ℂ} {δ r a b : ℝ} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) (hδ : 0 < δ) (hr : 0 < r) (hr1 : r ≤ 1) (ha : r ≤ a)
    (hb : r ≤ b) : ‖(a : ℂ) ^ (-ε - 1) - (b : ℂ) ^ (-ε - 1)‖ ≤ 2 * r⁻¹ ^ 2 * |a - b| := by
  have hδ1 : δ ≤ 1 / 4 := by
    have := (abs_le.1 ((abs_re_le_norm ε).trans hε)).1; rw [hεδ] at this; linarith
  have hne : (-ε - 1 : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [hεδ] at this; linarith
  have hd : ∀ t ∈ Ici r, HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-ε - 1)) ((-ε - 1) * (t : ℂ) ^ (-ε - 2)) (Ici r) t := fun t ht => by
    have h := hasDerivAt_ofReal_cpow_const (x := t) (hr.trans_le ht).ne' hne
    rw [show (-ε - 1 - 1 : ℂ) = -ε - 2 by ring] at h
    exact h.hasDerivWithinAt
  have hbd : ∀ t ∈ Ici r, ‖(-ε - 1) * (t : ℂ) ^ (-ε - 2)‖ ≤ 2 * r⁻¹ ^ 2 := fun t ht => by
    have t0 := hr.trans_le ht
    have e1 : ‖(-ε - 1 : ℂ)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_neg, norm_one]; linarith)
    have e2 : ‖(t : ℂ) ^ (-ε - 2)‖ ≤ r⁻¹ ^ 2 := by
      rw [norm_cpow_eq_rpow_re_of_pos t0]
      have : (-ε - 2).re = δ - 2 := by simp [hεδ]
      rw [this]
      calc t ^ (δ - 2) ≤ r ^ (δ - 2) := Real.rpow_le_rpow_of_nonpos hr ht (by linarith)
        _ ≤ r ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
        _ = _ := by rw [Real.rpow_neg hr.le, inv_pow]; norm_cast
    rw [norm_mul]
    exact mul_le_mul e1 e2 (norm_nonneg _) zero_le_two
  have h := (convex_Ici r).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (mem_Ici.2 hb) (mem_Ici.2 ha)
  rwa [Real.norm_eq_abs] at h

/-- **[P5.G.r.1.d1]** The integral over the plus fraction with end point `t`. -/
noncomputable def endS (ε : ℂ) (Φ : ℝ → ℂ) (t : ℝ) : ℂ := ∫ ξ in Ioo t 1, ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * Φ ξ

/-- **[P5.G.r.1.2]** The integral with end point `t`: integrable, bounded, and split at distance `r`. -/
theorem endS_split {ε : ℂ} {δ B r t : ℝ} {Φ : ℝ → ℂ} (hεδ : ε.re = -δ) (hδ : 0 < δ) (hm : Measurable Φ)
    (hB : ∀ ξ ∈ Ioo t 1, ‖Φ ξ‖ ≤ B) (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t + r < 1) :
    IntegrableOn (fun ξ : ℝ => ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * Φ ξ) (Ioo t 1) ∧ ‖endS ε Φ t‖ ≤ B / δ ∧
      IntegrableOn (fun k : ℝ => (k : ℂ) ^ (-ε - 1) * Φ (t + k)) (Ioo 0 r) ∧
      endS ε Φ t = (∫ k in Ioo (0 : ℝ) r, (k : ℂ) ^ (-ε - 1) * Φ (t + k)) +
        ∫ ξ in Ioo (0 : ℝ) 1, (Ici (t + r)).indicator (fun ξ : ℝ => ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * Φ ξ) ξ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ((t + 1) / 2) ⟨by linarith, by linarith⟩)
  have hw : ∀ k : ℝ, 0 < k → ‖(k : ℂ) ^ (-ε - 1)‖ = k ^ (δ - 1) := fun k hk => by
    rw [norm_cpow_eq_rpow_re_of_pos hk]; simp [hεδ]
  obtain ⟨k1, k2⟩ := kpow_int hδ
  -- the integrand in `k`
  have i0 : IntegrableOn (fun k : ℝ => (k : ℂ) ^ (-ε - 1) * Φ (t + k)) (Ioo 0 (1 - t)) := by
    refine Integrable.mono' ((k1.mono_set (Ioo_subset_Ioo_right (by linarith))).const_mul B) (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioo).mono fun k hk => ?_)
    rw [norm_mul, hw k hk.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _ ⟨by linarith [hk.1], by linarith [hk.2]⟩) (Real.rpow_nonneg hk.1.le _)
  have mp := measurePreserving_add_left (volume : Measure ℝ) t
  have me := (MeasurableEquiv.addLeft t).measurableEmbedding
  have pre : (fun k : ℝ => t + k) ⁻¹' Ioo t 1 = Ioo 0 (1 - t) := by ext k; simp [lt_sub_iff_add_lt']
  have i1 : IntegrableOn (fun ξ : ℝ => ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * Φ ξ) (Ioo t 1) := by
    rw [← mp.integrableOn_comp_preimage me, pre]
    exact i0.congr_fun (fun k _ => by simp) measurableSet_Ioo
  have e1 : endS ε Φ t = ∫ k in Ioo (0 : ℝ) (1 - t), (k : ℂ) ^ (-ε - 1) * Φ (t + k) := by
    unfold endS
    rw [← mp.setIntegral_preimage_emb me, pre]
    exact setIntegral_congr_fun measurableSet_Ioo fun k _ => by simp
  refine ⟨i1, ?_, i0.mono_set (Ioo_subset_Ioo_right (by linarith)), ?_⟩
  · rw [e1]
    refine (norm_integral_le_of_norm_le ((k1.mono_set (Ioo_subset_Ioo_right (by linarith : 1 - t ≤ 1))).const_mul B)
      ((ae_restrict_mem measurableSet_Ioo).mono fun k hk => ?_)).trans ?_
    · rw [norm_mul, hw k hk.1, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB _ ⟨by linarith [hk.1], by linarith [hk.2]⟩) (Real.rpow_nonneg hk.1.le _)
    · rw [integral_const_mul, div_eq_mul_one_div B δ]
      refine mul_le_mul_of_nonneg_left ?_ hB0
      rw [← k2]
      exact setIntegral_mono_set k1 ((ae_restrict_mem measurableSet_Ioo).mono fun k hk => Real.rpow_nonneg hk.1.le _)
        (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith : 1 - t ≤ 1)))
  · have hu : Ioo (0 : ℝ) (1 - t) = Ioo 0 r ∪ Ico r (1 - t) := (Ioo_union_Ico_eq_Ioo hr (by linarith)).symm
    have hdis : Disjoint (Ioo (0 : ℝ) r) (Ico r (1 - t)) := Set.disjoint_left.2 fun k h1 h2 => absurd h1.2 (not_lt.2 h2.1)
    rw [e1, hu, setIntegral_union hdis measurableSet_Ico (i0.mono_set (Ioo_subset_Ioo_right (by linarith)))
      (i0.mono_set (hu ▸ subset_union_right))]
    congr 1
    rw [setIntegral_indicator measurableSet_Ici]
    have h2 : Ioo (0 : ℝ) 1 ∩ Ici (t + r) = Ico (t + r) 1 := by
      ext ξ; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨by linarith, h⟩, h'⟩
    have h3 : (fun k : ℝ => t + k) ⁻¹' Ico (t + r) 1 = Ico r (1 - t) := by ext k; simp [lt_sub_iff_add_lt']
    rw [h2]
    refine Eq.trans ?_ (mp.setIntegral_preimage_emb me _ (Ico (t + r) 1))
    rw [h3]
    exact setIntegral_congr_fun measurableSet_Ico fun k _ => by simp

/-- **[P5.G.r.1.3] Shift of the end point:** if `Φ` is bounded and Hölder continuous near `x < 1`, the integral with weight
`(ξ - t)^{-1-ε}`, `Re ε = -δ`, moves by at most `|t - x|^β`. The power is the Hölder exponent and does not depend on `δ`. Hölder
continuity is used only on `[x/2, (1+x)/2]`. -/
theorem endS_shift {x δ β : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hβ : 0 < β) (hβ1 : β ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ε : ℂ) (Φ : ℝ → ℂ) (B H t : ℝ), ‖ε‖ ≤ 1 / 4 → ε.re = -δ → Measurable Φ → 0 ≤ H → (∀ ξ ∈ Ioo (x / 2) 1, ‖Φ ξ‖ ≤ B) →
      (∀ ξ ∈ Icc (x / 2) ((1 + x) / 2), ∀ ξ' ∈ Icc (x / 2) ((1 + x) / 2), ‖Φ ξ - Φ ξ'‖ ≤ H * |ξ - ξ'| ^ β) →
      x / 2 ≤ t → |t - x| ≤ (1 - x) / 4 → ‖endS ε Φ t - endS ε Φ x‖ ≤ C * (B + H) * |t - x| ^ β := by
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - x) / 4 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; linarith
  have r1 : r ≤ 1 := by rw [hr]; linarith
  refine ⟨1 / δ + (2 * r⁻¹ ^ 2 + r⁻¹), by positivity, fun ε Φ B H t hε hεδ hm hH hB hhol ht hd => ?_⟩
  rw [← hr] at hd
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ((x + 1) / 2) ⟨by linarith, by linarith⟩)
  obtain ⟨-, -, a3, a4⟩ := endS_split (r := r) hεδ hδ hm (fun ξ hξ => hB ξ ⟨by linarith [hξ.1], hξ.2⟩) r0 (by linarith) (by linarith : t + r < 1)
  obtain ⟨-, -, b3, b4⟩ := endS_split (r := r) (t := x) hεδ hδ hm (fun ξ hξ => hB ξ ⟨by linarith [hξ.1], hξ.2⟩) r0 hx.le (by linarith)
  obtain ⟨k1, k2⟩ := kpow_int hδ
  obtain ⟨D, hD⟩ : ∃ D, D = |t - x| := ⟨_, rfl⟩
  have D0 : 0 ≤ D := hD ▸ abs_nonneg _
  have D1 : D ≤ D ^ β := by
    rcases D0.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hβ.ne']
    · exact (Real.rpow_one D).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge h (by rw [hD]; linarith) hβ1)
  have Dβ : 0 ≤ D ^ β := Real.rpow_nonneg D0 _
  -- near the end point
  have n1 : ‖(∫ k in Ioo (0 : ℝ) r, (k : ℂ) ^ (-ε - 1) * Φ (t + k)) - ∫ k in Ioo (0 : ℝ) r, (k : ℂ) ^ (-ε - 1) * Φ (x + k)‖ ≤
      H * D ^ β * (1 / δ) := by
    rw [← integral_sub a3 b3]
    refine (norm_integral_le_of_norm_le ((k1.mono_set (Ioo_subset_Ioo_right r1)).const_mul (H * D ^ β))
      ((ae_restrict_mem measurableSet_Ioo).mono fun k hk => ?_)).trans ?_
    · have h := hhol (t + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩ (x + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩
      rw [add_sub_add_right_eq_sub, ← hD] at h
      rw [← mul_sub, norm_mul, norm_cpow_eq_rpow_re_of_pos hk.1, mul_comm]
      simp only [sub_re, neg_re, hεδ, neg_neg, one_re]
      exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hk.1.le _)
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← k2]
      exact setIntegral_mono_set k1 ((ae_restrict_mem measurableSet_Ioo).mono fun k hk => Real.rpow_nonneg hk.1.le _)
        (Eventually.of_forall (Ioo_subset_Ioo_right r1))
  -- away from the end point
  have far : ∀ s : ℝ, x / 2 ≤ s → IntegrableOn (fun ξ => (Ici (s + r)).indicator (fun ξ : ℝ => ((ξ - s : ℝ) : ℂ) ^ (-ε - 1) * Φ ξ) ξ) (Ioo 0 1) ∧
      ∀ ξ : ℝ, s + r ≤ ξ → ‖((ξ - s : ℝ) : ℂ) ^ (-ε - 1)‖ ≤ r⁻¹ := fun s hs => by
    have hk : ∀ ξ : ℝ, s + r ≤ ξ → ‖((ξ - s : ℝ) : ℂ) ^ (-ε - 1)‖ ≤ r⁻¹ := fun ξ hξ => by
      rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
      simp only [sub_re, neg_re, hεδ, neg_neg, one_re]
      calc (ξ - s) ^ (δ - 1) ≤ r ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos r0 (by linarith) (by linarith)
        _ ≤ r ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge r0 r1 (by linarith)
        _ = _ := Real.rpow_neg_one r
    refine ⟨Integrable.mono' (g := fun _ => r⁻¹ * B) (integrableOn_const (by simp)) ?_ ((ae_restrict_mem measurableSet_Ioo).mono fun ξ hξ => ?_), hk⟩
    · exact (Measurable.indicator (by fun_prop) measurableSet_Ici).aestronglyMeasurable
    · by_cases h : ξ ∈ Ici (s + r)
      · rw [indicator_of_mem h, norm_mul]
        exact mul_le_mul (hk ξ h) (hB ξ ⟨by linarith [mem_Ici.1 h], hξ.2⟩) (norm_nonneg _) (by positivity)
      · rw [indicator_of_notMem h, norm_zero]; positivity
  obtain ⟨f1, f2⟩ := far t ht
  obtain ⟨g1, g2⟩ := far x (by linarith)
  have J : IntegrableOn (fun ξ => (uIcc (t + r) (x + r)).indicator (fun _ => (1 : ℝ)) ξ) (Ioo (0 : ℝ) 1) := by
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp))
      (Measurable.aestronglyMeasurable (measurable_const.indicator measurableSet_uIcc)) (Eventually.of_forall fun ξ => ?_)
    by_cases h : ξ ∈ uIcc (t + r) (x + r) <;> simp [h]
  have J1 : ∫ ξ in Ioo (0 : ℝ) 1, (uIcc (t + r) (x + r)).indicator (fun _ => (1 : ℝ)) ξ ≤ D := by
    rw [setIntegral_indicator measurableSet_uIcc, setIntegral_const, smul_eq_mul, mul_one]
    refine (measureReal_mono inter_subset_right (by simp [uIcc])).trans (le_of_eq ?_)
    rw [measureReal_def, Real.volume_interval, ENNReal.toReal_ofReal (abs_nonneg _), hD, add_sub_add_right_eq_sub, abs_sub_comm]
  have n2 : ‖(∫ ξ in Ioo (0 : ℝ) 1, (Ici (t + r)).indicator (fun ξ : ℝ => ((ξ - t : ℝ) : ℂ) ^ (-ε - 1) * Φ ξ) ξ) -
      ∫ ξ in Ioo (0 : ℝ) 1, (Ici (x + r)).indicator (fun ξ : ℝ => ((ξ - x : ℝ) : ℂ) ^ (-ε - 1) * Φ ξ) ξ‖ ≤
      B * (2 * r⁻¹ ^ 2 + r⁻¹) * D := by
    rw [← integral_sub f1 g1]
    have hi : IntegrableOn (fun ξ => B * (2 * r⁻¹ ^ 2 * D) + B * r⁻¹ * (uIcc (t + r) (x + r)).indicator (fun _ => (1 : ℝ)) ξ) (Ioo (0 : ℝ) 1) :=
      (integrableOn_const (by simp)).add (J.const_mul _)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioo).mono fun ξ hξ => ?_)).trans ?_
    · have i0 : 0 ≤ (uIcc (t + r) (x + r)).indicator (fun _ => (1 : ℝ)) ξ := indicator_nonneg (fun _ _ => zero_le_one) _
      by_cases h : t + r ≤ ξ <;> by_cases h' : x + r ≤ ξ
      · rw [indicator_of_mem (mem_Ici.2 h), indicator_of_mem (mem_Ici.2 h'), ← sub_mul, norm_mul, mul_comm]
        have h1 := cpow_line_lip (a := ξ - t) (b := ξ - x) hε hεδ hδ r0 r1 (by linarith) (by linarith)
        rw [show ξ - t - (ξ - x) = x - t by ring, abs_sub_comm, ← hD] at h1
        exact (mul_le_mul (hB ξ ⟨by linarith, hξ.2⟩) h1 (norm_nonneg _) hB0).trans (le_add_of_nonneg_right (by positivity))
      · have hm' : ξ ∈ uIcc (t + r) (x + r) := mem_uIcc.2 (.inl ⟨h, (not_le.1 h').le⟩)
        rw [indicator_of_mem (mem_Ici.2 h), indicator_of_notMem (fun h2 => h' (mem_Ici.1 h2)), sub_zero, norm_mul, indicator_of_mem hm', mul_one, mul_comm]
        exact (mul_le_mul (hB ξ ⟨by linarith, hξ.2⟩) (f2 ξ h) (norm_nonneg _) hB0).trans (le_add_of_nonneg_left (by positivity))
      · have hm' : ξ ∈ uIcc (t + r) (x + r) := mem_uIcc.2 (.inr ⟨h', (not_le.1 h).le⟩)
        rw [indicator_of_mem (mem_Ici.2 h'), indicator_of_notMem (fun h2 => h (mem_Ici.1 h2)), zero_sub, norm_neg, norm_mul, indicator_of_mem hm', mul_one,
          mul_comm]
        exact (mul_le_mul (hB ξ ⟨by linarith, hξ.2⟩) (g2 ξ h') (norm_nonneg _) hB0).trans (le_add_of_nonneg_left (by positivity))
      · rw [indicator_of_notMem (fun h2 => h' (mem_Ici.1 h2)), indicator_of_notMem (fun h2 => h (mem_Ici.1 h2)), sub_zero, norm_zero]
        positivity
    · have c1 : ∫ _ξ in Ioo (0 : ℝ) 1, B * (2 * r⁻¹ ^ 2 * D) = B * (2 * r⁻¹ ^ 2 * D) := by rw [setIntegral_const]; simp
      have c2 : ∫ ξ in Ioo (0 : ℝ) 1, B * r⁻¹ * (uIcc (t + r) (x + r)).indicator (fun _ => (1 : ℝ)) ξ ≤ B * r⁻¹ * D := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left J1 (by positivity)
      rw [integral_add (integrableOn_const (by simp)) (J.const_mul _), c1]
      linarith
  rw [a4, b4, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans ?_)
  rw [← hD]
  have q0 : 0 ≤ 2 * r⁻¹ ^ 2 + r⁻¹ := by positivity
  have q1 : B * (2 * r⁻¹ ^ 2 + r⁻¹) * D ≤ B * (2 * r⁻¹ ^ 2 + r⁻¹) * D ^ β := mul_le_mul_of_nonneg_left D1 (by positivity)
  have q2 : 0 ≤ 1 / δ := by positivity
  nlinarith [mul_nonneg (mul_nonneg hB0 q2) Dβ, mul_nonneg (mul_nonneg hH q0) Dβ]

/-! ### Hölder continuity in `k⁺` -/

/-- **[P5.G.r.1.d2] Hölder continuity in `k⁺` at interior points.** The constant may depend in any way on the distance to the edges. -/
structure GenPlus (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (a : ℝ) : Prop where
  pos : 0 < a
  le : a ≤ 1
  hol : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ kp kp' u v, δ ≤ kp → kp ≤ 1 - δ → δ ≤ kp' → kp' ≤ 1 - δ → ‖G kp u v - G kp' u v‖ ≤ C * |kp - kp'| ^ a

/-- **[P5.G.r.1.4] H3 `holder` gives the interior Hölder continuity in `k⁺`** of every pair component. No regularity condition is used. -/
theorem genPlus_of_target {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) (b : Bool)
    (s : (j : Fin (TargetSubgraph.pairLegsOf f b).length) → ((TargetSubgraph.pairLegsOf f b).get j).1.spinIdx)
    (c : (j : Fin (TargetSubgraph.pairLegsOf f b).length) → ((TargetSubgraph.pairLegsOf f b).get j).1.colorIdx)
    (hT : T.CollinearScaling) : ∃ a, GenPlus (pairDens T f b s c) a := by
  have hP := T.Pplus_pos
  have hm := T.m_pos
  obtain ⟨a, a0, a1, H⟩ := hT.holder
  refine ⟨a, a0, a1, fun δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := H (TargetSubgraph.pairLegsOf f b) s c δ hδ 0
  have hs : ∀ {E : Type} [AddCommMonoid E] (e : E), ∑ j with ((TargetSubgraph.pairLegsOf f b).get j).2 = true, (fun _ => e) j =
      ∑ j with ((TargetSubgraph.pairLegsOf f b).get j).2 = false, (fun _ => e) j := fun e => by
    rw [pairLegs_sum f b e true, pairLegs_sum f b e false]
  have hin : ∀ (kp u : ℝ) (v : EuclideanSpace ℝ (Fin 2)), δ ≤ kp → kp ≤ 1 - δ → T.InteriorConserving δ (TargetSubgraph.pairLegsOf f b)
      (fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩) := fun kp u v h1 h2 => by
    have k0 : 0 < kp := by linarith
    refine ⟨?_, ?_, fun j => ?_, hs _, hs _, hs _⟩
    · rw [pairLegs_sum f b (kp * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne']; exact h1
    · rw [pairLegs_sum f b (kp * T.Pplus) true, mul_div_cancel_right₀ _ hP.ne']; exact h2
    · simp only [abs_of_pos (mul_pos k0 hP)]
      constructor <;> gcongr
  refine ⟨C * 2 ^ a * 2, fun kp kp' u v h1 h2 h3 h4 => ?_⟩
  have h := hC _ _ (hin kp u v h1 h2) (hin kp' u v h3 h4)
  have hd : T.collinearDist (legs := TargetSubgraph.pairLegsOf f b) (fun _ => ⟨kp * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩)
      (fun _ => ⟨kp' * T.Pplus, u * T.m ^ 2 / T.Pplus, T.m • v⟩) = 2 * |kp - kp'| := by
    unfold TargetSubgraph.collinearDist
    simp only [sub_self, abs_zero, zero_mul, zero_div, norm_zero, add_zero]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, show (TargetSubgraph.pairLegsOf f b).length = 2 from rfl, ← sub_mul, abs_mul,
      abs_of_pos hP, mul_div_cancel_right₀ _ hP.ne']
    simp
  have hw : ∀ ks, T.decayWeight 0 (legs := TargetSubgraph.pairLegsOf f b) ks = 1 := fun ks => by
    unfold TargetSubgraph.decayWeight; simp
  rw [hd, hw, hw, Real.mul_rpow zero_le_two (abs_nonneg _)] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **[P5.G.r.1.5]** The factor `(-k²)^{-ε}` keeps the Hölder exponent, because the density vanishes at `k² = 0` with the power `α`. -/
theorem vir_holder {g g' ε : ℂ} {b b' D W α δ : ℝ} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) (hδ : 0 < δ) (hα : 0 < α) (hα1 : α ≤ 1)
    (h0 : b ≤ 0 → g = 0) (h0' : b' ≤ 0 → g' = 0) (hg : ‖g‖ ≤ D * |b| ^ α) (hg' : ‖g'‖ ≤ D * |b'| ^ α) (hD : 0 ≤ D) (hb : b ≤ W) (hb' : b' ≤ W)
    (hW : 1 ≤ W) : ‖g * (b : ℂ) ^ (-ε) - g' * (b' : ℂ) ^ (-ε)‖ ≤ W * (‖g - g'‖ + (2 + 1 / δ) * D * |b - b'| ^ α) := by
  have hδ1 : δ ≤ 1 / 4 := by
    have := (abs_le.1 ((abs_re_le_norm ε).trans hε)).1; rw [hεδ] at this; linarith
  have hp : ∀ b : ℝ, 0 < b → b ≤ W → ‖(b : ℂ) ^ (-ε)‖ ≤ W := fun b h h' => by
    rw [norm_cpow_eq_rpow_re_of_pos h, neg_re, hεδ, neg_neg]
    calc b ^ δ ≤ W ^ δ := Real.rpow_le_rpow h.le h' hδ.le
      _ ≤ W ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW (by linarith)
      _ = W := Real.rpow_one W
  have W0 : 0 ≤ W := by linarith
  have c0 : 0 ≤ 1 / δ := by positivity
  have key : ∀ (g g' : ℂ) (b b' : ℝ), (b' ≤ 0 → g' = 0) → ‖g‖ ≤ D * |b| ^ α → ‖g'‖ ≤ D * |b'| ^ α → b ≤ W → b' ≤ W → 0 < b → b' ≤ b →
      ‖g * (b : ℂ) ^ (-ε) - g' * (b' : ℂ) ^ (-ε)‖ ≤ W * (‖g - g'‖ + (2 + 1 / δ) * D * |b - b'| ^ α) := fun g g' b b' h0' hg hg' hb hb' bp hle => by
    have n0 : 0 ≤ |b - b'| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    rcases le_or_gt b' 0 with h | h
    · rw [h0' h, zero_mul, sub_zero, norm_mul, sub_zero]
      have h1 : |b| ^ α ≤ |b - b'| ^ α := Real.rpow_le_rpow (abs_nonneg _) (by rw [abs_of_pos bp, abs_of_nonneg (by linarith)]; linarith) hα.le
      have h2 : ‖g‖ ≤ D * |b - b'| ^ α := hg.trans (mul_le_mul_of_nonneg_left h1 hD)
      calc _ ≤ ‖g‖ * W := mul_le_mul_of_nonneg_left (hp b bp hb) (norm_nonneg _)
        _ = W * (‖g‖ + 0) := by ring
        _ ≤ _ := by gcongr; positivity
    · rw [show g * (b : ℂ) ^ (-ε) - g' * (b' : ℂ) ^ (-ε) = (g - g') * (b : ℂ) ^ (-ε) + g' * ((b : ℂ) ^ (-ε) - (b' : ℂ) ^ (-ε)) by ring]
      have hq : b / b' = 1 + (b - b') / b' := by field_simp; ring
      obtain ⟨t, ht⟩ : ∃ t, t = (b - b') / b' := ⟨_, rfl⟩
      have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) h.le
      have e1 : (b : ℂ) ^ (-ε) - (b' : ℂ) ^ (-ε) = (b' : ℂ) ^ (-ε) * (((b / b' : ℝ) : ℂ) ^ (-ε) - 1) := by
        rw [mul_sub, mul_one, ← mul_cpow_ofReal_nonneg h.le (by positivity), ← ofReal_mul, mul_div_cancel₀ _ h.ne']
      have e2 : ‖(b : ℂ) ^ (-ε) - (b' : ℂ) ^ (-ε)‖ ≤ W * ((1 / δ) * t) := by
        rw [e1, norm_mul]
        refine mul_le_mul (hp b' h hb') ?_ (norm_nonneg _) W0
        have := cpow_sub_one_le (b := b / b') (by positivity) (w := -ε) (by simp [hεδ, hδ]) (by simp [hεδ]; linarith)
        rw [hq, add_sub_cancel_left, ← ht, abs_of_nonneg t0, norm_neg, neg_re, hεδ, neg_neg] at this
        rw [hq, ← ht]
        refine this.trans (mul_le_mul_of_nonneg_right ?_ t0)
        gcongr; linarith
      have e3 : ‖(b : ℂ) ^ (-ε) - (b' : ℂ) ^ (-ε)‖ ≤ W * 2 := (norm_sub_le _ _).trans (by linarith [hp b bp hb, hp b' h hb'])
      have e4 : ‖(b : ℂ) ^ (-ε) - (b' : ℂ) ^ (-ε)‖ ≤ W * ((2 + 1 / δ) * t ^ α) := by
        rcases le_total t 1 with h1 | h1
        · have : t ≤ t ^ α := by
            rcases t0.eq_or_lt with h2 | h2
            · rw [← h2, Real.zero_rpow hα.ne']
            · exact (Real.rpow_one t).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge h2 h1 hα1)
          refine e2.trans (mul_le_mul_of_nonneg_left ?_ W0)
          have := Real.rpow_nonneg t0 α
          nlinarith
        · have : 1 ≤ t ^ α := Real.one_le_rpow h1 hα.le
          refine e3.trans (mul_le_mul_of_nonneg_left ?_ W0)
          nlinarith
      have e5 : |b'| ^ α * t ^ α = |b - b'| ^ α := by
        rw [← Real.mul_rpow (abs_nonneg _) t0, abs_of_pos h, ht, mul_div_cancel₀ _ h.ne', abs_of_nonneg (by linarith)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have p1 := mul_le_mul_of_nonneg_left (hp b bp hb) (norm_nonneg (g - g'))
      have p2 := mul_le_mul hg' e4 (norm_nonneg _) (by positivity)
      calc _ ≤ ‖g - g'‖ * W + D * |b'| ^ α * (W * ((2 + 1 / δ) * t ^ α)) := add_le_add p1 p2
        _ = W * (‖g - g'‖ + (2 + 1 / δ) * D * (|b'| ^ α * t ^ α)) := by ring
        _ = _ := by rw [e5]
  rcases le_or_gt b 0 with h | h
  · rcases le_or_gt b' 0 with h' | h'
    · rw [h0 h, h0' h', zero_mul, zero_mul, sub_zero, norm_zero]
      have := Real.rpow_nonneg (abs_nonneg (b - b')) α
      positivity
    · have := key g' g b' b h0 hg' hg hb' hb h' (by linarith)
      rwa [norm_sub_rev, norm_sub_rev g', abs_sub_comm] at this
  · rcases le_total b' b with h' | h'
    · exact key g g' b b' h0' hg hg' hb hb' h h'
    · have := key g' g b' b h0 hg' hg hb' hb (by linarith) h'
      rwa [norm_sub_rev, norm_sub_rev g', abs_sub_comm] at this

end DISFact.NonVac
