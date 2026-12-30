import DISFact.Assembly.NonVacuityVertexBoundRealPt

/-!
# [P5.V.1.X11] The metric mode integrated over `(k⁻, k_T)`: distance to the limit
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X11.d21]** The factor of the metric mode in scaled variables. -/
noncomputable def metC0 (A ε : ℂ) (q : ℝ) : ℂ := -(A * (1 - ε) * (4 : ℂ) ^ (-ε) / 4) * ((2 * q : ℝ) : ℂ) ^ (-ε)

/-- **[P5.V.1.X11.h25]** Its size on the line `Re ε = -δ`. -/
theorem metC0_le (A : ℂ) {ε : ℂ} {q δ : ℝ} (hq : 0 < q) (hδ1 : δ ≤ 1 / 4) (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) :
    ‖metC0 A ε q‖ ≤ ‖A‖ * 2 * (2 * q) ^ δ := by
  have e1 : ‖(1 - ε : ℂ)‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have e2 : ‖(4 : ℂ) ^ (-ε)‖ ≤ 4 := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re, hεδ, neg_neg]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)
  have e3 : ‖((2 * q : ℝ) : ℂ) ^ (-ε)‖ = (2 * q) ^ δ := by rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re, hεδ, neg_neg]
  unfold metC0
  rw [norm_mul, e3, norm_neg, norm_div, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc _ ≤ ‖A‖ * (5 / 4) * 4 / ‖(4 : ℂ)‖ := by gcongr
    _ ≤ _ := by rw [Complex.norm_ofNat]; nlinarith [norm_nonneg A]

/-- **[P5.V.1.X11.h26]** The limit integrand is integrable in `k`, and so are its two parts. -/
theorem lim_integrable {x δ : ℝ} (hδ : 0 < δ) {ε : ℂ} (hεδ : ε.re = -δ) {F : ℝ → ℂ} (hF : Measurable F) {C : ℝ}
    (hb : ∀ k ∈ Ioo (0 : ℝ) 1, ‖F k‖ ≤ C) : IntegrableOn (fun k : ℝ => (k : ℂ) ^ (-ε - 1) * F k) (Ioo 0 1) ∧
      ‖∫ k in Ioo (0 : ℝ) 1, (k : ℂ) ^ (-ε - 1) * F k‖ ≤ C * (1 / δ) := by
  obtain ⟨k1, k2⟩ := kpow_int hδ
  have h : ∀ k ∈ Ioo (0 : ℝ) 1, ‖(k : ℂ) ^ (-ε - 1) * F k‖ ≤ C * k ^ (δ - 1) := fun k hk => by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hk.1, sub_re, neg_re, hεδ, neg_neg, one_re, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb k hk) (Real.rpow_nonneg hk.1.le _)
  have hae := (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).mono h
  refine ⟨Integrable.mono' (k1.const_mul C) (Measurable.aestronglyMeasurable (by fun_prop)) hae, ?_⟩
  refine (norm_integral_le_of_norm_le (k1.const_mul C) hae).trans (le_of_eq ?_)
  rw [integral_const_mul, k2]

/-- **[P5.V.1.X11.h27]** Measurability of the limit integrand in all variables. -/
theorem measurable_lim (x h : ℝ) (ε : ℂ) : Measurable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => limA x w.1 w.2) ∧
    Measurable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (gk (x + w.2) : ℂ) * (1 * sB0 ε x (x + w.2) (h * limA x w.1 w.2))) := by
  have m1 : Measurable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => limA x w.1 w.2) := by unfold limA; fun_prop
  have m2 : Measurable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => gk (x + w.2)) := gk_props.2.2.comp (by fun_prop)
  refine ⟨m1, ?_⟩
  unfold sB0
  fun_prop

/-- **[P5.V.1.X11.h34]** Measurability of the limit integrand in `k`. -/
theorem measurable_lim_sect (x h : ℝ) (ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun k : ℝ => (gk (x + k) : ℂ) * (1 * sB0 ε x (x + k) (h * limA x z k))) := by
  have m1 : Measurable (fun k : ℝ => limA x z k) := by unfold limA; fun_prop
  have m2 : Measurable (fun k : ℝ => gk (x + k)) := gk_props.2.2.comp (by fun_prop)
  unfold sB0
  fun_prop

/-- **[P5.V.1.X11.h30]** The bulk estimate [P5.V.1.X11.12] with the variables written out. -/
theorem bulk_raw {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧
    ∀ (ε : ℂ) (h x' u T k : ℝ), ε.re = -δ → ‖ε‖ ≤ 1 / 4 → 0 < h → h * (1 + |u| + T) ^ 2 ≤ x ^ 2 / 64 → |x' - x| ≤ h → x / 2 ≤ x' → x' ≤ 1 → u < 0 →
      0 ≤ T → k ∈ Ioo (0 : ℝ) 1 → 1 / 2 ≤ 1 + h * u ∧ 0 < sR x' (1 + h * u) ((k + h * T / 2) / (1 + h * u)) k ∧
        0 < sA x' (1 + h * u) ((k + h * T / 2) / (1 + h * u)) k ∧
        ‖(gk (x' + (k + h * T / 2) / (1 + h * u)) : ℂ) * (((1 + h * u : ℝ) : ℂ)⁻¹ * sB ε x' (1 + h * u) ((k + h * T / 2) / (1 + h * u)) k) -
          (gk (x + k) : ℂ) * (1 * sB0 ε x (x + k) (x * h * (T - 2 * (x + k) * u) / (2 * (x + k) ^ 2)))‖ ≤ C * (1 + |u| + T) ^ n * Real.sqrt h := by
  obtain ⟨hpos, C, n, hC, hN⟩ := bulk_near (c := 1) hx hx1 hδ hδ1 zero_le_one
  refine ⟨C, n, hC, fun ε h x' u T k h1 h2 h3 h4 h5 h6 h7 h8 h9 hk => ?_⟩
  have hi : (⟨ε, h, x', u, T, k⟩ : BulkPt) ∈ BulkPt.bulk x δ 1 := ⟨h1, h2, h3, h4, by rw [one_mul]; exact h5, h6, h7, h8, h9, hk.1, hk.2.le⟩
  obtain ⟨p1, p2, p3⟩ := hpos _ hi
  exact ⟨p1, p2, p3, (hN _ hi).2⟩

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.h31]** The metric integrand after the substitution `K⁺ = (k + h k_T²/2)/m`. -/
theorem metI_scaled {x q h m T : ℝ} (A : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hx : 0 < x) (hq : 0 < q) (h0 : 0 < h)
    (qh : q * h = 1) (hm : m = 1 + h * z.1) (mp : 0 < m) (m1 : m ≤ 1) (hT : T = ‖z.2‖ ^ 2)
    (hp : ∀ k ∈ Ioo (0 : ℝ) 1, 0 < sR x m ((k + h * T / 2) / m) k ∧ 0 < sA x m ((k + h * T / 2) / m) k) (k : ℝ) :
    (m : ℂ)⁻¹ * metI x q A ε z ((k + h * T / 2) / m) = (Ioo (0 : ℝ) 1).indicator (fun k : ℝ => metC0 A ε q * bW z * ((k : ℂ) ^ (-ε - 1) *
      ((gk (x + (k + h * T / 2) / m) : ℂ) * ((m : ℂ)⁻¹ * sB ε x m ((k + h * T / 2) / m) k)))) k := by
  have T0 : 0 ≤ T := hT ▸ sq_nonneg _
  have hT0 := mul_nonneg h0.le T0
  have hM : z.1 + q = q * m := by rw [hm, mul_add, ← mul_assoc, qh]; ring
  obtain ⟨K, hK⟩ : ∃ K, K = (k + h * T / 2) / m := ⟨_, rfl⟩
  have e1 : 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 = 2 * q * k := by
    rw [hK, hM, ← hT]; field_simp; linear_combination T * qh
  by_cases hk : k ∈ Ioo (0 : ℝ) 1
  swap
  · rw [indicator_of_notMem hk, ← hK]
    have : metI x q A ε z K = 0 := by
      unfold metI
      split_ifs with hK0
      swap; · rfl
      rw [e1]
      by_cases hk0 : 0 < k
      · have hk1 : 1 ≤ k := not_lt.1 fun h' => hk ⟨hk0, h'⟩
        have : 1 ≤ K := by rw [hK, le_div_iff₀ mp]; linarith
        have : gk (x + K) = 0 := by unfold gk; rw [ite_eq_right fun h' => by linarith [h'.2]]
        rw [this]; simp
      · unfold metS
        rw [ite_eq_right fun h' => hk0 ((mul_pos_iff_of_pos_left (by positivity)).1 h')]; simp
    rw [this, mul_zero]
  · obtain ⟨p2, p3⟩ := hp k hk
    rw [indicator_of_mem hk, ← hK]
    rw [← hK] at p2 p3
    have hk0 := hk.1
    have K0 : 0 < K := by rw [hK]; positivity
    have hs : 0 < 2 * q * k := by positivity
    unfold metI
    rw [ite_eq_left K0, e1, hM, metY_scaled A hε hq p2 p3]
    unfold metS metC0
    have q2 : ((2 * q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * q).ne'
    rw [ite_eq_left hs, ofReal_mul (2 * q) k, mul_cpow_ofReal_nonneg (by positivity) hk.1.le, cpow_sub (-ε) 1 q2, cpow_one]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    obtain ⟨P, hP⟩ : ∃ P, P = ((2 * q : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
    rw [← hP]
    push_cast
    field_simp
    ring

/-- **[P5.V.1.X11.h33]** An affine substitution on the line. -/
theorem subst_affine {f : ℝ → ℂ} (hf : Integrable f) {m : ℝ} (hm : 0 < m) (b : ℝ) :
    Integrable (fun k : ℝ => (m : ℂ)⁻¹ * f ((k + b) / m)) ∧ ∫ K, f K = ∫ k : ℝ, (m : ℂ)⁻¹ * f ((k + b) / m) := by
  have a1 := Measure.integral_comp_div f m
  have a2 := integral_add_right_eq_self (μ := volume) (fun y : ℝ => f (y / m)) b
  have t1 : Integrable (fun y : ℝ => f (y / m)) := hf.comp_div hm.ne'
  have t2 : Integrable (fun k : ℝ => f ((k + b) / m)) := t1.comp_add_right b
  refine ⟨t2.const_mul _, ?_⟩
  rw [integral_const_mul, a2, a1, abs_of_pos hm, real_smul, inv_mul_cancel_left₀ (by exact_mod_cast hm.ne')]

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.21]** Distance to the limit at fixed `(k⁻, k_T)` in the bulk. -/
theorem metI_bulk {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧
    ∀ (x' q : ℝ) (A ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), 0 < q → |x' - x| ≤ q⁻¹ → x / 2 ≤ x' → x' ≤ 1 → ‖ε‖ ≤ 1 / 4 → ε.re = -δ → z.1 < 0 →
      q⁻¹ * (1 + |z.1| + ‖z.2‖ ^ 2) ^ 2 ≤ x ^ 2 / 64 → Integrable (fun K => metI x' q A ε z K) →
      ‖(∫ K, metI x' q A ε z K) - metC0 A ε q * limZ x q⁻¹ ε z‖ ≤
        ‖A‖ * C * (2 * q) ^ δ * Real.sqrt q⁻¹ * ((1 + |z.1| + ‖z.2‖ ^ 2) ^ n * bW z) := by
  obtain ⟨C, n, hC, hN⟩ := bulk_raw hx hx1 hδ hδ1
  obtain ⟨D, hD, hDb⟩ := lim_bound hx hx1 hδ hδ1
  refine ⟨2 * C / δ, n, by positivity, fun x' q A ε z hq hxx hx' hx1' hε hεδ hz hb hI => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, h = q⁻¹ := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ inv_pos.2 hq
  have qh : q * h = 1 := by rw [hh]; exact mul_inv_cancel₀ hq.ne'
  rw [← hh] at hb hxx ⊢
  obtain ⟨T, hT⟩ : ∃ T, T = ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have T0 : 0 ≤ T := hT ▸ sq_nonneg _
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + |z.1| + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; linarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
  have hb' : h * (1 + |z.1| + T) ^ 2 ≤ x ^ 2 / 64 := by rw [hT]; exact hb
  have hN' := fun k hk => hN ε h x' z.1 T k hεδ hε h0 hb' hxx hx' hx1' hz T0 hk
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + h * z.1 := ⟨_, rfl⟩
  rw [← hm] at hN'
  have m0 : 1 / 2 ≤ m := (hN' (1 / 2) ⟨by norm_num, by norm_num⟩).1
  have m1 : m ≤ 1 := by rw [hm]; nlinarith
  have mp : 0 < m := by linarith
  have b0 := (bW_div hz).1
  have hlim : h ≤ 1 := by
    have : h * 1 ≤ h * (1 + |z.1| + ‖z.2‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ (hW ▸ W1)) h0.le
    nlinarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun K => metI x' q A ε z K := ⟨_, rfl⟩
  rw [← hf] at hI
  obtain ⟨s2, s1⟩ := subst_affine hI mp (h * T / 2)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun k => (gk (x' + (k + h * T / 2) / m) : ℂ) * ((m : ℂ)⁻¹ * sB ε x' m ((k + h * T / 2) / m) k) := ⟨_, rfl⟩
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ → ℂ, F0 = fun k => (gk (x + k) : ℂ) * (1 * sB0 ε x (x + k) (h * limA x z k)) := ⟨_, rfl⟩
  have s3 : ∀ k : ℝ, (m : ℂ)⁻¹ * f ((k + h * T / 2) / m) = (Ioo (0 : ℝ) 1).indicator (fun k : ℝ => metC0 A ε q * bW z * ((k : ℂ) ^ (-ε - 1) * F k)) k :=
    fun k => by
      rw [hf, hF]
      exact metI_scaled A hε (by linarith) hq h0 qh hm mp m1 hT (fun k hk => ⟨(hN' k hk).2.1, (hN' k hk).2.2.1⟩) k
  have h2 : ∀ k ∈ Ioo (0 : ℝ) 1, ‖F k - F0 k‖ ≤ C * W ^ n * Real.sqrt h := fun k hk => by
    have h1 := (hN' k hk).2.2.2
    have e0 : x * h * (T - 2 * (x + k) * z.1) / (2 * (x + k) ^ 2) = h * limA x z k := by unfold limA; rw [hT]; ring
    rw [e0, hT, ← hW] at h1
    rw [hF, hF0, hT]; exact h1
  have mF0 : Measurable F0 := by rw [hF0]; exact measurable_lim_sect x h ε z
  have bF0 : ∀ k ∈ Ioo (0 : ℝ) 1, ‖F0 k‖ ≤ D * (1 + |z.1| + ‖z.2‖ ^ 2) := fun k hk => by rw [hF0]; exact hDb z h ε hz h0 hlim hε hεδ k hk
  obtain ⟨l1, -⟩ := lim_integrable (x := x) hδ hεδ mF0 bF0
  have s4 : metC0 A ε q * limZ x h ε z = ∫ k : ℝ, (Ioo (0 : ℝ) 1).indicator (fun k : ℝ => metC0 A ε q * bW z * ((k : ℂ) ^ (-ε - 1) * F0 k)) k := by
    rw [integral_indicator measurableSet_Ioo, integral_const_mul]
    unfold limZ
    rw [integral_const_mul, hF0]; ring
  have s5 : Integrable (μ := volume) fun k : ℝ => (Ioo (0 : ℝ) 1).indicator (fun k : ℝ => metC0 A ε q * bW z * ((k : ℂ) ^ (-ε - 1) * F0 k)) k :=
    (integrable_indicator_iff measurableSet_Ioo).2 (l1.const_mul _)
  obtain ⟨k1, k2⟩ := kpow_int hδ
  have w0 : 0 ≤ W ^ n := by positivity
  have e9 : (∫ K, metI x' q A ε z K) = ∫ K, f K := by rw [hf]
  rw [e9, s1, s4, ← integral_sub s2 s5]
  have hc := metC0_le A hq hδ1 hε hεδ
  have q2 : 0 ≤ (2 * q) ^ δ := by positivity
  refine (norm_integral_le_of_norm_le (g := (Ioo (0 : ℝ) 1).indicator fun k : ℝ => ‖A‖ * 2 * (2 * q) ^ δ * bW z * (C * W ^ n * Real.sqrt h) * k ^ (δ - 1))
    ((integrable_indicator_iff measurableSet_Ioo).2 (k1.const_mul _)) (Eventually.of_forall fun k => ?_)).trans ?_
  · rw [s3 k]
    by_cases hk : k ∈ Ioo (0 : ℝ) 1
    swap; · simp [hk]
    rw [indicator_of_mem hk, indicator_of_mem hk, indicator_of_mem hk, ← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hk.1, sub_re, neg_re, hεδ, neg_neg, one_re, norm_real, Real.norm_of_nonneg b0]
    have k0 : 0 ≤ k ^ (δ - 1) := Real.rpow_nonneg hk.1.le _
    calc _ ≤ ‖A‖ * 2 * (2 * q) ^ δ * bW z * (k ^ (δ - 1) * (C * W ^ n * Real.sqrt h)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc b0) (mul_le_mul_of_nonneg_left (h2 k hk) k0) (by positivity) (by positivity)
      _ = _ := by ring
  · rw [integral_indicator measurableSet_Ioo, integral_const_mul, k2, ← hW]
    exact le_of_eq (by field_simp)

/-- **[P5.V.1.X11.d22]** The dominating function in `(k⁻, k_T)`. -/
noncomputable def domZ (δ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-|z.1|) * (Real.exp (-1 * ‖z.2‖ ^ 2) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)))

/-- **[P5.V.1.X11.h28]** It is integrable: `|k_T|^{2δ-2}` is, in two dimensions. -/
theorem integrable_domZ {δ : ℝ} (hδ : 0 < δ) : Integrable (domZ δ) := by
  have h1 : Integrable fun v : EuclideanSpace ℝ (Fin 2) => Real.exp (-1 * ‖v‖ ^ 2) * (‖v‖ ^ 2) ^ (δ - 1) := by
    have h := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (f := fun r : ℝ => Real.exp (-1 * r ^ 2) * (r ^ 2) ^ (δ - 1))).2 ?_
    · exact h
    · refine (integrableOn_rpow_mul_exp_neg_mul_sq one_pos (s := 2 * δ - 1) (by linarith)).congr_fun (fun r hr => ?_) measurableSet_Ioi
      have r0 : (0 : ℝ) < r := hr
      beta_reduce
      have e : r ^ (2 * δ - 1) = r * (r ^ 2) ^ (δ - 1) := by
        rw [← Real.rpow_two, ← Real.rpow_mul r0.le, show 2 * δ - 1 = 1 + 2 * (δ - 1) by ring, Real.rpow_add r0, Real.rpow_one]
      rw [e]
      simp
      ring
  have h2 : Integrable fun v : EuclideanSpace ℝ (Fin 2) => Real.exp (-1 * ‖v‖ ^ 2) * (1 + (‖v‖ ^ 2) ^ (δ - 1)) := by
    refine (NonVacuityZero.integrable_gauss.add h1).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]; ring
  rw [Measure.volume_eq_prod]
  exact NonVacuityZero.integrable_exp_abs.mul_prod h2

/-- **[P5.V.1.X11.h29]** Powers of the weight against the density. -/
theorem weight_exp (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : (1 + |z.1| + ‖z.2‖ ^ 2) ^ n * Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) ≤
    n.factorial * Real.exp 1 * (Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = |z.1| + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have h := Real.pow_div_factorial_le_exp (1 + W) (by linarith) n
  rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos)] at h
  rw [show 1 + |z.1| + ‖z.2‖ ^ 2 = 1 + W by rw [hW]; ring, ← hW, ← Real.exp_add, show -|z.1| + -1 * ‖z.2‖ ^ 2 = -W by rw [hW]; ring]
  calc _ ≤ Real.exp (1 + W) * n.factorial * Real.exp (-2 * W) := by gcongr
    _ = n.factorial * Real.exp 1 * (Real.exp W * Real.exp (-2 * W)) := by rw [Real.exp_add]; ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X11.22]** Distance to the limit at fixed `(k⁻, k_T)`, everywhere. -/
theorem metI_near {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x' q : ℝ) (A ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), 1 ≤ q → |x' - x| ≤ q⁻¹ → x / 2 ≤ x' → x' ≤ 1 → ‖ε‖ ≤ 1 / 4 → ε.re = -δ →
      0 < ‖z.2‖ ^ 2 → Integrable (fun K => metI x' q A ε z K) →
      ‖(∫ K, metI x' q A ε z K) - metC0 A ε q * limZ x q⁻¹ ε z‖ ≤ ‖A‖ * C * (2 * q) ^ δ * Real.sqrt q⁻¹ * domZ δ z := by
  obtain ⟨C, n, hC, h1⟩ := metI_bulk hx hx1 hδ hδ1
  obtain ⟨D, hD, h2⟩ := lim_bound hx hx1 hδ hδ1
  obtain ⟨a, ha⟩ : ∃ a, a = 64 / x ^ 2 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  refine ⟨C * (n.factorial * Real.exp 1) + 120 / (x * δ) * a ^ 3 * (Nat.factorial 6 * Real.exp 1) + 2 * D / δ * a * (Nat.factorial 3 * Real.exp 1),
    by positivity, fun x' q A ε z hq hxx hx' hx1' hε hεδ hT hI => ?_⟩
  have q0 : 0 < q := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = q⁻¹ := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ inv_pos.2 q0
  have hle : h ≤ 1 := hh ▸ inv_le_one_of_one_le₀ hq
  have qh : q * h = 1 := by rw [hh]; exact mul_inv_cancel₀ q0.ne'
  have s0 := Real.sqrt_nonneg h
  have hs : h ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by nlinarith)
  have A0 := norm_nonneg A
  have qd : 1 ≤ (2 * q) ^ δ := Real.one_le_rpow (by linarith) hδ.le
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-|z.1|) * Real.exp (-1 * ‖z.2‖ ^ 2) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; positivity
  have T0 : 0 ≤ (‖z.2‖ ^ 2) ^ (δ - 1) := by positivity
  have hdom : domZ δ z = E * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)) := by rw [hE]; unfold domZ; ring
  have dE : E ≤ domZ δ z := by rw [hdom]; exact le_mul_of_one_le_right E0.le (by linarith)
  have dT : E * (‖z.2‖ ^ 2) ^ (δ - 1) ≤ domZ δ z := by rw [hdom]; exact mul_le_mul_of_nonneg_left (by linarith) E0.le
  have d0 : 0 ≤ domZ δ z := E0.le.trans dE
  rcases le_or_gt 0 z.1 with hz | hz
  · have hb : bW z = 0 := by
      unfold bW edgeProf spacelikeCutoff
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]; simp
    have e1 : ∀ K, metI x' q A ε z K = 0 := fun K => by unfold metI; rw [hb]; simp
    have e2 : limZ x q⁻¹ ε z = 0 := by unfold limZ; rw [hb]; simp
    simp only [e1, e2, integral_zero, mul_zero, sub_zero, norm_zero]; positivity
  obtain ⟨b0, -, b2⟩ := bW_div hz
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + |z.1| + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; linarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
  have wE : ∀ m : ℕ, W ^ m * Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) ≤ m.factorial * Real.exp 1 * E := fun m => by rw [hW, hE]; exact weight_exp m z
  have wb : ∀ m : ℕ, W ^ m * bW z ≤ m.factorial * Real.exp 1 * E := fun m => (mul_le_mul_of_nonneg_left b2 (by positivity)).trans (wE m)
  by_cases hbulk : q⁻¹ * (1 + |z.1| + ‖z.2‖ ^ 2) ^ 2 ≤ x ^ 2 / 64
  · refine (h1 x' q A ε z q0 hxx hx' hx1' hε hεδ hz hbulk hI).trans ?_
    rw [← hW, ← hh]
    calc _ ≤ ‖A‖ * C * (2 * q) ^ δ * Real.sqrt h * (n.factorial * Real.exp 1 * domZ δ z) := by
          refine mul_le_mul_of_nonneg_left ((wb n).trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left dE (by positivity)
      _ = ‖A‖ * (C * (n.factorial * Real.exp 1)) * (2 * q) ^ δ * Real.sqrt h * domZ δ z := by ring
      _ ≤ _ := by
          gcongr
          rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)
  · rw [← hh, ← hW, not_le] at hbulk
    have k1 : 1 ≤ a * W ^ 2 * h := by
      rw [ha, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have k2 : q ≤ a * W ^ 2 := by
      calc q = q * 1 := (mul_one q).symm
        _ ≤ q * (a * W ^ 2 * h) := mul_le_mul_of_nonneg_left k1 q0.le
        _ = a * W ^ 2 * (q * h) := by ring
        _ = _ := by rw [qh, mul_one]
    have k3 : q ^ 2 ≤ a ^ 3 * W ^ 6 * Real.sqrt h := by
      calc q ^ 2 = q ^ 3 * h := by linear_combination (-(q ^ 2)) * qh
        _ ≤ (a * W ^ 2) ^ 3 * Real.sqrt h := by gcongr
        _ = _ := by ring
    have hx0 : 0 < x' := by linarith
    have c1 := metI_crude A hε hεδ hδ hx0 q0 hz hT
    have c2 : ‖metC0 A ε q * limZ x q⁻¹ ε z‖ ≤ ‖A‖ * 2 * (2 * q) ^ δ * (bW z * (D * W * (1 / δ))) := by
      rw [norm_mul]
      refine mul_le_mul (metC0_le A q0 hδ1 hε hεδ) ?_ (norm_nonneg _) (by positivity)
      unfold limZ
      rw [integral_const_mul, norm_mul, norm_real, Real.norm_of_nonneg b0]
      refine mul_le_mul_of_nonneg_left ?_ b0
      exact (lim_integrable (x := x) hδ hεδ (measurable_lim_sect x q⁻¹ ε z)
        fun k hk => by rw [hW]; exact h2 z q⁻¹ ε hz (inv_pos.2 q0) (inv_le_one_of_one_le₀ hq) hε hεδ k hk).2
    have c3 : 60 / (x' * δ) ≤ 120 / (x * δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add c1 c2).trans ?_)
    have t1 : ‖A‖ * (60 / (x' * δ)) * q ^ 2 * (Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) * (‖z.2‖ ^ 2) ^ (δ - 1)) ≤
        ‖A‖ * (120 / (x * δ) * a ^ 3 * (Nat.factorial 6 * Real.exp 1)) * (2 * q) ^ δ * Real.sqrt h * domZ δ z := by
      calc _ ≤ ‖A‖ * (120 / (x * δ)) * (a ^ 3 * W ^ 6 * Real.sqrt h) * (Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) * (‖z.2‖ ^ 2) ^ (δ - 1)) := by gcongr
        _ = ‖A‖ * (120 / (x * δ)) * a ^ 3 * Real.sqrt h * (W ^ 6 * Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2))) * (‖z.2‖ ^ 2) ^ (δ - 1) := by ring
        _ ≤ ‖A‖ * (120 / (x * δ)) * a ^ 3 * Real.sqrt h * (Nat.factorial 6 * Real.exp 1 * E) * (‖z.2‖ ^ 2) ^ (δ - 1) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wE 6) (by positivity)) T0
        _ = ‖A‖ * (120 / (x * δ) * a ^ 3 * (Nat.factorial 6 * Real.exp 1)) * 1 * Real.sqrt h * (E * (‖z.2‖ ^ 2) ^ (δ - 1)) := by ring
        _ ≤ _ := by gcongr
    have t2 : ‖A‖ * 2 * (2 * q) ^ δ * (bW z * (D * W * (1 / δ))) ≤
        ‖A‖ * (2 * D / δ * a * (Nat.factorial 3 * Real.exp 1)) * (2 * q) ^ δ * Real.sqrt h * domZ δ z := by
      calc _ = ‖A‖ * 2 * (2 * q) ^ δ * (D * (1 / δ)) * (W * bW z) * 1 := by ring
        _ ≤ ‖A‖ * 2 * (2 * q) ^ δ * (D * (1 / δ)) * (W * bW z) * (a * W ^ 2 * Real.sqrt h) := by
            gcongr; exact k1.trans (by gcongr)
        _ = ‖A‖ * 2 * (2 * q) ^ δ * (D * (1 / δ)) * a * Real.sqrt h * (W ^ 3 * bW z) := by ring
        _ ≤ ‖A‖ * 2 * (2 * q) ^ δ * (D * (1 / δ)) * a * Real.sqrt h * (Nat.factorial 3 * Real.exp 1 * domZ δ z) := by
            refine mul_le_mul_of_nonneg_left ((wb 3).trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left dE (by positivity)
        _ = _ := by ring
    have t3 : 0 ≤ ‖A‖ * (C * (n.factorial * Real.exp 1)) * (2 * q) ^ δ * Real.sqrt h * domZ δ z := by positivity
    rw [← hh]
    refine (add_le_add t1 t2).trans ?_
    linarith

end DISFact.NonVac
