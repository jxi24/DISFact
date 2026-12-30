import DISFact.Assembly.NonVacuityVertexBoundRealEnd

/-!
# [P5.V.1.X11] The metric mode at large `q⁻`: scaled variables and the limit of the integrand

With `h = 1/q⁻`, `K⁻ = q⁻ m`, `s = 2 q⁻ k` the `y` integral is a function of `(x, m, K, k)` ([P5.V.1.X11.11]). At `h → 0` it tends to hard part
plus endpoint part, with error `√h` times a power of `1 + |k⁻| + k_T²` ([P5.V.1.X11.12]).
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X11.d4]** `ρ/q⁻`. -/
noncomputable def sR (x m K k : ℝ) : ℝ := Real.sqrt ((x * m - K) ^ 2 + 4 * x * k)

/-- **[P5.V.1.X11.d5]** `λ/q⁻`. -/
noncomputable def sL (x m K k : ℝ) : ℝ := (m * (x * m - K) + 2 * k) / (2 * sR x m K k)

/-- **[P5.V.1.X11.d6]** The endpoint scale `(c₀ - ρ)/(2ρ)`. -/
noncomputable def sA (x m K k : ℝ) : ℝ := (2 * x + K - x * m - sR x m K k) / (2 * sR x m K k)

/-- **[P5.V.1.X11.d7]** The numerator at `y = 0`. -/
noncomputable def sN0 (ε : ℂ) (x m K k : ℝ) : ℂ :=
  ε * (k * (m / 2 + sL x m K k - 1) + m * (sR x m K k - (2 * x + K - x * m) + 2 * x) / 2) - (2 + ε) * ((k - K + x * m) * (m / 2 + sL x m K k))

/-- **[P5.V.1.X11.d8]** The coefficient of `y` in the numerator. -/
noncomputable def sN1 (ε : ℂ) (x m K k : ℝ) : ℂ :=
  -2 * (ε * (k * sL x m K k + m * sR x m K k / 2) - (2 + ε) * ((k - K + x * m) * sL x m K k))

/-- **[P5.V.1.X11.d9]** The `y` integral in scaled variables. -/
noncomputable def sB (ε : ℂ) (x m K k : ℝ) : ℂ :=
  (sR x m K k : ℂ)⁻¹ * (sN1 ε x m K k * betaIntegral (1 - ε) (1 - ε) + (sN0 ε x m K k - sA x m K k * sN1 ε x m K k) * endJ ε (sA x m K k))

/-- **[P5.V.1.X11.d10]** Its limit at large `q⁻`, `p = x + k`, with the endpoint scale `a`. -/
noncomputable def sB0 (ε : ℂ) (x p a : ℝ) : ℂ :=
  (p : ℂ)⁻¹ * ((2 * (1 + ε) * x - 2 * ε * p) * betaIntegral (1 - ε) (1 - ε) -
    2 * x * (betaIntegral (-ε) (1 - ε) + Gamma ε * Gamma (1 - ε) * (a : ℂ) ^ (-ε)))

/-- **[P5.V.1.X11.h21]** The two weights in `y` are integrable. -/
theorem endJ_integrable {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) : IntegrableOn (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε)) (Ioo 0 1) ∧
    ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) = betaIntegral (1 - ε) (1 - ε) ∧
    ∀ a : ℝ, 0 < a → IntegrableOn (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ((y + a : ℝ) : ℂ)⁻¹) (Ioo 0 1) := by
  have hr := abs_le.1 ((abs_re_le_norm ε).trans hε)
  have hq : 0 < (1 - ε).re := by simp; linarith
  have e : ∀ y ∈ Ioo (0 : ℝ) 1, (y : ℂ) ^ (1 - ε - 1) * (1 - (y : ℂ)) ^ (1 - ε - 1) = ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) := fun y hy => by
    rw [ypow_split hy, show (1 - ε - 1 : ℂ) = -ε by ring]; push_cast; rfl
  have h1 : IntegrableOn (fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (betaIntegral_convergent hq hq)).congr_fun e measurableSet_Ioo
  refine ⟨h1, ?_, fun a ha => ?_⟩
  · rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (setIntegral_congr_fun measurableSet_Ioo e).symm
  · refine Integrable.mono' (h1.norm.mul_const a⁻¹) (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (add_pos hy.1 ha).le]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (by linarith [hy.1])) (norm_nonneg _)

/-- **[P5.V.1.X11.11]** The `y` integral of the metric mode in scaled variables. -/
theorem metY_scaled {x q m K k : ℝ} (A : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hq : 0 < q) (hR : 0 < sR x m K k) (hA : 0 < sA x m K k) :
    metY x q A ε K (q * m) (2 * q * k) = -(A * (1 - ε) * (4 : ℂ) ^ (-ε) / 2) * q * sB ε x m K k := by
  obtain ⟨R, hRe⟩ : ∃ R, R = sR x m K k := ⟨_, rfl⟩
  obtain ⟨L, hLe⟩ : ∃ L, L = sL x m K k := ⟨_, rfl⟩
  obtain ⟨a, hae⟩ : ∃ a, a = sA x m K k := ⟨_, rfl⟩
  have e1 : metR x q K (q * m) (2 * q * k) = q * R := by
    rw [hRe]; unfold metR sR
    rw [show (x * (q * m) - q * K) ^ 2 + 2 * x * q * (2 * q * k) = q ^ 2 * ((x * m - K) ^ 2 + 4 * x * k) by ring,
      Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le]
  have R0 : 0 < R := hRe ▸ hR
  have a0 : 0 < a := hae ▸ hA
  have e2 : metL x q K (q * m) (2 * q * k) = q * L := by
    rw [hLe]; unfold metL sL
    rw [e1, ← hRe]; field_simp
  have e3 : metC x q K (q * m) = q * (2 * x + K - x * m) := by unfold metC; ring
  have e4 : 2 * x + K - x * m = R + 2 * R * a := by rw [hae]; unfold sA; rw [← hRe]; field_simp; ring
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast R0.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨i1, i2, i3⟩ := endJ_integrable hε
  have key : ∀ y ∈ Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * metG x q A ε K (q * m) (2 * q * k) (1 - 2 * y) =
      -(A * (1 - ε) * (4 : ℂ) ^ (-ε) / 2) * q * (R : ℂ)⁻¹ * (sN1 ε x m K k * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) +
        (sN0 ε x m K k - a * sN1 ε x m K k) * (((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ((y + a : ℝ) : ℂ)⁻¹)) := fun y hy => by
    have h4 : ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) = (4 : ℂ) ^ (-ε) * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num) (mul_pos hy.1 (sub_pos.2 hy.2)).le]; norm_num
    have hya : ((y + a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos hy.1 a0).ne'
    have hd : ((q * R * (1 - 2 * y) - q * (2 * x + K - x * m) : ℝ) : ℂ) = -(2 * q * R) * ((y + a : ℝ) : ℂ) := by
      rw [e4]; push_cast; ring
    have e4C : (2 * x + K - x * m : ℂ) = R + 2 * R * a := by exact_mod_cast e4
    unfold metG
    rw [e1, e2, e3, h4, hd]
    unfold sN0 sN1
    rw [← hRe, ← hLe, e4C]
    have e5 : ((q * R * (1 - 2 * y) - q * (2 * x + K - x * m) + 2 * x * q : ℝ) : ℂ) = q * (R * (1 - 2 * y) - (R + 2 * R * a) + 2 * x) := by
      push_cast; linear_combination (-q : ℂ) * e4C
    push_cast at e5 hya ⊢
    rw [show ((q : ℂ) * R * (1 - 2 * y) - q * (2 * x + K - x * m) + 2 * x * q) = q * (R * (1 - 2 * y) - (R + 2 * R * a) + 2 * x) from e5]
    field_simp
    ring
  unfold metY
  rw [setIntegral_congr_fun measurableSet_Ioo key, integral_const_mul, integral_add (i1.const_mul _) ((i3 a a0).const_mul _),
    integral_const_mul, integral_const_mul, i2]
  unfold sB
  rw [← hRe, ← hae]
  change _ = -(A * (1 - ε) * (4 : ℂ) ^ (-ε) / 2) * q * ((R : ℂ)⁻¹ * (sN1 ε x m K k * betaIntegral (1 - ε) (1 - ε) +
    (sN0 ε x m K k - a * sN1 ε x m K k) * ∫ y in Ioo (0 : ℝ) 1, ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ((y + a : ℝ) : ℂ)⁻¹))
  ring

/-- **[P5.V.1.X11.h22]** The constants are bounded on the line `Re ε = -δ`. -/
theorem line_const {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℂ, ε.re = -δ → ‖betaIntegral (1 - ε) (1 - ε)‖ ≤ C ∧
    ‖betaIntegral (-ε) (1 - ε)‖ ≤ C ∧ ‖Gamma ε * Gamma (1 - ε)‖ ≤ C := by
  have key : ∀ a b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℂ, u.re = a → v.re = b → ‖betaIntegral u v‖ ≤ C := fun a b => by
    refine ⟨∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1), setIntegral_nonneg measurableSet_Ioo fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.2 ht.2).le _), fun u v hu hv => ?_⟩
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_))
    beta_reduce
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos (sub_pos.2 ht.2)]
    simp [hu, hv]
  obtain ⟨C1, h1, k1⟩ := key (1 + δ) (1 + δ)
  obtain ⟨C2, h2, k2⟩ := key δ (1 + δ)
  obtain ⟨C3, h3, k3⟩ := key δ (1 - δ)
  refine ⟨C1 + C2 + C3, by positivity, fun ε hε => ⟨?_, ?_, ?_⟩⟩
  · exact (k1 _ _ (by simp [hε]) (by simp [hε])).trans (by linarith)
  · exact (k2 _ _ (by simp [hε]) (by simp [hε])).trans (by linarith)
  · have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε; linarith
    have h := Gamma_mul_Gamma_eq_betaIntegral (s := -ε) (t := 1 + ε) (by simp [hε, hδ]) (by simp [hε]; linarith)
    rw [show -ε + (1 + ε) = 1 by ring, Gamma_one, one_mul, show 1 + ε = ε + 1 by ring, Gamma_add_one _ hε0] at h
    have e : Gamma ε * Gamma (1 - ε) = -betaIntegral (-ε) (ε + 1) := by
      rw [← h, show 1 - ε = -ε + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 hε0)]; ring
    rw [e, norm_neg]
    exact (k3 _ _ (by simp [hε]) (by simp [hε]; ring)).trans (by linarith)

/-- **[P5.V.1.X11.d11]** The arguments of the scaled integrand: `ε`, `h = 1/q⁻`, `x_N`, `k⁻`, `k_T²`, `k = s/(2q⁻)`. -/
structure BulkPt where
  /-- **[P5.V.1.X11.d11a]** `ε` -/
  e : ℂ
  /-- **[P5.V.1.X11.d11b]** `1/q⁻` -/
  h : ℝ
  /-- **[P5.V.1.X11.d11c]** `x_N` -/
  x : ℝ
  /-- **[P5.V.1.X11.d11d]** `k⁻` -/
  u : ℝ
  /-- **[P5.V.1.X11.d11e]** `k_T²` -/
  T : ℝ
  /-- **[P5.V.1.X11.d11f]** `s/(2q⁻)` -/
  k : ℝ

namespace BulkPt

/-- **[P5.V.1.X11.d12]** The weight `1 + |k⁻| + k_T²`. -/
def w (i : BulkPt) : ℝ := 1 + |i.u| + i.T

/-- **[P5.V.1.X11.d13]** `K⁻/q⁻`. -/
def m (i : BulkPt) : ℝ := 1 + i.h * i.u

/-- **[P5.V.1.X11.d14]** `K⁺`. -/
noncomputable def K (i : BulkPt) : ℝ := (i.k + i.h * i.T / 2) / i.m

/-- **[P5.V.1.X11.d15]** The endpoint scale to leading order. -/
noncomputable def a (x : ℝ) (i : BulkPt) : ℝ := x * i.h * (i.T - 2 * (x + i.k) * i.u) / (2 * (x + i.k) ^ 2)

/-- **[P5.V.1.X11.d16]** The bulk region: `h w² ≤ x²/64`. -/
def bulk (x δ c : ℝ) : Set BulkPt := {i | i.e.re = -δ ∧ ‖i.e‖ ≤ 1 / 4 ∧ 0 < i.h ∧ i.h * i.w ^ 2 ≤ x ^ 2 / 64 ∧ |i.x - x| ≤ c * i.h ∧ x / 2 ≤ i.x ∧
  i.x ≤ 1 ∧ i.u < 0 ∧ 0 ≤ i.T ∧ 0 < i.k ∧ i.k ≤ 1}

end BulkPt

set_option maxHeartbeats 3200000 in
/-- **[P5.V.1.X11.12] The scaled integrand tends to hard part plus endpoint part**, with error `√h` times a power of the weight. The first
part gives the positivity used in [P5.V.1.X11.11]. -/
theorem bulk_near {x δ c : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hc : 0 ≤ c) :
    (∀ i ∈ BulkPt.bulk x δ c, 1 / 2 ≤ i.m ∧ 0 < sR i.x i.m i.K i.k ∧ 0 < sA i.x i.m i.K i.k) ∧
    Nr (BulkPt.bulk x δ c) BulkPt.h BulkPt.w (fun i => (gk (i.x + i.K) : ℂ) * ((i.m : ℂ)⁻¹ * sB i.e i.x i.m i.K i.k))
      fun i => (gk (x + i.k) : ℂ) * (1 * sB0 i.e x (x + i.k) (i.a x)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = BulkPt.bulk x δ c := ⟨_, rfl⟩
  rw [← hS]
  -- elementary facts
  have F : ∀ i ∈ S, 1 ≤ i.w ∧ |i.u| ≤ i.w ∧ i.T ≤ i.w ∧ i.h ≤ 1 / 64 ∧ i.h * i.w ≤ x ^ 2 / 64 ∧ 1 / 2 ≤ i.m ∧ i.m ≤ 1 ∧ 0 ≤ i.K ∧
      i.k = i.m * i.K - i.h * i.T / 2 := fun i hi => by
    rw [hS] at hi
    obtain ⟨-, -, h0, h1, -, h3, h4, hu, hT, hk, hk1⟩ := hi
    have w1 : 1 ≤ i.w := by unfold BulkPt.w; linarith [abs_nonneg i.u]
    have w2 : i.w ≤ i.w ^ 2 := by nlinarith
    have x2 : x ^ 2 ≤ 1 := by nlinarith
    have hw : i.h * i.w ≤ x ^ 2 / 64 := (mul_le_mul_of_nonneg_left w2 h0.le).trans h1
    have hh : i.h ≤ i.h * i.w := le_mul_of_one_le_right h0.le w1
    have u1 : |i.u| ≤ i.w := by unfold BulkPt.w; linarith
    have hm : 1 / 2 ≤ i.m := by
      have : i.h * |i.u| ≤ 1 / 64 := (mul_le_mul_of_nonneg_left u1 h0.le).trans (by linarith)
      rw [abs_of_neg hu] at this
      unfold BulkPt.m; linarith
    have hm0 : i.m ≠ 0 := by linarith
    refine ⟨w1, u1, by unfold BulkPt.w; linarith [abs_nonneg i.u], by linarith, hw, hm, ?_, ?_, ?_⟩
    · unfold BulkPt.m; nlinarith
    · unfold BulkPt.K; positivity
    · unfold BulkPt.K; field_simp; ring
  have hw : ∀ i ∈ S, 1 ≤ i.w := fun i hi => (F i hi).1
  have hh : ∀ i ∈ S, i.h ≤ 1 := fun i hi => by linarith [(F i hi).2.2.2.1]
  have h0 : ∀ i ∈ S, 0 < i.h := fun i hi => by rw [hS] at hi; exact hi.2.2.1
  have hsq : ∀ i ∈ S, i.h ≤ Real.sqrt i.h := fun i hi => Real.le_sqrt_of_sq_le (by nlinarith [h0 i hi, hh i hi])
  have D : ∀ i ∈ S, i.e.re = -δ ∧ ‖i.e‖ ≤ 1 / 4 ∧ |i.x - x| ≤ c * i.h ∧ x / 2 ≤ i.x ∧ i.x ≤ 1 ∧ i.u < 0 ∧ 0 ≤ i.T ∧ 0 < i.k ∧ i.k ≤ 1 :=
    fun i hi => by rw [hS] at hi; exact ⟨hi.1, hi.2.1, hi.2.2.2.2⟩
  have congr : ∀ {f g f' g' : BulkPt → ℂ}, Nr S BulkPt.h BulkPt.w f g → (∀ i ∈ S, f i = f' i) → (∀ i ∈ S, g i = g' i) →
      Nr S BulkPt.h BulkPt.w f' g' := fun {f g f' g'} H h1 h2 => by
    obtain ⟨C, n, hC, H⟩ := H
    exact ⟨C, n, hC, fun i hi => by rw [← h1 i hi, ← h2 i hi]; exact H i hi⟩
  have cst : ∀ a : ℂ, Nr S BulkPt.h BulkPt.w (fun _ => a) fun _ => a := fun a =>
    Nr.same (C := ‖a‖) (n := 0) (norm_nonneg a) hw fun i _ => by simp
  -- the variables
  have nh : Nr S BulkPt.h BulkPt.w (fun i => (i.h : ℂ)) fun _ => 0 := ⟨1, 0, zero_le_one, fun i hi => by
    refine ⟨by simp, ?_⟩
    rw [sub_zero, norm_real, Real.norm_of_nonneg (h0 i hi).le]; simpa using hsq i hi⟩
  have ne : Nr S BulkPt.h BulkPt.w (fun i => i.e) fun i => i.e := Nr.same (C := 1) (n := 0) zero_le_one hw fun i hi => by
    simpa using (D i hi).2.1.trans (by norm_num)
  have nx : Nr S BulkPt.h BulkPt.w (fun i => (i.x : ℂ)) fun _ => (x : ℂ) := ⟨c + 1, 0, by positivity, fun i hi => by
    refine ⟨by rw [norm_real, Real.norm_of_nonneg hx.le]; simp; linarith, ?_⟩
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    have := hsq i hi
    have := h0 i hi
    exact (D i hi).2.2.1.trans (by nlinarith)⟩
  have nu : Nr S BulkPt.h BulkPt.w (fun i => (i.u : ℂ)) fun i => (i.u : ℂ) := Nr.same (C := 1) (n := 1) zero_le_one hw fun i hi => by
    rw [norm_real, Real.norm_eq_abs]; simpa using (F i hi).2.1
  have nT : Nr S BulkPt.h BulkPt.w (fun i => (i.T : ℂ)) fun i => (i.T : ℂ) := Nr.same (C := 1) (n := 1) zero_le_one hw fun i hi => by
    rw [norm_real, Real.norm_of_nonneg (D i hi).2.2.2.2.2.2.1]; simpa using (F i hi).2.2.1
  have nk : Nr S BulkPt.h BulkPt.w (fun i => (i.k : ℂ)) fun i => (i.k : ℂ) := Nr.same (C := 1) (n := 0) zero_le_one hw fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, k0, k1⟩ := D i hi
    rw [norm_real, Real.norm_of_nonneg k0.le]; simpa using k1
  have ad := @fun f g f' g' => Nr.add (S := S) (h := BulkPt.h) (w := BulkPt.w) (f := f) (g := g) (f' := f') (g' := g') hw
  have mu := @fun f g f' g' => Nr.mul (S := S) (h := BulkPt.h) (w := BulkPt.w) (f := f) (g := g) (f' := f') (g' := g') hw hh
  have sb : ∀ {f g f' g' : BulkPt → ℂ}, Nr S BulkPt.h BulkPt.w f g → Nr S BulkPt.h BulkPt.w f' g' →
      Nr S BulkPt.h BulkPt.w (fun i => f i - f' i) fun i => g i - g' i := fun H H' =>
    congr (ad _ _ _ _ H (mu _ _ _ _ (cst (-1)) H')) (fun i _ => by ring) (fun i _ => by ring)
  have nm : Nr S BulkPt.h BulkPt.w (fun i => (i.m : ℂ)) fun _ => 1 :=
    congr (ad _ _ _ _ (cst 1) (mu _ _ _ _ nh nu)) (fun i _ => by unfold BulkPt.m; push_cast; ring) (fun i _ => by ring)
  have nmi : Nr S BulkPt.h BulkPt.w (fun i => (i.m : ℂ)⁻¹) fun _ => 1 :=
    congr (Nr.inv hw (c := 1 / 2) (by norm_num) (fun i hi => by
      have := (F i hi).2.2.2.2.2.1
      rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact this) (fun i _ => by norm_num) nm) (fun i _ => rfl) (fun i _ => by simp)
  have nK : Nr S BulkPt.h BulkPt.w (fun i => (i.K : ℂ)) fun i => (i.k : ℂ) :=
    congr (mu _ _ _ _ (ad _ _ _ _ nk (mu _ _ _ _ nh (mu _ _ _ _ nT (cst (1 / 2))))) nmi)
      (fun i _ => by unfold BulkPt.K; push_cast; ring) (fun i _ => by ring)
  have np : Nr S BulkPt.h BulkPt.w (fun i => ((x + i.k : ℝ) : ℂ)) fun i => ((x + i.k : ℝ) : ℂ) :=
    congr (ad _ _ _ _ (cst x) nk) (fun i _ => by push_cast; ring) (fun i _ => by push_cast; ring)
  have p0 : ∀ i ∈ S, x ≤ x + i.k ∧ x + i.k ≤ 2 := fun i hi => by
    obtain ⟨-, -, -, -, -, -, -, k0, k1⟩ := D i hi
    constructor <;> linarith
  -- `ρ`
  have R2 : ∀ i ∈ S, sR i.x i.m i.K i.k ^ 2 = (i.x * i.m - i.K) ^ 2 + 4 * i.x * i.k := fun i hi => by
    obtain ⟨-, -, -, x0, -, -, -, k0, -⟩ := D i hi
    have : 0 < i.x := by linarith
    exact Real.sq_sqrt (by positivity)
  have Rl : ∀ i ∈ S, x / 6 ≤ sR i.x i.m i.K i.k := fun i hi => by
    obtain ⟨-, -, -, x0, x1, -, T0, k0, -⟩ := D i hi
    obtain ⟨-, -, hTw, -, hhw, hm, -, hK, hk⟩ := F i hi
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : i.h * i.T ≤ x ^ 2 / 64 := (mul_le_mul_of_nonneg_left hTw (h0 i hi).le).trans hhw
    have h2 : (i.x * i.m - i.K) ^ 2 + 4 * i.x * i.k = (i.x * i.m + i.K) ^ 2 - 2 * i.x * (i.h * i.T) := by rw [hk]; ring
    have h3 : x / 4 ≤ i.x * i.m := by nlinarith
    have h4 : x ^ 2 / 16 ≤ (i.x * i.m + i.K) ^ 2 := by nlinarith
    have h5 : i.x * (i.h * i.T) ≤ 1 * (x ^ 2 / 64) := mul_le_mul x1 h1 (mul_nonneg (h0 i hi).le T0) zero_le_one
    rw [h2]; nlinarith
  have Rn : ∀ i : BulkPt, 0 ≤ sR i.x i.m i.K i.k := fun i => Real.sqrt_nonneg _
  have nR : Nr S BulkPt.h BulkPt.w (fun i => (sR i.x i.m i.K i.k : ℂ)) fun i => ((x + i.k : ℝ) : ℂ) := by
    refine Nr.sqrt hw (c := x) (C := 2) (n := 0) hx (fun i hi => ?_) zero_le_two (fun i hi => ?_) ?_
    · rw [← ofReal_add, norm_real, Real.norm_eq_abs]
      exact (by linarith [Rn i, (p0 i hi).1] : x ≤ sR i.x i.m i.K i.k + (x + i.k)).trans (le_abs_self _)
    · rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; simpa using (p0 i hi).2
    · have d := sb (mu _ _ _ _ nx nm) nK
      refine congr (ad _ _ _ _ (mu _ _ _ _ d d) (mu _ _ _ _ (cst 4) (mu _ _ _ _ nx nk))) (fun i hi => ?_) (fun i _ => by push_cast; ring)
      have := R2 i hi
      rw [← ofReal_pow, this]; push_cast; ring
  have nRi : Nr S BulkPt.h BulkPt.w (fun i => (sR i.x i.m i.K i.k : ℂ)⁻¹) fun i => ((x + i.k : ℝ) : ℂ)⁻¹ :=
    Nr.inv hw (c := x / 6) (by positivity) (fun i hi => by rw [norm_real, Real.norm_of_nonneg (Rn i)]; exact Rl i hi)
      (fun i hi => by rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; linarith [(p0 i hi).1]) nR
  have pC : ∀ i ∈ S, ((x + i.k : ℝ) : ℂ) ≠ 0 := fun i hi => by exact_mod_cast (by linarith [(p0 i hi).1] : 0 < x + i.k).ne'
  have RC : ∀ i ∈ S, (sR i.x i.m i.K i.k : ℂ) ≠ 0 := fun i hi => by exact_mod_cast (by linarith [Rl i hi] : 0 < sR i.x i.m i.K i.k).ne'
  -- `λ` and the numerators
  have nL : Nr S BulkPt.h BulkPt.w (fun i => (sL i.x i.m i.K i.k : ℂ)) fun _ => 1 / 2 := by
    refine congr (mu _ _ _ _ (mu _ _ _ _ (ad _ _ _ _ (mu _ _ _ _ nm (sb (mu _ _ _ _ nx nm) nK)) (mu _ _ _ _ (cst 2) nk)) (cst (1 / 2))) nRi)
      (fun i hi => ?_) (fun i hi => ?_)
    · unfold sL; push_cast; field_simp
    · have := pC i hi
      field_simp; push_cast; ring
  have nks := ad _ _ _ _ (sb nk nK) (mu _ _ _ _ nx nm)
  have n0 : Nr S BulkPt.h BulkPt.w (fun i => sN0 i.e i.x i.m i.K i.k) fun _ => -2 * x := by
    refine congr (sb (mu _ _ _ _ ne (ad _ _ _ _ (mu _ _ _ _ nk (sb (ad _ _ _ _ (mu _ _ _ _ nm (cst (1 / 2))) nL) (cst 1)))
      (mu _ _ _ _ (mu _ _ _ _ nm (ad _ _ _ _ (sb nR (sb (ad _ _ _ _ (mu _ _ _ _ (cst 2) nx) nK) (mu _ _ _ _ nx nm))) (mu _ _ _ _ (cst 2) nx)))
        (cst (1 / 2))))) (mu _ _ _ _ (ad _ _ _ _ (cst 2) ne) (mu _ _ _ _ nks (ad _ _ _ _ (mu _ _ _ _ nm (cst (1 / 2))) nL))))
      (fun i _ => by unfold sN0; ring) (fun i _ => by push_cast; ring)
  have n1 : Nr S BulkPt.h BulkPt.w (fun i => sN1 i.e i.x i.m i.K i.k) fun i => 2 * (1 + i.e) * x - 2 * i.e * ((x + i.k : ℝ) : ℂ) := by
    refine congr (mu _ _ _ _ (cst (-2)) (sb (mu _ _ _ _ ne (ad _ _ _ _ (mu _ _ _ _ nk nL) (mu _ _ _ _ (mu _ _ _ _ nm nR) (cst (1 / 2)))))
      (mu _ _ _ _ (ad _ _ _ _ (cst 2) ne) (mu _ _ _ _ nks nL)))) (fun i _ => by unfold sN1; ring) (fun i _ => by push_cast; ring)
  -- the endpoint scale
  have cR : ∀ i ∈ S, x / 2 ≤ 2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k := fun i hi => by
    obtain ⟨-, -, -, x0, -, -, -, -, -⟩ := D i hi
    obtain ⟨-, -, -, -, -, -, hm, hK, -⟩ := F i hi
    nlinarith [Rn i]
  have kp : ∀ i ∈ S, 0 < i.T - 2 * (x + i.k) * i.u ∧ 2 * x * |i.u| ≤ i.T - 2 * (x + i.k) * i.u := fun i hi => by
    obtain ⟨-, -, -, -, -, u0, T0, k0, -⟩ := D i hi
    rw [abs_of_neg u0]
    constructor <;> nlinarith [mul_pos k0 (neg_pos.2 u0), mul_pos hx (neg_pos.2 u0)]
  let v : BulkPt → ℝ := fun i => i.u / (i.T - 2 * (x + i.k) * i.u)
  have nv : Nr S BulkPt.h BulkPt.w (fun i => (v i : ℂ)) fun i => (v i : ℂ) := Nr.same (C := 1 / (2 * x)) (n := 0) (by positivity) hw fun i hi => by
    obtain ⟨k1, k2⟩ := kp i hi
    rw [norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    simp only [v]
    rw [abs_div, abs_of_pos k1, div_le_div_iff₀ k1 (by positivity)]; linarith
  let r : BulkPt → ℝ := fun i => i.x * x⁻¹ * (2 * (x + i.k) ^ 2) * (1 - 2 * (i.x + i.K - (x + i.k)) * v i) *
    (2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k)⁻¹ * (sR i.x i.m i.K i.k)⁻¹
  have nr : Nr S BulkPt.h BulkPt.w (fun i => (r i : ℂ)) fun _ => 1 := by
    have nc := ad _ _ _ _ (sb (ad _ _ _ _ (mu _ _ _ _ (cst 2) nx) nK) (mu _ _ _ _ nx nm)) nR
    have nci : Nr S BulkPt.h BulkPt.w (fun i => ((2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k : ℝ) : ℂ)⁻¹) fun i => ((2 * (x + i.k) : ℝ) : ℂ)⁻¹ :=
      Nr.inv hw (c := x / 2) (by positivity) (fun i hi => by
          rw [norm_real, Real.norm_of_nonneg (by linarith [cR i hi])]; exact cR i hi)
        (fun i hi => by rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; linarith [(p0 i hi).1])
        (congr nc (fun i _ => by push_cast; ring) (fun i _ => by push_cast; ring))
    refine congr (mu _ _ _ _ (mu _ _ _ _ (mu _ _ _ _ (mu _ _ _ _ (mu _ _ _ _ nx (cst (x : ℂ)⁻¹)) (mu _ _ _ _ (cst 2) (mu _ _ _ _ np np)))
      (sb (cst 1) (mu _ _ _ _ (mu _ _ _ _ (cst 2) (sb (ad _ _ _ _ nx nK) np)) nv))) nci) nRi) (fun i _ => ?_) (fun i hi => ?_)
    · simp only [r]; push_cast; ring
    · have hp := pC i hi
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have e : ((2 * (x + i.k) : ℝ) : ℂ) = 2 * ((x + i.k : ℝ) : ℂ) := by push_cast; ring
      rw [e, show (x : ℂ) + i.k - ((x + i.k : ℝ) : ℂ) = 0 by push_cast; ring]
      field_simp
      ring
  have ar : ∀ i ∈ S, sA i.x i.m i.K i.k = i.a x * r i := fun i hi => by
    have hR0 : sR i.x i.m i.K i.k ≠ 0 := (by linarith [Rl i hi] : 0 < sR i.x i.m i.K i.k).ne'
    have hc0 : 2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k ≠ 0 :=
      (by linarith [cR i hi] : 0 < 2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k).ne'
    have hk0 := (kp i hi).1.ne'
    have hp0 : x + i.k ≠ 0 := (by linarith [(p0 i hi).1] : 0 < x + i.k).ne'
    have h1 : (2 * i.x + i.K - i.x * i.m) ^ 2 - sR i.x i.m i.K i.k ^ 2 = 2 * i.x * i.h * (i.T - 2 * (i.x + i.K) * i.u) := by
      rw [R2 i hi, (F i hi).2.2.2.2.2.2.2.2]; unfold BulkPt.m; ring
    have h2 : 1 - 2 * (i.x + i.K - (x + i.k)) * v i = (i.T - 2 * (i.x + i.K) * i.u) / (i.T - 2 * (x + i.k) * i.u) := by
      simp only [v]; field_simp; ring
    have h3 : sA i.x i.m i.K i.k = i.x * i.h * (i.T - 2 * (i.x + i.K) * i.u) * (2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k)⁻¹ *
        (sR i.x i.m i.K i.k)⁻¹ := by
      unfold sA; field_simp; linear_combination h1
    rw [h3]; simp only [r]
    rw [h2]; unfold BulkPt.a
    obtain ⟨z, hz⟩ : ∃ z, z = i.T - 2 * (x + i.k) * i.u := ⟨_, rfl⟩
    rw [← hz] at hk0 ⊢
    field_simp
  have a0p : ∀ i ∈ S, 0 < i.a x := fun i hi => by
    have h1 := h0 i hi
    have h2 := (kp i hi).1
    have h3 : 0 < x + i.k := by linarith [(p0 i hi).1]
    unfold BulkPt.a; positivity
  have sAp : ∀ i ∈ S, 0 < sA i.x i.m i.K i.k := fun i hi => by
    obtain ⟨-, -, -, x0, -, u0, T0, -, -⟩ := D i hi
    have h1 : 0 < i.T - 2 * (i.x + i.K) * i.u := by nlinarith [mul_pos (by linarith [(F i hi).2.2.2.2.2.2.2.1] : 0 < i.x + i.K) (neg_pos.2 u0)]
    have h2 : (2 * i.x + i.K - i.x * i.m) ^ 2 - sR i.x i.m i.K i.k ^ 2 = 2 * i.x * i.h * (i.T - 2 * (i.x + i.K) * i.u) := by
      rw [R2 i hi, (F i hi).2.2.2.2.2.2.2.2]; unfold BulkPt.m; ring
    have h3 : 0 < 2 * i.x * i.h * (i.T - 2 * (i.x + i.K) * i.u) := mul_pos (mul_pos (by linarith) (h0 i hi)) h1
    have h4 := cR i hi
    have h5 := Rl i hi
    unfold sA
    refine div_pos ?_ (by linarith)
    nlinarith
  have rp : ∀ i ∈ S, 0 < r i := fun i hi => (mul_pos_iff_of_pos_left (a0p i hi)).1 (ar i hi ▸ sAp i hi)
  refine ⟨fun i hi => ⟨(F i hi).2.2.2.2.2.1, by linarith [Rl i hi], sAp i hi⟩, ?_⟩
  -- size of the endpoint scale
  let a1 : BulkPt → ℝ := fun i => x * (i.T - 2 * (x + i.k) * i.u) / (2 * (x + i.k) ^ 2)
  have npi : Nr S BulkPt.h BulkPt.w (fun i => ((x + i.k : ℝ) : ℂ)⁻¹) fun i => ((x + i.k : ℝ) : ℂ)⁻¹ :=
    Nr.inv hw (c := x) hx (fun i hi => by rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; linarith [(p0 i hi).1])
      (fun i hi => by rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; linarith [(p0 i hi).1]) np
  have na1 : Nr S BulkPt.h BulkPt.w (fun i => (a1 i : ℂ)) fun i => (a1 i : ℂ) := by
    have h := mu _ _ _ _ (mu _ _ _ _ (cst (x / 2)) (sb nT (mu _ _ _ _ (mu _ _ _ _ (cst 2) np) nu))) (mu _ _ _ _ npi npi)
    refine congr h (fun i hi => ?_) (fun i hi => ?_) <;>
    · have hp := pC i hi
      simp only [a1]; push_cast at hp ⊢; field_simp
  have aa : ∀ i : BulkPt, i.a x = i.h * a1 i := fun i => by simp only [a1]; unfold BulkPt.a; ring
  obtain ⟨Ca, na, hCa, ha⟩ := (mu _ _ _ _ na1 nr).bound hw hh
  have sAb : ∀ i ∈ S, sA i.x i.m i.K i.k ≤ Ca * i.w ^ na * i.h := fun i hi => by
    have h1 := ha i hi
    rw [← ofReal_mul, norm_real, Real.norm_eq_abs] at h1
    rw [ar i hi, aa]
    calc _ = a1 i * r i * i.h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (h0 i hi).le
  have nsA : Nr S BulkPt.h BulkPt.w (fun i => (sA i.x i.m i.K i.k : ℂ)) fun _ => 0 :=
    congr (mu _ _ _ _ (mu _ _ _ _ nh na1) nr) (fun i hi => by rw [ar i hi, aa]; push_cast; ring) (fun i _ => by ring)
  have npow : Nr S BulkPt.h BulkPt.w (fun i => (sA i.x i.m i.K i.k : ℂ) ^ (-i.e)) fun i => (i.a x : ℂ) ^ (-i.e) := by
    obtain ⟨Cb, nb, hCb, hb⟩ := na1.bound hw hh
    have h1 : Nr S BulkPt.h BulkPt.w (fun i => (i.a x : ℂ) ^ (-i.e)) fun i => (i.a x : ℂ) ^ (-i.e) := by
      refine Nr.same (C := 1 + Cb) (n := nb) (by positivity) hw fun i hi => ?_
      have hp := a0p i hi
      have w1 : 1 ≤ i.w ^ nb := one_le_pow₀ (hw i hi)
      have h2 : i.a x ≤ Cb * i.w ^ nb := by
        have h3 := hb i hi
        rw [norm_real, Real.norm_eq_abs] at h3
        have h4 : 0 < a1 i := (mul_pos_iff_of_pos_left (h0 i hi)).1 (aa i ▸ hp)
        rw [aa]
        exact (mul_le_of_le_one_left h4.le (hh i hi)).trans ((le_abs_self _).trans h3)
      rw [norm_cpow_eq_rpow_re_of_pos hp, neg_re, (D i hi).1, neg_neg]
      have h5 : i.a x ^ δ ≤ 1 + i.a x := by
        rcases le_total (i.a x) 1 with h | h
        · exact (Real.rpow_le_one hp.le h hδ.le).trans (by linarith)
        · exact ((Real.rpow_le_rpow_of_exponent_le h (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)).trans (by linarith)
      nlinarith
    have h2 : Nr S BulkPt.h BulkPt.w (fun i => (r i : ℂ) ^ (-i.e)) fun _ => 1 := by
      obtain ⟨C, n, hC, H⟩ := nr
      refine ⟨1 + 1 / (4 * δ) * C, n, by positivity, fun i hi => ⟨?_, ?_⟩⟩
      · have w1 : 1 ≤ i.w ^ n := one_le_pow₀ (hw i hi)
        have : 0 ≤ 1 / (4 * δ) * C := by positivity
        rw [norm_one]; nlinarith
      · have h3 := (H i hi).2
        have hre : (-i.e).re = δ := by rw [neg_re, (D i hi).1, neg_neg]
        have h4 := cpow_sub_one_le (rp i hi) (w := -i.e) (by rw [hre]; exact hδ) (by rw [hre]; linarith)
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h3
        rw [hre, norm_neg] at h4
        have w0 : 0 ≤ i.w ^ n := by have := hw i hi; positivity
        have s0 := Real.sqrt_nonneg i.h
        refine h4.trans ?_
        calc _ ≤ 1 / 4 / δ * (C * i.w ^ n * Real.sqrt i.h) := by gcongr; exact (D i hi).2.1
          _ = 1 / (4 * δ) * C * i.w ^ n * Real.sqrt i.h := by field_simp
          _ ≤ _ := by gcongr; linarith
    exact congr (mu _ _ _ _ h1 h2) (fun i hi => by rw [ar i hi, ofReal_mul (i.a x) (r i), mul_cpow_ofReal_nonneg (a0p i hi).le (rp i hi).le]) (fun i _ => by ring)
  -- the constants
  obtain ⟨B, hB, hBc⟩ := line_const hδ hδ1
  have b1 : Nr S BulkPt.h BulkPt.w (fun i => betaIntegral (1 - i.e) (1 - i.e)) fun i => betaIntegral (1 - i.e) (1 - i.e) :=
    Nr.same (C := B) (n := 0) hB hw fun i hi => by simpa using (hBc i.e (D i hi).1).1
  have b2 : Nr S BulkPt.h BulkPt.w (fun i => betaIntegral (-i.e) (1 - i.e)) fun i => betaIntegral (-i.e) (1 - i.e) :=
    Nr.same (C := B) (n := 0) hB hw fun i hi => by simpa using (hBc i.e (D i hi).1).2.1
  have b3 : Nr S BulkPt.h BulkPt.w (fun i => Gamma i.e * Gamma (1 - i.e)) fun i => Gamma i.e * Gamma (1 - i.e) :=
    Nr.same (C := B) (n := 0) hB hw fun i hi => by simpa using (hBc i.e (D i hi).1).2.2
  have nJ : Nr S BulkPt.h BulkPt.w (fun i => endJ i.e (sA i.x i.m i.K i.k)) fun i =>
      betaIntegral (-i.e) (1 - i.e) + Gamma i.e * Gamma (1 - i.e) * (i.a x : ℂ) ^ (-i.e) := by
    have h1 : Nr S BulkPt.h BulkPt.w (fun i => endJ i.e (sA i.x i.m i.K i.k) - betaIntegral (-i.e) (1 - i.e) -
        Gamma i.e * Gamma (1 - i.e) * (sA i.x i.m i.K i.k : ℂ) ^ (-i.e)) fun _ => 0 := by
      refine ⟨(2 + 1 / δ) * (Ca + Real.sqrt Ca), na, by positivity, fun i hi => ⟨?_, ?_⟩⟩
      · have := hw i hi
        rw [norm_zero]; positivity
      · have hre := (D i hi).1
        have h2 := endJ_regions (ε := i.e) (by linarith) (D i hi).2.1 (sAp i hi)
        rw [hre, neg_neg] at h2
        rw [sub_zero]
        refine h2.trans ?_
        have h3 := sAb i hi
        have w1 : 1 ≤ i.w ^ na := one_le_pow₀ (hw i hi)
        have w0 : 0 ≤ i.w ^ na := by linarith
        have s0 := Real.sqrt_nonneg i.h
        have h4 : Real.sqrt (sA i.x i.m i.K i.k) ≤ Real.sqrt Ca * i.w ^ na * Real.sqrt i.h := by
          refine (Real.sqrt_le_sqrt h3).trans ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCa]
          gcongr
          exact Real.sqrt_le_iff.2 ⟨w0, by nlinarith⟩
        have h5 : sA i.x i.m i.K i.k ≤ Ca * i.w ^ na * Real.sqrt i.h := h3.trans (mul_le_mul_of_nonneg_left (hsq i hi) (by positivity))
        calc _ ≤ (2 + 1 / δ) * (Ca * i.w ^ na * Real.sqrt i.h + Real.sqrt Ca * i.w ^ na * Real.sqrt i.h) := by gcongr
          _ = _ := by ring
    exact congr (ad _ _ _ _ h1 (ad _ _ _ _ b2 (mu _ _ _ _ b3 npow))) (fun i _ => by ring) (fun i _ => by ring)
  have nB : Nr S BulkPt.h BulkPt.w (fun i => sB i.e i.x i.m i.K i.k) fun i => sB0 i.e x (x + i.k) (i.a x) :=
    congr (mu _ _ _ _ nRi (ad _ _ _ _ (mu _ _ _ _ n1 b1) (mu _ _ _ _ (sb n0 (mu _ _ _ _ nsA n1)) nJ)))
      (fun i _ => by unfold sB; ring) (fun i _ => by unfold sB0; ring)
  have ng : Nr S BulkPt.h BulkPt.w (fun i => (gk (i.x + i.K) : ℂ)) fun i => (gk (x + i.k) : ℂ) := by
    obtain ⟨g1, g2, -⟩ := gk_props
    obtain ⟨C, n, hC, H⟩ := sb (ad _ _ _ _ nx nK) np
    refine ⟨6 + 12 * C, n, by positivity, fun i hi => ⟨?_, ?_⟩⟩
    · have w1 : 1 ≤ i.w ^ n := one_le_pow₀ (hw i hi)
      rw [norm_real, Real.norm_of_nonneg (g1 _).1]; nlinarith [(g1 (x + i.k)).2]
    · have h1 := (H i hi).2
      have e : (i.x : ℂ) + i.K - ((x + i.k : ℝ) : ℂ) - (x + i.k - ((x + i.k : ℝ) : ℂ)) = ((i.x + i.K - (x + i.k) : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_real, Real.norm_eq_abs] at h1
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
      have w0 : 0 ≤ i.w ^ n := by have := hw i hi; positivity
      have s0 := Real.sqrt_nonneg i.h
      refine (g2 _ _ (by linarith [(D i hi).2.2.2.1, (F i hi).2.2.2.2.2.2.2.1]) (by linarith [(p0 i hi).1])).trans ?_
      calc _ ≤ 12 * (C * i.w ^ n * Real.sqrt i.h) := by gcongr
        _ = 12 * C * i.w ^ n * Real.sqrt i.h := by ring
        _ ≤ _ := by gcongr; linarith
  exact mu _ _ _ _ ng (mu _ _ _ _ nmi nB)

end DISFact.NonVac
