import DISFact.Assembly.NonVacuityVertexBoundRealLim

/-!
# [P5.V.1.X11] The metric mode at fixed `(k⁻, k_T)`: distance to the limit

In the bulk by [P5.V.1.X11.12]; outside the bulk each side is small because the density is exponentially small.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.X11.17]** A crude bound of the metric integrand: at most `q² / (x |k⁻|)`. -/
theorem metG_crude {x q K M s t : ℝ} (A : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hx : 0 < x) (hK : 0 < K) (hxK : x + K ≤ 1) (hM : 0 < M) (hMq : M < q)
    (hs : 0 < s) (hsM : s ≤ 2 * K * M) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖metG x q A ε K M s t‖ ≤ ‖A‖ * (10 * q ^ 2) / (x * (q - M)) := by
  have q0 : 0 < q := hM.trans hMq
  have hx1 : x ≤ 1 := by linarith
  have hK1 : K ≤ 1 := by linarith
  have hu : 0 < q - M := sub_pos.2 hMq
  have h0 : 0 ≤ (x * M - q * K) ^ 2 + 2 * x * q * s := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = metR x q K M s := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = metC x q K M := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = metL x q K M s := ⟨_, rfl⟩
  have R2 : R ^ 2 = (x * M - q * K) ^ 2 + 2 * x * q * s := by rw [hR]; exact Real.sq_sqrt h0
  have Rp : 0 < R := by rw [hR]; exact Real.sqrt_pos.2 (by positivity)
  have hk : c ^ 2 - R ^ 2 = (2 * K * q + 2 * x * q - 2 * x * M - s) * (2 * x * q) := by rw [hc, hR]; exact vmet_kin h0
  have hc' : c = 2 * x * q + K * q - x * M := hc
  have xM : x * M ≤ x * q := mul_le_mul_of_nonneg_left hMq.le hx.le
  have c0 : 0 < c := by rw [hc']; nlinarith [mul_pos hx q0, mul_pos hK q0]
  have c1 : c ≤ 2 * q * (x + K) := by rw [hc']; nlinarith [mul_pos hx hM, mul_pos hK q0]
  have c2 : c ≤ 2 * q := c1.trans (by nlinarith)
  have k1 : 2 * (x + K) * (q - M) ≤ 2 * K * q + 2 * x * q - 2 * x * M - s := by linarith
  have xK : 0 < x + K := by linarith
  have hd : x * (q - M) ≤ c - R := by
    have h1 : 2 * (x + K) * (q - M) * (2 * x * q) ≤ (c - R) * (c + R) := by
      rw [show (c - R) * (c + R) = c ^ 2 - R ^ 2 by ring, hk]
      exact mul_le_mul_of_nonneg_right k1 (by positivity)
    have h2 : 0 < c - R := by
      by_contra h
      have : (c - R) * (c + R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith)
      have : 0 < 2 * (x + K) * (q - M) * (2 * x * q) := by positivity
      linarith
    have h3 : (c - R) * (c + R) ≤ (c - R) * (4 * q * (x + K)) := mul_le_mul_of_nonneg_left (by linarith) h2.le
    have h4 : 4 * q * (x + K) * (x * (q - M)) ≤ 4 * q * (x + K) * (c - R) := by linarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hRc : R ≤ c := by nlinarith [mul_pos hx hu]
  have hLM : |L| ≤ M / 2 := by
    have e : L = (M * (x * M - q * K) + q * s) / (2 * R) := by rw [hL, hR]; rfl
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 2 * R), div_le_iff₀ (by positivity)]
    refine (abs_le_of_sq_le_sq ?_ (by positivity)).trans (le_of_eq (by ring : M * R = M / 2 * (2 * R)))
    have : 0 ≤ q ^ 2 * s * (2 * K * M - s) := by have := sub_nonneg.2 hsM; positivity
    rw [mul_pow, R2]; nlinarith
  have hLt : |L * t| ≤ M / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hLM (abs_le.2 ht) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  obtain ⟨l1, l2⟩ := abs_le.1 hLt
  have hRt : |R * t| ≤ R := by
    rw [abs_mul, abs_of_pos Rp]
    exact (mul_le_mul_of_nonneg_left (abs_le.2 ht) Rp.le).trans_eq (mul_one _)
  obtain ⟨r1, r2⟩ := abs_le.1 hRt
  have KM : K * M ≤ q := by nlinarith
  have hv : |M / 2 + L * t| ≤ q := abs_le.2 ⟨by linarith, by linarith⟩
  have n1 : |s / 2 * (M / 2 + L * t - q) + M * (R * t - c + 2 * x * q) / 2| ≤ 3 * q ^ 2 := by
    have a1 : |s / 2 * (M / 2 + L * t - q)| ≤ q * q := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s / 2)]
      exact mul_le_mul (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) q0.le
    have xq : x * q ≤ q := by nlinarith
    have a2 : |M * (R * t - c + 2 * x * q) / 2| ≤ q * (4 * q) / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hM, abs_two]
      have := mul_pos hx q0
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))
  have n2 : |(s / 2 - K * q + x * M) * (M / 2 + L * t)| ≤ 2 * q * q := by
    rw [abs_mul]
    have Kq : K * q ≤ q := by nlinarith
    have xq : x * q ≤ q := by nlinarith
    have p1 := mul_pos hx hM
    have p2 := mul_pos hK q0
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hv (abs_nonneg _) (by positivity)
  have dn : x * (q - M) ≤ |R * t - c| := by rw [abs_sub_comm]; exact (by linarith : x * (q - M) ≤ c - R * t).trans (le_abs_self _)
  have hp : 0 ≤ ‖A‖ * (10 * q ^ 2) := by positivity
  unfold metG
  rw [← hR, ← hc, ← hL, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, div_eq_mul_inv]
  refine mul_le_mul ?_ (inv_anti₀ (mul_pos hx hu) dn) (inv_nonneg.2 (abs_nonneg _)) hp
  have e1 : ‖(1 - ε : ℂ)‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have e2 : ‖(2 + ε : ℂ)‖ ≤ 9 / 4 := (norm_add_le _ _).trans (by norm_num; linarith)
  rw [norm_mul, norm_mul]
  calc _ ≤ ‖A‖ * (5 / 4) * (1 / 4 * (3 * q ^ 2) + 9 / 4 * (2 * q * q)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left e1 (norm_nonneg _)) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by positivity)
        · rw [norm_mul, norm_real]; exact mul_le_mul hε n1 (norm_nonneg _) (by norm_num)
        · rw [norm_mul, norm_real]; exact mul_le_mul e2 n2 (norm_nonneg _) (by norm_num)
    _ ≤ ‖A‖ * (10 * q ^ 2) := by nlinarith [mul_nonneg (norm_nonneg A) (sq_nonneg q)]

/-- **[P5.V.1.X11.h23]** The density weight over `|k⁻|`. -/
theorem bW_div {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : z.1 < 0) : 0 ≤ bW z ∧ bW z ≤ |z.1| * Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) ∧
    bW z ≤ Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) := by
  have c0 : 0 ≤ spacelikeCutoff z.1 := le_min zero_le_one (le_max_left _ _)
  have c1 : spacelikeCutoff z.1 ≤ 1 := min_le_left _ _
  have c2 : spacelikeCutoff z.1 ≤ |z.1| := (min_le_right _ _).trans (by rw [abs_of_neg hz]; exact max_le (by linarith) le_rfl)
  have e : bW z = spacelikeCutoff z.1 ^ 2 * Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) := by
    unfold bW edgeProf
    rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
  have p := (Real.exp_pos (-2 * (|z.1| + ‖z.2‖ ^ 2))).le
  rw [e]
  refine ⟨by positivity, mul_le_mul_of_nonneg_right (by nlinarith) p, ?_⟩
  exact mul_le_of_le_one_left p (by nlinarith)

/-- **[P5.V.1.X11.18]** The crude bound of the metric mode at fixed `(k⁻, k_T)`. -/
theorem metI_crude {x q δ : ℝ} (A : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) (hδ : 0 < δ) (hx : 0 < x) (hq : 0 < q)
    {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : z.1 < 0) (hT : 0 < ‖z.2‖ ^ 2) :
    ‖∫ K : ℝ, metI x q A ε z K‖ ≤ ‖A‖ * (60 / (x * δ)) * q ^ 2 * (Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) * (‖z.2‖ ^ 2) ^ (δ - 1)) := by
  have hδ1 : δ ≤ 1 / 4 := by
    have := (abs_le.1 ((abs_re_le_norm ε).trans hε)).1; rw [hεδ] at this; linarith
  obtain ⟨T, hTe⟩ : ∃ T, T = ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = z.1 + q := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-2 * (|z.1| + ‖z.2‖ ^ 2)) := ⟨_, rfl⟩
  have E0 : 0 < E := hE ▸ Real.exp_pos _
  obtain ⟨b0, b1, -⟩ := bW_div hz
  rw [← hE] at b1
  rw [← hTe] at hT
  rw [← hE, ← hTe]
  have rhs0 : 0 ≤ ‖A‖ * (60 / (x * δ)) * q ^ 2 * (E * T ^ (δ - 1)) := by positivity
  by_cases hgood : 0 < M ∧ T < 2 * M
  swap
  · have : ∀ K, metI x q A ε z K = 0 := fun K => by
      unfold metI
      split_ifs with hK
      swap; · rfl
      rw [← hMe, ← hTe]
      by_cases hs : 0 < 2 * K * M - T
      swap; · unfold metS; rw [ite_eq_right hs]; simp
      have hM : 0 < M := by
        by_contra h
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hK.le (not_lt.1 h)]
      have hK1 : 1 < K := by
        by_contra h
        exact hgood ⟨hM, by nlinarith [not_lt.1 h]⟩
      have : gk (x + K) = 0 := by unfold gk; rw [ite_eq_right fun h => by linarith [h.2]]
      rw [this]; simp
    simp only [this, integral_zero, norm_zero]; exact rhs0
  obtain ⟨hM, hTM⟩ := hgood
  have hMq : M < q := by rw [hMe]; linarith
  have hu : q - M = |z.1| := by rw [hMe, abs_of_neg hz]; ring
  have hu0 : 0 < |z.1| := abs_pos.2 hz.ne
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = T / (2 * M) := ⟨_, rfl⟩
  have K01 : K0 ≤ 1 := by rw [hK0, div_le_one (by positivity)]; exact hTM.le
  have K00 : 0 < K0 := by rw [hK0]; positivity
  obtain ⟨i1, i2⟩ := integral_edge_pow (s := 1 - δ) K01 (by linarith)
  have hpt : ∀ K, ‖metI x q A ε z K‖ ≤ E * 60 * ‖A‖ * q ^ 2 / x * (2 * M) ^ (δ - 1) * (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K := fun K => by
    have r0 : 0 ≤ E * 60 * ‖A‖ * q ^ 2 / x * (2 * M) ^ (δ - 1) * (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K :=
      mul_nonneg (by positivity) (indicator_nonneg (fun (t : ℝ) (ht : t ∈ Ioo K0 1) => Real.rpow_nonneg (sub_pos.2 ht.1).le _) _)
    unfold metI
    split_ifs with hK
    swap; · rw [norm_zero]; exact r0
    rw [← hMe, ← hTe]
    by_cases hs : 0 < 2 * K * M - T
    swap; · unfold metS; rw [ite_eq_right hs]; simpa using r0
    by_cases hxK : x + K ≤ 1
    swap
    · have : gk (x + K) = 0 := by unfold gk; rw [ite_eq_right fun h => hxK h.2]
      rw [this]; simpa using r0
    have hKm : K ∈ Ioo K0 1 := ⟨by rw [hK0, div_lt_iff₀ (by positivity)]; linarith, by linarith⟩
    have e1 : ‖metS ε (2 * K * M - T)‖ = (2 * M) ^ (δ - 1) * (K - K0) ^ (-(1 - δ)) := by
      unfold metS
      rw [ite_eq_left hs, norm_cpow_eq_rpow_re_of_pos hs, show 2 * K * M - T = 2 * M * (K - K0) by rw [hK0]; field_simp,
        Real.mul_rpow (by positivity) (sub_pos.2 hKm.1).le]
      simp only [sub_re, neg_re, hεδ, one_re, neg_neg, neg_sub]
    have e2 : ‖metY x q A ε K M (2 * K * M - T)‖ ≤ ‖A‖ * (10 * q ^ 2) / (x * |z.1|) := by
      unfold metY
      have hb : ∀ y ∈ Ioo (0 : ℝ) 1, ‖((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * metG x q A ε K M (2 * K * M - T) (1 - 2 * y)‖ ≤
          ‖A‖ * (10 * q ^ 2) / (x * |z.1|) := fun y hy => by
        have hy1 : 0 < 1 - y := sub_pos.2 hy.2
        have h4 : 0 < 4 * (y * (1 - y)) := by have := hy.1; positivity
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos h4, neg_re, hεδ, neg_neg]
        have h5 : (4 * (y * (1 - y))) ^ δ ≤ 1 := Real.rpow_le_one h4.le (by nlinarith [sq_nonneg (1 - 2 * y)]) hδ.le
        have h6 := metG_crude (t := 1 - 2 * y) A hε hx hK hxK hM hMq hs (by linarith) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [hu] at h6
        exact (mul_le_mul h5 h6 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1) (by simp) hb
      simpa using this
    have g1 := gk_props.1 (x + K)
    rw [indicator_of_mem hKm, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (mul_nonneg b0 g1.1), e1]
    have k0 : 0 ≤ (K - K0) ^ (-(1 - δ)) := Real.rpow_nonneg (sub_pos.2 hKm.1).le _
    calc _ ≤ |z.1| * E * 6 * ((2 * M) ^ (δ - 1) * (K - K0) ^ (-(1 - δ)) * (‖A‖ * (10 * q ^ 2) / (x * |z.1|))) := by
          have := g1.1
          have := g1.2
          gcongr
      _ = _ := by field_simp; ring
  refine (norm_integral_le_of_norm_le (i1.const_mul _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, i2]
  have h1 : (1 - K0) ^ (1 - (1 - δ)) ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have h2 : (2 * M) ^ (δ - 1) ≤ T ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos hT hTM.le (by linarith)
  have h3 : 0 ≤ (1 - K0) ^ (1 - (1 - δ)) := Real.rpow_nonneg (by linarith) _
  have h4 : 1 - (1 - δ) = δ := by ring
  rw [h4] at h1 h3 ⊢
  calc _ ≤ E * 60 * ‖A‖ * q ^ 2 / x * T ^ (δ - 1) * (1 / δ) := by gcongr
    _ = _ := by field_simp

/-- **[P5.V.1.X11.d20]** The limit of the metric mode at fixed `(k⁻, k_T)`. -/
noncomputable def limZ (x h : ℝ) (ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ k in Ioo (0 : ℝ) 1, (bW z : ℂ) * ((k : ℂ) ^ (-ε - 1) * ((gk (x + k) : ℂ) * (1 * sB0 ε x (x + k) (h * limA x z k))))

/-- **[P5.V.1.X11.h24]** The weight `k^{δ-1}` on `(0, 1)`. -/
theorem kpow_int {δ : ℝ} (hδ : 0 < δ) : IntegrableOn (fun k : ℝ => k ^ (δ - 1)) (Ioo 0 1) ∧ ∫ k in Ioo (0 : ℝ) 1, k ^ (δ - 1) = 1 / δ := by
  refine ⟨(intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by linarith))]
  simp [hδ.ne']

/-- **[P5.V.1.X11.19]** Bounds of the limit integrand and of its two parts: linear in the weight. -/
theorem limA_bound {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : z.1 < 0) {k : ℝ}
    (hk : k ∈ Ioo (0 : ℝ) 1) {ε : ℂ} (hε : ε.re = -δ) : 0 < limA x z k ∧
      ‖(limA x z k : ℂ) ^ (-ε)‖ ≤ 1 + 2 / x * (1 + |z.1| + ‖z.2‖ ^ 2) := by
  have hp0 : 0 < x + k := by linarith [hk.1]
  have hu := neg_pos.2 hz
  have h1 : 0 < ‖z.2‖ ^ 2 - 2 * (x + k) * z.1 := by nlinarith [mul_pos hp0 hu, sq_nonneg ‖z.2‖]
  have h2 : 0 < limA x z k := by unfold limA; positivity
  refine ⟨h2, ?_⟩
  have h3 : limA x z k ≤ 2 / x * (1 + |z.1| + ‖z.2‖ ^ 2) := by
    unfold limA
    rw [abs_of_neg hz, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx]
    have a1 : ‖z.2‖ ^ 2 - 2 * (x + k) * z.1 ≤ 4 * (1 + -z.1 + ‖z.2‖ ^ 2) := by nlinarith [hk.2, sq_nonneg ‖z.2‖]
    have a2 : x ^ 2 ≤ (x + k) ^ 2 := by gcongr; linarith [hk.1]
    have a3 : 0 ≤ 1 + -z.1 + ‖z.2‖ ^ 2 := by positivity
    calc _ = x ^ 2 * (‖z.2‖ ^ 2 - 2 * (x + k) * z.1) := by ring
      _ ≤ (x + k) ^ 2 * (4 * (1 + -z.1 + ‖z.2‖ ^ 2)) := mul_le_mul a2 a1 h1.le (by positivity)
      _ = _ := by ring
  rw [norm_cpow_eq_rpow_re_of_pos h2, neg_re, hε, neg_neg]
  rcases le_total (limA x z k) 1 with h | h
  · exact (Real.rpow_le_one h2.le h hδ.le).trans (by linarith)
  · exact ((Real.rpow_le_rpow_of_exponent_le h (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)).trans (by linarith)

/-- **[P5.V.1.X11.20]** The limit integrand is at most linear in the weight, uniformly for `0 < h ≤ 1` and on the line `Re ε = -δ`. -/
theorem lim_bound {x δ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : ℝ × EuclideanSpace ℝ (Fin 2)) (h : ℝ) (ε : ℂ), z.1 < 0 → 0 < h → h ≤ 1 → ‖ε‖ ≤ 1 / 4 → ε.re = -δ → ∀ k ∈ Ioo (0 : ℝ) 1,
      ‖(gk (x + k) : ℂ) * (1 * sB0 ε x (x + k) (h * limA x z k))‖ ≤ C * (1 + |z.1| + ‖z.2‖ ^ 2) := by
  obtain ⟨B, hB, hBc⟩ := line_const hδ hδ1
  refine ⟨6 * (x⁻¹ * (4 * B + 2 * (B + B * (1 + 2 / x)))), by positivity, fun z h ε hz h0 h1 hε hεδ k hk => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hBc ε hεδ
  obtain ⟨a0, a1⟩ := limA_bound hx hx1 hδ hδ1 hz hk hεδ
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + |z.1| + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  have W1 : 1 ≤ W := by rw [hW]; linarith [abs_nonneg z.1, sq_nonneg ‖z.2‖]
  rw [← hW] at a1 ⊢
  have hp0 : 0 < x + k := by linarith [hk.1]
  have hp2 : x + k ≤ 2 := by linarith [hk.2]
  have hpow : ‖((h * limA x z k : ℝ) : ℂ) ^ (-ε)‖ ≤ (1 + 2 / x) * W := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg h0.le a0.le, norm_mul, norm_cpow_eq_rpow_re_of_pos h0, neg_re, hεδ, neg_neg]
    have : h ^ δ ≤ 1 := Real.rpow_le_one h0.le h1 hδ.le
    calc _ ≤ 1 * (1 + 2 / x * W) := mul_le_mul this a1 (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith
  have e1 : ‖(1 + ε : ℂ)‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have g1 := gk_props.1 (x + k)
  unfold sB0
  rw [one_mul, norm_mul, norm_mul, norm_inv, norm_real, norm_real, Real.norm_of_nonneg g1.1, Real.norm_of_nonneg hp0.le]
  have c1 : ‖2 * (1 + ε) * (x : ℂ) - 2 * ε * ((x + k : ℝ) : ℂ)‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hp0.le, Complex.norm_ofNat]
    nlinarith [norm_nonneg ε, norm_nonneg (1 + ε)]
  have c2 : ‖betaIntegral (-ε) (1 - ε) + Gamma ε * Gamma (1 - ε) * ((h * limA x z k : ℝ) : ℂ) ^ (-ε)‖ ≤ B + B * ((1 + 2 / x) * W) := by
    refine (norm_add_le _ _).trans (add_le_add b2 ?_)
    rw [norm_mul]; exact mul_le_mul b3 hpow (norm_nonneg _) hB
  have c3 : ‖(2 * x : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_ofNat]; linarith
  push_cast at c1 c2 ⊢
  calc _ ≤ 6 * (x⁻¹ * (4 * B + 2 * (B + B * ((1 + 2 / x) * W)))) := by
        refine mul_le_mul g1.2 (mul_le_mul (inv_anti₀ hx (by linarith [hk.1])) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
          (by positivity)) (by positivity) (by norm_num)
        · rw [norm_mul]; exact mul_le_mul c1 b1 (norm_nonneg _) (by norm_num)
        · rw [norm_mul]; exact mul_le_mul c3 c2 (norm_nonneg _) (by norm_num)
    _ ≤ 6 * (x⁻¹ * (4 * B * W + 2 * (B * W + B * ((1 + 2 / x) * W)))) := by
        have s1 : B ≤ B * W := le_mul_of_one_le_right hB W1
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by norm_num)
    _ = _ := by ring

end DISFact.NonVac
