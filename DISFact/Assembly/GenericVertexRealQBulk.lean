import DISFact.Assembly.GenericVertexRealQ

/-!
# [P5.G.r.2] The `y` integral of the metric mode: uniform bound, and the limit in the bulk at fixed `k⁺`

The bulk estimate [P5.V.1.X11.12] compares the exact integrand at `k⁺ = x_N + K⁺` with its limit at `x + k`, and needs `k⁻ < 0`. Here both sides
have the same `k⁺`, so the density is a common factor and only `k² < 0` is used. No property of the density enters.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.G.r.2.1]** Bounds of the end point integral, uniform in `a > 0`. -/
theorem endJ_crude {ε : ℂ} {δ a : ℝ} (hεδ : ε.re = -δ) (hδ : 0 < δ) (ha : 0 < a) :
    ‖endJ ε a‖ ≤ 1 / δ ∧ a * ‖endJ ε a‖ ≤ 1 ∧ ‖betaIntegral (1 - ε) (1 - ε)‖ ≤ 1 := by
  obtain ⟨k1, k2⟩ := kpow_int hδ
  have hn : ∀ y ∈ Ioo (0 : ℝ) 1, ‖((y * (1 - y) : ℝ) : ℂ) ^ (-ε)‖ ≤ y ^ δ ∧ y ^ δ ≤ 1 := fun y hy => by
    have h1 : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
    rw [norm_cpow_eq_rpow_re_of_pos h1, neg_re, hεδ, neg_neg]
    exact ⟨Real.rpow_le_rpow h1.le (by nlinarith [hy.1]) hδ.le, Real.rpow_le_one hy.1.le hy.2.le hδ.le⟩
  have hi : ∀ y ∈ Ioo (0 : ℝ) 1, ‖((y + a : ℝ) : ℂ)⁻¹‖ = (y + a)⁻¹ := fun y hy => by
    rw [norm_inv, norm_real, Real.norm_of_nonneg (by linarith [hy.1])]
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  refine ⟨?_, ?_, ?_⟩
  · rw [← k2]
    refine norm_integral_le_of_norm_le k1 (hae.mono fun y hy => ?_)
    rw [norm_mul, hi y hy, Real.rpow_sub_one hy.1.ne', div_eq_mul_inv]
    exact mul_le_mul (hn y hy).1 (inv_anti₀ hy.1 (by linarith)) (by have := hy.1; positivity) (Real.rpow_nonneg hy.1.le _)
  · have h : ‖endJ ε a‖ ≤ a⁻¹ := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1) (C := a⁻¹)
        (f := fun y : ℝ => ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * ((y + a : ℝ) : ℂ)⁻¹) (by simp) fun y hy => by
          rw [norm_mul, hi y hy]
          exact (mul_le_mul ((hn y hy).1.trans (hn y hy).2) (inv_anti₀ ha (by linarith [hy.1])) (by have := hy.1; positivity) zero_le_one).trans_eq (one_mul _)
      simpa [endJ] using this
    exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (mul_inv_cancel₀ ha.ne')
  · rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) 1) (C := 1)
        (f := fun y : ℝ => (y : ℂ) ^ (1 - ε - 1) * (1 - (y : ℂ)) ^ (1 - ε - 1)) (by simp) fun y hy => by
          have e : (y : ℂ) ^ (1 - ε - 1) * (1 - (y : ℂ)) ^ (1 - ε - 1) = ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) := by
            rw [ypow_split hy, show (1 - ε - 1 : ℂ) = -ε by ring]; push_cast; rfl
          rw [e]; exact (hn y hy).1.trans (hn y hy).2
    simpa using this

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.2.2] The scaled `y` integral is bounded uniformly** in `K⁻/q⁻ = m`, `K⁺ = K` and `s/(2q⁻) = k`, as long as `k² < 0`. It has no
singularity at `k² = 0` (`sA → 0`), nor at `K⁺ = x_N m`, `s = 0` (`sR → 0`). -/
theorem sB_crude {X E δ m K k : ℝ} {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) (hδ : 0 < δ) (hX : 0 < X) (hX1 : X ≤ 1) (hm : 0 < m)
    (hK1 : K ≤ 1) (hk : 0 < k) (hkm : k ≤ m * K) (hE : 2 + 1 / X ≤ E) (hA : sR X m K k < 2 * X + K - X * m) :
    0 < sR X m K k ∧ 0 < sA X m K k ∧ m ≤ E ∧ ‖sB ε X m K k‖ ≤ 60 * E ^ 4 * (1 / δ + 2) := by
  obtain ⟨R, hR⟩ : ∃ R, R = sR X m K k := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = sA X m K k := ⟨_, rfl⟩
  have R2 : R ^ 2 = (X * m - K) ^ 2 + 4 * X * k := by rw [hR]; exact Real.sq_sqrt (by positivity)
  have R0 : 0 < R := by rw [hR]; exact Real.sqrt_pos.2 (by positivity)
  rw [← hR] at hA
  have a0 : 0 < a := by rw [ha]; unfold sA; rw [← hR]; exact div_pos (by linarith) (by linarith)
  have hiX : 1 ≤ 1 / X := (le_div_iff₀ hX).2 (by linarith)
  have E1 : 1 / X ≤ E := by linarith
  have E3 : 3 ≤ E := by linarith
  have XE : 1 ≤ X * E := by rwa [div_le_iff₀ hX, mul_comm] at E1
  have mE : m ≤ E := by
    refine le_trans ?_ hE
    have : X * m ≤ X * (2 + 1 / X) := by rw [mul_add, mul_one_div_cancel hX.ne']; linarith
    exact le_of_mul_le_mul_left this hX
  have kE : k ≤ E := hkm.trans ((mul_le_of_le_one_right hm.le hK1).trans mE)
  -- ratios
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k / R := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (X * m - K) / R := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  have κ1 : κ ≤ E := by
    rw [hκ, div_le_iff₀ R0]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 : k * 1 ≤ E * (X * E) := mul_le_mul kE XE zero_le_one (by linarith)
    have h2 : 4 * X * k * E ^ 2 ≤ R ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_right (by rw [R2]; nlinarith [sq_nonneg (X * m - K)]) (sq_nonneg _)
    nlinarith
  have d1 : |d| ≤ 1 := by
    rw [hd, abs_div, abs_of_pos R0, div_le_one R0]
    exact abs_le_of_sq_le_sq (by rw [R2]; nlinarith [mul_pos hX hk]) R0.le
  have hL : sL X m K k = m * d / 2 + κ := by unfold sL; rw [← hR, hd, hκ]; field_simp
  obtain ⟨L, hLe⟩ : ∃ L, L = sL X m K k := ⟨_, rfl⟩
  have L1 : |L| ≤ 2 * E := by
    rw [hLe, hL]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos hm, abs_of_nonneg κ0, abs_two]
    nlinarith [abs_nonneg d]
  have RC : (R : ℂ) ≠ 0 := by exact_mod_cast R0.ne'
  have n1 : (R : ℂ)⁻¹ * sN1 ε X m K k = -2 * (ε * ((κ * L + m / 2 : ℝ) : ℂ) - (2 + ε) * (((κ + d) * L : ℝ) : ℂ)) := by
    unfold sN1; rw [← hR, ← hLe, hκ, hd]; push_cast; field_simp; ring
  have n0 : (R : ℂ)⁻¹ * sN0 ε X m K k = ε * ((κ * (m / 2 + L - 1) + m * (1 + d) / 2 : ℝ) : ℂ) - (2 + ε) * (((κ + d) * (m / 2 + L) : ℝ) : ℂ) := by
    unfold sN0; rw [← hR, ← hLe, hκ, hd]; push_cast; field_simp; ring
  have e2 : ‖(2 + ε : ℂ)‖ ≤ 9 / 4 := (norm_add_le _ _).trans (by rw [Complex.norm_ofNat]; linarith)
  obtain ⟨L2, L3⟩ := abs_le.1 L1
  obtain ⟨d2, d3⟩ := abs_le.1 d1
  have cd : ∀ {p r P Q : ℝ}, |p| ≤ P → |r| ≤ Q → |p * r| ≤ P * Q := fun h h' => by
    rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
  have aκ : |κ| ≤ E := by rwa [abs_of_nonneg κ0]
  have aκd : |κ + d| ≤ 2 * E := (abs_add_le _ _).trans (by linarith)
  have am : |m / 2 + L| ≤ 3 * E := abs_le.2 ⟨by linarith, by linarith⟩
  have E2 : E ≤ E ^ 2 := by nlinarith
  have N1 : ‖(R : ℂ)⁻¹ * sN1 ε X m K k‖ ≤ 22 * E ^ 2 := by
    have q1 : |κ * L + m / 2| ≤ 3 * E ^ 2 := (abs_add_le _ _).trans (by
      have := cd aκ L1
      rw [abs_of_pos (by linarith : 0 < m / 2)]; nlinarith)
    have q2 := cd aκd L1
    rw [n1, norm_mul, norm_neg, Complex.norm_ofNat]
    have := norm_sub_le (ε * ((κ * L + m / 2 : ℝ) : ℂ)) ((2 + ε) * (((κ + d) * L : ℝ) : ℂ))
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have p1 := mul_le_mul hε q1 (abs_nonneg _) (by norm_num)
    have p2 := mul_le_mul e2 q2 (abs_nonneg _) (by norm_num)
    nlinarith
  have N0 : ‖(R : ℂ)⁻¹ * sN0 ε X m K k‖ ≤ 22 * E ^ 2 := by
    have q1 : |κ * (m / 2 + L - 1) + m * (1 + d) / 2| ≤ 5 * E ^ 2 := (abs_add_le _ _).trans (by
      have h1 := cd aκ (abs_le.2 ⟨by linarith, by linarith⟩ : |m / 2 + L - 1| ≤ 4 * E)
      have h2 : 0 ≤ m * (1 + d) / 2 := by have : 0 ≤ 1 + d := by linarith
                                          positivity
      rw [abs_of_nonneg h2]; nlinarith)
    have q2 := cd aκd am
    rw [n0]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have p1 := mul_le_mul hε q1 (abs_nonneg _) (by norm_num)
    have p2 := mul_le_mul e2 q2 (abs_nonneg _) (by norm_num)
    nlinarith
  obtain ⟨j1, j2, j3⟩ := endJ_crude (ε := ε) hεδ hδ a0
  refine ⟨hR ▸ R0, ha ▸ a0, mE, ?_⟩
  have e : sB ε X m K k = (R : ℂ)⁻¹ * sN1 ε X m K k * betaIntegral (1 - ε) (1 - ε) + (R : ℂ)⁻¹ * sN0 ε X m K k * endJ ε a -
      (R : ℂ)⁻¹ * sN1 ε X m K k * (a * endJ ε a) := by unfold sB; rw [← hR, ← ha]; ring
  have j2' : ‖(a : ℂ) * endJ ε a‖ ≤ 1 := by rw [norm_mul, norm_real, Real.norm_of_nonneg a0.le]; exact j2
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul _ (betaIntegral _ _), norm_mul _ (endJ ε a), norm_mul _ ((a : ℂ) * endJ ε a)]
  have p1 := mul_le_mul N1 j3 (norm_nonneg _) (by positivity)
  have p2 := mul_le_mul N0 j1 (norm_nonneg _) (by positivity)
  have p3 := mul_le_mul N1 j2' (norm_nonneg _) (by positivity)
  have c0 : 0 ≤ 1 / δ := by positivity
  have E4 : E ^ 2 ≤ E ^ 4 := by nlinarith [sq_nonneg E]
  have : 22 * E ^ 2 * 1 + 22 * E ^ 2 * (1 / δ) + 22 * E ^ 2 * 1 ≤ 60 * E ^ 2 * (1 / δ + 2) := by nlinarith [mul_nonneg (sq_nonneg E) c0]
  refine (by linarith : _ ≤ 60 * E ^ 2 * (1 / δ + 2)).trans ?_
  gcongr

namespace BulkPt

/-- **[P5.G.r.2.d1]** The plus fraction `k⁺`. -/
noncomputable def p (i : BulkPt) : ℝ := i.x + i.K

/-- **[P5.G.r.2.d2]** The spacelike virtuality `-k²` at this `k⁺`. -/
noncomputable def V (i : BulkPt) : ℝ := i.T - 2 * i.p * i.u

/-- **[P5.G.r.2.d3]** The endpoint scale to leading order at this `k⁺`. -/
noncomputable def b (x : ℝ) (i : BulkPt) : ℝ := i.h * (x * i.V / (2 * i.p ^ 2))

/-- **[P5.G.r.2.d4]** The bulk region for a general density: `k² < 0` in place of `k⁻ < 0`. -/
def bulkG (x δ c : ℝ) : Set BulkPt := {i | i.e.re = -δ ∧ ‖i.e‖ ≤ 1 / 4 ∧ 0 < i.h ∧ i.h * i.w ^ 2 ≤ x ^ 2 / 64 ∧ |i.x - x| ≤ c * i.h ∧ x / 2 ≤ i.x ∧
  i.x ≤ 1 ∧ 0 < i.V ∧ 0 ≤ i.T ∧ 0 < i.k ∧ i.K ≤ 1}

end BulkPt

set_option maxHeartbeats 3200000 in
/-- **[P5.G.r.2.3] The scaled integrand at fixed `k⁺` tends to hard part plus endpoint part**, with error `√h` times a power of the weight. The
power `n` does not depend on `δ`: this makes the final power of `Q` independent of `δ`. -/
theorem bulkG_near {x c : ℝ} (hx : 0 < x) (hx1 : x < 1) (hc : 0 ≤ c) : ∃ n : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ i ∈ BulkPt.bulkG x δ c, ‖(i.m : ℂ) ^ (-i.e - 1) * sB i.e i.x i.m i.K i.k - sB0 i.e x i.p (i.b x)‖ ≤ C * i.w ^ n * Real.sqrt i.h := by
  -- a function of `δ` that bounds all constants; it is put into the weight
  have hL : ∀ δ : ℝ, ∃ L : ℝ, 1 ≤ L ∧ 1 / δ ≤ L ∧ (0 < δ → δ ≤ 1 / 4 → ∀ ε : ℂ, ε.re = -δ → ‖betaIntegral (1 - ε) (1 - ε)‖ ≤ L ∧
      ‖betaIntegral (-ε) (1 - ε)‖ ≤ L ∧ ‖Gamma ε * Gamma (1 - ε)‖ ≤ L) := fun δ => by
    by_cases h : 0 < δ ∧ δ ≤ 1 / 4
    · obtain ⟨B, hB, hb⟩ := line_const h.1 h.2
      refine ⟨1 + |1 / δ| + B, by linarith [abs_nonneg (1 / δ)], by linarith [le_abs_self (1 / δ)], fun _ _ ε hε => ?_⟩
      obtain ⟨b1, b2, b3⟩ := hb ε hε
      have := abs_nonneg (1 / δ)
      exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨1 + |1 / δ|, by linarith [abs_nonneg (1 / δ)], by linarith [le_abs_self (1 / δ)], fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose L L1 L2 L3 using hL
  obtain ⟨W, hW⟩ : ∃ W : BulkPt → ℝ, W = fun i => i.w * L (-i.e.re) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set BulkPt, S = {i | 0 < -i.e.re ∧ -i.e.re ≤ 1 / 4 ∧ i ∈ BulkPt.bulkG x (-i.e.re) c} := ⟨_, rfl⟩
  suffices hN : Nr S BulkPt.h W (fun i => (i.m : ℂ) ^ (-i.e - 1) * sB i.e i.x i.m i.K i.k) fun i => sB0 i.e x i.p (i.b x) by
    obtain ⟨C, n, hC, hN⟩ := hN
    refine ⟨n, fun δ h1 h2 => ⟨C * L δ ^ n, by have := L1 δ; positivity, fun i hi => ?_⟩⟩
    have he : -i.e.re = δ := by rw [hi.1, neg_neg]
    have h := (hN i (by rw [hS]; exact ⟨by rwa [he], by rwa [he], by rw [he]; exact hi⟩)).2
    rw [hW] at h
    simp only [he] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_pow]; ring
  have F : ∀ i ∈ S, 1 ≤ i.w ∧ |i.u| ≤ i.w ∧ i.T ≤ i.w ∧ i.h ≤ 1 / 64 ∧ i.h * i.w ≤ x ^ 2 / 64 ∧ 1 / 2 ≤ i.m ∧ i.m ≤ 65 / 64 ∧ 0 ≤ i.K ∧
      i.k = i.m * i.K - i.h * i.T / 2 := fun i hi => by
    rw [hS] at hi
    obtain ⟨-, -, -, -, h0, h1, -, h3, h4, hu, hT, hk, hk1⟩ := hi
    have w1 : 1 ≤ i.w := by unfold BulkPt.w; linarith [abs_nonneg i.u]
    have w2 : i.w ≤ i.w ^ 2 := by nlinarith
    have x2 : x ^ 2 ≤ 1 := by nlinarith
    have hw : i.h * i.w ≤ x ^ 2 / 64 := (mul_le_mul_of_nonneg_left w2 h0.le).trans h1
    have hh : i.h ≤ i.h * i.w := le_mul_of_one_le_right h0.le w1
    have u1 : |i.u| ≤ i.w := by unfold BulkPt.w; linarith
    have h5 : |i.h * i.u| ≤ 1 / 64 := by
      rw [abs_mul, abs_of_pos h0]; exact (mul_le_mul_of_nonneg_left u1 h0.le).trans (by linarith)
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    have hm : 1 / 2 ≤ i.m := by unfold BulkPt.m; linarith
    have hm0 : i.m ≠ 0 := by linarith
    refine ⟨w1, u1, by unfold BulkPt.w; linarith [abs_nonneg i.u], by linarith, hw, hm, ?_, ?_, ?_⟩
    · unfold BulkPt.m; linarith
    · unfold BulkPt.K; positivity
    · unfold BulkPt.K; field_simp; ring
  have wW : ∀ i ∈ S, i.w ≤ W i := fun i hi => by
    rw [hW]; exact le_mul_of_one_le_right (by linarith [(F i hi).1]) (L1 _)
  have LW : ∀ i ∈ S, L (-i.e.re) ≤ W i := fun i hi => by
    rw [hW]; exact le_mul_of_one_le_left (by linarith [L1 (-i.e.re)]) (F i hi).1
  have hw : ∀ i ∈ S, 1 ≤ W i := fun i hi => (F i hi).1.trans (wW i hi)
  have hh : ∀ i ∈ S, i.h ≤ 1 := fun i hi => by linarith [(F i hi).2.2.2.1]
  have h0 : ∀ i ∈ S, 0 < i.h := fun i hi => by rw [hS] at hi; exact hi.2.2.2.2.1
  have hsq : ∀ i ∈ S, i.h ≤ Real.sqrt i.h := fun i hi => Real.le_sqrt_of_sq_le (by nlinarith [h0 i hi, hh i hi])
  have dp : ∀ i ∈ S, 0 < -i.e.re ∧ -i.e.re ≤ 1 / 4 := fun i hi => by rw [hS] at hi; exact ⟨hi.1, hi.2.1⟩
  have D : ∀ i ∈ S, i.e.re = i.e.re ∧ ‖i.e‖ ≤ 1 / 4 ∧ |i.x - x| ≤ c * i.h ∧ x / 2 ≤ i.x ∧ i.x ≤ 1 ∧ 0 < i.V ∧ 0 ≤ i.T ∧ 0 < i.k ∧ i.K ≤ 1 :=
    fun i hi => by rw [hS] at hi; exact ⟨rfl, hi.2.2.2.1, hi.2.2.2.2.2.2⟩
  have congr : ∀ {f g f' g' : BulkPt → ℂ}, Nr S BulkPt.h W f g → (∀ i ∈ S, f i = f' i) → (∀ i ∈ S, g i = g' i) →
      Nr S BulkPt.h W f' g' := fun {f g f' g'} H h1 h2 => by
    obtain ⟨C, n, hC, H⟩ := H
    exact ⟨C, n, hC, fun i hi => by rw [← h1 i hi, ← h2 i hi]; exact H i hi⟩
  have cst : ∀ a : ℂ, Nr S BulkPt.h W (fun _ => a) fun _ => a := fun a =>
    Nr.same (C := ‖a‖) (n := 0) (norm_nonneg a) hw fun i _ => by simp
  have p0 : ∀ i ∈ S, x / 2 ≤ i.p ∧ i.p ≤ 2 := fun i hi => by
    obtain ⟨-, -, -, x0, x1, -, -, -, k1⟩ := D i hi
    have := (F i hi).2.2.2.2.2.2.2.1
    unfold BulkPt.p
    constructor <;> linarith
  -- the variables
  have nh : Nr S BulkPt.h W (fun i => (i.h : ℂ)) fun _ => 0 := ⟨1, 0, zero_le_one, fun i hi => by
    refine ⟨by simp, ?_⟩
    rw [sub_zero, norm_real, Real.norm_of_nonneg (h0 i hi).le]; simpa using hsq i hi⟩
  have ne : Nr S BulkPt.h W (fun i => i.e) fun i => i.e := Nr.same (C := 1) (n := 0) zero_le_one hw fun i hi => by
    simpa using (D i hi).2.1.trans (by norm_num)
  have nx : Nr S BulkPt.h W (fun i => (i.x : ℂ)) fun _ => (x : ℂ) := ⟨c + 1, 0, by positivity, fun i hi => by
    refine ⟨by rw [norm_real, Real.norm_of_nonneg hx.le]; simp; linarith, ?_⟩
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, pow_zero, mul_one]
    have := hsq i hi
    have := h0 i hi
    exact (D i hi).2.2.1.trans (by nlinarith)⟩
  have nu : Nr S BulkPt.h W (fun i => (i.u : ℂ)) fun i => (i.u : ℂ) := Nr.same (C := 1) (n := 1) zero_le_one hw fun i hi => by
    rw [norm_real, Real.norm_eq_abs]; simpa using (F i hi).2.1.trans (wW i hi)
  have nT : Nr S BulkPt.h W (fun i => (i.T : ℂ)) fun i => (i.T : ℂ) := Nr.same (C := 1) (n := 1) zero_le_one hw fun i hi => by
    rw [norm_real, Real.norm_of_nonneg (D i hi).2.2.2.2.2.2.1]; simpa using (F i hi).2.2.1.trans (wW i hi)
  have np : Nr S BulkPt.h W (fun i => (i.p : ℂ)) fun i => (i.p : ℂ) := Nr.same (C := 2) (n := 0) zero_le_two hw fun i hi => by
    rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; simpa using (p0 i hi).2
  have ad := @fun f g f' g' => Nr.add (S := S) (h := BulkPt.h) (w := W) (f := f) (g := g) (f' := f') (g' := g') hw
  have mu := @fun f g f' g' => Nr.mul (S := S) (h := BulkPt.h) (w := W) (f := f) (g := g) (f' := f') (g' := g') hw hh
  have sb : ∀ {f g f' g' : BulkPt → ℂ}, Nr S BulkPt.h W f g → Nr S BulkPt.h W f' g' →
      Nr S BulkPt.h W (fun i => f i - f' i) fun i => g i - g' i := fun H H' =>
    congr (ad _ _ _ _ H (mu _ _ _ _ (cst (-1)) H')) (fun i _ => by ring) (fun i _ => by ring)
  have nm : Nr S BulkPt.h W (fun i => (i.m : ℂ)) fun _ => 1 :=
    congr (ad _ _ _ _ (cst 1) (mu _ _ _ _ nh nu)) (fun i _ => by unfold BulkPt.m; push_cast; ring) (fun i _ => by ring)
  have nmi : Nr S BulkPt.h W (fun i => (i.m : ℂ)⁻¹) fun _ => 1 :=
    congr (Nr.inv hw (c := 1 / 2) (by norm_num) (fun i hi => by
      have := (F i hi).2.2.2.2.2.1
      rw [norm_real, Real.norm_of_nonneg (by linarith)]; exact this) (fun i _ => by norm_num) nm) (fun i _ => rfl) (fun i _ => by simp)
  have nK : Nr S BulkPt.h W (fun i => (i.K : ℂ)) fun i => (i.p - x : ℂ) :=
    congr (sb np nx) (fun i _ => by unfold BulkPt.p; push_cast; ring) (fun i _ => rfl)
  have nk : Nr S BulkPt.h W (fun i => (i.k : ℂ)) fun i => (i.p - x : ℂ) :=
    congr (sb (mu _ _ _ _ nm nK) (mu _ _ _ _ nh (mu _ _ _ _ nT (cst (1 / 2))))) (fun i hi => by
      have := congrArg (fun r : ℝ => (r : ℂ)) (F i hi).2.2.2.2.2.2.2.2
      rw [this]; push_cast; ring) (fun i _ => by ring)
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
  have nR : Nr S BulkPt.h W (fun i => (sR i.x i.m i.K i.k : ℂ)) fun i => (i.p : ℂ) := by
    refine Nr.sqrt hw (c := x / 2) (C := 2) (n := 0) (by positivity) (fun i hi => ?_) zero_le_two (fun i hi => ?_) ?_
    · rw [← ofReal_add, norm_real, Real.norm_eq_abs]
      exact (by linarith [Rn i, (p0 i hi).1] : x / 2 ≤ sR i.x i.m i.K i.k + i.p).trans (le_abs_self _)
    · rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; simpa using (p0 i hi).2
    · have d := sb (mu _ _ _ _ nx nm) nK
      refine congr (ad _ _ _ _ (mu _ _ _ _ d d) (mu _ _ _ _ (cst 4) (mu _ _ _ _ nx nk))) (fun i hi => ?_) (fun i _ => by ring)
      have := R2 i hi
      rw [← ofReal_pow, this]; push_cast; ring
  have pl : ∀ i ∈ S, x / 2 ≤ ‖(i.p : ℂ)‖ := fun i hi => by
    rw [norm_real, Real.norm_of_nonneg (by linarith [(p0 i hi).1])]; exact (p0 i hi).1
  have nRi : Nr S BulkPt.h W (fun i => (sR i.x i.m i.K i.k : ℂ)⁻¹) fun i => (i.p : ℂ)⁻¹ :=
    Nr.inv hw (c := x / 6) (by positivity) (fun i hi => by rw [norm_real, Real.norm_of_nonneg (Rn i)]; exact Rl i hi)
      (fun i hi => by linarith [pl i hi]) nR
  have pC : ∀ i ∈ S, (i.p : ℂ) ≠ 0 := fun i hi => by exact_mod_cast (by linarith [(p0 i hi).1] : 0 < i.p).ne'
  have RC : ∀ i ∈ S, (sR i.x i.m i.K i.k : ℂ) ≠ 0 := fun i hi => by exact_mod_cast (by linarith [Rl i hi] : 0 < sR i.x i.m i.K i.k).ne'
  -- `λ` and the numerators
  have nL : Nr S BulkPt.h W (fun i => (sL i.x i.m i.K i.k : ℂ)) fun _ => 1 / 2 := by
    refine congr (mu _ _ _ _ (mu _ _ _ _ (ad _ _ _ _ (mu _ _ _ _ nm (sb (mu _ _ _ _ nx nm) nK)) (mu _ _ _ _ (cst 2) nk)) (cst (1 / 2))) nRi)
      (fun i hi => ?_) (fun i hi => ?_)
    · unfold sL; push_cast; field_simp
    · have := pC i hi
      field_simp; push_cast; ring
  have nks := ad _ _ _ _ (sb nk nK) (mu _ _ _ _ nx nm)
  have n0 : Nr S BulkPt.h W (fun i => sN0 i.e i.x i.m i.K i.k) fun _ => -2 * x := by
    refine congr (sb (mu _ _ _ _ ne (ad _ _ _ _ (mu _ _ _ _ nk (sb (ad _ _ _ _ (mu _ _ _ _ nm (cst (1 / 2))) nL) (cst 1)))
      (mu _ _ _ _ (mu _ _ _ _ nm (ad _ _ _ _ (sb nR (sb (ad _ _ _ _ (mu _ _ _ _ (cst 2) nx) nK) (mu _ _ _ _ nx nm))) (mu _ _ _ _ (cst 2) nx)))
        (cst (1 / 2))))) (mu _ _ _ _ (ad _ _ _ _ (cst 2) ne) (mu _ _ _ _ nks (ad _ _ _ _ (mu _ _ _ _ nm (cst (1 / 2))) nL))))
      (fun i _ => by unfold sN0; ring) (fun i _ => by push_cast; ring)
  have n1 : Nr S BulkPt.h W (fun i => sN1 i.e i.x i.m i.K i.k) fun i => 2 * (1 + i.e) * x - 2 * i.e * (i.p : ℂ) := by
    refine congr (mu _ _ _ _ (cst (-2)) (sb (mu _ _ _ _ ne (ad _ _ _ _ (mu _ _ _ _ nk nL) (mu _ _ _ _ (mu _ _ _ _ nm nR) (cst (1 / 2)))))
      (mu _ _ _ _ (ad _ _ _ _ (cst 2) ne) (mu _ _ _ _ nks nL)))) (fun i _ => by unfold sN1; ring) (fun i _ => by push_cast; ring)
  -- the endpoint scale
  have cR : ∀ i ∈ S, x / 2 ≤ 2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k := fun i hi => by
    obtain ⟨-, -, -, x0, -, -, -, -, -⟩ := D i hi
    obtain ⟨-, -, -, -, -, -, hm, hK, -⟩ := F i hi
    nlinarith [Rl i hi]
  let r : BulkPt → ℝ := fun i => i.x * x⁻¹ * (2 * i.p ^ 2) * (2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k)⁻¹ * (sR i.x i.m i.K i.k)⁻¹
  have nr : Nr S BulkPt.h W (fun i => (r i : ℂ)) fun _ => 1 := by
    have nc := ad _ _ _ _ (sb (ad _ _ _ _ (mu _ _ _ _ (cst 2) nx) nK) (mu _ _ _ _ nx nm)) nR
    have nci : Nr S BulkPt.h W (fun i => ((2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k : ℝ) : ℂ)⁻¹) fun i => (2 * i.p : ℂ)⁻¹ :=
      Nr.inv hw (c := x / 2) (by positivity) (fun i hi => by
          rw [norm_real, Real.norm_of_nonneg (by linarith [cR i hi])]; exact cR i hi)
        (fun i hi => by rw [norm_mul, Complex.norm_ofNat]; linarith [pl i hi])
        (congr nc (fun i _ => by push_cast; ring) (fun i _ => by ring))
    refine congr (mu _ _ _ _ (mu _ _ _ _ (mu _ _ _ _ (mu _ _ _ _ nx (cst (x : ℂ)⁻¹)) (mu _ _ _ _ (cst 2) (mu _ _ _ _ np np)))
      nci) nRi) (fun i _ => ?_) (fun i hi => ?_)
    · simp only [r]; push_cast; ring
    · have hp := pC i hi
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      field_simp
  have ar0 : ∀ i ∈ S, (2 * i.x + i.K - i.x * i.m) ^ 2 - sR i.x i.m i.K i.k ^ 2 = 2 * i.x * i.h * i.V := fun i hi => by
    rw [R2 i hi, (F i hi).2.2.2.2.2.2.2.2]; unfold BulkPt.m BulkPt.V BulkPt.p; ring
  have ar : ∀ i ∈ S, sA i.x i.m i.K i.k = i.b x * r i := fun i hi => by
    have hR0 : sR i.x i.m i.K i.k ≠ 0 := (by linarith [Rl i hi] : 0 < sR i.x i.m i.K i.k).ne'
    have hc0 : 2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k ≠ 0 :=
      (by linarith [cR i hi] : 0 < 2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k).ne'
    have hp0 : i.p ≠ 0 := (by linarith [(p0 i hi).1] : 0 < i.p).ne'
    have h1 := ar0 i hi
    have h3 : sA i.x i.m i.K i.k = i.x * i.h * i.V * (2 * i.x + i.K - i.x * i.m + sR i.x i.m i.K i.k)⁻¹ * (sR i.x i.m i.K i.k)⁻¹ := by
      unfold sA; field_simp; linear_combination h1
    rw [h3]; simp only [r]; unfold BulkPt.b
    field_simp
  have a0p : ∀ i ∈ S, 0 < i.b x := fun i hi => by
    have h1 := h0 i hi
    have h2 := (D i hi).2.2.2.2.2.1
    have h3 : 0 < i.p := by linarith [(p0 i hi).1]
    unfold BulkPt.b; positivity
  have sAp : ∀ i ∈ S, 0 < sA i.x i.m i.K i.k := fun i hi => by
    obtain ⟨-, -, -, x0, -, V0, -, -, -⟩ := D i hi
    have h3 : 0 < 2 * i.x * i.h * i.V := mul_pos (mul_pos (by linarith) (h0 i hi)) V0
    have h2 := ar0 i hi
    have h4 := cR i hi
    have h5 := Rl i hi
    unfold sA
    refine div_pos ?_ (by linarith)
    nlinarith
  have rp : ∀ i ∈ S, 0 < r i := fun i hi => (mul_pos_iff_of_pos_left (a0p i hi)).1 (ar i hi ▸ sAp i hi)
  let a1 : BulkPt → ℝ := fun i => x * i.V / (2 * i.p ^ 2)
  have npi : Nr S BulkPt.h W (fun i => (i.p : ℂ)⁻¹) fun i => (i.p : ℂ)⁻¹ := Nr.inv hw (c := x / 2) (by positivity) pl pl np
  have na1 : Nr S BulkPt.h W (fun i => (a1 i : ℂ)) fun i => (a1 i : ℂ) := by
    have h := mu _ _ _ _ (mu _ _ _ _ (cst (x / 2)) (sb nT (mu _ _ _ _ (mu _ _ _ _ (cst 2) np) nu))) (mu _ _ _ _ npi npi)
    refine congr h (fun i hi => ?_) (fun i hi => ?_) <;>
    · have hp := pC i hi
      simp only [a1]; unfold BulkPt.V; push_cast; field_simp
  have aa : ∀ i : BulkPt, i.b x = i.h * a1 i := fun i => rfl
  have pw : ∀ r : BulkPt → ℝ, (∀ i ∈ S, 0 < r i) → Nr S BulkPt.h W (fun i => (r i : ℂ)) (fun _ => 1) →
      Nr S BulkPt.h W (fun i => (r i : ℂ) ^ (-i.e)) fun _ => 1 := fun r rp nr => by
      obtain ⟨C, n, hC, H⟩ := nr
      refine ⟨1 + C, n + 1, by positivity, fun i hi => ⟨?_, ?_⟩⟩
      · have w1 : 1 ≤ W i ^ (n + 1) := one_le_pow₀ (hw i hi)
        rw [norm_one]; nlinarith
      · obtain ⟨d0, d1⟩ := dp i hi
        have h3 := (H i hi).2
        have h4 := cpow_sub_one_le (rp i hi) (w := -i.e) (by rw [neg_re]; exact d0) (by rw [neg_re]; linarith)
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h3
        rw [neg_re, norm_neg] at h4
        have w1 := hw i hi
        have w0 : 0 ≤ W i ^ n := by positivity
        have s0 := Real.sqrt_nonneg i.h
        have h5 : ‖i.e‖ / -i.e.re ≤ W i := by
          have h6 : 1 / -i.e.re ≤ W i := (L2 _).trans (LW i hi)
          refine le_trans ?_ h6
          gcongr
          exact (D i hi).2.1.trans (by norm_num)
        refine h4.trans ?_
        calc _ ≤ W i * (C * W i ^ n * Real.sqrt i.h) := mul_le_mul h5 h3 (abs_nonneg _) (by linarith)
          _ = C * W i ^ (n + 1) * Real.sqrt i.h := by ring
          _ ≤ _ := by gcongr; linarith
  obtain ⟨Ca, na, hCa, ha⟩ := (mu _ _ _ _ na1 nr).bound hw hh
  have sAb : ∀ i ∈ S, sA i.x i.m i.K i.k ≤ Ca * W i ^ na * i.h := fun i hi => by
    have h1 := ha i hi
    rw [← ofReal_mul, norm_real, Real.norm_eq_abs] at h1
    rw [ar i hi, aa]
    calc _ = a1 i * r i * i.h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (h0 i hi).le
  have nsA : Nr S BulkPt.h W (fun i => (sA i.x i.m i.K i.k : ℂ)) fun _ => 0 :=
    congr (mu _ _ _ _ (mu _ _ _ _ nh na1) nr) (fun i hi => by rw [ar i hi, aa]; push_cast; ring) (fun i _ => by ring)
  have npow : Nr S BulkPt.h W (fun i => (sA i.x i.m i.K i.k : ℂ) ^ (-i.e)) fun i => (i.b x : ℂ) ^ (-i.e) := by
    obtain ⟨Cb, nb, hCb, hb⟩ := na1.bound hw hh
    have h1 : Nr S BulkPt.h W (fun i => (i.b x : ℂ) ^ (-i.e)) fun i => (i.b x : ℂ) ^ (-i.e) := by
      refine Nr.same (C := 1 + Cb) (n := nb) (by positivity) hw fun i hi => ?_
      have hp := a0p i hi
      have w1 : 1 ≤ W i ^ nb := one_le_pow₀ (hw i hi)
      have h2 : i.b x ≤ Cb * W i ^ nb := by
        have h3 := hb i hi
        rw [norm_real, Real.norm_eq_abs] at h3
        have h4 : 0 < a1 i := (mul_pos_iff_of_pos_left (h0 i hi)).1 (aa i ▸ hp)
        rw [aa]
        exact (mul_le_of_le_one_left h4.le (hh i hi)).trans ((le_abs_self _).trans h3)
      rw [norm_cpow_eq_rpow_re_of_pos hp, neg_re]
      obtain ⟨d0, d1⟩ := dp i hi
      have h5 : i.b x ^ (-i.e.re) ≤ 1 + i.b x := by
        rcases le_total (i.b x) 1 with h | h
        · exact (Real.rpow_le_one hp.le h d0.le).trans (by linarith)
        · exact ((Real.rpow_le_rpow_of_exponent_le h (by linarith : -i.e.re ≤ 1)).trans_eq (Real.rpow_one _)).trans (by linarith)
      nlinarith
    have h2 := pw r rp nr
    exact congr (mu _ _ _ _ h1 h2) (fun i hi => by rw [ar i hi, ofReal_mul (i.b x) (r i), mul_cpow_ofReal_nonneg (a0p i hi).le (rp i hi).le]) (fun i _ => by ring)
  -- the constants
  have hBc := fun i hi => L3 (-i.e.re) (dp i hi).1 (dp i hi).2 i.e (by rw [neg_neg])
  have b1 : Nr S BulkPt.h W (fun i => betaIntegral (1 - i.e) (1 - i.e)) fun i => betaIntegral (1 - i.e) (1 - i.e) :=
    Nr.same (C := 1) (n := 1) zero_le_one hw fun i hi => by simpa using (hBc i hi).1.trans (LW i hi)
  have b2 : Nr S BulkPt.h W (fun i => betaIntegral (-i.e) (1 - i.e)) fun i => betaIntegral (-i.e) (1 - i.e) :=
    Nr.same (C := 1) (n := 1) zero_le_one hw fun i hi => by simpa using (hBc i hi).2.1.trans (LW i hi)
  have b3 : Nr S BulkPt.h W (fun i => Gamma i.e * Gamma (1 - i.e)) fun i => Gamma i.e * Gamma (1 - i.e) :=
    Nr.same (C := 1) (n := 1) zero_le_one hw fun i hi => by simpa using (hBc i hi).2.2.trans (LW i hi)
  have nJ : Nr S BulkPt.h W (fun i => endJ i.e (sA i.x i.m i.K i.k)) fun i =>
      betaIntegral (-i.e) (1 - i.e) + Gamma i.e * Gamma (1 - i.e) * (i.b x : ℂ) ^ (-i.e) := by
    have h1 : Nr S BulkPt.h W (fun i => endJ i.e (sA i.x i.m i.K i.k) - betaIntegral (-i.e) (1 - i.e) -
        Gamma i.e * Gamma (1 - i.e) * (sA i.x i.m i.K i.k : ℂ) ^ (-i.e)) fun _ => 0 := by
      refine ⟨3 * (Ca + Real.sqrt Ca), na + 1, by positivity, fun i hi => ⟨?_, ?_⟩⟩
      · have := hw i hi
        rw [norm_zero]; positivity
      · obtain ⟨d0, d1⟩ := dp i hi
        have h2 := endJ_regions (ε := i.e) (by linarith) (D i hi).2.1 (sAp i hi)
        have h6 : 2 + 1 / -i.e.re ≤ 3 * W i := by linarith [(L2 (-i.e.re)).trans (LW i hi), hw i hi]
        have w2 : 0 < W i := by linarith [hw i hi]
        rw [sub_zero]
        refine h2.trans ?_
        have h3 := sAb i hi
        have w1 : 1 ≤ W i ^ na := one_le_pow₀ (hw i hi)
        have w0 : 0 ≤ W i ^ na := by linarith
        have s0 := Real.sqrt_nonneg i.h
        have h4 : Real.sqrt (sA i.x i.m i.K i.k) ≤ Real.sqrt Ca * W i ^ na * Real.sqrt i.h := by
          refine (Real.sqrt_le_sqrt h3).trans ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCa]
          gcongr
          exact Real.sqrt_le_iff.2 ⟨w0, by nlinarith⟩
        have h5 : sA i.x i.m i.K i.k ≤ Ca * W i ^ na * Real.sqrt i.h := h3.trans (mul_le_mul_of_nonneg_left (hsq i hi) (by positivity))
        calc _ ≤ (3 * W i) * (Ca * W i ^ na * Real.sqrt i.h + Real.sqrt Ca * W i ^ na * Real.sqrt i.h) := mul_le_mul h6 (add_le_add h5 h4) (by have := (sAp i hi).le; positivity) (by linarith)
          _ = _ := by ring
    exact congr (ad _ _ _ _ h1 (ad _ _ _ _ b2 (mu _ _ _ _ b3 npow))) (fun i _ => by ring) (fun i _ => by ring)
  have nB : Nr S BulkPt.h W (fun i => sB i.e i.x i.m i.K i.k) fun i => sB0 i.e x i.p (i.b x) :=
    congr (mu _ _ _ _ nRi (ad _ _ _ _ (mu _ _ _ _ n1 b1) (mu _ _ _ _ (sb n0 (mu _ _ _ _ nsA n1)) nJ)))
      (fun i _ => by unfold sB; ring) (fun i _ => by unfold sB0; ring)
  have nmp := mu _ _ _ _ (pw (fun i => i.m) (fun i hi => by linarith [(F i hi).2.2.2.2.2.1]) nm) nmi
  refine congr (mu _ _ _ _ nmp nB) (fun i hi => ?_) (fun i _ => by ring)
  have m0 : (i.m : ℂ) ≠ 0 := by exact_mod_cast (by linarith [(F i hi).2.2.2.2.2.1] : 0 < i.m).ne'
  rw [cpow_sub _ _ m0, cpow_one, div_eq_mul_inv]

end DISFact.NonVac
