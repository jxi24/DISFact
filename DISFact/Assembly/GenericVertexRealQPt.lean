import DISFact.Assembly.GenericVertexRealQBulk

/-!
# [P5.G.r.3] Metric mode for a general density at fixed `(k⁻, k_T)`: exact integrand, limit, and uniform bounds

The bounds hold for all `(k⁻, k_T)`. They decay like `w^{-s}`, `w = 1 + |k⁻| + k_T²`, with `s = 2N₀ - 1 > 2`: this is where H3 needs `N₀ > 3/2`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M : ℝ}

/-- **[P5.G.r.3.d1]** The weight `1 + |k⁻| + k_T²`. -/
noncomputable def zW (z : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := 1 + |z.1| + ‖z.2‖ ^ 2

/-- **[P5.G.r.3.1]** Bounds of the weight. -/
theorem zW_ge (z : ℝ × EuclideanSpace ℝ (Fin 2)) : 1 ≤ zW z ∧ |z.1| ≤ zW z ∧ ‖z.2‖ ^ 2 ≤ zW z := by
  have a := abs_nonneg z.1
  have b := sq_nonneg ‖z.2‖
  unfold zW
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **[P5.G.r.3.d2]** The metric integrand [P5.V.1.X9.d22] for a general density. -/
noncomputable def genI (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x q : ℝ) (A ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (K : ℝ) : ℂ :=
  if 0 < K then G (x + K) z.1 z.2 * (metS ε (2 * K * (z.1 + q) - ‖z.2‖ ^ 2) * metY x q A ε K (z.1 + q) (2 * K * (z.1 + q) - ‖z.2‖ ^ 2))
    else 0

/-- **[P5.G.r.3.d3]** The factor of the endpoint scale at plus fraction `ξ`. -/
noncomputable def genA (x : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : ℝ := x * (‖z.2‖ ^ 2 - 2 * ξ * z.1) / (2 * ξ ^ 2)

/-- **[P5.G.r.3.d4]** The limit integrand at plus fraction `ξ`, without the weight `(ξ - x)^{-1-ε}`. -/
noncomputable def genPhi (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (x h : ℝ) (ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) : ℂ :=
  G ξ z.1 z.2 * sB0 ε x ξ (h * genA x z ξ)

/-- **[P5.G.r.3.2] The uniform decay of H3 as one power of the weight:** `w |G| ≤ C w^{-s}` with `s = 2N₀ - 1 > 2`. -/
theorem GenDens.dec (hG : GenDens G α M) : ∃ s : ℝ, 2 < s ∧ ∀ x : ℝ, 0 < x → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), x / 2 ≤ ξ →
    zW z * ‖G ξ z.1 z.2‖ ≤ C * zW z ^ (-s) := by
  obtain ⟨η, N, -, e2, e3, -, C₀, H⟩ := hG.decay
  refine ⟨2 * N - 1, by linarith, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + 2 / x := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ((x / 2) ^ (1 - η)) ^ 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have κ0 : 0 < κ := by rw [hκ]; positivity
  refine ⟨|C₀| * c ^ (2 * N) / κ, by positivity, fun ξ z hξ => ?_⟩
  obtain ⟨w1, -, -⟩ := zW_ge z
  have w0 : 0 < zW z := by linarith
  have h := H ξ z.1 z.2 (by linarith)
  obtain ⟨y, hy⟩ : ∃ y, y = |2 * ξ * z.1 - ‖z.2‖ ^ 2| + ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  rw [← hy] at h
  have T0 := sq_nonneg ‖z.2‖
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have hw : zW z ≤ c * (1 + y) := by
    have h1 : x * |z.1| ≤ y := by
      have h2 : |2 * ξ * z.1| ≤ y := by
        have := abs_add_le (2 * ξ * z.1 - ‖z.2‖ ^ 2) (‖z.2‖ ^ 2)
        rwa [sub_add_cancel, abs_of_nonneg T0, ← hy] at this
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ξ)] at h2
      exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans h2
    have h3 : |z.1| ≤ 2 / x * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hx]; linarith
    have h4 : ‖z.2‖ ^ 2 ≤ y := by rw [hy]; linarith [abs_nonneg (2 * ξ * z.1 - ‖z.2‖ ^ 2)]
    have h5 : 0 ≤ 2 / x := by positivity
    unfold zW; rw [hc]; nlinarith
  have e4 : ((1 + y) ^ (-N)) ^ 2 ≤ c ^ (2 * N) * zW z ^ (-(2 * N)) := by
    have h6 : ((1 + y) ^ (-N)) ^ 2 = (1 + y) ^ (-(2 * N)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
    have h7 : zW z / c ≤ 1 + y := by rw [div_le_iff₀ c0]; linarith
    rw [h6]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h7 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow w0.le c0.le, Real.rpow_neg c0.le, div_inv_eq_mul, mul_comm]
  have e5 : κ ≤ (ξ ^ (1 - η)) ^ 2 := by
    rw [hκ]
    exact pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) hξ (by linarith)) 2
  have e6 : κ * ‖G ξ z.1 z.2‖ ≤ |C₀| * (c ^ (2 * N) * zW z ^ (-(2 * N))) :=
    (mul_le_mul_of_nonneg_right e5 (norm_nonneg _)).trans (h.trans (mul_le_mul (le_abs_self _) e4 (by positivity) (abs_nonneg _)))
  have e7 : zW z ^ (-(2 * N - 1)) = zW z * zW z ^ (-(2 * N)) := by
    rw [show -(2 * N - 1) = 1 + -(2 * N) by ring, Real.rpow_add w0, Real.rpow_one]
  rw [e7, div_mul_eq_mul_div, le_div_iff₀ κ0]
  calc _ = zW z * (κ * ‖G ξ z.1 z.2‖) := by ring
    _ ≤ zW z * (|C₀| * (c ^ (2 * N) * zW z ^ (-(2 * N)))) := mul_le_mul_of_nonneg_left e6 w0.le
    _ = _ := by ring

/-- **[P5.G.r.3.3]** The metric integrand in scaled variables, where it is not zero. -/
theorem genI_val (hG : GenDens G α M) {x q h m K k δ : ℝ} (A : ℂ) {ε : ℂ} {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ)
    (hδ : 0 < δ) (hx : 0 < x) (hx1 : x ≤ 1) (hq : 0 < q) (qh : q * h = 1) (hm : m = 1 + h * z.1) (hk : k = m * K - h * ‖z.2‖ ^ 2 / 2)
    (hK : 0 < K) (k0 : 0 < k) (hne : G (x + K) z.1 z.2 ≠ 0) :
    0 < m ∧ x + K < 1 ∧ 0 < ‖z.2‖ ^ 2 - 2 * (x + K) * z.1 ∧ (∀ E, 2 + 1 / x ≤ E → ‖sB ε x m K k‖ ≤ 60 * E ^ 4 * (1 / δ + 2)) ∧
      genI G x q A ε z K = metC0 A ε q * ((k : ℂ) ^ (-ε - 1) * (G (x + K) z.1 z.2 * sB ε x m K k)) := by
  have h0 : 0 < h := (mul_pos_iff_of_pos_left hq).1 (by rw [qh]; exact one_pos)
  have T0 := sq_nonneg ‖z.2‖
  have hT := mul_nonneg h0.le T0
  have K1 : x + K < 1 := by by_contra hc; exact hne (hG.edge _ _ _ (not_lt.1 hc))
  have V0 : 0 < ‖z.2‖ ^ 2 - 2 * (x + K) * z.1 := by
    by_contra hc; exact hne (hG.space _ _ _ (by linarith) (by linarith))
  have m0 : 0 < m := (mul_pos_iff_of_pos_right hK).1 (by linarith)
  have cx : x < 2 * x + K - x * m := by
    have h1 : x * (h * z.1) < K := by
      have a1 : 0 < h * (‖z.2‖ ^ 2 - 2 * (x + K) * z.1) := mul_pos h0 V0
      rw [hm] at hk
      nlinarith
    rw [hm]; linarith
  have R0 : 0 ≤ (x * m - K) ^ 2 + 4 * x * k := by positivity
  have hA : sR x m K k < 2 * x + K - x * m := by
    unfold sR
    rw [Real.sqrt_lt' (by linarith)]
    have e : (2 * x + K - x * m) ^ 2 - ((x * m - K) ^ 2 + 4 * x * k) = 2 * x * (h * (‖z.2‖ ^ 2 - 2 * (x + K) * z.1)) := by rw [hk, hm]; ring
    have : 0 < 2 * x * (h * (‖z.2‖ ^ 2 - 2 * (x + K) * z.1)) := by positivity
    linarith
  have crude := fun E hE => sB_crude (E := E) hε hεδ hδ hx hx1 m0 (by linarith : K ≤ 1) k0 (by linarith) hE hA
  obtain ⟨p2, p3, -, -⟩ := crude _ le_rfl
  refine ⟨m0, K1, V0, fun E hE => (crude E hE).2.2.2, ?_⟩
  have hM : z.1 + q = q * m := by rw [hm, mul_add, ← mul_assoc, qh]; ring
  have e1 : 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 = 2 * q * k := by
    rw [hk, hM]; linear_combination ‖z.2‖ ^ 2 * qh
  have hs : 0 < 2 * q * k := by positivity
  unfold genI
  rw [ite_eq_left hK, e1, hM, metY_scaled A hε hq p2 p3]
  unfold metS metC0
  have q2 : ((2 * q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * q).ne'
  rw [ite_eq_left hs, ofReal_mul (2 * q) k, mul_cpow_ofReal_nonneg (by positivity) k0.le, cpow_sub (-ε) 1 q2, cpow_one]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  obtain ⟨P, hP⟩ : ∃ P, P = ((2 * q : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  rw [← hP]
  push_cast
  field_simp
  ring

/-- **[P5.G.r.3.4]** It vanishes for `s ≤ 0` and outside the support. -/
theorem genI_zero {x q h m K k : ℝ} (A ε : ℂ) {z : ℝ × EuclideanSpace ℝ (Fin 2)} (hq : 0 < q) (qh : q * h = 1) (hm : m = 1 + h * z.1)
    (hk : k = m * K - h * ‖z.2‖ ^ 2 / 2) (h0 : ¬ (0 < K ∧ 0 < k ∧ G (x + K) z.1 z.2 ≠ 0)) : genI G x q A ε z K = 0 := by
  unfold genI
  split_ifs with hK
  swap; · rfl
  by_cases hg : G (x + K) z.1 z.2 = 0
  · rw [hg, zero_mul]
  have k0 : ¬ 0 < k := fun h => h0 ⟨hK, h, hg⟩
  have hM : z.1 + q = q * m := by rw [hm, mul_add, ← mul_assoc, qh]; ring
  have e1 : 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 = 2 * q * k := by
    rw [hk, hM]; linear_combination ‖z.2‖ ^ 2 * qh
  rw [e1, metS, ite_eq_right fun h => k0 ((mul_pos_iff_of_pos_left (by positivity)).1 h)]
  simp

/-- **[P5.G.r.3.5] The metric mode is bounded uniformly in `(k⁻, k_T)`** by `w^{-s} (1 + k_T^{2(δ-1)})`. The case `K⁻ ≪ q⁻` is the region
`|k²| ~ Q²`, `k⁺ → 1`; there the extra factor `w` of the density pays for `1/K⁻`. -/
theorem genI_crude (hG : GenDens G α M) {x δ s Cd : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hCd : 0 ≤ Cd)
    (hdec : ∀ (ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), x / 2 ≤ ξ → zW z * ‖G ξ z.1 z.2‖ ≤ Cd * zW z ^ (-s)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x' q : ℝ) (A ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), x / 2 ≤ x' → x' ≤ 1 → 1 ≤ q → ‖ε‖ ≤ 1 / 4 → ε.re = -δ → 0 < ‖z.2‖ ^ 2 →
      ‖∫ K, genI G x' q A ε z K‖ ≤ ‖A‖ * (2 * q) ^ δ * C * (zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1))) := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = 60 * (2 + 2 / x) ^ 4 * (1 / δ + 2) := ⟨_, rfl⟩
  have Cb0 : 0 ≤ Cb := by rw [hCb]; positivity
  refine ⟨2 * Cd * Cb * 4 * (1 / δ), by positivity, fun x' q A ε z hx' hx1' hq hε hεδ hT => ?_⟩
  have q0 : 0 < q := by linarith
  have x0 : 0 < x' := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = q⁻¹ := ⟨_, rfl⟩
  have h0 : 0 < h := hh ▸ inv_pos.2 q0
  have qh : q * h = 1 := by rw [hh]; exact mul_inv_cancel₀ q0.ne'
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + h * z.1 := ⟨_, rfl⟩
  obtain ⟨T, hTe⟩ : ∃ T, T = ‖z.2‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨w1, w2, w3⟩ := zW_ge z
  obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
  rw [← hw] at w1 w2 w3
  have w0 : 0 < w := by linarith
  have ws : 0 < w ^ (-s) := Real.rpow_pos_of_pos w0 _
  rw [← hTe] at hT
  rw [← hw, ← hTe]
  have Tp : 0 < T ^ (δ - 1) := Real.rpow_pos_of_pos hT _
  have rhs0 : 0 ≤ ‖A‖ * (2 * q) ^ δ * (2 * Cd * Cb * 4 * (1 / δ)) * (w ^ (-s) * (1 + T ^ (δ - 1))) := by positivity
  by_cases hgood : 0 < m ∧ h * T / 2 < m
  swap
  · have : ∀ K, genI G x' q A ε z K = 0 := fun K => by
      refine genI_zero A ε q0 qh hm (k := m * K - h * ‖z.2‖ ^ 2 / 2) rfl fun ⟨a1, a2, a3⟩ => hgood ?_
      obtain ⟨b1, b2, -⟩ := genI_val hG A hε hεδ hδ x0 hx1' q0 qh hm rfl a1 a2 a3
      refine ⟨b1, ?_⟩
      rw [hTe]; nlinarith
    simp only [this, integral_zero, norm_zero]; exact rhs0
  obtain ⟨m0, hTm⟩ := hgood
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = h * T / 2 / m := ⟨_, rfl⟩
  have K00 : 0 < K0 := by rw [hK0]; positivity
  have K01 : K0 ≤ 1 := by rw [hK0, div_le_one m0]; exact hTm.le
  obtain ⟨i1, i2⟩ := integral_edge_pow (s := 1 - δ) K01 (by linarith)
  have mb : m ^ (δ - 1) ≤ 4 * w * (1 + T ^ (δ - 1)) := by
    rcases le_or_gt (1 / 2) m with h1 | h1
    · have : m ^ (δ - 1) ≤ 2 := by
        calc _ ≤ (1 / 2 : ℝ) ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 (by linarith)
          _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 2 := by rw [Real.rpow_neg_one]; norm_num
      nlinarith [mul_pos w0 Tp]
    · have h2 : q ≤ 2 * w := by
        have a1 : 1 / 2 < h * |z.1| := by
          have : -(h * z.1) ≤ |h * z.1| := neg_le_abs _
          rw [abs_mul, abs_of_pos h0] at this; linarith
        have a2 : q * (1 / 2) < q * (h * |z.1|) := mul_lt_mul_of_pos_left a1 q0
        rw [← mul_assoc, qh, one_mul] at a2; linarith
      have h3 : (h / 2) ^ (δ - 1) ≤ 2 * q := by
        have : h ≤ 1 := by nlinarith
        calc _ ≤ (h / 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
          _ = 2 * q := by rw [Real.rpow_neg_one, hh]; field_simp
      calc m ^ (δ - 1) ≤ (h / 2 * T) ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = (h / 2) ^ (δ - 1) * T ^ (δ - 1) := Real.mul_rpow (by positivity) hT.le
        _ ≤ 4 * w * T ^ (δ - 1) := mul_le_mul_of_nonneg_right (by linarith) Tp.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpt : ∀ K, ‖genI G x' q A ε z K‖ ≤ ‖A‖ * 2 * (2 * q) ^ δ * (Cd * w ^ (-s) / w * Cb * m ^ (δ - 1)) *
      (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K := fun K => by
    have r0 : 0 ≤ ‖A‖ * 2 * (2 * q) ^ δ * (Cd * w ^ (-s) / w * Cb * m ^ (δ - 1)) * (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K :=
      mul_nonneg (by positivity) (indicator_nonneg (fun (t : ℝ) (ht : t ∈ Ioo K0 1) => Real.rpow_nonneg (sub_pos.2 ht.1).le _) _)
    by_cases hc : 0 < K ∧ 0 < m * K - h * ‖z.2‖ ^ 2 / 2 ∧ G (x' + K) z.1 z.2 ≠ 0
    swap; · rw [genI_zero A ε q0 qh hm rfl hc, norm_zero]; exact r0
    obtain ⟨a1, a2, a3⟩ := hc
    obtain ⟨-, b2, -, b4, b5⟩ := genI_val hG A hε hεδ hδ x0 hx1' q0 qh hm rfl a1 a2 a3
    have ek : m * K - h * ‖z.2‖ ^ 2 / 2 = m * (K - K0) := by rw [hK0, ← hTe]; field_simp
    have hKK : 0 < K - K0 := (mul_pos_iff_of_pos_left m0).1 (ek ▸ a2)
    have b6 := b4 (2 + 2 / x) (by
      have : 1 / x' ≤ 2 / x := by rw [div_le_div_iff₀ x0 hx]; linarith
      linarith)
    rw [← hCb] at b6
    have b7 : ‖G (x' + K) z.1 z.2‖ ≤ Cd * w ^ (-s) / w := by
      rw [le_div_iff₀ w0, hw, mul_comm]; exact hdec _ z (by linarith)
    rw [b5, indicator_of_mem (show K ∈ Ioo K0 1 from ⟨by linarith, by linarith⟩), norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos a2, ek,
      Real.mul_rpow m0.le hKK.le]
    simp only [sub_re, neg_re, hεδ, neg_neg, one_re, neg_sub]
    rw [ek] at b6
    have c1 := metC0_le A q0 hδ1 hε hεδ
    have k1 : 0 ≤ (K - K0) ^ (δ - 1) := Real.rpow_nonneg hKK.le _
    calc _ ≤ ‖A‖ * 2 * (2 * q) ^ δ * (m ^ (δ - 1) * (K - K0) ^ (δ - 1) * (Cd * w ^ (-s) / w * Cb)) := by gcongr
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (i1.const_mul _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, i2, show 1 - (1 - δ) = δ by ring]
  have h1 : (1 - K0) ^ δ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hδ.le
  have h3 : 0 ≤ (1 - K0) ^ δ := Real.rpow_nonneg (by linarith) _
  calc _ ≤ ‖A‖ * 2 * (2 * q) ^ δ * (Cd * w ^ (-s) / w * Cb * (4 * w * (1 + T ^ (δ - 1)))) * (1 / δ) := by gcongr
    _ = _ := by field_simp

/-- **[P5.G.r.3.6]** The limit integrand is bounded by `w^{-s}`, uniformly in `0 < h ≤ 1`. -/
theorem genPhi_bound (hG : GenDens G α M) {x δ s Cd : ℝ} (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hCd : 0 ≤ Cd)
    (hdec : ∀ (ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), x / 2 ≤ ξ → zW z * ‖G ξ z.1 z.2‖ ≤ Cd * zW z ^ (-s)) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h : ℝ) (ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (ξ : ℝ), 0 < h → h ≤ 1 → ‖ε‖ ≤ 1 / 4 → ε.re = -δ → x / 2 ≤ ξ →
      ‖genPhi G x h ε z ξ‖ ≤ C * zW z ^ (-s) := by
  obtain ⟨B, hB, hBc⟩ := line_const hδ hδ1
  obtain ⟨c, hc⟩ : ∃ c, c = 2 / x * (4 * B + 2 * (B + B * (1 + 4 / x))) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨2 * c * Cd, by positivity, fun h ε z ξ h0 h1 hε hεδ hξ => ?_⟩
  obtain ⟨w1, w2, w3⟩ := zW_ge z
  have hd := hdec ξ z hξ
  obtain ⟨w, hw⟩ : ∃ w, w = zW z := ⟨_, rfl⟩
  rw [← hw] at w1 w2 w3 hd ⊢
  have w0 : 0 < w := by linarith
  have ws : 0 < w ^ (-s) := Real.rpow_pos_of_pos w0 _
  have ξ0 : 0 < ξ := by linarith
  unfold genPhi
  by_cases hne : G ξ z.1 z.2 = 0
  · rw [hne, zero_mul, norm_zero]; positivity
  have ξ1 : ξ < 1 := by by_contra hc; exact hne (hG.edge _ _ _ (not_lt.1 hc))
  have V0 : 0 < ‖z.2‖ ^ 2 - 2 * ξ * z.1 := by by_contra hc; exact hne (hG.space _ _ _ ξ0 (by linarith))
  have a0 : 0 < genA x z ξ := by unfold genA; positivity
  have a1 : genA x z ξ ≤ 4 / x * (2 * w) := by
    unfold genA
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx]
    have p1 : ‖z.2‖ ^ 2 - 2 * ξ * z.1 ≤ 4 * w := by
      have : -(ξ * z.1) ≤ w := by
        have := neg_le_abs (ξ * z.1)
        rw [abs_mul, abs_of_pos ξ0] at this
        nlinarith [abs_nonneg z.1]
      linarith
    have p2 : x ^ 2 ≤ 4 * ξ ^ 2 := by nlinarith
    calc _ = x ^ 2 * (‖z.2‖ ^ 2 - 2 * ξ * z.1) := by ring
      _ ≤ 4 * ξ ^ 2 * (4 * w) := mul_le_mul p2 p1 V0.le (by positivity)
      _ = _ := by ring
  have hpow : ‖((h * genA x z ξ : ℝ) : ℂ) ^ (-ε)‖ ≤ 2 * (1 + 4 / x) * w := by
    have b0 : 0 < h * genA x z ξ := by positivity
    have b1 : h * genA x z ξ ≤ genA x z ξ := mul_le_of_le_one_left a0.le h1
    rw [norm_cpow_eq_rpow_re_of_pos b0, neg_re, hεδ, neg_neg]
    have : (h * genA x z ξ) ^ δ ≤ 1 + h * genA x z ξ := by
      rcases le_total (h * genA x z ξ) 1 with h' | h'
      · exact (Real.rpow_le_one b0.le h' hδ.le).trans (by linarith)
      · exact ((Real.rpow_le_rpow_of_exponent_le h' (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _)).trans (by linarith)
    refine this.trans ?_
    have : 0 ≤ 4 / x := by positivity
    nlinarith
  obtain ⟨b1, b2, b3⟩ := hBc ε hεδ
  have key : ‖sB0 ε x ξ (h * genA x z ξ)‖ ≤ 2 * c * w := by
    unfold sB0
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ξ0.le]
    have i1 : ξ⁻¹ ≤ 2 / x := by rw [inv_le_comm₀ ξ0 (by positivity), inv_div]; exact hξ
    have c1 : ‖2 * (1 + ε) * (x : ℂ) - 2 * ε * (ξ : ℂ)‖ ≤ 4 := by
      refine (norm_sub_le _ _).trans ?_
      have e1 : ‖(1 + ε : ℂ)‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      simp only [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg ξ0.le, Complex.norm_ofNat]
      nlinarith [norm_nonneg ε, norm_nonneg (1 + ε)]
    have c2 : ‖betaIntegral (-ε) (1 - ε) + Gamma ε * Gamma (1 - ε) * ((h * genA x z ξ : ℝ) : ℂ) ^ (-ε)‖ ≤ B + B * (2 * (1 + 4 / x) * w) := by
      refine (norm_add_le _ _).trans (add_le_add b2 ?_)
      rw [norm_mul]; exact mul_le_mul b3 hpow (norm_nonneg _) hB
    have c3 : ‖(2 * x : ℂ)‖ ≤ 2 := by rw [norm_mul, norm_real, Real.norm_of_nonneg hx.le, Complex.norm_ofNat]; linarith
    have t : ‖(2 * (1 + ε) * (x : ℂ) - 2 * ε * (ξ : ℂ)) * betaIntegral (1 - ε) (1 - ε) - 2 * x * (betaIntegral (-ε) (1 - ε) +
        Gamma ε * Gamma (1 - ε) * ((h * genA x z ξ : ℝ) : ℂ) ^ (-ε))‖ ≤ 4 * B + 2 * (B + B * (2 * (1 + 4 / x) * w)) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul c1 b1 (norm_nonneg _) (by norm_num)
      · rw [norm_mul]; exact mul_le_mul c3 c2 (norm_nonneg _) (by norm_num)
    have q1 : 4 * B + 2 * (B + B * (2 * (1 + 4 / x) * w)) ≤ 2 * w * (4 * B + 2 * (B + B * (1 + 4 / x))) := by nlinarith [mul_le_mul_of_nonneg_left w1 hB]
    calc _ ≤ 2 / x * (2 * w * (4 * B + 2 * (B + B * (1 + 4 / x)))) := mul_le_mul i1 (t.trans q1) (norm_nonneg _) (by positivity)
      _ = _ := by rw [hc]; ring
  rw [norm_mul]
  calc _ ≤ ‖G ξ z.1 z.2‖ * (2 * c * w) := mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = 2 * c * (w * ‖G ξ z.1 z.2‖) := by ring
    _ ≤ 2 * c * (Cd * w ^ (-s)) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end DISFact.NonVac
