import DISFact.Assembly.GenericVertexRealQMet

/-!
# [P5.G.r.6] The momenta mode of the real vertex cut at large `Q` for a general target density

The numerator is `O(q² K⁺)`. For `k⁻ > 0`, `k² < 0` the virtuality `S²` of the struck line can be small also away from `y = 1`; after the rotation
[P5.V.1.X9.24] its inverse is integrable uniformly ([P5.G.r.6.3]). The mode is `O(q⁻ (q⁻)^{δ-1})` times its coefficient, which is `O(Q^{-2})`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {α M : ℝ}

set_option maxHeartbeats 800000 in
/-- **[P5.G.r.6.1] The numerator of the momenta mode is `O(q² K⁺)`** (analogue of [P5.V.1.X11.25] with bound `L ≥ q⁻` of the minus momenta). -/
theorem mom_num_gen {x q c v K M s L : ℝ} (B : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hx : 0 < x) (hx1 : x ≤ 1) (hq : 1 ≤ q) (hK : 0 < K) (hK1 : K ≤ 1)
    (c0 : 0 ≤ c) (hc : c ≤ K) (v0 : 0 ≤ v) (hv : v ≤ L) (M0 : 0 ≤ M) (hM : M ≤ L) (hL : q ≤ L) (s0 : 0 ≤ s) (hs : s ≤ 2 * K * M) :
    ‖realNum 1 (1 / 2) x q 0 B ε (c, (v, (K, (M, s))))‖ ≤ ‖B‖ * (40 * L ^ 2 * K) := by
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = c / K := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = s / (2 * K) := ⟨_, rfl⟩
  have ec : c = K * c1 := by rw [hc1]; field_simp
  have es : s = 2 * K * s1 := by rw [hs1]; field_simp
  have c10 : 0 ≤ c1 := by rw [hc1]; positivity
  have c11 : c1 ≤ 1 := by rw [hc1, div_le_one hK]; exact hc
  have s10 : 0 ≤ s1 := by rw [hs1]; positivity
  have s11 : s1 ≤ L := by rw [hs1, div_le_iff₀ (by positivity)]; nlinarith
  have q0 : 0 < q := by linarith
  have t : ∀ {a b A B' : ℝ}, 0 ≤ A → |a| ≤ A → |b| ≤ B' → |a * b| ≤ A * B' := fun h0 h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) h0
  have ab : ∀ {a A : ℝ}, 0 ≤ a → a ≤ A → |a| ≤ A := fun h1 h2 => by rwa [abs_of_nonneg h1]
  have L0 : 0 < L := by linarith
  have q2 : L ≤ L ^ 2 := by nlinarith
  have xv : x * v ≤ L := by nlinarith
  have qc : q * c ≤ L := by nlinarith
  have hD : |x * v - q * c| ≤ L := abs_le.2 ⟨by linarith [mul_nonneg hx.le v0], by linarith [mul_nonneg q0.le c0]⟩
  have hvq : |v - q| ≤ L := abs_le.2 ⟨by linarith, by linarith⟩
  have hcx : |c + x| ≤ 2 := ab (by linarith) (by linarith)
  have hP : |v - q + (c + x) / 2| ≤ 2 * L := abs_le.2 ⟨by linarith, by linarith⟩
  have hks : |K * s1 - K * q + x * M| ≤ 2 * L := by
    have h1 : K * s1 ≤ L := by nlinarith
    have h2 : K * q ≤ L := by nlinarith
    have h3 : x * M ≤ L := by nlinarith
    exact abs_le.2 ⟨by linarith [mul_nonneg hK.le s10, mul_nonneg hx.le M0], by linarith [mul_nonneg hK.le q0.le]⟩
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = -((x * v - q * c) / 4) - M * v * c1 / 2 - M * (c1 * (c + x)) / 4 + (v + c / 2) * (v - q) / 2 + s1 * (c + x) / 4 +
    (s1 - q) * v / 2 := ⟨_, rfl⟩
  obtain ⟨e2, he2⟩ : ∃ e2, e2 = (x * v - q * c) / 4 + M * (v - q + (c + x) / 2) * c1 / 2 - (v - q + (c + x) / 2) * v / 2 -
    (K * s1 - K * q + x * M) * c1 / 4 - s1 * (v - q) / 2 := ⟨_, rfl⟩
  have key : realNum 1 (1 / 2) x q 0 B ε (c, (v, (K, (M, s)))) = B * ((K : ℂ) * (e1 + ε * e2)) := by
    unfold realNum
    simp only [Fin.sum_univ_six, realCoef, realN, lkD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [he1, he2, ec, es]
    push_cast
    ring
  have b1 : |e1| ≤ 8 * L ^ 2 := by
    have a2 := t (B' := 1) (by positivity) (t (B' := L) L0.le (ab M0 hM) (ab v0 hv)) (ab c10 c11)
    have a3 := t (B' := 1 * 2) L0.le (ab M0 hM) (t zero_le_one (ab c10 c11) hcx)
    have a4 := t (A := 2 * L) (B' := L) (by positivity) (ab (by linarith) (by linarith : v + c / 2 ≤ 2 * L)) hvq
    have a5 := t (B' := 2) L0.le (ab s10 s11) hcx
    have a6 := t (A := L) (B' := L) L0.le (abs_le.2 ⟨by linarith, by linarith⟩ : |s1 - q| ≤ L) (ab v0 hv)
    rw [abs_le] at hD a2 a3 a4 a5 a6 ⊢
    rw [he1]
    constructor <;> linarith [hD.1, hD.2]
  have b2 : |e2| ≤ 8 * L ^ 2 := by
    have a2 := t (B' := 1) (by positivity) (t (B' := 2 * L) L0.le (ab M0 hM) hP) (ab c10 c11)
    have a3 := t (B' := L) (by positivity) hP (ab v0 hv)
    have a4 := t (B' := 1) (by positivity) hks (ab c10 c11)
    have a5 := t (B' := L) L0.le (ab s10 s11) hvq
    rw [abs_le] at hD a2 a3 a4 a5 ⊢
    rw [he2]
    constructor <;> linarith [hD.1, hD.2]
  rw [key, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hK.le]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h3 : ‖(e1 : ℂ) + ε * e2‖ ≤ 8 * L ^ 2 + 1 / 4 * (8 * L ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_real]; exact b1
    · rw [norm_mul, norm_real]; exact mul_le_mul hε b2 (norm_nonneg _) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left h3 hK.le, mul_pos hK (by positivity : 0 < L ^ 2)]

/-- **[P5.G.r.6.2]** The integral over `K⁺` at fixed `(k⁻, k_T)` of a function bounded by density times `k^{δ-1}`, `k = s/(2q⁻)`. The proof is the one of
[P5.G.r.3.5]. -/
theorem crudeK (hG : GenDens G α M) {x δ s Cd : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hCd : 0 ≤ Cd)
    (hdec : ∀ (ξ : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin 2)), x / 2 ≤ ξ → zW z * ‖G ξ z.1 z.2‖ ≤ Cd * zW z ^ (-s)) (J : ℝ → ℂ)
    {x' q N : ℝ} (z : ℝ × EuclideanSpace ℝ (Fin 2)) (hx' : x / 2 ≤ x') (hx1' : x' ≤ 1) (hq : 1 ≤ q) (hT : 0 < ‖z.2‖ ^ 2) (hN : 0 ≤ N)
    (hJ0 : ∀ K, ¬ (0 < K ∧ 0 < (1 + q⁻¹ * z.1) * K - q⁻¹ * ‖z.2‖ ^ 2 / 2 ∧ G (x' + K) z.1 z.2 ≠ 0) → J K = 0)
    (hJ : ∀ K, 0 < K → 0 < (1 + q⁻¹ * z.1) * K - q⁻¹ * ‖z.2‖ ^ 2 / 2 → G (x' + K) z.1 z.2 ≠ 0 →
      ‖J K‖ ≤ N * (‖G (x' + K) z.1 z.2‖ * ((1 + q⁻¹ * z.1) * K - q⁻¹ * ‖z.2‖ ^ 2 / 2) ^ (δ - 1))) :
    ‖∫ K, J K‖ ≤ N * (Cd * 4 * (1 / δ)) * (zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1))) := by
  have hε : ‖((-δ : ℝ) : ℂ)‖ ≤ 1 / 4 := by rw [norm_real, norm_neg, Real.norm_of_nonneg hδ.le]; exact hδ1
  have hεδ : ((-δ : ℝ) : ℂ).re = -δ := ofReal_re _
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
  rw [← hh] at hJ0 hJ
  rw [← hTe] at hT
  rw [← hw, ← hTe]
  have Tp : 0 < T ^ (δ - 1) := Real.rpow_pos_of_pos hT _
  have rhs0 : 0 ≤ N * (Cd * 4 * (1 / δ)) * (w ^ (-s) * (1 + T ^ (δ - 1))) := by positivity
  by_cases hgood : 0 < m ∧ h * T / 2 < m
  swap
  · have : ∀ K, J K = 0 := fun K => by
      refine hJ0 K fun ⟨a1, a2, a3⟩ => hgood ?_
      obtain ⟨b1, b2, -⟩ := genI_val hG 0 hε hεδ hδ x0 hx1' q0 qh hm rfl a1 (by rw [hm]; exact a2) a3
      refine ⟨b1, ?_⟩
      rw [hTe]; rw [← hm] at a2; nlinarith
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
  have hpt : ∀ K, ‖J K‖ ≤ N * (Cd * w ^ (-s) / w * m ^ (δ - 1)) *
      (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K := fun K => by
    have r0 : 0 ≤ N * (Cd * w ^ (-s) / w * m ^ (δ - 1)) * (Ioo K0 1).indicator (fun t => (t - K0) ^ (-(1 - δ))) K :=
      mul_nonneg (by positivity) (indicator_nonneg (fun (t : ℝ) (ht : t ∈ Ioo K0 1) => Real.rpow_nonneg (sub_pos.2 ht.1).le _) _)
    by_cases hc : 0 < K ∧ 0 < m * K - h * ‖z.2‖ ^ 2 / 2 ∧ G (x' + K) z.1 z.2 ≠ 0
    swap; · rw [hJ0 K (by rw [← hm]; exact hc), norm_zero]; exact r0
    obtain ⟨a1, a2, a3⟩ := hc
    obtain ⟨-, b2, -, -, -⟩ := genI_val hG 0 hε hεδ hδ x0 hx1' q0 qh hm rfl a1 a2 a3
    have b5 := hJ K a1 (by rw [← hm]; exact a2) a3
    rw [← hm] at b5
    have ek : m * K - h * ‖z.2‖ ^ 2 / 2 = m * (K - K0) := by rw [hK0, ← hTe]; field_simp
    have hKK : 0 < K - K0 := (mul_pos_iff_of_pos_left m0).1 (ek ▸ a2)
    have b7 : ‖G (x' + K) z.1 z.2‖ ≤ Cd * w ^ (-s) / w := by
      rw [le_div_iff₀ w0, hw, mul_comm]; exact hdec _ z (by linarith)
    rw [ek, Real.mul_rpow m0.le hKK.le] at b5
    rw [indicator_of_mem (show K ∈ Ioo K0 1 from ⟨by linarith, by linarith⟩), neg_sub]
    have k1 : 0 ≤ (K - K0) ^ (δ - 1) := Real.rpow_nonneg hKK.le _
    refine b5.trans ?_
    calc _ ≤ N * (Cd * w ^ (-s) / w * (m ^ (δ - 1) * (K - K0) ^ (δ - 1))) := by gcongr
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (i1.const_mul _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, i2, show 1 - (1 - δ) = δ by ring]
  have h1 : (1 - K0) ^ δ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hδ.le
  have h3 : 0 ≤ (1 - K0) ^ δ := Real.rpow_nonneg (by linarith) _
  calc _ ≤ N * (Cd * w ^ (-s) / w * (4 * w * (1 + T ^ (δ - 1)))) * (1 / δ) := by gcongr
    _ = _ := by field_simp

/-- **[P5.G.r.6.3] The inverse virtuality integrated over the directions of the gluon** is at most `4π/(δ x q)`, uniformly for `k² < 0`. -/
theorem angle_inv {x q R c δ c₁ d : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hR : 0 ≤ R) (hRc : R < c) (hcd : c₁ ^ 2 + d ^ 2 = 1) (hxq : 0 < x * q)
    (hc : x * q ≤ c) :
    let t : ℝ → ℝ → ℝ := fun y θ => c₁ * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)
    let b : ℝ → ℝ → ℝ := fun y θ => (4 * (y * (1 - y))) ^ δ * Real.sin θ ^ (2 * δ) * (c - R * t y θ)⁻¹
    (∀ y ∈ Ioo (0 : ℝ) 1, ∀ θ, c - R ≤ c - R * t y θ) ∧
    IntegrableOn (fun y => ∫ θ in Ioo (0 : ℝ) Real.pi, b y θ) (Ioo 0 1) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, IntegrableOn (b y) (Ioo 0 Real.pi)) ∧
      ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, b y θ ≤ 4 * Real.pi / (δ * (x * q)) := by
  intro t b
  have hp := Real.pi_pos
  have c0 : 0 < c := hxq.trans_le hc
  have cR : 0 < c - R := by linarith
  have ht : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ θ, t y θ ≤ 1 := fun y hy θ => by
    have hy' : 0 ≤ y * (1 - y) := mul_nonneg hy.1.le (by linarith [hy.2])
    have h1 : (1 - 2 * y) ^ 2 + (2 * Real.sqrt (y * (1 - y)) * Real.cos θ) ^ 2 ≤ 1 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hy']; nlinarith [Real.cos_sq_le_one θ]
    simp only [t]
    obtain ⟨u, hu⟩ : ∃ u, u = 1 - 2 * y := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = 2 * Real.sqrt (y * (1 - y)) * Real.cos θ := ⟨_, rfl⟩
    rw [← hu, ← hv] at h1 ⊢
    nlinarith [sq_nonneg (c₁ - u), sq_nonneg (d + v)]
  have hb1 : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ θ, c - R ≤ c - R * t y θ := fun y hy θ => by nlinarith [ht y hy θ]
  have hbb : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) Real.pi, 0 ≤ b y θ ∧ b y θ ≤ (c - R)⁻¹ := fun y hy θ hθ => by
    have h1 := Real.sin_pos_of_mem_Ioo hθ
    have h2 : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
    have h3 := hb1 y hy θ
    have h4 : 0 < c - R * t y θ := by linarith
    have h5 : (4 * (y * (1 - y))) ^ δ ≤ 1 := Real.rpow_le_one (by positivity) (by nlinarith [sq_nonneg (1 - 2 * y)]) hδ.le
    have h6 : Real.sin θ ^ (2 * δ) ≤ 1 := Real.rpow_le_one h1.le (Real.sin_le_one θ) (by positivity)
    have h7 : (c - R * t y θ)⁻¹ ≤ (c - R)⁻¹ := inv_anti₀ cR h3
    refine ⟨by simp only [b]; positivity, ?_⟩
    calc b y θ ≤ 1 * 1 * (c - R)⁻¹ := by simp only [b]; gcongr
      _ = _ := by ring
  have mb : Measurable fun w : ℝ × ℝ => b w.1 w.2 := by simp only [b, t]; fun_prop
  have i1 : ∀ y ∈ Ioo (0 : ℝ) 1, IntegrableOn (b y) (Ioo 0 Real.pi) := fun y hy =>
    Integrable.mono' (g := fun _ => (c - R)⁻¹) (integrableOn_const (by simp)) (mb.comp (f := fun θ : ℝ => (y, θ)) (by fun_prop)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => by rw [Real.norm_of_nonneg (hbb y hy θ hθ).1]; exact (hbb y hy θ hθ).2)
  have i2 : IntegrableOn (fun y => ∫ θ in Ioo (0 : ℝ) Real.pi, b y θ) (Ioo 0 1) := by
    refine Integrable.mono' (g := fun _ => (c - R)⁻¹ * Real.pi) (integrableOn_const (by simp))
      (mb.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo (0 : ℝ) Real.pi))).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) Real.pi) (f := b y) (C := (c - R)⁻¹) (by simp) fun θ hθ => by
      rw [Real.norm_of_nonneg (hbb y hy θ hθ).1]; exact (hbb y hy θ hθ).2
    refine h.trans (le_of_eq ?_)
    simp [hp.le]
  refine ⟨hb1, i2, i1, ?_⟩
  -- one angle
  let g₀ : ℝ → ℂ := fun s => ((c - R * s : ℝ) : ℂ)⁻¹
  have hg0 : ∀ s ∈ Icc (-1 : ℝ) 1, ‖g₀ s‖ ≤ (c - R)⁻¹ := fun s hs => by
    have : c - R ≤ c - R * s := by nlinarith [hs.2]
    simp only [g₀]
    rw [norm_inv, norm_real, Real.norm_of_nonneg (by linarith)]; exact inv_anti₀ cR this
  have m0 : Measurable g₀ := by simp only [g₀]; fun_prop
  have hone := integral_one_angle (ε := ((-δ : ℝ) : ℂ)) (by rw [ofReal_re]; linarith) hcd m0 (g₁ := fun _ => 0) measurable_const (C := (c - R)⁻¹) hg0
    (fun _ _ => by rw [norm_zero]; positivity)
  have e1 : ((∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, b y θ : ℝ) : ℂ) =
      sinInt ((-δ : ℝ) : ℂ) * ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-((-δ : ℝ) : ℂ)) * g₀ (1 - 2 * y) := by
    rw [← hone, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    beta_reduce
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    beta_reduce
    have h2 : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
    rw [show -((-δ : ℝ) : ℂ) = ((δ : ℝ) : ℂ) by push_cast; ring, show -2 * ((-δ : ℝ) : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← ofReal_cpow (Real.sin_pos_of_mem_Ioo hθ).le]
    simp only [b, g₀, t]
    push_cast
    ring
  have s1 : ‖sinInt ((-δ : ℝ) : ℂ)‖ ≤ Real.pi := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo (0 : ℝ) Real.pi) (C := 1)
      (f := fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ) ^ (-2 * ((-δ : ℝ) : ℂ))) (by simp) fun θ hθ => by
        have hs := Real.sin_pos_of_mem_Ioo hθ
        rw [norm_cpow_eq_rpow_re_of_pos hs]
        refine Real.rpow_le_one hs.le (Real.sin_le_one θ) ?_
        rw [show -2 * ((-δ : ℝ) : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; ring, ofReal_re]; positivity
    unfold sinInt
    refine h.trans (le_of_eq ?_)
    simp [hp.le]
  obtain ⟨k1, k2⟩ := kpow_int hδ
  have s2 : ‖∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-((-δ : ℝ) : ℂ)) * g₀ (1 - 2 * y)‖ ≤ 4 / c * (1 / δ) := by
    rw [← k2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (k1.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)
    have h1 : 0 < 1 - y := sub_pos.2 hy.2
    have h2 : 0 < y * (1 - y) := mul_pos hy.1 h1
    have h3 : c * y ≤ c - R * (1 - 2 * y) := by nlinarith [mul_pos cR h1, mul_nonneg hR hy.1.le]
    have h4 : 0 < c * y := mul_pos c0 hy.1
    have h5 : (4 * (y * (1 - y))) ^ δ ≤ 4 * y ^ δ := by
      calc _ ≤ (4 * y) ^ δ := Real.rpow_le_rpow (by positivity) (by nlinarith [hy.1]) hδ.le
        _ = 4 ^ δ * y ^ δ := Real.mul_rpow (by norm_num) hy.1.le
        _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : δ ≤ 1)).trans_eq (Real.rpow_one _))
          (Real.rpow_nonneg hy.1.le _)
    simp only [g₀]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by positivity), norm_inv, norm_real, Real.norm_of_nonneg (by linarith), Real.rpow_sub_one hy.1.ne', neg_re,
      ofReal_re, neg_neg]
    calc _ ≤ 4 * y ^ δ * (c * y)⁻¹ := mul_le_mul h5 (inv_anti₀ h4 h3) (inv_nonneg.2 (by linarith)) (by have := hy.1; positivity)
      _ = _ := by have := hy.1.ne'; field_simp
  have h := congrArg norm e1
  rw [norm_real, norm_mul] at h
  refine (Real.le_norm_self _).trans (h.le.trans ((mul_le_mul s1 s2 (norm_nonneg _) hp.le).trans ?_))
  calc _ = 4 * Real.pi / (δ * c) := by field_simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.6.4]** The momenta mode at fixed `k` and `K²`, integrated over the directions of the gluon, for a general density. -/
theorem mom_pt_gen (hG : GenDens G α M) {x x' q δ : ℝ} (B : ℂ) {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 4) (hεδ : ε.re = -δ) (hδ : 0 < δ) (hx : 0 < x)
    (hx' : x / 2 ≤ x') (hx1' : x' ≤ 1) (hq : 1 ≤ q) (p : LF.Momentum) {σ : ℝ} (hσ : 0 < σ) (hX : 0 < p.1 - x') :
    ‖∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x' q ε (p, (y, (σ, θ))) *
      polA G (realNum 1 (1 / 2) x' q 0 B ε) x' q p y σ θ‖ ≤
      ‖B‖ * q * (40 * (1 + 2 / x) ^ 2 * (4 * Real.pi * 2 / (δ * x))) * (‖G p.1 (polU x' q p σ) p.2‖ * (2 * (p.1 - x') * σ) ^ (δ - 1)) := by
  have hp := Real.pi_pos
  have q0 : 0 < q := by linarith
  have x0 : 0 < x' := by linarith
  have hδ1 : δ ≤ 1 / 4 := by
    have := (abs_le.1 ((abs_re_le_norm ε).trans hε)).1; rw [hεδ] at this; linarith
  by_cases hne : G p.1 (polU x' q p σ) p.2 = 0
  · simp only [polA, hne, zero_mul, mul_zero, integral_zero, norm_zero, le_refl]
  have h1 : p.1 < 1 := by by_contra hc; exact hne (hG.edge _ _ _ (not_lt.1 hc))
  have hV : 0 < ‖p.2‖ ^ 2 - 2 * p.1 * polU x' q p σ := by
    by_contra hc; exact hne (hG.space _ _ _ (by linarith) (by linarith))
  obtain ⟨K, hKe⟩ : ∃ K, K = p.1 - x' := ⟨_, rfl⟩
  obtain ⟨m, hMe⟩ : ∃ m, m = polU x' q p σ + q := ⟨_, rfl⟩
  obtain ⟨s, hse⟩ : ∃ s, s = 2 * (p.1 - x') * σ := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hse]; positivity
  have hK0 : 0 < K := hKe ▸ hX
  have K1 : K ≤ 1 := by linarith
  have hMs : m = (s + ‖p.2‖ ^ 2) / (2 * K) := by rw [hMe, hse, hKe]; unfold polU; rw [sub_add_cancel]
  have hM : 0 < m := by rw [hMs]; positivity
  have hKM : 2 * K * m = s + ‖p.2‖ ^ 2 := by rw [hMs]; field_simp
  have hsV : s < 2 * K * q + 2 * x' * q - 2 * x' * m := by
    have e : ‖p.2‖ ^ 2 - 2 * p.1 * polU x' q p σ = 2 * K * q + 2 * x' * q - 2 * x' * m - s := by
      rw [show polU x' q p σ = m - q by rw [hMe]; ring, show p.1 = x' + K by rw [hKe]; ring]; linear_combination -hKM
    rw [e] at hV; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = (1 + 2 / x) * q := ⟨_, rfl⟩
  have qL : q ≤ L := by rw [hL]; exact le_mul_of_one_le_left q0.le (by linarith [show 0 < 2 / x by positivity])
  have mL : m ≤ L := by
    have a1 : x' * m < q + x' * q := by nlinarith
    have a2 : 1 ≤ x' * (2 / x) := by rw [mul_div_assoc', le_div_iff₀ hx]; linarith
    have a3 : x' * m ≤ x' * L := by
      rw [hL]; nlinarith
    exact le_of_mul_le_mul_left a3 x0
  have hR : 0 < metR x' q K m s := Real.sqrt_pos.2 (by positivity)
  obtain ⟨n1, -⟩ := vmet_neg_gen (t := 1) x0 hK0 q0 hs.le (by linarith [sq_nonneg ‖p.2‖] : s ≤ 2 * K * m) hsV (by constructor <;> norm_num)
  have hcx : x' * q ≤ metC x' q K m := by unfold metC; linarith
  have hR' := hR
  rw [hKe, hMe, hse] at hR'
  obtain ⟨c, hc⟩ : ∃ c, c = (-(K * q) + x' * (‖p.2‖ ^ 2 - s) / (2 * K)) / metR x' q K m s := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x' * ‖p.2‖ * Real.sqrt s / K / metR x' q K m s := ⟨_, rfl⟩
  have key : ∀ y θ : ℝ, c ^ 2 + d ^ 2 = 1 ∧ realS x' q (polPt x' p y σ θ) =
      metR x' q K m s * (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) - metC x' q K m := fun y θ => by
    have h := vmet_point hX (y := y) hσ.le θ hR'
    dsimp only at h
    rw [← hKe] at h
    rw [show 2 * K * σ = s by rw [hse, hKe], ← hMe, ← hc, ← hd] at h
    exact ⟨h.1, h.2.1⟩
  obtain ⟨a1, a2, a3, a4⟩ := angle_inv (x := x') (q := q) hδ hδ1 hR.le n1 (key 0 0).1 (by positivity) hcx
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = ‖G p.1 (polU x' q p σ) p.2‖ * s ^ (δ - 1) * (‖B‖ * (40 * L ^ 2)) := ⟨_, rfl⟩
  have R00 : 0 ≤ R0 := by rw [hR0]; positivity
  have hpt : ∀ y ∈ Ioo (0 : ℝ) 1, ∀ θ ∈ Ioo (0 : ℝ) Real.pi, ‖polW x' q ε (p, (y, (σ, θ))) *
      polA G (realNum 1 (1 / 2) x' q 0 B ε) x' q p y σ θ‖ ≤ R0 * ((4 * (y * (1 - y))) ^ δ * Real.sin θ ^ (2 * δ) * (metC x' q K m - metR x' q K m s *
        (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)))⁻¹) := fun y hy θ hθ => by
    have hy1 : 0 < 1 - y := sub_pos.2 hy.2
    have hyy : 0 < y * (1 - y) := mul_pos hy.1 hy1
    have hsn := Real.sin_pos_of_mem_Ioo hθ
    have hSp := a1 y hy θ
    have hS0 : 0 < metC x' q K m - metR x' q K m s * (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)) := by linarith
    have hw : (Real.sqrt (2 * (p.1 - x') * σ) * Real.cos θ) ^ 2 ≤ 2 * (p.1 - x') * σ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [Real.cos_sq_le_one θ, show 0 < 2 * (p.1 - x') * σ by positivity]
    obtain ⟨c1, c2⟩ := lcm'_mem (m := ‖p.2‖) hX hy.1.le hy.2.le hw
    have hN : ‖realNum 1 (1 / 2) x' q 0 B ε (polPt x' p y σ θ)‖ ≤ ‖B‖ * (40 * L ^ 2) := by
      have e3 : polPt x' p y σ θ = ((1 - y) * K, (lcm' (p.1 - x') ‖p.2‖ y (2 * (p.1 - x') * σ) (Real.sqrt (2 * (p.1 - x') * σ) * Real.cos θ), (K, (m, s)))) := by
        rw [hMs, hKe, hse]; rfl
      rw [e3]
      refine (mom_num_gen (L := L) B hε x0 hx1' hq hK0 K1 (mul_nonneg hy1.le hK0.le) (by nlinarith [hy.1]) c1 (le_trans (c2.trans_eq ?_) mL) hM.le mL qL hs.le
        (by linarith [sq_nonneg ‖p.2‖])).trans ?_
      · rw [hMs, hKe, hse]
      · have := mul_le_mul_of_nonneg_left K1 (show 0 ≤ ‖B‖ * (40 * L ^ 2) by positivity)
        linarith
    have w1 : ‖polX x' ε p‖ = (2 * (p.1 - x')) ^ (δ - 1) := by
      unfold polX
      rw [ite_eq_left hX, norm_cpow_eq_rpow_re_of_pos (by positivity), sub_re, neg_re, hεδ, neg_neg, one_re]
    have w2 : ‖polS q ε σ‖ ≤ σ ^ (δ - 1) := by
      unfold polS
      by_cases h : σ ∈ Ioo (0 : ℝ) q
      · rw [indicator_of_mem h, norm_cpow_eq_rpow_re_of_pos hσ, sub_re, neg_re, hεδ, neg_neg, one_re]
      · rw [indicator_of_notMem h, norm_zero]; positivity
    have w3 : ‖((y * (1 - y) : ℝ) : ℂ) ^ (-ε)‖ ≤ (4 * (y * (1 - y))) ^ δ := by
      rw [norm_cpow_eq_rpow_re_of_pos hyy, neg_re, hεδ, neg_neg]
      exact Real.rpow_le_rpow hyy.le (by linarith) hδ.le
    have w4 : ‖((Real.sin θ : ℝ) : ℂ) ^ (-2 * ε)‖ = Real.sin θ ^ (2 * δ) := by
      rw [norm_cpow_eq_rpow_re_of_pos hsn]; congr 1; simp [hεδ]
    have w6 : (2 * (p.1 - x')) ^ (δ - 1) * σ ^ (δ - 1) = s ^ (δ - 1) := by rw [hse]; exact (Real.mul_rpow (by positivity) hσ.le).symm
    have w7 : ‖((realS x' q (polPt x' p y σ θ) : ℝ) : ℂ)⁻¹‖ = (metC x' q K m - metR x' q K m s *
        (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)))⁻¹ := by
      rw [norm_inv, norm_real, (key y θ).2, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hS0]
    obtain ⟨I, hI⟩ : ∃ I, I = (metC x' q K m - metR x' q K m s * (c * (1 - 2 * y) - d * (2 * Real.sqrt (y * (1 - y)) * Real.cos θ)))⁻¹ := ⟨_, rfl⟩
    have I0 : 0 ≤ I := by rw [hI]; exact (inv_pos.2 hS0).le
    rw [← hI] at w7 ⊢
    unfold polW polA
    dsimp only
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, w1, w4, w7]
    have r1 : 0 ≤ (4 * (y * (1 - y))) ^ δ := by positivity
    have r2 : 0 ≤ (2 * (p.1 - x')) ^ (δ - 1) := by positivity
    have r3 : 0 ≤ σ ^ (δ - 1) := by positivity
    have r4 : 0 ≤ Real.sin θ ^ (2 * δ) := by positivity
    calc _ ≤ (2 * (p.1 - x')) ^ (δ - 1) * ((4 * (y * (1 - y))) ^ δ * (σ ^ (δ - 1) * Real.sin θ ^ (2 * δ))) *
          (‖G p.1 (polU x' q p σ) p.2‖ * (I * (‖B‖ * (40 * L ^ 2)))) := by gcongr
      _ = ‖G p.1 (polU x' q p σ) p.2‖ * ((2 * (p.1 - x')) ^ (δ - 1) * σ ^ (δ - 1)) * (‖B‖ * (40 * L ^ 2)) *
          ((4 * (y * (1 - y))) ^ δ * Real.sin θ ^ (2 * δ) * I) := by ring
      _ = _ := by rw [w6, hR0]
  refine (norm_integral_le_of_norm_le (a2.const_mul R0) ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => ?_)).trans ?_
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((a3 y hy).const_mul R0) ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => hpt y hy θ hθ)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left a4 R00).trans ?_
    have : 4 * Real.pi / (δ * (x' * q)) ≤ 4 * Real.pi * 2 / (δ * x) / q := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 4 * Real.pi * (δ * x * q) ≤ 4 * Real.pi * (δ * (2 * x') * q) := by gcongr; linarith
      linarith
    refine (mul_le_mul_of_nonneg_left this R00).trans (le_of_eq ?_)
    rw [hR0, hL, hse]
    field_simp

set_option maxHeartbeats 1600000 in
/-- **[P5.G.r.6.5] The momenta mode of the real cut on `Re ε = -δ` for a general density** is at most its coefficient times `q⁻ (2q⁻)^{δ-1}`. -/
theorem mom_bound_gen (hG : GenDens G α M) {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x' q : ℝ) (B ε : ℂ), x / 2 ≤ x' → x' ≤ 1 → 1 ≤ q → ‖ε‖ < genExp α M / 8 → ε.re = -δ →
      ‖-((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes G (realNum 1 (1 / 2) x' q 0 B ε) x' q ε +
        realRest G (realNum 1 (1 / 2) x' q 0 B ε) x' q ε‖ ≤ C * ‖B‖ * q * (2 * q) ^ (δ - 1) := by
  obtain ⟨s, hs2, hd⟩ := hG.dec
  obtain ⟨Cd, hCd, hdec⟩ := hd x hx
  have hp := Real.pi_pos
  have idom := integrable_zW hs2 hδ (by linarith)
  have d0 : 0 ≤ ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)) := integral_nonneg fun z => by
    have : 0 ≤ zW z := by linarith [(zW_ge z).1]
    positivity
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = 40 * (1 + 2 / x) ^ 2 * (4 * Real.pi * 2 / (δ * x)) := ⟨_, rfl⟩
  have C00 : 0 ≤ C0 := by rw [hC0]; positivity
  refine ⟨C0 * (Cd * 4 * (1 / δ)) * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), zW z ^ (-s) * (1 + (‖z.2‖ ^ 2) ^ (δ - 1)), by positivity,
    fun x' q B ε hx' hx1' hq hε hεδ => ?_⟩
  have q0 : 0 < q := by linarith
  have x0 : 0 < x' := by linarith
  have hε4 : ‖ε‖ ≤ 1 / 4 := by linarith [(genExp_mem hG).2]
  have hneg : ε.re < 0 := by linarith
  obtain ⟨i1, e1⟩ := real_unsub_gen hG x0 q0 (contDiff_realNum (Pp := 1) (Pm := 1 / 2) (x := x') (qm := q) 0 B ε) hneg hε
  rw [← e1]
  have N0 : 0 ≤ ‖B‖ * q * C0 * (2 * q) ^ (δ - 1) := by positivity
  refine (polMu_outer x' q i1 (idom.const_mul (‖B‖ * q * C0 * (2 * q) ^ (δ - 1) * (Cd * 4 * (1 / δ)))) fun z hT J hJ => ?_).trans
    (le_of_eq (by rw [integral_const_mul]; ring))
  have hk : ∀ K : ℝ, 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 = 2 * q * ((1 + q⁻¹ * z.1) * K - q⁻¹ * ‖z.2‖ ^ 2 / 2) := fun K => by field_simp; ring
  have hU : ∀ K : ℝ, 0 < K → polU x' q (x' + K, z.2) (z.1 + (q - ‖z.2‖ ^ 2 / (2 * K))) = z.1 := fun K hK => by
    unfold polU; simp only [add_sub_cancel_left]; field_simp; ring
  have h2 : ∀ K : ℝ, 0 < K → 2 * K * (z.1 + (q - ‖z.2‖ ^ 2 / (2 * K))) = 2 * K * (z.1 + q) - ‖z.2‖ ^ 2 := fun K hK => by field_simp; ring
  refine crudeK hG hx hδ hδ1 hCd hdec J z hx' hx1' hq hT N0 (fun K hK => ?_) (fun K hK k0 hne => ?_)
  · rw [hJ K _ rfl]
    split_ifs with hσ
    swap; · rfl
    by_cases hK0 : 0 < K
    swap
    · have h0 : polX x' ε (x' + K, z.2) = 0 := by unfold polX; rw [ite_eq_right (by rw [add_sub_cancel_left]; exact hK0)]
      simp only [polW, h0, zero_mul, integral_zero]
    have k0 : 0 < (1 + q⁻¹ * z.1) * K - q⁻¹ * ‖z.2‖ ^ 2 / 2 := by
      have h3 : 0 < 2 * K * (z.1 + (q - ‖z.2‖ ^ 2 / (2 * K))) := by positivity
      rw [h2 K hK0, hk] at h3
      exact (mul_pos_iff_of_pos_left (by positivity)).1 h3
    have hg : G (x' + K) z.1 z.2 = 0 := by by_contra hg; exact hK ⟨hK0, k0, hg⟩
    simp only [polA, hU K hK0, hg, zero_mul, mul_zero, integral_zero]
  · have h3 : 0 < 2 * K * (z.1 + (q - ‖z.2‖ ^ 2 / (2 * K))) := by rw [h2 K hK, hk]; positivity
    have hσ : 0 < z.1 + (q - ‖z.2‖ ^ 2 / (2 * K)) := (mul_pos_iff_of_pos_left (by positivity)).1 h3
    have h5 := mom_pt_gen hG B hε4 hεδ hδ hx hx' hx1' hq (x' + K, z.2) hσ (by rw [add_sub_cancel_left]; exact hK)
    rw [hU K hK, ← hC0] at h5
    simp only [add_sub_cancel_left] at h5
    rw [h2 K hK, hk, Real.mul_rpow (by positivity) k0.le] at h5
    rw [hJ K _ rfl, ite_eq_left hσ]
    refine h5.trans (le_of_eq (by ring))

end DISFact.NonVac
