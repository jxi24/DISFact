import DISFact.Assembly.NonVacuityVertexVirtDom

/-!
# [P5.V.1.X6] The limit `η → 0⁺` of the exact virtual vertex cut under all integrals, for `Re ε < 0`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

set_option maxHeartbeats 1600000

/-- **[P5.V.1.X6.h30]** The weight is at least 1. -/
theorem one_le_virtOm {β x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hβ : 0 ≤ β) : 1 ≤ virtOm β x := by
  have h := le_virtOm (s := 0) (r := 0) hx hβ hβ
  simpa using h

namespace VirtSupp

variable {X qm p T : ℝ}

/-- **[P5.V.1.X6.d31]** The pointwise weight at one momentum. -/
noncomputable def wt (X p β y τ : ℝ) : ℝ := (p - X) ^ (-(13 / 8) : ℝ) * (virtOm β y * virtOm β τ)

/-- **[P5.V.1.X6.h31] The four types of terms below the weight,** for a density `g ≤ L a`. -/
theorem terms (h : VirtSupp X qm p T) {g L : ℝ} (hL : 0 ≤ L) (hg : g ≤ L * (qm - T / (2 * (p - X)))) {y τ β : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) (hβ : 15 / 16 ≤ β) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 9 / 8) :
    (e ≤ β → g * (y * (τ * ((p - X) * y * p⁻¹) *
      virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ) ^ (-e)) ≤ L * bC X qm * wt X p β y τ) ∧
    g * (y * (virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ) ^ (-e)) *
      (p - X)⁻¹ ≤ L * bC X qm * wt X p β y τ ∧
    g * (p - X)⁻¹ ≤ L * qm * wt X p β y τ ∧
    (e ≤ β → e ≤ 1 → g * (p - X)⁻¹ * (y * (1 - y) * (2 * X * qm)) ^ (-e) ≤ L * qm * (1 + (2 * X * qm)⁻¹) * wt X p β y τ) := by
  have oy := one_le_virtOm hy (by linarith : 0 ≤ β)
  have oτ := one_le_virtOm hτ (by linarith : 0 ≤ β)
  have hK := h.K0
  have h1 := h.X0
  have h2 := h.q0
  obtain ⟨hp, hX1, hi, -, -, hKm, ha, -, -, -⟩ := h.facts
  have hK1 : p - X ≤ 1 := by linarith [h.p1]
  have kk : (p - X)⁻¹ ≤ (p - X) ^ (-(13 / 8) : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hK hK1 (by norm_num)
  have hbC : 0 ≤ bC X qm := by unfold bC; positivity
  have k0 : 0 ≤ (p - X) ^ (-(13 / 8) : ℝ) := Real.rpow_nonneg hK.le _
  have t1 : 0 < 1 - τ := sub_pos.2 hτ.2
  have y1 : 0 < 1 - y := sub_pos.2 hy.2
  have hy0 := hy.1
  have hτ0 := hτ.1
  have hgq : g ≤ L * qm := hg.trans (mul_le_mul_of_nonneg_left (by linarith) hL)
  have hone : g * (p - X)⁻¹ ≤ L * qm * (p - X) ^ (-(13 / 8) : ℝ) := mul_le_mul hgq kk (inv_nonneg.2 hK.le) (by positivity)
  refine ⟨fun heβ => ?_, ?_, ?_, fun heβ he1' => ?_⟩
  · have b := h.bound_low hy ⟨hτ0.le, hτ.2⟩ he0 he1 he0 (by linarith) hβ
    obtain ⟨b1, -, -⟩ := h.BL hy ⟨hτ0.le, hτ.2⟩
    set a := qm - T / (2 * (p - X))
    set b' := virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ
    have hb' : 0 < b' := lt_of_lt_of_le (by positivity) b1
    have hu : 0 < (p - X) * y * p⁻¹ := by positivity
    rw [Real.mul_rpow (x := τ * ((p - X) * y * p⁻¹)) (y := b') (by positivity) hb'.le, Real.mul_rpow (x := τ) hτ0.le hu.le]
    have hom : τ ^ (-e) * (1 - τ) ^ (-β) ≤ virtOm β τ := le_virtOm hτ heβ le_rfl
    calc g * (y * (τ ^ (-e) * ((p - X) * y * p⁻¹) ^ (-e) * b' ^ (-e)))
        ≤ (L * a) * (y * (τ ^ (-e) * ((p - X) * y * p⁻¹) ^ (-e) * b' ^ (-e))) := by gcongr
      _ = L * τ ^ (-e) * (y * ((p - X) * y * p⁻¹) ^ (-e) * b' ^ (-e) * a) := by ring
      _ ≤ L * τ ^ (-e) * (bC X qm * (p - X) ^ (-(13 / 8) : ℝ) * virtOm β y * (1 - τ) ^ (-β)) := by gcongr
      _ = L * bC X qm * (p - X) ^ (-(13 / 8) : ℝ) * virtOm β y * (τ ^ (-e) * (1 - τ) ^ (-β)) := by ring
      _ ≤ L * bC X qm * (p - X) ^ (-(13 / 8) : ℝ) * virtOm β y * virtOm β τ := by gcongr
      _ = _ := by unfold wt; ring
  · have b := h.bound_high hy hτ he0 he1 hβ
    obtain ⟨b1, -, -, x1, -, -⟩ := h.BH hy hτ
    set a := qm - T / (2 * (p - X))
    set b' := virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ
    have hb' : 0 < b' := lt_of_lt_of_le (by positivity) b1
    have hx : 0 < virtX1 (X * p⁻¹) y τ := lt_of_lt_of_le y1 x1
    calc g * (y * (virtX1 (X * p⁻¹) y τ * y * b') ^ (-e)) * (p - X)⁻¹
        ≤ (L * a) * (y * (virtX1 (X * p⁻¹) y τ * y * b') ^ (-e)) * (p - X)⁻¹ := by gcongr
      _ = L * (y * (virtX1 (X * p⁻¹) y τ * y * b') ^ (-e) * a * (p - X)⁻¹) := by ring
      _ ≤ L * (bC X qm * (p - X) ^ (-(13 / 8) : ℝ) * virtOm β y * virtOm β τ) := by gcongr
      _ = _ := by unfold wt; ring
  · refine hone.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold wt
    exact le_mul_of_one_le_right k0 (one_le_mul_of_one_le_of_one_le oy oτ)
  · rw [Real.mul_rpow (x := y * (1 - y)) (by positivity) (by positivity)]
    have c2 := rpow_neg_le_const (c := 2 * X * qm) (s := e) (by positivity) he0 he1'
    have c3 : (y * (1 - y)) ^ (-e) ≤ virtOm β y := by
      rw [Real.mul_rpow hy0.le y1.le]; exact le_virtOm hy heβ heβ
    calc g * (p - X)⁻¹ * ((y * (1 - y)) ^ (-e) * (2 * X * qm) ^ (-e))
        ≤ L * qm * (p - X) ^ (-(13 / 8) : ℝ) * (virtOm β y * (1 + (2 * X * qm)⁻¹)) := by gcongr
      _ = L * qm * (1 + (2 * X * qm)⁻¹) * ((p - X) ^ (-(13 / 8) : ℝ) * (virtOm β y * 1)) := by ring
      _ ≤ _ := by unfold wt; gcongr

/-- **[P5.V.1.X6.h32]** Both brackets are in `(0, 6 q⁻]`, that of the tadpole too. -/
theorem brackets (h : VirtSupp X qm p T) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ ∈ Ioc 0 (6 * qm)) ∧
    (virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ ∈ Ioc 0 (6 * qm)) ∧
    (y * (1 - y) * (2 * X * qm) ∈ Ioc 0 (6 * qm)) := by
  obtain ⟨b1, -, b3⟩ := h.BL hy ⟨hτ.1.le, hτ.2⟩
  obtain ⟨d1, -, d3, x1, -, x3⟩ := h.BH hy hτ
  have hK := h.K0
  have h1 := h.X0
  have h2 := h.q0
  obtain ⟨hp, hX1, hi, -, hs, hKm, ha, -, -, -⟩ := h.facts
  have y1 : 0 < 1 - y := sub_pos.2 hy.2
  have hy0 := hy.1
  have hτ0 := hτ.1
  set a := qm - T / (2 * (p - X))
  set b := virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ
  set d := virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ
  have hb : 0 < b := lt_of_lt_of_le (by positivity) b1
  have hd : 0 < d := lt_of_lt_of_le (by positivity) d1
  have hx : 0 < virtX1 (X * p⁻¹) y τ := lt_of_lt_of_le y1 x1
  have hu : (p - X) * y * p⁻¹ ≤ 1 := by
    have : (p - X) * y * p⁻¹ = (p - X) * p⁻¹ * y := by ring
    rw [this]
    exact mul_le_one₀ (by linarith [mul_pos h1 (inv_pos.2 hp)]) hy0.le hy.2.le
  refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
  · refine (mul_le_mul (mul_le_one₀ hτ.2.le (by positivity) hu) b3 hb.le zero_le_one).trans (by linarith)
  · refine (mul_le_mul (mul_le_one₀ x3 hy0.le hy.2.le) d3 hd.le zero_le_one).trans (by linarith)
  · refine (mul_le_mul (mul_le_one₀ hy.2.le y1.le (by linarith)) (show 2 * X * qm ≤ 6 * qm by nlinarith) (by positivity) zero_le_one).trans
      (by linarith)

end VirtSupp

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ}

/-- **[P5.V.1.X6.h33]** The joined centres are bounded. -/
theorem centre_le {X qm p T : ℝ} (h : VirtSupp X qm p T) {y τ : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    |(τ * ((p - X) * y * p⁻¹) + (1 - τ) * y) * T| ≤ 2 * qm ∧ |(τ * (1 - X * y * p⁻¹) + (1 - τ) * 1) * T| ≤ 2 * qm := by
  obtain ⟨hp, hX1, hi, -, hs, hKm, ha, -, -, hT⟩ := h.facts
  have hK := h.K0
  have h1 := h.X0
  have h2 := h.q0
  have hT0 := h.T0
  have i0 : 0 < p⁻¹ := inv_pos.2 hp
  have hu0 : 0 ≤ (p - X) * y * p⁻¹ := mul_nonneg (mul_nonneg hK.le hy.1) i0.le
  have hu : (p - X) * y * p⁻¹ ≤ 1 := by
    have : (p - X) * y * p⁻¹ = (p - X) * p⁻¹ * y := by ring
    rw [this]
    exact mul_le_one₀ (by linarith [mul_pos h1 i0]) hy.1 hy.2
  have hw0 : 0 ≤ X * y * p⁻¹ := mul_nonneg (mul_nonneg h1.le hy.1) i0.le
  have hw : X * y * p⁻¹ ≤ 1 := by
    have : X * y * p⁻¹ = X * p⁻¹ * y := by ring
    rw [this]
    exact mul_le_one₀ (by linarith [mul_pos hK i0]) hy.1 hy.2
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → |c * T| ≤ 2 * qm := fun c c0 c1 => by
    rw [abs_of_nonneg (mul_nonneg c0 hT0)]
    exact (mul_le_of_le_one_left hT0 c1).trans hT
  obtain ⟨t0, t1⟩ := hτ
  have t2 : 0 ≤ 1 - τ := by linarith
  refine ⟨key _ (add_nonneg (mul_nonneg t0 hu0) (mul_nonneg t2 hy.1)) ?_, key _ ?_ ?_⟩
  · have := mul_le_mul_of_nonneg_left hu t0
    have := mul_le_mul_of_nonneg_left hy.2 t2
    linarith
  · have := mul_nonneg t0 (sub_nonneg.2 hw); linarith
  · have := mul_nonneg t0 hw0; linarith

set_option maxHeartbeats 6400000 in
/-- **[P5.V.1.X6.h34] The bound uniform in `η`** at fixed `Re ε < 0`. -/
theorem virtFam_bound (hG : StruckDens G M L) (hL : 0 ≤ L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) {ε : ℂ}
    (hε : ‖ε‖ ≤ 1 / 8) (hre : ε.re < 0) : ∃ C β : ℝ, β < 1 ∧ ∀ η ∈ Icc (0 : ℝ) 1, ∀ q : LF.Momentum × (ℝ × ℝ),
      q.2.1 ∈ Ioo (0 : ℝ) 1 → q.2.2 ∈ Ioo (0 : ℝ) 1 → ‖virtFam G A B Pp Pm X qm ε η q.1 q.2.1 q.2.2‖ ≤ C * virtWt X qm β q := by
  obtain ⟨N, hN0, hN⟩ := exists_numBound A B Pp Pm X qm
  set E := Real.exp Real.pi with hE
  have hE1 : 1 ≤ E := Real.one_le_exp Real.pi_pos.le
  set g1 := ‖Gamma (1 + ε)‖
  set g0 := ‖Gamma ε‖
  have hr := (abs_le.1 (Complex.abs_re_le_norm ε))
  have hi := Complex.abs_im_le_norm ε
  set D := 6 * qm + 1 with hD
  have hD1 : 1 ≤ D := by linarith
  set N' := g1 * (2 * N) * E + g0 * (qm * N * (D * E)) with hN'
  have hN'0 : 0 ≤ N' := by positivity
  have hbC : 0 ≤ VirtSupp.bC X qm := by unfold VirtSupp.bC; positivity
  set C := X⁻¹ * N' * (L * VirtSupp.bC X qm) + g0 * X⁻¹ * N * E * (L * qm) + X⁻¹ * N' * (L * VirtSupp.bC X qm) +
    g0 * X⁻¹ * N * (D * E) * (L * qm * (1 + (2 * X * qm)⁻¹)) with hC
  refine ⟨C, max (15 / 16) (1 + ε.re), max_lt (by norm_num) (by linarith), fun η hη q hy hτ => ?_⟩
  obtain ⟨m, y, τ⟩ := q
  dsimp only at hy hτ ⊢
  set β := max (15 / 16) (1 + ε.re)
  have hβ : 15 / 16 ≤ β := le_max_left _ _
  have heβ : 1 + ε.re ≤ β := le_max_right _ _
  rcases dens_supp hG hX hq m with ⟨h, ho, hd⟩ | ⟨hd, ho⟩
  swap
  · have : virtFam G A B Pp Pm X qm ε η m y τ = 0 := by
      unfold virtFam
      dsimp only
      split_ifs with hK
      · rw [hd hK, zero_mul]
      · rfl
    rw [this, norm_zero, virtWt, ho, zero_mul, mul_zero]
  have hW : virtWt X qm β (m, y, τ) = VirtSupp.wt X m.1 β y τ := by unfold virtWt VirtSupp.wt; rw [ho]
  rw [hW]
  obtain ⟨p, v⟩ := m
  dsimp only at h hd ⊢
  have yI := Ioo_subset_Icc_self hy
  have τI := Ioo_subset_Icc_self hτ
  obtain ⟨cc1, cc2⟩ := centre_le h yI τI
  have hε1 : ‖ε‖ ≤ 1 := by linarith
  obtain ⟨a1, a2, a3, -, -, -, a7, -⟩ := hN ε hε1 h y yI _ cc1
  obtain ⟨-, -, -, a4, a5, a6, -, -⟩ := hN ε hε1 h y yI _ cc2
  obtain ⟨t1, t2, t3, t4⟩ := h.terms hL hd hy hτ hβ (e := 1 + ε.re) (by linarith) (by linarith)
  have t1 := t1 heβ
  have t4 := t4 heβ (by linarith)
  obtain ⟨bL, bH, bT⟩ := h.brackets hy hτ
  obtain ⟨pL1, pL0⟩ := norm_cpow_eta bL.1 bL.2 hη.1 hη.2 hε
  obtain ⟨pH1, pH0⟩ := norm_cpow_eta bH.1 bH.2 hη.1 hη.2 hε
  obtain ⟨-, pT0⟩ := norm_cpow_eta bT.1 bT.2 hη.1 hη.2 hε
  have pZ : ‖(-((η : ℂ) * I)) ^ (-ε)‖ ≤ E := by
    refine (norm_cpow_le_exp _ _).trans ?_
    rw [norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.1, neg_re, neg_im, abs_neg]
    have e1 : Real.exp (Real.pi * |ε.im|) ≤ E := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have e2 : η ^ (-ε.re) ≤ 1 := Real.rpow_le_one hη.1 hη.2 (by linarith)
    calc _ ≤ E * 1 := mul_le_mul e1 e2 (Real.rpow_nonneg hη.1 _) (by positivity)
      _ = E := mul_one _
  obtain ⟨hp, hX1, hi1, hi2, hs, hKm, ha, -, -, hT⟩ := h.facts
  have hK := h.K0
  have hT0 := h.T0
  have hy0 := hy.1
  have i0 : 0 < p⁻¹ := inv_pos.2 hp
  set W := VirtSupp.wt X p β y τ
  have hW0 : 0 ≤ W := by
    have h1 := one_le_virtOm hy (by linarith : 0 ≤ β)
    have h2 := one_le_virtOm hτ (by linarith : 0 ≤ β)
    exact mul_nonneg (Real.rpow_nonneg hK.le _) (by positivity)
  unfold virtFam
  dsimp only
  rw [ite_eq_left hK]
  set T := ‖v‖ ^ 2
  set ΔL := τ * ((p - X) * y * p⁻¹) * virtBL (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) ((p - X) * y * p⁻¹) y τ
  set ΔH := virtX1 (X * p⁻¹) y τ * y * virtBH (T - 2 * p * (T / (2 * (p - X)) - qm)) (2 * X * qm) (X * p⁻¹) τ
  set ΔT := y * (1 - y) * (2 * X * qm)
  set g := G p (T / (2 * (p - X)) - qm) v
  set FS := virtFS A B ε Pp Pm (p - X) (T / (2 * (p - X)))
  have hηF : ‖(η : ℂ) * I * FS‖ ≤ N := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.1]
    exact (mul_le_mul hη.2 a7 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have nT : ‖(T : ℂ) / 2‖ ≤ qm := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hT0]
    simp only [Complex.norm_ofNat]
    linarith
  have npair : ∀ {n n2 x1 x0 : ℂ} {Δ : ℝ}, ‖n‖ ≤ N → ‖n2‖ ≤ N → 0 < Δ → ‖x1‖ ≤ E * Δ ^ (-(1 + ε.re)) →
      ‖x0‖ ≤ (6 * qm + 1) * (E * Δ ^ (-(1 + ε.re))) →
      ‖((y * p⁻¹ / 2 : ℝ) : ℂ) * (Gamma (1 + ε) * ((n + η * I * FS) * x1) + Gamma ε * (T / 2 * n2 * (1 * x0)))‖ ≤
        X⁻¹ * N' * (y * Δ ^ (-(1 + ε.re))) := fun {n n2 x1 x0 Δ} hn hn2 hΔ hx1 hx0 => by
    have hP : 0 ≤ Δ ^ (-(1 + ε.re)) := Real.rpow_nonneg hΔ.le _
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have e1 : ‖Gamma (1 + ε) * ((n + η * I * FS) * x1) + Gamma ε * (T / 2 * n2 * (1 * x0))‖ ≤ N' * Δ ^ (-(1 + ε.re)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_one, one_mul]
      have s1 : ‖n + η * I * FS‖ ≤ 2 * N := (norm_add_le _ _).trans (by linarith)
      calc g1 * (‖n + η * I * FS‖ * ‖x1‖) + g0 * (‖(T : ℂ) / 2‖ * ‖n2‖ * ‖x0‖)
          ≤ g1 * (2 * N * (E * Δ ^ (-(1 + ε.re)))) + g0 * (qm * N * ((6 * qm + 1) * (E * Δ ^ (-(1 + ε.re))))) := by gcongr
        _ = _ := by rw [hN', hD]; ring
    calc y * p⁻¹ / 2 * _ ≤ y * p⁻¹ / 2 * (N' * Δ ^ (-(1 + ε.re))) := by gcongr
      _ ≤ y * X⁻¹ * (N' * Δ ^ (-(1 + ε.re))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left hi2.le hy0.le
        have : 0 ≤ y * p⁻¹ := by positivity
        linarith
      _ = _ := by ring
  have q1 := npair a1 a2 bL.1 pL1 pL0
  have q3 := npair a4 a5 bH.1 pH1 pH0
  have q2 : ‖Gamma ε * (((p⁻¹ / (4 * (p - X)) : ℝ) : ℂ) * virtWL A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y * (-((η : ℂ) * I)) ^ (-ε))‖ ≤
      g0 * X⁻¹ * N * E * (p - X)⁻¹ := by
    rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have : p⁻¹ / (4 * (p - X)) ≤ X⁻¹ * (p - X)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]
      have k := inv_pos.2 hK
      calc p⁻¹ * (4⁻¹ * (p - X)⁻¹) ≤ X⁻¹ * (1 * (p - X)⁻¹) := by gcongr; norm_num
        _ = _ := by ring
    calc g0 * (p⁻¹ / (4 * (p - X)) * _ * _) ≤ g0 * (X⁻¹ * (p - X)⁻¹ * N * E) := by gcongr
      _ = _ := by ring
  have q4 : ‖Gamma ε * (((p⁻¹ / (4 * X) : ℝ) : ℂ) * virtWH A B Pp Pm X qm ε p p⁻¹ (T / (2 * (p - X))) T y * ((ΔT : ℂ) - η * I) ^ (-ε))‖ *
      (X / (p - X)) ≤ g0 * X⁻¹ * N * (D * E) * ((p - X)⁻¹ * ΔT ^ (-(1 + ε.re))) := by
    have hP : 0 ≤ ΔT ^ (-(1 + ε.re)) := Real.rpow_nonneg bT.1.le _
    rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    calc g0 * (p⁻¹ / (4 * X) * _ * _) * (X / (p - X)) ≤ g0 * (X⁻¹ / (4 * X) * N * ((6 * qm + 1) * (E * ΔT ^ (-(1 + ε.re))))) * (X / (p - X)) := by
          gcongr
      _ = g0 * (X⁻¹ * 4⁻¹) * N * (D * E) * ((p - X)⁻¹ * ΔT ^ (-(1 + ε.re))) := by rw [hD]; field_simp
      _ ≤ g0 * (X⁻¹ * 1) * N * (D * E) * ((p - X)⁻¹ * ΔT ^ (-(1 + ε.re))) := by
          have := inv_pos.2 hK
          gcongr; norm_num
      _ = _ := by ring
  rw [norm_mul]
  have hXK : 0 ≤ X / (p - X) := by positivity
  have hXK1 : X / (p - X) ≤ (p - X)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hK.le) hX1.le
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))))) (norm_nonneg g)).trans ?_
  rw [norm_real, Real.norm_of_nonneg hXK]
  have pH : 0 ≤ X⁻¹ * N' * (y * ΔH ^ (-(1 + ε.re))) := by
    have := Real.rpow_nonneg bH.1.le (-(1 + ε.re)); positivity
  calc _ ≤ ‖g‖ * (X⁻¹ * N' * (y * ΔL ^ (-(1 + ε.re))) + g0 * X⁻¹ * N * E * (p - X)⁻¹ +
        ((p - X)⁻¹ * (X⁻¹ * N' * (y * ΔH ^ (-(1 + ε.re)))) + g0 * X⁻¹ * N * (D * E) * ((p - X)⁻¹ * ΔT ^ (-(1 + ε.re))))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add q1 q2) ?_) (norm_nonneg g)
        rw [mul_add]
        refine add_le_add (mul_le_mul hXK1 q3 (norm_nonneg _) (inv_nonneg.2 hK.le)) ?_
        rw [mul_comm]; exact q4
    _ = X⁻¹ * N' * (‖g‖ * (y * ΔL ^ (-(1 + ε.re)))) + g0 * X⁻¹ * N * E * (‖g‖ * (p - X)⁻¹) +
        X⁻¹ * N' * (‖g‖ * (y * ΔH ^ (-(1 + ε.re))) * (p - X)⁻¹) +
          g0 * X⁻¹ * N * (D * E) * (‖g‖ * (p - X)⁻¹ * ΔT ^ (-(1 + ε.re))) := by ring
    _ ≤ X⁻¹ * N' * (L * VirtSupp.bC X qm * W) + g0 * X⁻¹ * N * E * (L * qm * W) + X⁻¹ * N' * (L * VirtSupp.bC X qm * W) +
          g0 * X⁻¹ * N * (D * E) * (L * qm * (1 + (2 * X * qm)⁻¹) * W) := by gcongr
    _ = _ := by rw [hC]; ring

end DISFact.NonVac
