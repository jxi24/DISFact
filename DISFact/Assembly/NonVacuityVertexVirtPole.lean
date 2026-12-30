import DISFact.Assembly.NonVacuityVertexVirtLim
import DISFact.Assembly.NonVacuityLimit

/-!
# [P5.V.1.X6] The poles of the exact virtual vertex cut

Only the first region has a pole, at `τ → 0`. It is taken out at fixed `(k⁺, k_T, y)`. The rest is analytic near `ε = 0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.HardKernelReal

set_option maxHeartbeats 1600000

/-- **[P5.V.1.X6.h38] Hölder bound of a power** with exponent `1/4`. -/
theorem norm_cpow_sub_cpow_le {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') {s : ℂ} (hs : ‖s‖ ≤ 2) (hs0 : s.re ≤ 0) :
    ‖(b : ℂ) ^ s - (b' : ℂ) ^ s‖ ≤ 2 * |b - b'| ^ (1 / 4 : ℝ) * (b ^ (s.re - 1 / 4) + b' ^ (s.re - 1 / 4)) := by
  have main : ∀ {b b' : ℝ}, 0 < b → b ≤ b' → ‖(b : ℂ) ^ s - (b' : ℂ) ^ s‖ ≤ 2 * |b - b'| ^ (1 / 4 : ℝ) * b ^ (s.re - 1 / 4) := by
    intro b b' hb h
    have hb' : 0 < b' := hb.trans_le h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    rcases le_or_gt (b' - b) b with hr | hr
    · have hd : ∀ x ∈ Icc b b', HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) (Icc b b') x := fun x hx => by
        have hx0 : 0 < x := hb.trans_le hx.1
        have h1 := ((hasDerivAt_id (x : ℂ)).cpow_const (c := s) (Or.inl (by simpa using hx0))).comp_ofReal
        simpa using h1.hasDerivWithinAt
      have hB : ∀ x ∈ Icc b b', ‖s * (x : ℂ) ^ (s - 1)‖ ≤ 2 * b ^ (s.re - 1) := fun x hx => by
        have hx0 : 0 < x := hb.trans_le hx.1
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re]
        exact mul_le_mul hs (Real.rpow_le_rpow_of_nonpos hb hx.1 (by linarith)) (Real.rpow_nonneg hx0.le _) zero_le_two
      have hm := (convex_Icc b b').norm_image_sub_le_of_norm_hasDerivWithin_le hd hB (right_mem_Icc.2 h) (left_mem_Icc.2 h)
      refine hm.trans ?_
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      have hr0 : 0 ≤ b' - b := sub_nonneg.2 h
      have e1 : b' - b = (b' - b) ^ (1 / 4 : ℝ) * (b' - b) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hr0 (by norm_num) (by norm_num)]; norm_num
      have e2 : (b' - b) ^ (3 / 4 : ℝ) ≤ b ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hr0 hr (by norm_num)
      have e3 : b ^ (s.re - 1) * b ^ (3 / 4 : ℝ) = b ^ (s.re - 1 / 4) := by rw [← Real.rpow_add hb]; congr 1; ring
      calc 2 * b ^ (s.re - 1) * (b' - b) = 2 * b ^ (s.re - 1) * ((b' - b) ^ (1 / 4 : ℝ) * (b' - b) ^ (3 / 4 : ℝ)) := by rw [← e1]
        _ ≤ 2 * b ^ (s.re - 1) * ((b' - b) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ)) := by
          have := Real.rpow_nonneg hr0 (1 / 4); have := Real.rpow_nonneg hb.le (s.re - 1); gcongr
        _ = 2 * (b' - b) ^ (1 / 4 : ℝ) * (b ^ (s.re - 1) * b ^ (3 / 4 : ℝ)) := by ring
        _ = _ := by rw [e3]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_cpow_eq_rpow_re_of_pos hb, norm_cpow_eq_rpow_re_of_pos hb']
      have e0 : b' ^ s.re ≤ b ^ s.re := Real.rpow_le_rpow_of_nonpos hb h hs0
      have e1 : b ^ s.re = b ^ (1 / 4 : ℝ) * b ^ (s.re - 1 / 4) := by rw [← Real.rpow_add hb]; congr 1; ring
      have e2 : b ^ (1 / 4 : ℝ) ≤ (b' - b) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hb.le hr.le (by norm_num)
      have e3 := Real.rpow_nonneg hb.le (s.re - 1 / 4)
      calc _ ≤ 2 * b ^ s.re := by linarith
        _ = 2 * (b ^ (1 / 4 : ℝ) * b ^ (s.re - 1 / 4)) := by rw [← e1]
        _ ≤ 2 * ((b' - b) ^ (1 / 4 : ℝ) * b ^ (s.re - 1 / 4)) := by gcongr
        _ = _ := by ring
  have n1 := Real.rpow_nonneg hb.le (s.re - 1 / 4)
  have n2 := Real.rpow_nonneg hb'.le (s.re - 1 / 4)
  have n3 := Real.rpow_nonneg (abs_nonneg (b - b')) (1 / 4)
  rcases le_total b b' with h | h
  · refine (main hb h).trans ?_
    gcongr; linarith
  · rw [norm_sub_rev, abs_sub_comm]
    rw [abs_sub_comm] at n3
    refine (main hb' h).trans ?_
    gcongr; linarith

/-- **[P5.V.1.X6.h39]** A small power below the fixed power `-1/8`. -/
theorem rpow_small {Δ D r : ℝ} (hΔ : 0 < Δ) (hD : Δ ≤ D) (hr : |r| ≤ 1 / 8) : Δ ^ (-r) ≤ (D + 1) * Δ ^ (-(1 / 8) : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have e : Δ ^ (-r) = Δ ^ (1 / 8 - r) * Δ ^ (-(1 / 8) : ℝ) := by rw [← Real.rpow_add hΔ]; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hΔ.le _)
  calc Δ ^ (1 / 8 - r) ≤ (D + 1) ^ (1 / 8 - r) := Real.rpow_le_rpow hΔ.le (by linarith) (by linarith)
    _ ≤ (D + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = _ := Real.rpow_one _

section Fam

variable (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ) (A B : ℂ) (Pp Pm X qm : ℝ)

/-- **[P5.V.1.X6.d32]** The density on the mass shell of `k + q`. -/
noncomputable def vDens (m : LF.Momentum) : ℂ := if 0 < m.1 - X then G m.1 (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm) m.2 else 0

/-- **[P5.V.1.X6.d33]** `κ = -k²`. -/
noncomputable def vKap (m : LF.Momentum) : ℝ := ‖m.2‖ ^ 2 - 2 * m.1 * (‖m.2‖ ^ 2 / (2 * (m.1 - X)) - qm)

/-- **[P5.V.1.X6.d34] The jet pole:** the coefficient of `τ^{-1-ε}` at `τ = 0`. The bracket is `(1 - y) κ + y Q²`. -/
noncomputable def famJ (ε : ℂ) (m : LF.Momentum) (y : ℝ) : ℂ :=
  vDens G X qm m * (((y * m.1⁻¹ / 2 : ℝ) : ℂ) * ((((m.1 - X) * y * m.1⁻¹ : ℝ) : ℂ) ^ (-1 - ε) *
    (virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ) *
      ((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 : ℝ) : ℂ) ^ (-1 - ε))))

/-- **[P5.V.1.X6.d35]** The rest of the first region. -/
noncomputable def famR (ε : ℂ) (m : LF.Momentum) (y τ : ℝ) : ℂ :=
  vDens G X qm m * (((y * m.1⁻¹ / 2 : ℝ) : ℂ) * ((((m.1 - X) * y * m.1⁻¹ : ℝ) : ℂ) ^ (-1 - ε) * ((τ : ℂ) ^ (-1 - ε) *
    (virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y
        (((τ * ((m.1 - X) * y * m.1⁻¹) + (1 - τ) * y) * ‖m.2‖ ^ 2 : ℝ) : ℂ) *
      ((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ : ℝ) : ℂ) ^ (-1 - ε) -
    virtNL A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y ((y * ‖m.2‖ ^ 2 : ℝ) : ℂ) *
      ((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y 0 : ℝ) : ℂ) ^ (-1 - ε)))))

/-- **[P5.V.1.X6.d36]** The second region, two denominators. -/
noncomputable def famH (ε : ℂ) (m : LF.Momentum) (y τ : ℝ) : ℂ :=
  vDens G X qm m * (((X / (m.1 - X) : ℝ) : ℂ) * (((y * m.1⁻¹ / 2 : ℝ) : ℂ) *
    (virtNH A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y
        (((τ * (1 - X * y * m.1⁻¹) + (1 - τ) * 1) * ‖m.2‖ ^ 2 : ℝ) : ℂ) *
      ((virtX1 (X * m.1⁻¹) y τ * y * virtBH (vKap X qm m) (2 * X * qm) (X * m.1⁻¹) τ : ℝ) : ℂ) ^ (-1 - ε))))

/-- **[P5.V.1.X6.d37] The coefficient of the UV pole `Γ(ε)`.** -/
noncomputable def famU (ε : ℂ) (m : LF.Momentum) (y τ : ℝ) : ℂ :=
  vDens G X qm m * (((y * m.1⁻¹ / 2 : ℝ) : ℂ) * (((‖m.2‖ ^ 2 : ℝ) : ℂ) / 2 *
      virtNL2 A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y *
      ((τ * ((m.1 - X) * y * m.1⁻¹) * virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ : ℝ) : ℂ) ^ (-ε)) +
    ((X / (m.1 - X) : ℝ) : ℂ) * (((y * m.1⁻¹ / 2 : ℝ) : ℂ) * (((‖m.2‖ ^ 2 : ℝ) : ℂ) / 2 *
        virtNH2 A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y *
        ((virtX1 (X * m.1⁻¹) y τ * y * virtBH (vKap X qm m) (2 * X * qm) (X * m.1⁻¹) τ : ℝ) : ℂ) ^ (-ε)) -
      ((m.1⁻¹ / (4 * X) : ℝ) : ℂ) * virtWH A B Pp Pm X qm ε m.1 m.1⁻¹ (‖m.2‖ ^ 2 / (2 * (m.1 - X))) (‖m.2‖ ^ 2) y *
        ((y * (1 - y) * (2 * X * qm) : ℝ) : ℂ) ^ (-ε)))

end Fam

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {M L X qm : ℝ}

/-- **[P5.V.1.X6.7a] The integrand at `η = 0`** in terms of the four families. -/
theorem virtFam_split (hG : StruckDens G M L) (hX : 0 < X) (hq : 0 < qm) (A B : ℂ) (Pp Pm : ℝ) {ε : ℂ} (h0 : ε ≠ 0)
    (m : LF.Momentum) {y τ : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    virtFam G A B Pp Pm X qm ε 0 m y τ = Gamma (1 + ε) * (famR G A B Pp Pm X qm ε m y τ + famJ G A B Pp Pm X qm ε m y * (τ : ℂ) ^ (-1 - ε) +
      famH G A B Pp Pm X qm ε m y τ) + Gamma ε * famU G A B Pp Pm X qm ε m y τ := by
  unfold virtFam famR famJ famH famU vDens
  dsimp only
  split_ifs with hK
  swap
  · simp
  rcases dens_supp hG hX hq m with ⟨h, -, -⟩ | ⟨hd, -⟩
  swap
  · rw [hd hK]; simp
  obtain ⟨b1, -, -⟩ := h.BL hy ⟨hτ.1.le, hτ.2⟩
  obtain ⟨hp, -, -, -, -, -, ha, -, -, -⟩ := h.facts
  have hb : 0 ≤ virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ := le_trans (by positivity) b1
  have hu : 0 ≤ (m.1 - X) * y * m.1⁻¹ := mul_nonneg (mul_nonneg hK.le hy.1.le) (inv_nonneg.2 hp.le)
  have e1 : ((τ * ((m.1 - X) * y * m.1⁻¹) * virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ : ℝ) : ℂ) ^ (-1 - ε) =
      (τ : ℂ) ^ (-1 - ε) * (((m.1 - X) * y * m.1⁻¹ : ℝ) : ℂ) ^ (-1 - ε) *
        ((virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ : ℝ) : ℂ) ^ (-1 - ε) := by
    rw [ofReal_mul (τ * ((m.1 - X) * y * m.1⁻¹)), mul_cpow_ofReal_nonneg (mul_nonneg hτ.1.le hu) hb, ofReal_mul τ,
      mul_cpow_ofReal_nonneg hτ.1.le hu]
  have ez : (-(((0 : ℝ) : ℂ) * I)) ^ (-ε) = 0 := by simp [h0]
  have es : ∀ z : ℂ, z - ((0 : ℝ) : ℂ) * I = z := fun z => by simp
  have ef : ∀ z : ℂ, ((0 : ℝ) : ℂ) * I * z = 0 := fun z => by simp
  change G m.1 _ m.2 * (((y * m.1⁻¹ / 2 : ℝ) : ℂ) * (Gamma (1 + ε) * ((_ + _) * (((τ * ((m.1 - X) * y * m.1⁻¹) *
    virtBL (vKap X qm m) (2 * X * qm) ((m.1 - X) * y * m.1⁻¹) y τ : ℝ) : ℂ) - _) ^ (-1 - ε)) + _) + _ + _) = _
  rw [ez, es, es, ef, e1]
  change G m.1 _ m.2 * (_ + _ + _ * (_ * (_ * ((_ + _) * (((virtX1 (X * m.1⁻¹) y τ * y * virtBH (vKap X qm m) (2 * X * qm)
    (X * m.1⁻¹) τ : ℝ) : ℂ) - _) ^ (-1 - ε)) + _) - _)) = _
  simp only [ef, es, vKap]
  ring

end DISFact.NonVac
