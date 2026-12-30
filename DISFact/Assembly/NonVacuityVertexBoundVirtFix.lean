import DISFact.Assembly.NonVacuityVertexBoundVirtBeta

/-!
# [P5.V.1.X10] The virtual vertex cut at a fixed target leg in closed form

At fixed `(k⁺, k_T)` the integrals of the four families over `(y, τ)` are a sum of the `J_n`. First for `Re ε < 0`, then for all
`0 < |ε| < 1/8`, since both sides times `ε` are holomorphic.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.RegionReal

set_option maxHeartbeats 3200000

/-- **[P5.V.1.X10.d15]** `ε` times the closed form without `Γ(1+ε) B(1-ε, 1-ε)`; `T = k_T²`, `p = k⁺`. -/
noncomputable def vW (c : Fin 3 → Fin 3 → ℂ) (n : ℂ) (w : ℂ × ℂ) (ε : ℂ) (κ Q2 T : ℝ) : ℂ :=
  (∑ j : Fin 3, (-(1 - 2 * ε) * c 0 j + ε * (c 1 j + c 2 j / 2)) * vJ κ Q2 j ε) +
    T / 4 * n * (Q2 * vJ κ Q2 1 ε + κ * (vJ κ Q2 0 ε - vJ κ Q2 1 ε)) - (w.1 + w.2 / 2) / 2 * (Q2 : ℂ) ^ (-ε)

/-- **[P5.V.1.X10.h17]** Three factors under one power. -/
theorem cpow_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : ℂ) :
    ((a * b * c : ℝ) : ℂ) ^ s = (a : ℂ) ^ s * (b : ℂ) ^ s * (c : ℂ) ^ s := by
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (mul_nonneg ha hb) hc, ofReal_mul, mul_cpow_ofReal_nonneg ha hb]

variable {G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → ℂ} {A B : ℂ} {Pp Pm X q K h : ℝ} {ε : ℂ} {kT : EuclideanSpace ℝ (Fin 2)}
  {c : Fin 3 → Fin 3 → ℂ} {n : ℂ} {w : ℂ × ℂ}

/-- **[P5.V.1.X10.11] The four families at `Re ε < 0` and fixed `(k⁺, k_T)`.** -/
theorem fams_left (H : VirtSupp X q (X + K) (‖kT‖ ^ 2)) (hh : ‖kT‖ ^ 2 = 2 * K * h) (hV : VNum A B Pp Pm ε X q K h c n w)
    (h1 : ‖ε‖ < 1 / 8) (hre : ε.re < 0) (hR : IntegrableOn (fun r : ℝ × ℝ => famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) vSq) :
    Gamma (1 + ε) * (-(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2) +
      Gamma ε * ∫ r in vSq, famU G A B Pp Pm X q ε (X + K, kT) r.1 r.2 =
    vDens G X q (X + K, kT) * (Gamma (1 + ε) * vB ε / (2 * K * ((X : ℂ) + K) ^ 2 * ε) *
      vW c n w ε (vKap X q (X + K, kT)) (2 * X * q) (2 * K * h)) := by
  have hf := H.facts
  have hX := H.X0
  have hq := H.q0
  have hK : 0 < K := by have := H.K0; linarith
  obtain ⟨hp, -, -, -, -, -, ha, hκ, -, -⟩ := hf
  rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp] at ha hκ
  have h0 : ε ≠ 0 := fun h => by simp [h] at hre
  have h2 : ‖ε‖ < 1 / 2 := by linarith
  have hκ' : vKap X q (X + K, kT) = 2 * K * h - 2 * (X + K) * (h - q) := by
    unfold vKap; dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp]
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = vKap X q (X + K, kT) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκe, hκ']; exact lt_of_lt_of_le (by positivity) hκ
  obtain ⟨Q2, hQe⟩ : ∃ Q2, Q2 = 2 * X * q := ⟨_, rfl⟩
  have hQ : 0 < Q2 := by rw [hQe]; positivity
  have hp0 : X + K ≠ 0 := hp.ne'
  have c1 : (X : ℂ) + K ≠ 0 := by exact_mod_cast hp0
  have c2 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hgw : K / (X + K) + X / (X + K) = 1 := by field_simp; ring
  have hg : 0 < K / (X + K) := by positivity
  have hw : 0 < X / (X + K) := by positivity
  -- triple cut
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℂ, F = fun x => virtNL A B Pp Pm X q ε (X + K) (X + K)⁻¹ h (2 * K * h) (((X + K) * x.1 + K * x.2) / K)
      (((x.1 + x.2) * (2 * K * h) : ℝ) : ℂ) * ((virtDelta κ Q2 x.1 x.2 : ℝ) : ℂ) ^ (-1 - ε) := ⟨_, rfl⟩
  have eF : ∀ r : ℝ × ℝ, ((1 - r.1 : ℝ) : ℂ) * F (r.1, (1 - r.1) * r.2) = (((X : ℂ) + K) ^ 2)⁻¹ * (((1 - r.1 : ℝ) : ℂ) *
      (vPoly c r.1 r.2 * ((virtDelta κ Q2 r.1 ((1 - r.1) * r.2) : ℝ) : ℂ) ^ (-1 - ε))) := fun r => by
    rw [hF]
    dsimp only
    rw [hV.triple _ r.1 r.2 (by field_simp)]
    ring
  obtain ⟨p1, p2⟩ := simplex_poly hκ0 hQ c h2 hre
  obtain ⟨s1, s2, s3⟩ := simplex_regions hg hw hgw (F := F) (by simp only [eF]; exact p1.const_mul _)
  simp only [eF] at s3
  rw [integral_const_mul, p2] at s3
  -- UV pole
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ × ℝ → ℂ, F' = fun x => ((virtDelta κ Q2 x.1 x.2 : ℝ) : ℂ) ^ (-ε) := ⟨_, rfl⟩
  obtain ⟨u1, u2⟩ := simplex_uv hκ0 hQ h2 hre
  obtain ⟨v1, v2, v3⟩ := simplex_regions hg hw hgw (F := F') (by rw [hF']; exact u1)
  have u3 : ∫ r in vSq, ((1 - r.1 : ℝ) : ℂ) * F' (r.1, (1 - r.1) * r.2) =
      vB ε / 2 * (Q2 * vJ κ Q2 1 ε + κ * (vJ κ Q2 0 ε - vJ κ Q2 1 ε)) := by rw [hF']; exact u2
  rw [u3] at v3
  obtain ⟨w1, w2⟩ := tadpole_int hQ w h2 hre
  obtain ⟨D, hD⟩ : ∃ D, D = vDens G X q (X + K, kT) := ⟨_, rfl⟩
  have hBL : ∀ r ∈ vSq, 0 ≤ virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 ∧ 0 ≤ K * r.1 * (X + K)⁻¹ := fun r hr => by
    have a1 : K * r.1 * (X + K)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hp]; nlinarith [hr.1.1, hr.1.2]
    have a0 : 0 ≤ K * r.1 * (X + K)⁻¹ := by have := hr.1.1; positivity
    refine ⟨?_, a0⟩
    unfold virtBL
    have b1 : 0 ≤ 1 - r.2 * (K * r.1 * (X + K)⁻¹) - (1 - r.2) * r.1 := by
      nlinarith [mul_le_mul_of_nonneg_left a1 hr.2.1.le, mul_le_mul_of_nonneg_left hr.1.2.le (sub_nonneg.2 hr.2.2.le)]
    have b2 : 0 ≤ (1 - r.2) * r.1 * Q2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hr.2.2.le) hr.1.1.le) hQ.le
    nlinarith [mul_nonneg b1 hκ0.le]
  have dL : ∀ r : ℝ × ℝ, virtDelta κ Q2 (K / (X + K) * r.1 * r.2) (r.1 * (1 - r.2)) =
      K * r.1 * (X + K)⁻¹ * r.2 * virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 := fun r => by
    unfold virtDelta virtBL; field_simp
  have dH : ∀ r : ℝ × ℝ, virtDelta κ Q2 (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2) (r.1 * (1 - r.2)) =
      virtX1 (X * (X + K)⁻¹) r.1 r.2 * r.1 * virtBH κ Q2 (X * (X + K)⁻¹) r.2 := fun r => by
    unfold virtDelta virtX1 virtBH; field_simp; ring
  have eL : EqOn (fun r : ℝ × ℝ => famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2 + famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε))
      (fun r => D / (2 * K) * (((K / (X + K) * r.1 : ℝ) : ℂ) * F (K / (X + K) * r.1 * r.2, r.1 * (1 - r.2)))) vSq := fun r hr => by
    obtain ⟨b1, b2⟩ := hBL r hr
    beta_reduce
    rw [hF]
    unfold famR famJ
    dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp, ← hκe, ← hQe, ← hD, dL, cpow_three b2 hr.2.1.le b1,
      show ((X + K) * (K / (X + K) * r.1 * r.2) + K * (r.1 * (1 - r.2))) / K = r.1 by field_simp; ring,
      show K / (X + K) * r.1 * r.2 + r.1 * (1 - r.2) = r.2 * (K * r.1 * (X + K)⁻¹) + (1 - r.2) * r.1 by field_simp]
    push_cast
    field_simp
    ring
  have eH : EqOn (fun r : ℝ × ℝ => famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2)
      (fun r => D / (2 * K) * (((X / (X + K) * r.1 : ℝ) : ℂ) * F (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2, r.1 * (1 - r.2)))) vSq :=
    fun r hr => by
    beta_reduce
    rw [hF]
    unfold famH
    dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp, ← hκe, ← hQe, ← hD, dH,
      (virtNH_eq_NL A B ε Pp Pm hp0 (y := ((X + K) * (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2) + K * (r.1 * (1 - r.2))) / K)
        (y' := r.1) (by field_simp; ring)).1,
      show 1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2 + r.1 * (1 - r.2) = r.2 * (1 - X * r.1 * (X + K)⁻¹) + (1 - r.2) * 1 by
        field_simp; ring]
    push_cast
    field_simp
  have eU : EqOn (fun r : ℝ × ℝ => famU G A B Pp Pm X q ε (X + K, kT) r.1 r.2)
      (fun r => D * (h / 2 * n / ((X : ℂ) + K) ^ 2) * (((K / (X + K) * r.1 : ℝ) : ℂ) * F' (K / (X + K) * r.1 * r.2, r.1 * (1 - r.2))) +
        D * (h / 2 * n / ((X : ℂ) + K) ^ 2) * (((X / (X + K) * r.1 : ℝ) : ℂ) * F' (1 - r.1 * (1 - r.2) - X / (X + K) * r.1 * r.2, r.1 * (1 - r.2))) -
        D * (1 / (4 * K * ((X : ℂ) + K) ^ 2)) * ((w.1 + w.2 * r.1) * ((r.1 * (1 - r.1) * Q2 : ℝ) : ℂ) ^ (-ε))) vSq := fun r hr => by
    beta_reduce
    rw [hF']
    unfold famU
    dsimp only
    rw [add_sub_cancel_left, hh, show 2 * K * h / (2 * K) = h by field_simp, ← hκe, ← hQe, ← hD, dH, dL,
      (virtNH_eq_NL A B ε Pp Pm hp0 (y := ((X + K) - X * r.1) / K) (y' := r.1) (by field_simp)).2, hV.uv, hV.uv, hV.tad,
      show r.2 * (K * r.1 * (X + K)⁻¹) * virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 =
        K * r.1 * (X + K)⁻¹ * r.2 * virtBL κ Q2 (K * r.1 * (X + K)⁻¹) r.1 r.2 by ring]
    have c3 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    push_cast
    field_simp
    ring
  -- the integrals
  have jL : IntegrableOn (fun r : ℝ × ℝ => famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2 +
      famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε)) vSq :=
    (integrableOn_congr_fun eL measurableSet_vSq).2 (s1.const_mul _)
  have jJ : IntegrableOn (fun r : ℝ × ℝ => famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε)) vSq := by
    refine (jL.sub hR).congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]; ring
  have kJ : ∫ r in vSq, famJ G A B Pp Pm X q ε (X + K, kT) r.1 * (r.2 : ℂ) ^ (-1 - ε) =
      -(1 / ε) * ∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y := by
    unfold vSq
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun y : ℝ => famJ G A B Pp Pm X q ε (X + K, kT) y) (fun τ : ℝ => (τ : ℂ) ^ (-1 - ε)),
      (integral_jet hre).2]
    ring
  have kL := (integral_add hR jJ).symm.trans ((setIntegral_congr_fun (μ := volume) measurableSet_vSq eL).trans (integral_const_mul _ _))
  have kH := (setIntegral_congr_fun (μ := volume) measurableSet_vSq eH).trans (integral_const_mul _ _)
  have kU := (setIntegral_congr_fun (μ := volume) measurableSet_vSq eU).trans ((integral_sub ((v1.const_mul _).add (v2.const_mul _)) (w1.const_mul _)).trans
    (congrArg₂ (· - ·) (integral_add (v1.const_mul _) (v2.const_mul _)) (integral_const_mul _ _)))
  rw [integral_const_mul, integral_const_mul, ← mul_add, v3, w2] at kU
  rw [kJ] at kL
  have hG : Gamma ε = Gamma (1 + ε) / ε := by rw [add_comm, Gamma_add_one _ h0]; field_simp
  have tot : -(1 / ε) * (∫ y in Ioo (0 : ℝ) 1, famJ G A B Pp Pm X q ε (X + K, kT) y) +
        (∫ r in vSq, famR G A B Pp Pm X q ε (X + K, kT) r.1 r.2) + ∫ r in vSq, famH G A B Pp Pm X q ε (X + K, kT) r.1 r.2 =
      D / (2 * K) * ((((X : ℂ) + K) ^ 2)⁻¹ * (vB ε * ∑ j : Fin 3, vCo c ε j * vJ κ Q2 j ε)) := by
    rw [← s3, kH]
    linear_combination kL
  rw [tot, kU, hG, ← hκe, ← hQe, ← hD]
  unfold vW vCo
  simp only [Fin.sum_univ_three]
  push_cast
  field_simp
  ring

end DISFact.NonVac
