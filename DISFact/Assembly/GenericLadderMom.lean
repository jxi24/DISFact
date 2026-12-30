import DISFact.Assembly.GenericLadderBound

/-!
# [P5.G.b.5] The transverse component of the momentum photon mode, and an integrated bound

The momentum photon mode has no region term for a transverse component. Its kernel over `q⁻` is of order `1/Q`. The last
statement integrates [P5.G.b.3.b] against an arbitrary density over the physical region.
-/

namespace DISFact.NonVac

open Set MeasureTheory

variable {x q X u m : ℝ}

/-- **[P5.G.b.5.d1]** The kernel of the momentum photon mode for the transverse unit vector along `k_T` [P5.G.b.1.e5], with
`P = (1, 1/2, 0)`, over `(2T)²`. -/
noncomputable def lMt (x q X u m : ℝ) (a : ℝ × ℝ) : ℝ :=
  -((4 * (lCm q X u m a + (1 - a.1) * X / 2) * (lCm q X u m a - q + ((1 - a.1) * X + x) / 2) - 2 * x * q) * lCt q X u m a) /
    (4 * lT x q X u m a ^ 2)

/-- **[P5.G.b.5.a1]** `c_∥² ≤ 2 c⁺ c⁻` for the cut quark. -/
theorem lCt_sq_le (hX : 0 < X) (hs : m ^ 2 < 2 * X * (u + q)) {a : ℝ × ℝ} (h0 : 0 ≤ a.1) (h1 : a.1 ≤ 1) :
    lCt q X u m a ^ 2 ≤ 2 * ((1 - a.1) * X) * lCm q X u m a := by
  have hy : 0 ≤ 1 - a.1 := by linarith
  have h2 := Real.sq_sqrt (mul_nonneg h0 hy)
  have h3 := Real.sq_sqrt (by linarith : 0 ≤ 2 * X * (u + q) - m ^ 2)
  have h4 : 0 ≤ a.1 * (1 - a.1) * (2 * X * (u + q) - m ^ 2) := mul_nonneg (mul_nonneg h0 hy) (by linarith)
  have h5 := Real.cos_sq_le_one a.2
  unfold lCt lCm lcm'
  set r := Real.sqrt (a.1 * (1 - a.1))
  set w := Real.sqrt (2 * X * (u + q) - m ^ 2)
  set c := Real.cos a.2
  have e : 2 * ((1 - a.1) * X) * (((1 - a.1) * m ^ 2 - 2 * r * m * (w * c) + a.1 * (2 * X * (u + q) - m ^ 2)) / (2 * X)) -
      ((1 - a.1) * m - r * (w * c)) ^ 2 = a.1 * (1 - a.1) * (2 * X * (u + q) - m ^ 2) - r ^ 2 * (w ^ 2 * c ^ 2) := by
    field_simp; ring
  rw [h2, h3] at e
  nlinarith [mul_le_mul_of_nonneg_left h5 h4]

/-- **[P5.G.b.5.a] The pointwise bound in the cut angles.** -/
theorem lMt_le (hx : 0 < x) (hq : 1 ≤ q) (hX : 0 < X) (hk : x + X ≤ 1) (hu : u < 0) (hm : 0 < m)
    (hs : m ^ 2 < 2 * X * (u + q)) {a : ℝ × ℝ} (h0 : 0 < a.1) (h1 : a.1 < 1) :
    |lMt x q X u m a| ≤ q * (3 / (x * Real.sqrt (q * X)) * (1 - a.1) ^ (-(1 / 2) : ℝ) + (lT x q X u m a ^ 2)⁻¹ +
      2 * q * X * ((1 - a.1) * (lT x q X u m a ^ 2)⁻¹)) := by
  have hy : 0 < 1 - a.1 := by linarith
  have hq0 : 0 < q := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hs' : 0 ≤ 2 * X * (u + q) - m ^ 2 := by linarith
  obtain ⟨t1, -⟩ := lT_lower hx hX hk hu hm hs h0.le h1.le
  have hTe := lT_eq hx hX hm hs a
  have hcs := lCt_sq_le hX hs h0.le h1.le
  have hcm : 0 ≤ lCm q X u m a ∧ lCm q X u m a ≤ q := by
    have h := lcm'_mem (m := m) (s := 2 * X * (u + q) - m ^ 2) (w := Real.sqrt (2 * X * (u + q) - m ^ 2) * Real.cos a.2) hX h0.le h1.le (by
      rw [mul_pow, Real.sq_sqrt hs']
      exact mul_le_of_le_one_right hs' (Real.cos_sq_le_one _))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [sub_add_cancel, mul_div_cancel_left₀ _ (by positivity)]
    linarith
  have hC0 : 0 < q * (X * (1 - a.1)) := by positivity
  have T0 : 0 < lT x q X u m a := hC0.trans_le t1
  unfold lMt
  set T := lT x q X u m a
  set cm := lCm q X u m a
  set ct := lCt q X u m a
  set cp := (1 - a.1) * X with hcp
  have cp0 : 0 < cp := by positivity
  have cp1 : cp ≤ 1 := by rw [hcp]; nlinarith
  have hqcp : q * cp ≤ T := by rw [hcp]; linarith
  -- the two factors
  have f1 : |cm + cp / 2| ≤ 3 / 2 * q := by rw [abs_of_nonneg (by linarith [hcm.1])]; linarith [hcm.2]
  have f2 : |cm - q + (cp + x) / 2| ≤ T / x + 1 / 2 := by
    have h2 : q - cm ≤ T / x := by rw [le_div_iff₀ hx, hTe]; nlinarith
    have h3 : cp + x ≤ 1 := by rw [hcp]; nlinarith
    rw [abs_le]
    constructor <;> linarith [hcm.2, div_pos T0 hx]
  have f3 : |4 * (cm + cp / 2) * (cm - q + (cp + x) / 2) - 2 * x * q| ≤ q * (6 * (T / x) + 5) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by positivity : 0 < 2 * x * q)]
    calc _ ≤ 4 * (3 / 2 * q) * (T / x + 1 / 2) + 2 * 1 * q := by gcongr
      _ = _ := by ring
  -- the transverse momentum
  have c1 : |ct| ≤ Real.sqrt 2 * Real.sqrt T := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.abs_le_sqrt (hcs.trans ?_)
    calc 2 * cp * cm ≤ 2 * cp * q := by gcongr; exact hcm.2
      _ ≤ 2 * T := by linarith
  have c2 : |ct| ≤ (1 + 2 * q * cp) / 2 := by
    have : 2 * cp * cm ≤ 2 * cp * q := by gcongr; exact hcm.2
    nlinarith [sq_nonneg (|ct| - 1), sq_abs ct]
  have hsT : Real.sqrt (q * X) * Real.sqrt (1 - a.1) ≤ Real.sqrt T := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have sT : 0 < Real.sqrt T := Real.sqrt_pos.2 T0
  have sqX : 0 < Real.sqrt (q * X) := Real.sqrt_pos.2 (by positivity)
  have sy : 0 < Real.sqrt (1 - a.1) := Real.sqrt_pos.2 hy
  have g1 : |ct| / T ≤ 3 / 2 * (1 / (Real.sqrt (q * X) * Real.sqrt (1 - a.1))) := by
    calc |ct| / T ≤ Real.sqrt 2 * Real.sqrt T / T := by gcongr
      _ = Real.sqrt 2 * (1 / Real.sqrt T) := by
          nth_rewrite 2 [← Real.sq_sqrt T0.le]
          field_simp
      _ ≤ _ := by gcongr
  have g2 : |ct| / T ^ 2 ≤ (1 + 2 * q * cp) / 2 * (T ^ 2)⁻¹ := by rw [div_eq_mul_inv]; gcongr
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * T ^ 2)]
  calc _ ≤ q * (6 * (T / x) + 5) * |ct| / (4 * T ^ 2) := by gcongr
    _ = q * (3 / 2 / x * (|ct| / T) + 5 / 4 * (|ct| / T ^ 2)) := by field_simp; ring
    _ ≤ q * (3 / 2 / x * (3 / 2 * (1 / (Real.sqrt (q * X) * Real.sqrt (1 - a.1)))) +
          5 / 4 * ((1 + 2 * q * cp) / 2 * (T ^ 2)⁻¹)) := by gcongr
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ hq0.le
        have e1 : (1 - a.1) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt (1 - a.1) := by
          rw [Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow, one_div]
        have e2 : 3 / (x * Real.sqrt (q * X)) * (1 / Real.sqrt (1 - a.1)) =
          3 * (1 / x * (1 / (Real.sqrt (q * X) * Real.sqrt (1 - a.1)))) := by field_simp
        have e3 : 3 / 2 / x * (3 / 2 * (1 / (Real.sqrt (q * X) * Real.sqrt (1 - a.1)))) =
          9 / 4 * (1 / x * (1 / (Real.sqrt (q * X) * Real.sqrt (1 - a.1)))) := by field_simp; ring
        rw [e1, e2, e3]
        have p1 : 0 ≤ 1 / x * (1 / (Real.sqrt (q * X) * Real.sqrt (1 - a.1))) := by positivity
        have p2 : 0 ≤ (T ^ 2)⁻¹ := by positivity
        have p3 : 0 ≤ q * cp * (T ^ 2)⁻¹ := by positivity
        have e4 : 2 * q * X * ((1 - a.1) * (T ^ 2)⁻¹) = 2 * (q * cp * (T ^ 2)⁻¹) := by rw [hcp]; ring
        rw [e4]
        nlinarith

/-- **[P5.G.b.5] The momentum mode of the transverse component is power suppressed.** After division by `q⁻` (the photon
weight is of this order) the angular integral is at most `π (6/(x √(q⁻X)) + 2/(x q⁻ |k²|) + 2 lK/q⁻)`. With the bound
[P5.V.1.L10.5.b2] of `lK` by `√q⁻` this is of order `1/√q⁻`, that is `1/Q`. -/
theorem lMt_integral_le (hx : 0 < x) (hq : 1 ≤ q) (hX : 0 < X) (hk : x + X ≤ 1) (hu : u < 0) (hm : 0 < m)
    (hs : m ^ 2 < 2 * X * (u + q)) :
    |∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, lMt x q X u m a| / q ≤
      Real.pi * (6 / (x * Real.sqrt (q * X)) + 2 / (x * q * lE x X u m) + 2 * lK x q X u m / q) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨p1, p2, p3, p4, -, hD⟩ := lP_props hx hX hu hm hs
  have hD' : 0 < 4 * lP x X u m * lP' x q X m - lBb x q X u m := by rw [hD]; positivity
  obtain ⟨i0, -⟩ := integral_angles p1 p2 p3 hD'
  obtain ⟨i1, h1⟩ := integral_angles_sq p1 p2 p3 hD'
  have h0 := lK_integral hx hX hu hm hs
  change IntegrableOn (fun a : ℝ × ℝ => (1 - a.1) * (lT x q X u m a ^ 2)⁻¹) _ at i0
  change IntegrableOn (fun a : ℝ × ℝ => (lT x q X u m a ^ 2)⁻¹) _ at i1
  change ∫ a in _, (lT x q X u m a ^ 2)⁻¹ = _ at h1
  rw [hD] at h1
  rw [integral_const_mul] at h0
  -- the integral of `(1 - y)^(-1/2)`
  have j0 : IntervalIntegrable (fun y : ℝ => (1 - y) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left 1
    simpa using h.symm
  have j0' : IntegrableOn (fun y : ℝ => (1 - y) ^ (-(1 / 2) : ℝ)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 j0).mono_set Ioo_subset_Ioc_self
  have j1 : IntegrableOn (fun a : ℝ × ℝ => (1 - a.1) ^ (-(1 / 2) : ℝ)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) := by
    have h7 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 Real.pi) := integrableOn_const (by simp)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (j0'.mul_prod h7).congr (Filter.Eventually.of_forall fun a => by simp)
  have j2 : ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, (1 - a.1) ^ (-(1 / 2) : ℝ) = 2 * Real.pi := by
    have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun y : ℝ => (1 - y) ^ (-(1 / 2) : ℝ)) (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) (Ioo 0 Real.pi)
    simp only [mul_one] at h
    rw [Measure.volume_eq_prod, h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ (-(1 / 2) : ℝ)) 1, integral_rpow (Or.inl (by norm_num))]
    simp [Real.pi_pos.le]
    norm_num
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨k1, k2⟩ := integral_three j1 i1 i0 (3 / (x * Real.sqrt (q * X))) 1 (-(2 * q * X))
  have hle : ∀ᵐ a ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi), ‖lMt x q X u m a‖ ≤
      q * (3 / (x * Real.sqrt (q * X)) * (1 - a.1) ^ (-(1 / 2) : ℝ) + 1 * (lT x q X u m a ^ 2)⁻¹ -
        -(2 * q * X) * ((1 - a.1) * (lT x q X u m a ^ 2)⁻¹)) :=
    (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun a ha =>
      (lMt_le hx hq hX hk hu hm hs ha.1.1 ha.1.2).trans (le_of_eq (by ring)))
  have hb := norm_integral_le_of_norm_le (k1.const_mul q) hle
  rw [integral_const_mul, k2, j2, h1, Real.norm_eq_abs] at hb
  rw [div_le_iff₀ hq0]
  refine hb.trans (le_of_eq ?_)
  have e : ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, (1 - a.1) * (lT x q X u m a ^ 2)⁻¹ =
      Real.pi * lK x q X u m / (q ^ 2 * X) := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [e]
  have := p4.ne'
  field_simp
  ring

/-! ### An integrated bound -/

/-- **[P5.G.b.6] The transverse remainder over the physical region**, for any density `φ(X, k⁻, |k_T|)` and `Q² = 2xq ≥ 1`:
`O(ln Q²/Q²)` as soon as `|φ| k_T (1 + k_T²/|k²|)(1 + |ln |k²||)` is integrable. -/
theorem integral_trans_remainder (hx : 0 < x) (hQ : 1 ≤ 2 * x * q) (μ : Measure (ℝ × ℝ × ℝ)) (φ : ℝ × ℝ × ℝ → ℝ)
    {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    (hphys : ∀ p ∈ S, 0 < p.1 ∧ p.2.1 < 0 ∧ 0 < p.2.2 ∧ p.2.2 ^ 2 < 2 * p.1 * (p.2.1 + q))
    (hφ : IntegrableOn (fun p => |φ p| * (p.2.2 * (1 + |Real.log (lE x p.1 p.2.1 p.2.2)|) *
      (1 + p.2.2 ^ 2 / lE x p.1 p.2.1 p.2.2))) S μ) :
    |∫ p in S, φ p * (lKT x q p.1 p.2.1 p.2.2 - -(2 * x * p.2.2 / ((x + p.1) * lE x p.1 p.2.1 p.2.2))) ∂μ| ≤
      48 * (1 + Real.log (2 * x * q)) / (2 * x * q) * ∫ p in S, |φ p| * (p.2.2 *
        (1 + |Real.log (lE x p.1 p.2.1 p.2.2)|) * (1 + p.2.2 ^ 2 / lE x p.1 p.2.1 p.2.2)) ∂μ := by
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hφ.const_mul _) ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall fun p hp => ?_))
  obtain ⟨hX, hu, hm, hs⟩ := hphys p hp
  have h := lKT_sub_region hx hX hu hm hs
  have hE : 0 < lE x p.1 p.2.1 p.2.2 := (lP_props hx hX hu hm hs).2.2.2.1
  have hQ0 : 0 < 2 * x * q := by linarith
  have hl : 0 ≤ Real.log (2 * x * q) := Real.log_nonneg hQ
  rw [Real.norm_eq_abs, abs_mul]
  set E := lE x p.1 p.2.1 p.2.2
  have hlog : 1 + |Real.log (2 * x * q / E)| ≤ (1 + Real.log (2 * x * q)) * (1 + |Real.log E|) := by
    rw [Real.log_div hQ0.ne' hE.ne']
    have := abs_sub (Real.log (2 * x * q)) (Real.log E)
    rw [abs_of_nonneg hl] at this
    nlinarith [mul_nonneg hl (abs_nonneg (Real.log E))]
  calc _ ≤ |φ p| * (48 * p.2.2 * ((1 + Real.log (2 * x * q)) * (1 + |Real.log E|)) *
          ((E + p.2.2 ^ 2) / (2 * x * q * E))) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
        gcongr
    _ = _ := by field_simp

end DISFact.NonVac
