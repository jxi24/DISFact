import Mathlib

/-!
# [P5.V.1.L10.2] The angular integral of the exact ladder cut

With `T = p (1 - v) + p' v + √(b v (1 - v)) cos θ` the integral of `v / T²` over `0 < v < 1`, `0 < θ < π` is elementary.
-/

namespace DISFact.NonVac

open Set MeasureTheory

/-- **[P5.V.1.L10.2.a]** The integral over the azimuth. -/
theorem integral_azimuth {A B : ℝ} (hA : 0 < A) (hB : B ^ 2 < A ^ 2) :
    ∫ θ in (0 : ℝ)..Real.pi, ((A + B * Real.cos θ) ^ 2)⁻¹ = Real.pi * A / Real.sqrt (A ^ 2 - B ^ 2) ^ 3 := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (A ^ 2 - B ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 (by linarith)
  have r2 : r ^ 2 = A ^ 2 - B ^ 2 := by rw [hr, Real.sq_sqrt (by linarith)]
  have hpos : ∀ θ, 0 < A + B * Real.cos θ := fun θ => by
    have h1 : |B| < A := abs_lt_of_sq_lt_sq hB hA.le
    have h2 : |B * Real.cos θ| ≤ |B| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith [neg_abs_le (B * Real.cos θ)]
  rw [← hr]
  have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun θ => -(B * Real.sin θ) / (r ^ 2 * (A + B * Real.cos θ)) +
      A / r ^ 3 * (θ - 2 * Real.arctan (B * Real.sin θ / (A + r + B * Real.cos θ)))) (((A + B * Real.cos θ) ^ 2)⁻¹) θ := by
    intro θ _
    have hT := hpos θ
    have hM : 0 < A + r + B * Real.cos θ := by linarith
    have ds : HasDerivAt (fun θ => B * Real.sin θ) (B * Real.cos θ) θ := (Real.hasDerivAt_sin θ).const_mul B
    have dc : HasDerivAt (fun θ => B * Real.cos θ) (B * -Real.sin θ) θ := (Real.hasDerivAt_cos θ).const_mul B
    have d1 := ds.neg.div ((dc.const_add A).const_mul (r ^ 2)) (by positivity)
    have d2 := (ds.div (dc.const_add (A + r)) hM.ne').arctan
    have d3 := ((hasDerivAt_id θ).sub (d2.const_mul 2)).const_mul (A / r ^ 3)
    refine (d1.add d3).congr_deriv ?_
    have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    set c := Real.cos θ
    set s := Real.sin θ
    have hAr : 0 < A + r := by linarith
    have e1 : 1 + (B * s / (A + r + B * c)) ^ 2 = 2 * (A + r) * (A + B * c) / (A + r + B * c) ^ 2 := by
      field_simp
      linear_combination B ^ 2 * hs + r2
    have e2 : 1 / (1 + (B * s / (A + r + B * c)) ^ 2) * ((B * c * (A + r + B * c) - B * s * (B * -s)) / (A + r + B * c) ^ 2) =
        (B * c * (A + r) + B ^ 2) / (2 * (A + r) * (A + B * c)) := by
      rw [e1]
      field_simp
      linear_combination B ^ 2 * hs
    simp only [Pi.div_apply, Pi.neg_apply]
    rw [e2]
    have e3 : (1 : ℝ) - 2 * ((B * c * (A + r) + B ^ 2) / (2 * (A + r) * (A + B * c))) = r / (A + B * c) := by
      field_simp
      linear_combination -r2
    rw [e3]
    field_simp
    linear_combination -B ^ 2 * hs - r2
  have hcont : Continuous fun θ : ℝ => ((A + B * Real.cos θ) ^ 2)⁻¹ := by
    have h1 : Continuous fun θ : ℝ => (A + B * Real.cos θ) ^ 2 := by fun_prop
    have h2 : ∀ θ : ℝ, (A + B * Real.cos θ) ^ 2 ≠ 0 := fun θ => by
      have := hpos θ
      positivity
    exact h1.inv₀ h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L10.2.b]** The integral over `v`: here `n = p' - p`, `s² = n² + b`, `D = 4 p p' - b`. -/
theorem integral_polar {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 < b) (hD : 0 < 4 * p * p' - b) :
    ∫ v in (0 : ℝ)..1, v * ((p + (p' - p) * v) / Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ^ 3) =
      (p' - p) / Real.sqrt ((p' - p) ^ 2 + b) ^ 3 *
          Real.log ((p + p' + Real.sqrt ((p' - p) ^ 2 + b)) / (p + p' - Real.sqrt ((p' - p) ^ 2 + b))) +
        2 * (b - 2 * p * (p' - p)) / (Real.sqrt ((p' - p) ^ 2 + b) ^ 2 * (4 * p * p' - b)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = p' - p := ⟨_, rfl⟩
  have hp2 : p' = p + n := by linarith
  subst hp2
  simp only [add_sub_cancel_left] at *
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (n ^ 2 + b) := ⟨_, rfl⟩
  have s0 : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
  have s2 : s ^ 2 = n ^ 2 + b := by rw [hs, Real.sq_sqrt (by positivity)]
  rw [← hs]
  obtain ⟨D, hDd⟩ : ∃ D, D = 4 * p * (p + n) - b := ⟨_, rfl⟩
  rw [← hDd] at hD ⊢
  have sn : |n| < s := abs_lt_of_sq_lt_sq (by nlinarith) s0.le
  have sn1 : 0 < s + n := by linarith [neg_abs_le n]
  have sP : s < p + (p + n) := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
  have hR : ∀ v ∈ Icc (0 : ℝ) 1, 0 < (p + n * v) ^ 2 - b * v * (1 - v) := by
    intro v hv
    have e : (p + n * v) ^ 2 - b * v * (1 - v) = (p * (1 - v) - (p + n) * v) ^ 2 + D * (v * (1 - v)) := by rw [hDd]; ring
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]; simp; positivity
    · rcases eq_or_lt_of_le hv.2 with h' | h'
      · rw [h']; simp; positivity
      · rw [e]
        have := mul_pos hD (mul_pos h (sub_pos.2 h'))
        positivity
  set r : ℝ → ℝ := fun v => Real.sqrt ((p + n * v) ^ 2 - b * v * (1 - v)) with hr
  have r0 : ∀ v ∈ Icc (0 : ℝ) 1, 0 < r v := fun v hv => Real.sqrt_pos.2 (hR v hv)
  have r2 : ∀ v ∈ Icc (0 : ℝ) 1, r v ^ 2 = (p + n * v) ^ 2 - b * v * (1 - v) := fun v hv => Real.sq_sqrt (hR v hv).le
  have hN : ∀ v ∈ Icc (0 : ℝ) 1, 0 < 2 * s * r v + 2 * s ^ 2 * v + (2 * p * n - b) := by
    intro v hv
    have h1 : (2 * s ^ 2 * v + (2 * p * n - b)) ^ 2 < (2 * s * r v) ^ 2 := by
      have : (2 * s * r v) ^ 2 - (2 * s ^ 2 * v + (2 * p * n - b)) ^ 2 = b * D := by
        rw [mul_pow, r2 v hv, hDd, mul_pow, s2]; ring
      nlinarith [mul_pos hb hD]
    have h2 := abs_lt_of_sq_lt_sq h1 (mul_pos (mul_pos two_pos s0) (r0 v hv)).le
    linarith [neg_abs_le (2 * s ^ 2 * v + (2 * p * n - b))]
  set c1 : ℝ := -2 * n / s ^ 2 + 2 * p / D with hc1
  set c0 : ℝ := -2 * p ^ 2 * (n + 2 * p) / (D * s ^ 2) with hc0
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v => n / s ^ 3 * Real.log (2 * s * r v + 2 * s ^ 2 * v + (2 * p * n - b)) +
      (c1 * v + c0) / r v) (v * ((p + n * v) / r v ^ 3)) v := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    have q0 := r0 v hv
    have dR : HasDerivAt (fun v : ℝ => (p + n * v) ^ 2 - b * v * (1 - v)) (2 * s ^ 2 * v + (2 * p * n - b)) v := by
      have a1 := (((hasDerivAt_id v).const_mul n).const_add p).pow 2
      have a2 := ((hasDerivAt_id v).const_mul b).mul ((hasDerivAt_id v).const_sub 1)
      refine (a1.sub a2).congr_deriv ?_
      simp only [id, s2]; norm_num; ring
    have dr : HasDerivAt r ((2 * s ^ 2 * v + (2 * p * n - b)) / (2 * r v)) v := dR.sqrt (hR v hv).ne'
    have dl := (((dr.const_mul (2 * s)).add ((hasDerivAt_id v).const_mul (2 * s ^ 2))).add_const (2 * p * n - b)).log
      (by simpa using (hN v hv).ne')
    have dq := (((hasDerivAt_id v).const_mul c1).add_const c0).div dr q0.ne'
    refine ((dl.const_mul (n / s ^ 3)).add dq).congr_deriv ?_
    have hN' := hN v hv
    simp only [id, Pi.add_apply, mul_one]
    have e1 : (2 * s * ((2 * s ^ 2 * v + (2 * p * n - b)) / (2 * r v)) + 2 * s ^ 2) /
        (2 * s * r v + 2 * s ^ 2 * v + (2 * p * n - b)) = s / r v := by
      rw [div_eq_div_iff hN'.ne' q0.ne']
      field_simp
      ring
    rw [e1]
    have q2 := r2 v hv
    set ρ := r v
    have hs2 : b = s ^ 2 - n ^ 2 := by linarith
    have hD2 : D = 4 * p * (p + n) - (s ^ 2 - n ^ 2) := by rw [hDd, hs2]
    have key : n / s ^ 2 * ρ ^ 2 + c1 * ρ ^ 2 - (c1 * v + c0) * (2 * s ^ 2 * v + (2 * p * n - b)) / 2 = v * (p + n * v) := by
      rw [q2, hc1, hc0, hs2]
      have hD3 := hD.ne'
      field_simp
      rw [hD2]
      ring
    have : n / s ^ 3 * (s / ρ) + (c1 * ρ - (c1 * v + c0) * ((2 * s ^ 2 * v + (2 * p * n - b)) / (2 * ρ))) / ρ ^ 2 =
        (n / s ^ 2 * ρ ^ 2 + c1 * ρ ^ 2 - (c1 * v + c0) * (2 * s ^ 2 * v + (2 * p * n - b)) / 2) / ρ ^ 3 := by
      field_simp
      ring
    rw [this, key]
    ring
  have hrc : Continuous r := by rw [hr]; fun_prop
  have hint : IntervalIntegrable (fun v => v * ((p + n * v) / r v ^ 3)) volume 0 1 := by
    have h1 : ContinuousOn (fun v => p + n * v) (uIcc 0 1) := by fun_prop
    have h2 : ContinuousOn (fun v => r v ^ 3) (uIcc 0 1) := by fun_prop
    have h3 : ∀ v ∈ uIcc (0 : ℝ) 1, r v ^ 3 ≠ 0 := fun v hv => by
      rw [uIcc_of_le zero_le_one] at hv
      have := r0 v hv
      positivity
    exact (continuousOn_id.mul (h1.div h2 h3)).intervalIntegrable
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  refine h1.trans ?_
  have rr0 : r 0 = p := by rw [hr]; simp [Real.sqrt_sq hp.le]
  have rr1 : r 1 = p + n := by rw [hr]; simp [Real.sqrt_sq hp'.le]
  have hb2 : b = s ^ 2 - n ^ 2 := by linarith
  have f1 : 2 * s * r 1 + 2 * s ^ 2 * 1 + (2 * p * n - b) = (s + n) * (p + (p + n) + s) := by rw [rr1, hb2]; ring
  have f0 : 2 * s * r 0 + 2 * s ^ 2 * 0 + (2 * p * n - b) = (s + n) * (p + (p + n) - s) := by rw [rr0, hb2]; ring
  simp only [f1, f0]
  rw [rr0, rr1, Real.log_mul sn1.ne' (by positivity), Real.log_mul sn1.ne' (sub_pos.2 sP).ne',
    Real.log_div (by positivity) (sub_pos.2 sP).ne']
  have key2 : (c1 * 1 + c0) / (p + n) - (c1 * 0 + c0) / p = 2 * (b - 2 * p * n) / (s ^ 2 * D) := by
    rw [hc1, hc0, hb2]
    have hD3 := hD.ne'
    have hp3 := hp'.ne'
    have hD2 : D = 4 * p * (p + n) - (s ^ 2 - n ^ 2) := by rw [hDd, hb2]
    field_simp
    rw [hD2]
    ring
  linear_combination key2

/-- **[P5.V.1.L10.2.c]** Lower bound of the propagator: `T ≥ (D/(4p)) v` and `T ≥ (D/(4p')) (1 - v)`. -/
theorem polar_lower {p p' b v c : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 ≤ b)
    (h0 : 0 ≤ v) (h1 : v ≤ 1) (hc : |c| ≤ 1) :
    (4 * p * p' - b) / (4 * p) * v ≤ p * (1 - v) + p' * v + Real.sqrt (b * (v * (1 - v))) * c ∧
      (4 * p * p' - b) / (4 * p') * (1 - v) ≤ p * (1 - v) + p' * v + Real.sqrt (b * (v * (1 - v))) * c := by
  have hv : 0 ≤ 1 - v := by linarith
  set t := Real.sqrt (b * (v * (1 - v))) with ht
  have t0 : 0 ≤ t := Real.sqrt_nonneg _
  have hc' : -t ≤ t * c := by nlinarith [(abs_le.1 hc).1]
  have e1 : (4 * p * p' - b) / (4 * p) = p' - b / (4 * p) := by field_simp
  have e2 : (4 * p * p' - b) / (4 * p') = p - b / (4 * p') := by field_simp
  have k1 : t ≤ p * (1 - v) + b / (4 * p) * v := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (p * (1 - v) + b / (4 * p) * v) ^ 2 - b * (v * (1 - v)) = (p * (1 - v) - b / (4 * p) * v) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (p * (1 - v) - b / (4 * p) * v)]
  have k2 : t ≤ p' * v + b / (4 * p') * (1 - v) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : (p' * v + b / (4 * p') * (1 - v)) ^ 2 - b * (v * (1 - v)) = (p' * v - b / (4 * p') * (1 - v)) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (p' * v - b / (4 * p') * (1 - v))]
  rw [e1, e2]
  constructor <;> nlinarith

/-- **[P5.V.1.L10.2] The integral over both angles**, with integrability. -/
theorem integral_angles {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 < b) (hD : 0 < 4 * p * p' - b) :
    IntegrableOn (fun a : ℝ × ℝ => (1 - a.1) *
        ((p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2)⁻¹)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) ∧
    ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, (1 - a.1) *
        ((p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2)⁻¹ =
      Real.pi * ((p' - p) / Real.sqrt ((p' - p) ^ 2 + b) ^ 3 *
          Real.log ((p + p' + Real.sqrt ((p' - p) ^ 2 + b)) / (p + p' - Real.sqrt ((p' - p) ^ 2 + b))) +
        2 * (b - 2 * p * (p' - p)) / (Real.sqrt ((p' - p) ^ 2 + b) ^ 2 * (4 * p * p' - b))) := by
  have hT : ∀ y ∈ Icc (0 : ℝ) 1, ∀ θ, 0 < p * y + p' * (1 - y) + Real.sqrt (b * (y * (1 - y))) * Real.cos θ := by
    intro y hy θ
    obtain ⟨l1, l2⟩ := polar_lower (v := 1 - y) hp hp' hb.le (by linarith [hy.2]) (by linarith [hy.1]) (Real.abs_cos_le_one θ)
    rw [sub_sub_cancel, mul_comm (1 - y) y] at l1 l2
    have g1 : 0 < (4 * p * p' - b) / (4 * p) := by positivity
    have g2 : 0 < (4 * p * p' - b) / (4 * p') := by positivity
    rcases eq_or_lt_of_le hy.1 with h | h
    · refine lt_of_lt_of_le ?_ l1; rw [← h]; simpa using g1
    · exact lt_of_lt_of_le (mul_pos g2 h) l2
  have hc : ContinuousOn (fun a : ℝ × ℝ => (1 - a.1) *
        ((p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2)⁻¹) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) := by
    have h1 : Continuous fun a : ℝ × ℝ => (p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2 := by
      fun_prop
    have h2 : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi,
        (p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2 ≠ 0 := fun a ha => by
      have := hT a.1 ha.1 a.2
      positivity
    have h3 : Continuous fun a : ℝ × ℝ => 1 - a.1 := by fun_prop
    exact h3.continuousOn.mul (h1.continuousOn.inv₀ h2)
  have hi := (hc.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun v : ℝ => Real.pi *
    (v * ((p + (p' - p) * v) / Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ^ 3))) 1
  rw [sub_self, sub_zero] at hsub
  rw [setIntegral_prod _ hi, ← integral_polar hp hp' hb hD, ← intervalIntegral.integral_const_mul, ← hsub,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have h0 : 0 ≤ b * (y * (1 - y)) := mul_nonneg hb.le (mul_nonneg hy'.1 (sub_nonneg.2 hy'.2))
  have hA : 0 < p * y + p' * (1 - y) := by nlinarith [mul_pos hp hy.1, mul_pos hp' (sub_pos.2 hy.2)]
  have hB : Real.sqrt (b * (y * (1 - y))) ^ 2 < (p * y + p' * (1 - y)) ^ 2 := by
    rw [Real.sq_sqrt h0]
    nlinarith [sq_nonneg (p * y - p' * (1 - y)), mul_pos hD (mul_pos hy.1 (sub_pos.2 hy.2))]
  have := integral_azimuth hA hB
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at this
  simp only
  rw [integral_const_mul, this, Real.sq_sqrt h0]
  have e1 : p + (p' - p) * (1 - y) = p * y + p' * (1 - y) := by ring
  have e2 : b * (1 - y) * (1 - (1 - y)) = b * (y * (1 - y)) := by ring
  rw [e1, e2]
  ring

end DISFact.NonVac
