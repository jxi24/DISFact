import DISFact.Assembly.NonVacuityLadderBoundPt

/-!
# [P5.G.b.2] The ladder kernels for `γ⁺` and for a transverse component, integrated over the cut angles

With `T = -r²/2` on the uncut lines, the numerators for these components need the integrals of `1/T²` and `1/T` over the two
angles of the cut, next to [P5.V.1.L10.2]. Both kernels are then explicit.
-/

namespace DISFact.NonVac

open Set MeasureTheory

/-! ### Two elementary integrals -/

/-- **[P5.G.b.2.a1]** The integral of the first inverse power over the azimuth. -/
theorem integral_azimuth_one {A B : ℝ} (hA : 0 < A) (hB : B ^ 2 < A ^ 2) :
    ∫ θ in (0 : ℝ)..Real.pi, (A + B * Real.cos θ)⁻¹ = Real.pi / Real.sqrt (A ^ 2 - B ^ 2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (A ^ 2 - B ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 (by linarith)
  have r2 : r ^ 2 = A ^ 2 - B ^ 2 := by rw [hr, Real.sq_sqrt (by linarith)]
  have hpos : ∀ θ, 0 < A + B * Real.cos θ := fun θ => by
    have h1 : |B| < A := abs_lt_of_sq_lt_sq hB hA.le
    have h2 : |B * Real.cos θ| ≤ |B| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    linarith [neg_abs_le (B * Real.cos θ)]
  rw [← hr]
  have hd : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt (fun θ =>
      (θ - 2 * Real.arctan (B * Real.sin θ / (A + r + B * Real.cos θ))) / r) ((A + B * Real.cos θ)⁻¹) θ := by
    intro θ _
    have hT := hpos θ
    have hM : 0 < A + r + B * Real.cos θ := by linarith
    have ds : HasDerivAt (fun θ => B * Real.sin θ) (B * Real.cos θ) θ := (Real.hasDerivAt_sin θ).const_mul B
    have dc : HasDerivAt (fun θ => A + r + B * Real.cos θ) (B * -Real.sin θ) θ :=
      ((Real.hasDerivAt_cos θ).const_mul B).const_add _
    have h := (((hasDerivAt_id θ).sub ((ds.div dc hM.ne').arctan.const_mul 2)).div_const r)
    refine h.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    have e1 : 1 + (B * Real.sin θ / (A + r + B * Real.cos θ)) ^ 2 =
        2 * (A + r) * (A + B * Real.cos θ) / (A + r + B * Real.cos θ) ^ 2 := by
      field_simp
      linear_combination B ^ 2 * hsc + r2
    have e2 : B * Real.cos θ * (A + r + B * Real.cos θ) - B * Real.sin θ * (B * -Real.sin θ) =
        B * (B + (A + r) * Real.cos θ) := by linear_combination B ^ 2 * hsc
    have hAr : 0 < A + r := by linarith
    simp only [Pi.div_apply] at *
    rw [e1, e2]
    field_simp
    linear_combination -r2
  have hc : ContinuousOn (fun θ => (A + B * Real.cos θ)⁻¹) (uIcc (0 : ℝ) Real.pi) :=
    (Continuous.inv₀ (by fun_prop) fun θ => (hpos θ).ne').continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

/-- **[P5.G.b.2.h1]** The radicand is positive on `[0, 1]`. -/
theorem polar_pos {p p' b v : ℝ} (hp : 0 < p) (hp' : 0 < p') (hD : 0 < 4 * p * p' - b) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    0 < (p + (p' - p) * v) ^ 2 - b * v * (1 - v) := by
  have h2 : 0 ≤ 1 - v := by linarith
  have e : (p + (p' - p) * v) ^ 2 - b * v * (1 - v) = (p * (1 - v) - p' * v) ^ 2 + (4 * p * p' - b) * (v * (1 - v)) := by ring
  rw [e]
  rcases h0.eq_or_lt with h | h
  · subst h; simp; positivity
  rcases h2.eq_or_lt with h' | h'
  · have : v = 1 := by linarith
    subst this; simp; positivity
  · positivity

/-- **[P5.G.b.2.h2]** The derivative of the root. -/
theorem hasDerivAt_polar_root {p p' b v : ℝ} (h : 0 < (p + (p' - p) * v) ^ 2 - b * v * (1 - v)) :
    HasDerivAt (fun v : ℝ => Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)))
      ((((p' - p) ^ 2 + b) * v + (2 * p * (p' - p) - b) / 2) / Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v))) v := by
  have h1 : HasDerivAt (fun v : ℝ => (p + (p' - p) * v) ^ 2 - b * v * (1 - v))
      (2 * (((p' - p) ^ 2 + b) * v + (2 * p * (p' - p) - b) / 2)) v := by
    have a := ((((hasDerivAt_id v).const_mul (p' - p)).const_add p).pow 2).sub
      (((hasDerivAt_id v).const_mul b).mul ((hasDerivAt_id v).const_sub 1))
    refine a.congr_deriv ?_
    simp; ring
  refine (h1.sqrt h.ne').congr_deriv ?_
  have : Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  field_simp

/-- **[P5.G.b.2.a2]** The integral of `A(v)/√q(v)³`. -/
theorem integral_polar_zero {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hD : 0 < 4 * p * p' - b) :
    ∫ v in (0 : ℝ)..1, (p + (p' - p) * v) / Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ^ 3 = 4 / (4 * p * p' - b) := by
  have hq : ∀ v ∈ uIcc (0 : ℝ) 1, 0 < (p + (p' - p) * v) ^ 2 - b * v * (1 - v) := fun v hv => by
    rw [uIcc_of_le zero_le_one] at hv; exact polar_pos hp hp' hD hv.1 hv.2
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => 1 / (4 * p * p' - b) * ((2 * (p + p') * v - 2 * p) /
      Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v))))
      ((p + (p' - p) * v) / Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ^ 3) v := by
    intro v hv
    have hs := Real.sqrt_pos.2 (hq v hv)
    have hs2 := Real.sq_sqrt (hq v hv).le
    have dn : HasDerivAt (fun v : ℝ => 2 * (p + p') * v - 2 * p) (2 * (p + p')) v := by
      simpa using ((hasDerivAt_id v).const_mul (2 * (p + p'))).sub_const (2 * p)
    refine ((dn.div (hasDerivAt_polar_root (hq v hv)) hs.ne').const_mul _).congr_deriv ?_
    set r := Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v))
    field_simp
    linear_combination (2 * (p + p')) * hs2
  have hc : ContinuousOn (fun v : ℝ => (p + (p' - p) * v) / Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ^ 3)
      (uIcc (0 : ℝ) 1) := by
    have c1 : Continuous fun v : ℝ => p + (p' - p) * v := by fun_prop
    have c2 : Continuous fun v : ℝ => Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ^ 3 := by fun_prop
    exact c1.continuousOn.div c2.continuousOn fun v hv => (pow_pos (Real.sqrt_pos.2 (hq v hv)) 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have e1 : Real.sqrt ((p + (p' - p) * 1) ^ 2 - b * 1 * (1 - 1)) = p' := by
    rw [show (p + (p' - p) * 1) ^ 2 - b * 1 * (1 - 1) = p' ^ 2 by ring, Real.sqrt_sq hp'.le]
  have e0 : Real.sqrt ((p + (p' - p) * 0) ^ 2 - b * 0 * (1 - 0)) = p := by
    rw [show (p + (p' - p) * 0) ^ 2 - b * 0 * (1 - 0) = p ^ 2 by ring, Real.sqrt_sq hp.le]
  rw [e1, e0]
  field_simp
  ring

/-- **[P5.G.b.2.a3]** The integral of `1/√q(v)`. -/
theorem integral_polar_log {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 < b) (hD : 0 < 4 * p * p' - b) :
    ∫ v in (0 : ℝ)..1, (Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)))⁻¹ =
      (Real.sqrt ((p' - p) ^ 2 + b))⁻¹ *
        Real.log ((p + p' + Real.sqrt ((p' - p) ^ 2 + b)) / (p + p' - Real.sqrt ((p' - p) ^ 2 + b))) := by
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt ((p' - p) ^ 2 + b) := ⟨_, rfl⟩
  have s0 : 0 < s := hs ▸ Real.sqrt_pos.2 (by positivity)
  have s2 : s ^ 2 = (p' - p) ^ 2 + b := by rw [hs, Real.sq_sqrt (by positivity)]
  rw [← hs]
  have hq : ∀ v ∈ uIcc (0 : ℝ) 1, 0 < (p + (p' - p) * v) ^ 2 - b * v * (1 - v) := fun v hv => by
    rw [uIcc_of_le zero_le_one] at hv; exact polar_pos hp hp' hD hv.1 hv.2
  have hg : ∀ v ∈ uIcc (0 : ℝ) 1, 0 < ((p' - p) ^ 2 + b) * v + (2 * p * (p' - p) - b) / 2 +
      s * Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) := fun v hv => by
    have h1 := Real.sq_sqrt (hq v hv).le
    have h2 := Real.sqrt_pos.2 (hq v hv)
    set r := Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v))
    have h3 : (((p' - p) ^ 2 + b) * v + (2 * p * (p' - p) - b) / 2) ^ 2 < (s * r) ^ 2 := by
      have : (s * r) ^ 2 - (((p' - p) ^ 2 + b) * v + (2 * p * (p' - p) - b) / 2) ^ 2 = b * (4 * p * p' - b) / 4 := by
        rw [mul_pow, s2, h1]; ring
      have h4 : 0 < b * (4 * p * p' - b) / 4 := by positivity
      linarith
    have := (abs_lt.1 (abs_lt_of_sq_lt_sq h3 (by positivity))).1
    linarith
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => s⁻¹ * Real.log (((p' - p) ^ 2 + b) * v +
      (2 * p * (p' - p) - b) / 2 + s * Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v))))
      ((Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)))⁻¹) v := by
    intro v hv
    have hr := Real.sqrt_pos.2 (hq v hv)
    have hgv := hg v hv
    have dn : HasDerivAt (fun v : ℝ => ((p' - p) ^ 2 + b) * v + (2 * p * (p' - p) - b) / 2) ((p' - p) ^ 2 + b) v := by
      simpa using ((hasDerivAt_id v).const_mul ((p' - p) ^ 2 + b)).add_const ((2 * p * (p' - p) - b) / 2)
    refine (((dn.add ((hasDerivAt_polar_root (hq v hv)).const_mul s)).log hgv.ne').const_mul _).congr_deriv ?_
    simp only [Pi.add_apply] at *
    set r := Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v))
    rw [← s2] at hgv ⊢
    field_simp
    rw [div_eq_one_iff_eq (fun h => by linarith)]
    ring
  have hc : ContinuousOn (fun v : ℝ => (Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)))⁻¹) (uIcc (0 : ℝ) 1) := by
    have c1 : Continuous fun v : ℝ => Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) := by fun_prop
    exact c1.continuousOn.inv₀ fun v hv => (Real.sqrt_pos.2 (hq v hv)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, ← mul_sub, ← Real.log_div
    (hg 1 (by simp)).ne' (hg 0 (by simp)).ne']
  have e1 : Real.sqrt ((p + (p' - p) * 1) ^ 2 - b * 1 * (1 - 1)) = p' := by
    rw [show (p + (p' - p) * 1) ^ 2 - b * 1 * (1 - 1) = p' ^ 2 by ring, Real.sqrt_sq hp'.le]
  have e0 : Real.sqrt ((p + (p' - p) * 0) ^ 2 - b * 0 * (1 - 0)) = p := by
    rw [show (p + (p' - p) * 0) ^ 2 - b * 0 * (1 - 0) = p ^ 2 by ring, Real.sqrt_sq hp.le]
  have g1 := hg 1 (by simp)
  have g0 := hg 0 (by simp)
  rw [e1] at g1 ⊢
  rw [e0] at g0 ⊢
  have hm : 0 < p + p' - s := by
    have : s ^ 2 < (p + p') ^ 2 := by rw [s2]; linarith
    linarith [(abs_lt.1 (abs_lt_of_sq_lt_sq this (by positivity))).2]
  congr 2
  rw [div_eq_div_iff g0.ne' hm.ne']
  have hb' : b = s ^ 2 - (p' - p) ^ 2 := by linarith
  rw [hb']
  ring

/-! ### The angular integrals -/

/-- **[P5.G.b.2.h3]** `T` is positive on the closed rectangle. -/
theorem angles_pos {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 < b) (hD : 0 < 4 * p * p' - b) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (θ : ℝ) : 0 < p * y + p' * (1 - y) + Real.sqrt (b * (y * (1 - y))) * Real.cos θ := by
  obtain ⟨l1, l2⟩ := polar_lower (v := 1 - y) hp hp' hb.le (by linarith [hy.2]) (by linarith [hy.1]) (Real.abs_cos_le_one θ)
  rw [sub_sub_cancel, mul_comm (1 - y) y] at l1 l2
  have g1 : 0 < (4 * p * p' - b) / (4 * p) := by positivity
  have g2 : 0 < (4 * p * p' - b) / (4 * p') := by positivity
  rcases eq_or_lt_of_le hy.1 with h | h
  · refine lt_of_lt_of_le ?_ l1; rw [← h]; simpa using g1
  · exact lt_of_lt_of_le (mul_pos g2 h) l2

/-- **[P5.G.b.2.h4]** The azimuth conditions inside the interval. -/
theorem angles_cond {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 < b) (hD : 0 < 4 * p * p' - b) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) : 0 < p * y + p' * (1 - y) ∧
      Real.sqrt (b * (y * (1 - y))) ^ 2 < (p * y + p' * (1 - y)) ^ 2 := by
  have h1 : 0 < 1 - y := sub_pos.2 hy.2
  have h0 : 0 ≤ b * (y * (1 - y)) := mul_nonneg hb.le (mul_nonneg hy.1.le h1.le)
  refine ⟨by nlinarith [mul_pos hp hy.1, mul_pos hp' h1], ?_⟩
  rw [Real.sq_sqrt h0]
  nlinarith [sq_nonneg (p * y - p' * (1 - y)), mul_pos hD (mul_pos hy.1 h1)]

/-- **[P5.G.b.2.a4]** The integral of `1/T²` over both angles, with integrability. -/
theorem integral_angles_sq {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 < b) (hD : 0 < 4 * p * p' - b) :
    IntegrableOn (fun a : ℝ × ℝ => ((p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2)⁻¹)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) ∧
    ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
      ((p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2)⁻¹ =
        Real.pi * (4 / (4 * p * p' - b)) := by
  have hc : ContinuousOn (fun a : ℝ × ℝ => ((p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2)⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) := by
    have c1 : Continuous fun a : ℝ × ℝ => (p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2) ^ 2 := by fun_prop
    exact c1.continuousOn.inv₀ fun a ha => (pow_pos (angles_pos hp hp' hb hD ha.1 a.2) 2).ne'
  have hi := (hc.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun v : ℝ => Real.pi *
    ((p + (p' - p) * v) / Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)) ^ 3)) 1
  rw [sub_self, sub_zero] at hsub
  rw [setIntegral_prod _ hi, ← integral_polar_zero hp hp' hD, ← intervalIntegral.integral_const_mul, ← hsub,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  obtain ⟨hA, hB⟩ := angles_cond hp hp' hb hD hy
  have := integral_azimuth hA hB
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at this
  simp only
  rw [this, Real.sq_sqrt (mul_nonneg hb.le (mul_nonneg hy.1.le (sub_pos.2 hy.2).le)),
    show p + (p' - p) * (1 - y) = p * y + p' * (1 - y) by ring, show b * (1 - y) * (1 - (1 - y)) = b * (y * (1 - y)) by ring]
  ring

/-- **[P5.G.b.2.a5]** The integral of `1/T` over both angles, with integrability. -/
theorem integral_angles_one {p p' b : ℝ} (hp : 0 < p) (hp' : 0 < p') (hb : 0 < b) (hD : 0 < 4 * p * p' - b) :
    IntegrableOn (fun a : ℝ × ℝ => (p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2)⁻¹)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) ∧
    ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi,
      (p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2)⁻¹ =
        Real.pi * ((Real.sqrt ((p' - p) ^ 2 + b))⁻¹ *
          Real.log ((p + p' + Real.sqrt ((p' - p) ^ 2 + b)) / (p + p' - Real.sqrt ((p' - p) ^ 2 + b)))) := by
  have hc : ContinuousOn (fun a : ℝ × ℝ => (p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2)⁻¹)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi) := by
    have c1 : Continuous fun a : ℝ × ℝ => p * a.1 + p' * (1 - a.1) + Real.sqrt (b * (a.1 * (1 - a.1))) * Real.cos a.2 := by fun_prop
    exact c1.continuousOn.inv₀ fun a ha => (angles_pos hp hp' hb hD ha.1 a.2).ne'
  have hi := (hc.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun v : ℝ => Real.pi *
    (Real.sqrt ((p + (p' - p) * v) ^ 2 - b * v * (1 - v)))⁻¹) 1
  rw [sub_self, sub_zero] at hsub
  rw [setIntegral_prod _ hi, ← integral_polar_log hp hp' hb hD, ← intervalIntegral.integral_const_mul, ← hsub,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  obtain ⟨hA, hB⟩ := angles_cond hp hp' hb hD hy
  have := integral_azimuth_one hA hB
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at this
  simp only
  rw [this, Real.sq_sqrt (mul_nonneg hb.le (mul_nonneg hy.1.le (sub_pos.2 hy.2).le)),
    show p + (p' - p) * (1 - y) = p * y + p' * (1 - y) by ring, show b * (1 - y) * (1 - (1 - y)) = b * (y * (1 - y)) by ring]
  ring

/-! ### The kernels -/

/-- **[P5.G.b.2.h5]** Linearity for three terms. -/
theorem integral_three {S : Set (ℝ × ℝ)} {f g h : ℝ × ℝ → ℝ} (hf : IntegrableOn f S) (hg : IntegrableOn g S)
    (hh : IntegrableOn h S) (c₁ c₂ c₃ : ℝ) : IntegrableOn (fun a => c₁ * f a + c₂ * g a - c₃ * h a) S ∧
      ∫ a in S, (c₁ * f a + c₂ * g a - c₃ * h a) = c₁ * (∫ a in S, f a) + c₂ * (∫ a in S, g a) - c₃ * ∫ a in S, h a := by
  have h1 : IntegrableOn (fun a => c₁ * f a + c₂ * g a) S := (hf.const_mul c₁).add (hg.const_mul c₂)
  refine ⟨h1.sub (hh.const_mul c₃), ?_⟩
  rw [integral_sub h1 (hh.const_mul c₃), integral_add (hf.const_mul c₁) (hg.const_mul c₂), integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- **[P5.G.b.2.d1]** The component of the transverse momentum of the cut quark (and of the uncut lines) along `k_T`, in the
variables of [P5.V.1.L10.3.d6]: `c_T = (1-y) k_T - l'_T`. -/
noncomputable def lCt (q X u m : ℝ) (a : ℝ × ℝ) : ℝ :=
  (1 - a.1) * m - Real.sqrt (a.1 * (1 - a.1)) * (Real.sqrt (2 * X * (u + q) - m ^ 2) * Real.cos a.2)

/-- **[P5.G.b.2.d2]** `k·K` with `K = k + q`. -/
noncomputable def lKk (x q X u m : ℝ) : ℝ := q * (x + X) - x * u - lE x X u m

/-- **[P5.G.b.2.d3]** The logarithm of the exact kernels. -/
noncomputable def lLg (x q X u m : ℝ) : ℝ :=
  Real.log ((lP x X u m + lP' x q X m + lS x q X u m) / (lP x X u m + lP' x q X m - lS x q X u m))

/-- **[P5.G.b.2.d4]** The metric kernel of the exact cut for the transverse unit vector along `k_T`, over both angles, times `2/π`. -/
noncomputable def lKT (x q X u m : ℝ) : ℝ :=
  -(2 * m * (x * q / lS x q X u m ^ 2 * (lKk x q X u m / lE x X u m +
    (2 * X * (u + q) - m ^ 2 - lKk x q X u m) * lLg x q X u m / (2 * lS x q X u m))))

/-- **[P5.G.b.2.d5]** The same for `γ⁺`. -/
noncomputable def lKP (x q X u m : ℝ) : ℝ :=
  2 * x / lE x X u m + (x / q * lK x q X u m - x * lLg x q X u m / lS x q X u m)

variable {x q X u m : ℝ}

/-- **[P5.G.b.2.b1]** The transverse component is linear in `T` and `y`. -/
theorem lCt_eq (hx : 0 < x) (hX : 0 < X) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) (a : ℝ × ℝ) :
    lCt q X u m a = (m + X * (lP' x q X m - lP x X u m) / (x * m)) * (1 - a.1) + X * lP x X u m / (x * m) -
      X / (x * m) * lT x q X u m a := by
  have hs' : 0 ≤ 2 * X * (u + q) - m ^ 2 := by linarith
  have e : Real.sqrt (lBb x q X u m * (a.1 * (1 - a.1))) =
      x * m / X * (Real.sqrt (2 * X * (u + q) - m ^ 2) * Real.sqrt (a.1 * (1 - a.1))) := by
    unfold lBb
    rw [mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul hs']
  unfold lT lCt
  rw [e]
  field_simp
  ring

/-- **[P5.G.b.2.b] The transverse kernel after the angular integrals.** The numerator is `-Q² c_T·e` with `Q² = 2xq`
[P5.G.b.1.e3], over `(2T)²`. -/
theorem lKT_integral (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    IntegrableOn (fun a => -(2 * x * q * lCt q X u m a) / (4 * lT x q X u m a ^ 2)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) ∧
    ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, -(2 * x * q * lCt q X u m a) / (4 * lT x q X u m a ^ 2) =
      Real.pi / 2 * lKT x q X u m := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  have hD' : 0 < 4 * lP x X u m * lP' x q X m - lBb x q X u m := by rw [hD]; positivity
  obtain ⟨i0, h0⟩ := integral_angles p1 p2 p3 hD'
  obtain ⟨i1, h1⟩ := integral_angles_sq p1 p2 p3 hD'
  obtain ⟨i2, h2⟩ := integral_angles_one p1 p2 p3 hD'
  have hSS : lS x q X u m ^ 2 = (lP' x q X m - lP x X u m) ^ 2 + lBb x q X u m := Real.sq_sqrt (by positivity)
  have hS0 : 0 < lS x q X u m := Real.sqrt_pos.2 (by positivity)
  change IntegrableOn (fun a : ℝ × ℝ => (1 - a.1) * (lT x q X u m a ^ 2)⁻¹) _ at i0
  change IntegrableOn (fun a : ℝ × ℝ => (lT x q X u m a ^ 2)⁻¹) _ at i1
  change IntegrableOn (fun a : ℝ × ℝ => (lT x q X u m a)⁻¹) _ at i2
  change ∫ a in _, (1 - a.1) * (lT x q X u m a ^ 2)⁻¹ = Real.pi * ((lP' x q X m - lP x X u m) / lS x q X u m ^ 3 *
    lLg x q X u m + 2 * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) / (lS x q X u m ^ 2 * _)) at h0
  change ∫ a in _, (lT x q X u m a ^ 2)⁻¹ = _ at h1
  change ∫ a in _, (lT x q X u m a)⁻¹ = Real.pi * ((lS x q X u m)⁻¹ * lLg x q X u m) at h2
  rw [hD] at h0 h1
  set C1 := m + X * (lP' x q X m - lP x X u m) / (x * m) with hC1
  set C2 := X * lP x X u m / (x * m) with hC2
  set C3 := X / (x * m) with hC3
  have hcg : ∀ a ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, -(x * q / 2) * (C1 * ((1 - a.1) * (lT x q X u m a ^ 2)⁻¹) +
      C2 * (lT x q X u m a ^ 2)⁻¹ - C3 * (lT x q X u m a)⁻¹) = -(2 * x * q * lCt q X u m a) / (4 * lT x q X u m a ^ 2) := by
    intro a ha
    have hT : lT x q X u m a ≠ 0 := (angles_pos p1 p2 p3 hD' ⟨ha.1.1.le, ha.1.2.le⟩ a.2).ne'
    rw [lCt_eq hx hX hm hs a, ← hC1, ← hC2, ← hC3]
    field_simp
    ring
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) := measurableSet_Ioo.prod measurableSet_Ioo
  obtain ⟨j1, j2⟩ := integral_three i0 i1 i2 C1 C2 C3
  refine ⟨(j1.const_mul (-(x * q / 2))).congr
    ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun a ha => hcg a ha)), ?_⟩
  rw [← setIntegral_congr_fun hmeas hcg, integral_const_mul, j2, h0, h1, h2]
  -- the two coefficients
  have hE := p4.ne'
  have k1 : C1 * (lP' x q X m - lP x X u m) - C3 * lS x q X u m ^ 2 = m * (2 * X * (u + q) - m ^ 2 - lKk x q X u m) := by
    rw [hSS, hC1, hC3]
    unfold lKk lP lP' lBb lE
    field_simp
    ring
  have k2 : C1 * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) + 2 * C2 * lS x q X u m ^ 2 =
      2 * m * x * q * lKk x q X u m := by
    rw [hSS, hC1, hC2]
    unfold lKk lP lP' lBb lE
    field_simp
    ring
  unfold lKT
  generalize lS x q X u m = S at *
  generalize lLg x q X u m = L at *
  generalize lKk x q X u m = kK at *
  generalize lE x X u m = E at *
  have t1 : -(x * q / 2) * (C1 * (Real.pi * ((lP' x q X m - lP x X u m) / S ^ 3 * L +
      2 * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) / (S ^ 2 * (2 * x * q * E)))) +
      C2 * (Real.pi * (4 / (2 * x * q * E))) - C3 * (Real.pi * (S⁻¹ * L))) =
      -(x * q / 2) * Real.pi * ((C1 * (lP' x q X m - lP x X u m) - C3 * S ^ 2) / S ^ 3 * L +
        (C1 * (lBb x q X u m - 2 * lP x X u m * (lP' x q X m - lP x X u m)) + 2 * C2 * S ^ 2) / (S ^ 2 * (x * q * E))) := by
    field_simp
    ring
  rw [t1, k1, k2]
  field_simp
  ring

/-- **[P5.G.b.2.c] The `γ⁺` kernel after the angular integrals.** The numerator is `Q² r⁺ - 2xT` [P5.G.b.1.e4]. The integral of
`1/T²` gives the term `2x/|k²|` exactly. -/
theorem lKP_integral (hx : 0 < x) (hX : 0 < X) (hu : u < 0) (hm : 0 < m) (hs : m ^ 2 < 2 * X * (u + q)) :
    ∫ a in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, (2 * x * q * ((1 - a.1) * X + x) - 2 * x * lT x q X u m a) /
      (4 * lT x q X u m a ^ 2) = Real.pi / 2 * lKP x q X u m := by
  obtain ⟨p1, p2, p3, p4, hq, hD⟩ := lP_props hx hX hu hm hs
  have hD' : 0 < 4 * lP x X u m * lP' x q X m - lBb x q X u m := by rw [hD]; positivity
  obtain ⟨i0, -⟩ := integral_angles p1 p2 p3 hD'
  obtain ⟨i1, h1⟩ := integral_angles_sq p1 p2 p3 hD'
  obtain ⟨i2, h2⟩ := integral_angles_one p1 p2 p3 hD'
  have h0 := lK_integral hx hX hu hm hs
  change IntegrableOn (fun a : ℝ × ℝ => (1 - a.1) * (lT x q X u m a ^ 2)⁻¹) _ at i0
  change IntegrableOn (fun a : ℝ × ℝ => (lT x q X u m a ^ 2)⁻¹) _ at i1
  change IntegrableOn (fun a : ℝ × ℝ => (lT x q X u m a)⁻¹) _ at i2
  change ∫ a in _, (lT x q X u m a ^ 2)⁻¹ = _ at h1
  change ∫ a in _, (lT x q X u m a)⁻¹ = Real.pi * ((lS x q X u m)⁻¹ * lLg x q X u m) at h2
  rw [hD] at h1
  have hcg : ∀ a ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi, x / q * (q ^ 2 * X / 2 * ((1 - a.1) * (lT x q X u m a ^ 2)⁻¹)) +
      x ^ 2 * q / 2 * (lT x q X u m a ^ 2)⁻¹ - x / 2 * (lT x q X u m a)⁻¹ =
      (2 * x * q * ((1 - a.1) * X + x) - 2 * x * lT x q X u m a) / (4 * lT x q X u m a ^ 2) := by
    intro a ha
    have hT : lT x q X u m a ≠ 0 := (angles_pos p1 p2 p3 hD' ⟨ha.1.1.le, ha.1.2.le⟩ a.2).ne'
    field_simp
    ring
  rw [← setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hcg,
    (integral_three (i0.const_mul (q ^ 2 * X / 2)) i1 i2 (x / q) (x ^ 2 * q / 2) (x / 2)).2, h0, h1, h2]
  unfold lKP
  have := p4.ne'
  field_simp
  ring

end DISFact.NonVac
