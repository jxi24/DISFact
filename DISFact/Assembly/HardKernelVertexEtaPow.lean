import Mathlib

/-!
# Powers at finite `i0`, uniformly in `η` (P4.h13.reg.e)

For `0 < Re s < 1` (`s = −ε`), `Re a ≥ 0` (`a = ∓iη`, `a = 0` included) and `Δ ≥ 0`:
`‖(Δ + a)^s − a^s‖ ≤ C Δ^{Re s}` with `C` independent of `a` and `Δ`. Hence
`[n₁ a^s − n₂ (Δ + a)^s]/Δ` is bounded by `C Δ^{Re s − 1}` as soon as `n₁ − n₂ = O(Δ)`.
-/

namespace DISFact.HardKernelReal

open Complex Filter Topology MeasureTheory Set

/-- **[P4.h13.reg.e1a]** The bound for the principal branch. -/
theorem norm_cpow_le_exp (z s : ℂ) :
    ‖z ^ s‖ ≤ Real.exp (Real.pi * |s.im|) * ‖z‖ ^ s.re := by
  refine (norm_cpow_le z s).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  calc -(arg z * s.im) ≤ |arg z * s.im| := neg_le_abs _
    _ = |arg z| * |s.im| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)

/-- **[P4.h13.reg.e1b]** Adding `t ≥ 0` to a number with `Re a ≥ 0` does not decrease the norm. -/
theorem norm_le_norm_add {a : ℂ} (ha : 0 ≤ a.re) {t : ℝ} (ht : 0 ≤ t) : ‖a‖ ≤ ‖(t : ℂ) + a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply,
    normSq_apply]
  simp only [add_re, add_im, ofReal_re, ofReal_im, zero_add]
  nlinarith [mul_nonneg ha ht, mul_nonneg ht ht]

/-- **[P4.h13.reg.e1c]** Nonzero numbers with `Re ≥ 0` lie in the slit plane. -/
theorem mem_slitPlane_of_re_nonneg {z : ℂ} (h : 0 ≤ z.re) (h0 : z ≠ 0) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr fun hi => h0 (Complex.ext h.symm hi)

/-- **[P4.h13.reg.e1] Uniform Hölder bound for the powers at finite `i0`.** For `0 < Re s < 1`, `Re a ≥ 0`, `Δ ≥ 0`:
`‖(Δ + a)^s − a^s‖ ≤ (3 + ‖s‖) e^{π|Im s|} Δ^{Re s}`. Used with `s = −ε`, `a = ∓iη`. -/
theorem norm_add_cpow_sub_cpow_le {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {a : ℂ} (ha : 0 ≤ a.re)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖((Δ : ℂ) + a) ^ s - a ^ s‖ ≤ (3 + ‖s‖) * Real.exp (Real.pi * |s.im|) * Δ ^ s.re := by
  set E := Real.exp (Real.pi * |s.im|) with hE
  have hE0 : 0 < E := Real.exp_pos _
  rcases hΔ.eq_or_lt with rfl | hΔ'
  · simp [Real.zero_rpow h0.ne']
  have hP : 0 < Δ ^ s.re := Real.rpow_pos_of_pos hΔ' _
  rcases le_or_gt ‖a‖ Δ with h | h
  · have b1 : ‖(Δ : ℂ) + a‖ ≤ 2 * Δ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_of_nonneg hΔ]; linarith
    have b2 : ‖(Δ : ℂ) + a‖ ^ s.re ≤ 2 * Δ ^ s.re := by
      refine (Real.rpow_le_rpow (norm_nonneg _) b1 h0.le).trans ?_
      rw [Real.mul_rpow zero_le_two hΔ]
      refine mul_le_mul_of_nonneg_right ?_ hP.le
      calc (2 : ℝ) ^ s.re ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two h1.le
        _ = 2 := Real.rpow_one 2
    have b3 : ‖a‖ ^ s.re ≤ Δ ^ s.re := Real.rpow_le_rpow (norm_nonneg _) h h0.le
    calc _ ≤ ‖((Δ : ℂ) + a) ^ s‖ + ‖a ^ s‖ := norm_sub_le _ _
      _ ≤ E * (2 * Δ ^ s.re) + E * Δ ^ s.re :=
        add_le_add ((norm_cpow_le_exp _ _).trans (mul_le_mul_of_nonneg_left b2 hE0.le))
          ((norm_cpow_le_exp _ _).trans (mul_le_mul_of_nonneg_left b3 hE0.le))
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg s) hE0.le) hP.le]
  · have hz : ∀ t : ℝ, 0 ≤ t → ‖a‖ ≤ ‖((t * Δ : ℝ) : ℂ) + a‖ := fun t ht =>
      norm_le_norm_add ha (mul_nonneg ht hΔ)
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => (((t * Δ : ℝ) : ℂ) + a) ^ s)
        (s * (((t * Δ : ℝ) : ℂ) + a) ^ (s - 1) * Δ) (Icc 0 1) t := by
      intro t ht
      have hsl : ((t * Δ : ℝ) : ℂ) + a ∈ slitPlane := by
        refine mem_slitPlane_of_re_nonneg ?_ (norm_pos_iff.1 ((hΔ'.trans h).trans_le (hz t ht.1)))
        rw [add_re, ofReal_re]
        exact add_nonneg (mul_nonneg ht.1 hΔ) ha
      have hl : HasDerivAt (fun t : ℝ => ((t * Δ : ℝ) : ℂ) + a) (Δ : ℂ) t := by
        have := ((hasDerivAt_id t).mul_const Δ).ofReal_comp.add_const a
        simpa using this
      exact ((hasStrictDerivAt_cpow_const hsl).hasDerivAt.comp t hl).hasDerivWithinAt
    have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖s * (((t * Δ : ℝ) : ℂ) + a) ^ (s - 1) * Δ‖ ≤ ‖s‖ * E * Δ ^ s.re := by
      intro t ht
      have e1 : ‖(((t * Δ : ℝ) : ℂ) + a) ^ (s - 1)‖ ≤ E * Δ ^ (s.re - 1) := by
        refine (norm_cpow_le_exp _ _).trans ?_
        simp only [sub_re, sub_im, one_re, one_im, sub_zero]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hΔ' (h.le.trans (hz t ht.1)) (by linarith)) hE0.le
      have e2 : Δ ^ (s.re - 1) * Δ = Δ ^ s.re := by
        rw [Real.rpow_sub_one hΔ'.ne', div_mul_cancel₀ _ hΔ'.ne']
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hΔ]
      calc _ ≤ ‖s‖ * (E * Δ ^ (s.re - 1)) * Δ := by gcongr
        _ = ‖s‖ * E * (Δ ^ (s.re - 1) * Δ) := by ring
        _ = _ := by rw [e2]
    have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
    simp only [one_mul, zero_mul, ofReal_zero, zero_add] at key
    exact key.trans (by nlinarith [mul_pos hE0 hP])

/-- **[P4.h13.reg.e2a] The integrand after the `l_T` integral, uniformly in `a`.** The relation needed between the
numerators is `n₁ − n₂ = O(Δ)`; then `[n₁ a^s − n₂ (Δ + a)^s]/Δ = O(Δ^{Re s − 1})`, with a constant that
does not depend on `a`. -/
theorem norm_region_integrand_le {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {a : ℂ} (ha : 0 ≤ a.re) (ha1 : ‖a‖ ≤ 1)
    {Δ D K : ℝ} (hΔ : 0 < Δ) (hD : Δ ≤ D) {n₁ n₂ : ℂ} (hn₁ : ‖n₁‖ ≤ K) (hn : ‖n₁ - n₂‖ ≤ K * Δ) :
    ‖(n₁ * a ^ s - n₂ * ((Δ : ℂ) + a) ^ s) / Δ‖ ≤
      K * (4 + D + ‖s‖) * Real.exp (Real.pi * |s.im|) * Δ ^ (s.re - 1) := by
  set E := Real.exp (Real.pi * |s.im|) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hK : 0 ≤ K := (norm_nonneg _).trans hn₁
  have hP : 0 < Δ ^ (s.re - 1) := Real.rpow_pos_of_pos hΔ _
  have e2 : Δ ^ s.re = Δ ^ (s.re - 1) * Δ := by
    rw [Real.rpow_sub_one hΔ.ne', div_mul_cancel₀ _ hΔ.ne']
  have hw : ‖(Δ : ℂ) + a‖ ≤ D + 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg hΔ.le]; linarith
  have hD1 : 0 < D + 1 := by linarith
  have b2 : ‖((Δ : ℂ) + a) ^ s‖ ≤ E * ((D + 1) * Δ ^ (s.re - 1)) := by
    refine (norm_cpow_le_exp _ _).trans (mul_le_mul_of_nonneg_left ?_ hE0.le)
    refine (Real.rpow_le_rpow (norm_nonneg _) hw h0.le).trans ?_
    have : (D + 1) ^ s.re = (D + 1) * (D + 1) ^ (s.re - 1) := by
      rw [Real.rpow_sub_one hD1.ne', mul_div_cancel₀ _ hD1.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hΔ (by linarith) (by linarith)) hD1.le
  have b1 := norm_add_cpow_sub_cpow_le h0 h1 ha hΔ.le
  rw [← hE, e2] at b1
  rw [norm_div, norm_real, Real.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
  have e : n₁ * a ^ s - n₂ * ((Δ : ℂ) + a) ^ s =
      -(n₁ * (((Δ : ℂ) + a) ^ s - a ^ s)) + (n₁ - n₂) * ((Δ : ℂ) + a) ^ s := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul]
  calc _ ≤ K * ((3 + ‖s‖) * E * (Δ ^ (s.re - 1) * Δ)) + K * Δ * (E * ((D + 1) * Δ ^ (s.re - 1))) := by
        gcongr
    _ = _ := by ring

/-- **[P4.h13.reg.e2b]** The bound `(x (1 − x) q)^{σ − 1}` is integrable on `(0, 1)` for `σ > 0`. -/
theorem integrableOn_rpow_endpoint {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ => (x * (1 - x) * q) ^ (σ - 1)) (Ioo 0 1) := by
  have h := betaIntegral_convergent (u := (σ : ℂ)) (v := (σ : ℂ)) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  refine IntegrableOn.congr_fun (h.norm.mul_const (q ^ (σ - 1))) ?_ measurableSet_Ioo
  intro x hx
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  dsimp only
  rw [norm_mul, show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hx.1, norm_cpow_eq_rpow_re_of_pos h1x,
    Real.mul_rpow (mul_pos hx.1 h1x).le hq.le, Real.mul_rpow hx.1.le h1x.le]
  simp

end DISFact.HardKernelReal
