import DISFact.Assembly.UVStruckKernel

/-!
# [R.15a.3.p3.s34]–[R.15a.3.p3.s38] The struck-line loop on either side of the cut (B95)

The kernel [R.15a.3.p3.s04]–[R.15a.3.p3.s08] with the propagators of the right side, `D − iη`. No complex conjugation of
limits is needed: `(D − iη)(D' − iη) = (−D + iη)(−D' + iη)`, and `minusValue_struck` allows any real `P0`, `E₁`, `E₂`.
-/

namespace DISFact

open MeasureTheory Filter Complex
open scoped Topology

namespace LF

/-- **[R.15a.3.p3.s34]** The sign of `iη` left (`true`) and right of the cut. -/
def sideSg (left : Bool) : ℂ := if left then 1 else -1

/-- **[R.15a.3.p3.s34] The struck-line loop integral** [R.15a.3.p3.s04] on the side `left`. -/
noncomputable def struckLoopS (left : Bool) (e : Fin 4 → ℂ) (κ ρ Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2))
    (η : ℝ) : ℂ :=
  minusValue (fun _ : Unit => true) fun m : Unit → ℝ =>
    ((e 1 * lm + e 2 * (lT 0 : ℝ) + e 3 * (lT 1 : ℝ)) + e 0 * ((κ * m default + ρ : ℝ) : ℂ)) /
      ((((2 * (κ * m default + ρ) * lm - ‖lT‖ ^ 2 : ℝ) : ℂ) + sideSg left * (η * I)) *
        (((2 * (‖PT‖ ^ 2 / (2 * Pm) - (κ * m default + ρ)) * (Pm - lm) - ‖PT - lT‖ ^ 2 : ℝ) : ℂ) +
          sideSg left * (η * I)))

/-- **[R.15a.3.p3.s34]** Left of the cut this is [R.15a.3.p3.s04]. -/
theorem struckLoopS_true (e : Fin 4 → ℂ) (κ ρ Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    struckLoopS true e κ ρ Pm lm PT lT η = struckLoop e κ ρ Pm lm PT lT η := by
  simp only [struckLoopS, struckLoop, sideSg, ite_true, one_mul]

/-- **[R.15a.3.p3.s34]** Right of the cut: the form of `minusValue_struck` with all signs reversed. -/
theorem struckLoopS_false (e : Fin 4 → ℂ) (κ ρ Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    struckLoopS false e κ ρ Pm lm PT lT η = minusValue (fun _ : Unit => true) fun m : Unit → ℝ =>
      ((e 1 * lm + e 2 * (lT 0 : ℝ) + e 3 * (lT 1 : ℝ)) + -e 0 * ((-κ * m default + -ρ : ℝ) : ℂ)) /
        ((((2 * (-κ * m default + -ρ) * lm - -‖lT‖ ^ 2 : ℝ) : ℂ) + η * I) *
          (((2 * (-(‖PT‖ ^ 2 / (2 * Pm)) - (-κ * m default + -ρ)) * (Pm - lm) - -‖PT - lT‖ ^ 2 : ℝ) : ℂ) + η * I)) := by
  unfold struckLoopS
  refine congrArg _ (funext fun m => ?_)
  simp only [sideSg, Bool.false_eq_true, ite_false]
  refine congrArg₂ (· / ·) ?_ ?_
  · push_cast; ring
  · push_cast; ring

end LF

namespace GE

open LF

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.s35]** [R.15a.3.p3.s05] with any coefficient `κ` of `iη` in the denominator. -/
theorem uvBarInput_of_pole' {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {F : ℂ} {Pm κ : ℝ} (hP : 0 < Pm)
    {c : EuclideanSpace ℝ (Fin 2)} {M : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ}
    (hM : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => M q.1 q.2)
    (hval : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η =
      F * M v η / (((-(Pm * ‖v - c‖ ^ 2) : ℝ) : ℂ) + (η * κ : ℝ) * I)) {tt : ℝ} (htt : ‖c‖ ^ 2 < tt) :
    uvBarInput t u ℓ 0 tt = (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F * M (circlePt tt φ) 0 / (((-(Pm * ‖circlePt tt φ - c‖ ^ 2) : ℝ) : ℂ) + ((0 : ℝ) * κ : ℝ) * I) := by
  have hcp := continuous_circlePt tt
  have hre : ∀ φ η : ℝ, ((-(Pm * ‖circlePt tt φ - c‖ ^ 2) : ℝ) : ℂ) + (η * κ : ℝ) * I ≠ 0 := by
    intro φ η h2
    have h3 := congrArg Complex.re h2
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, zero_re] at h3
    exact mul_ne_zero hP.ne' (circlePt_sub_ne htt φ) (neg_eq_zero.mp h3)
  have kM : Continuous fun q : ℝ × ℝ => M (circlePt tt q.2) q.1 :=
    hM.comp ((hcp.comp continuous_snd).prodMk continuous_fst)
  have kn : Continuous fun q : ℝ × ℝ => ‖circlePt tt q.2 - c‖ ^ 2 :=
    (((hcp.comp continuous_snd).sub continuous_const).norm).pow 2
  have kd : Continuous fun q : ℝ × ℝ =>
      ((-(Pm * ‖circlePt tt q.2 - c‖ ^ 2) : ℝ) : ℂ) + (q.1 * κ : ℝ) * I :=
    (Complex.continuous_ofReal.comp (continuous_const.mul kn).neg).add
      ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)).mul continuous_const)
  have hJ : Continuous (Function.uncurry fun (η φ : ℝ) => F * M (circlePt tt φ) η /
      (((-(Pm * ‖circlePt tt φ - c‖ ^ 2) : ℝ) : ℂ) + (η * κ : ℝ) * I)) :=
    (continuous_const.mul kM).div kd fun q => hre q.2 q.1
  rw [uvBarInput_zero_eq]
  refine Tendsto.limUnder_eq ?_
  have hI := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hJ 0 (2 * Real.pi)).tendsto 0
  refine ((hI.mono_left nhdsWithin_le_nhds).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  simp only [fun φ => hval (circlePt tt φ) η hη]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p3.s36]** [R.15a.3.p3.s06] right of the cut: the opposite sign. -/
theorem uvLogCoeff_struckLoopS_false {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {C : ℂ} {e : Fin 4 → ℂ}
    {s ρ Pm lm : ℝ} {PT : EuclideanSpace ℝ (Fin 2)} (hs : s = 1 ∨ s = -1) (h0 : 0 < lm) (h1 : lm < Pm)
    (h : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η = C * struckLoopS false e s ρ Pm lm PT (s • v) η) :
    uvLogCoeff (uvBarInput t u ℓ 0) = C * -(Real.pi * I / Pm) * ((lm / Pm : ℝ) : ℂ) *
      (e 0 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) : ℂ) + e 1 * Pm + e 2 * (PT 0 : ℝ) + e 3 * (PT 1 : ℝ)) := by
  have hP : 0 < Pm := h0.trans h1
  have hsm : 0 < Pm - lm := sub_pos.mpr h1
  have hs0 : -s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsa' : |-s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsa : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set P0 := ‖PT‖ ^ 2 / (2 * Pm) with hP0
  set c : EuclideanSpace ℝ (Fin 2) := (s * (lm / Pm)) • PT with hc
  have hrel : ∀ v, ‖struckRel Pm lm PT (s • v)‖ ^ 2 = ‖v - c‖ ^ 2 := by
    intro v
    have : struckRel Pm lm PT (s • v) = s • (v - c) := by
      rw [struckRel, hc, smul_sub, smul_smul, ← mul_assoc, hss, one_mul]
    rw [this, norm_smul, Real.norm_eq_abs, hsa, one_mul]
  have hns : ∀ v : EuclideanSpace ℝ (Fin 2), ‖s • v‖ ^ 2 = ‖v‖ ^ 2 := fun v => by
    rw [norm_smul, Real.norm_eq_abs, hsa, one_mul]
  obtain ⟨M, hMd⟩ : ∃ M : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ, ∀ v η, M v η =
    (e 1 * lm + e 2 * ((s • v) 0 : ℝ) + e 3 * ((s • v) 1 : ℝ)) +
      -e 0 * struckPole (-s) (-P0) (-‖s • v‖ ^ 2) (-‖PT - s • v‖ ^ 2) lm (Pm - lm) η := ⟨_, fun _ _ => rfl⟩
  have hden : ∀ v, 2 * lm * (Pm - lm) * -P0 - lm * -‖PT - s • v‖ ^ 2 - (Pm - lm) * -‖s • v‖ ^ 2 =
      Pm * ‖v - c‖ ^ 2 := fun v => by
    have := struck_virtual_denom h0.ne' hsm.ne' hP.ne' PT (s • v)
    rw [hrel] at this
    linear_combination -this
  have hval : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η =
      C * (Real.pi * I) * M v η / (((-(Pm * ‖v - c‖ ^ 2) : ℝ) : ℂ) + (η * -Pm : ℝ) * I) := by
    intro v η hη
    rw [h v η hη, struckLoopS_false, minusValue_struck (ι := Unit) _ (-e 0) hη hs0 h0 hsm, hsa', hden, hMd,
      show lm + (Pm - lm) = Pm by ring, ofReal_one, one_mul,
      show ((-(Pm * ‖v - c‖ ^ 2) : ℝ) : ℂ) + (η * -Pm : ℝ) * I =
        -(((Pm * ‖v - c‖ ^ 2 : ℝ) : ℂ) + (η * Pm : ℝ) * I) by push_cast; ring, div_neg]
    ring
  have hcomp : ∀ i : Fin 2, Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (((s • q.1) i : ℝ) : ℂ) :=
    fun i => Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_fst.const_smul s))
  have hM : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => M q.1 q.2 := by
    have k2 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ =>
        struckPole (-s) (-P0) (-‖s • q.1‖ ^ 2) (-‖PT - s • q.1‖ ^ 2) lm (Pm - lm) q.2 := by
      unfold struckPole
      split_ifs <;> fun_prop
    simp only [hMd]
    exact (((continuous_const.add (continuous_const.mul (hcomp 0))).add
      (continuous_const.mul (hcomp 1)))).add (continuous_const.mul k2)
  have hin2 : ∃ a b₀ b₁ g : ℂ, (∀ v : EuclideanSpace ℝ (Fin 2), M v 0 =
      a + b₀ * (v 0 : ℝ) + b₁ * (v 1 : ℝ) + g * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
    have hq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖PT - s • v‖ ^ 2 =
        ‖PT‖ ^ 2 - 2 * s * (PT 0 * v 0 + PT 1 * v 1) + ‖v‖ ^ 2 := by
      intro v
      rw [norm_sub_sq_two]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.smul_apply,
        smul_eq_mul]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hss
    by_cases hsp : 0 < -s
    · refine ⟨e 1 * lm + e 0 * ((P0 - ‖PT‖ ^ 2 / (2 * (Pm - lm)) : ℝ) : ℂ),
        e 2 * s + e 0 * ((s * PT 0 / (Pm - lm) : ℝ) : ℂ), e 3 * s + e 0 * ((s * PT 1 / (Pm - lm) : ℝ) : ℂ),
        -(e 0 * ((1 / (2 * (Pm - lm)) : ℝ) : ℂ)), fun v => ?_⟩
      simp only [hMd, struckPole, ite_eq_left hsp, hq, PiLp.smul_apply, smul_eq_mul]
      have c2 : (Pm : ℂ) - lm ≠ 0 := by exact_mod_cast hsm.ne'
      push_cast
      field_simp
      ring
    · refine ⟨e 1 * lm, e 2 * s, e 3 * s, e 0 * ((1 / (2 * lm) : ℝ) : ℂ), fun v => ?_⟩
      simp only [hMd, struckPole, ite_eq_right hsp, hns, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring
  obtain ⟨a, b₀, b₁, g, hq⟩ := hin2
  set F : ℂ := C * -(Real.pi * I / Pm) with hF
  have cP : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have key := uvLogCoeff_of_average (G := uvBarInput t u ℓ 0) (c := c) (F * a) (F * b₀) (F * b₁) (F * g) (by
    filter_upwards [eventually_gt_atTop (‖c‖ ^ 2)] with tt hgt
    rw [uvBarInput_of_pole' hP hM hval hgt]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hn : ((‖circlePt tt φ - c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (circlePt_sub_ne hgt φ)
    simp only [hq, hF]
    generalize ‖circlePt tt φ - c‖ ^ 2 = D at hn ⊢
    rw [zero_mul, ofReal_zero, zero_mul, add_zero, ofReal_neg, ofReal_mul]
    generalize ((‖circlePt tt φ‖ ^ 2 : ℝ) : ℂ) = X
    generalize ((circlePt tt φ 0 : ℝ) : ℂ) = X0
    generalize ((circlePt tt φ 1 : ℝ) : ℂ) = X1
    rw [div_eq_div_iff (neg_ne_zero.mpr (mul_ne_zero cP hn)) hn]
    field_simp
    ring)
  rw [key, show F * a + F * b₀ * (c 0 : ℝ) + F * b₁ * (c 1 : ℝ) + F * g * ((‖c‖ ^ 2 : ℝ) : ℂ) = F * M c 0 by
    rw [hq]; ring]
  have hsc : s • c = (lm / Pm) • PT := by rw [hc, smul_smul, ← mul_assoc, hss, one_mul]
  have hpole : struckPole (-s) (-P0) (-‖s • c‖ ^ 2) (-‖PT - s • c‖ ^ 2) lm (Pm - lm) 0 =
      -((lm / Pm * P0 : ℝ) : ℂ) := by
    have n1 : ‖s • c‖ ^ 2 = (lm / Pm) ^ 2 * ‖PT‖ ^ 2 := by
      rw [hsc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have n2 : ‖PT - s • c‖ ^ 2 = (1 - lm / Pm) ^ 2 * ‖PT‖ ^ 2 := by
      rw [hsc, show PT - (lm / Pm) • PT = (1 - lm / Pm) • PT by rw [sub_smul, one_smul], norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    rw [n1, n2, struckPole, hP0, ← ofReal_neg]
    have := hsm.ne'
    have := hP.ne'
    have := h0.ne'
    split_ifs
    · rw [zero_div, ofReal_zero, zero_mul, add_zero]
      congr 1
      field_simp
      ring
    · rw [zero_div, ofReal_zero, zero_mul, sub_zero]
      congr 1
      field_simp
  rw [hMd, hpole]
  simp only [hsc, PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- **[R.15a.3.p3.s37]** [R.15a.3.p3.s07] right of the cut. -/
theorem uvLogCoeff_struckLoopS_false_outside {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {C : ℂ}
    {e : Fin 4 → ℂ} {s ρ Pm lm : ℝ} {PT : EuclideanSpace ℝ (Fin 2)} (hs : s = 1 ∨ s = -1) (hP : Pm ≠ 0)
    (h0 : lm * (Pm - lm) < 0)
    (h : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η = C * struckLoopS false e s ρ Pm lm PT (s • v) η) :
    uvLogCoeff (uvBarInput t u ℓ 0) = 0 := by
  have hs0 : -s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine uvLogCoeff_of_free (G := C * if -s * lm < 0 then
    -(Real.pi * I * -e 0) / (2 * (-s : ℝ) * lm * (Pm - lm : ℝ)) else 0) fun v η hη => ?_
  rw [h v η hη, struckLoopS_false, minusValue_struck_outside (ι := Unit) _ (-e 0) hη hs0 h0 (by rwa [add_sub_cancel])]

/-- **[R.15a.3.p3.s38]** The `l⁻` integral from the value inside `(0, P⁻)` and the zero outside (the last step of
[R.15a.3.p3.s08]). -/
theorem integral_uvLogCoeff_affine {A : ℝ → ℂ} {D : ℂ} {s r Pm : ℝ} (hs : s = 1 ∨ s = -1) (hP : 0 < Pm)
    (h1 : ∀ l, 0 < s * l + r → s * l + r < Pm → A l = ((((s * l + r) / Pm : ℝ) : ℂ)) * D)
    (h2 : ∀ l, (s * l + r) * (Pm - (s * l + r)) < 0 → A l = 0) : ∫ l, A l = Pm / 2 * D := by
  let g : ℝ → ℂ := fun x => Set.indicator (Set.Ioo 0 Pm) (fun x => ((x / Pm : ℝ) : ℂ) * D) x
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hne : ∀ c : ℝ, ∀ᵐ l : ℝ, l ≠ c := fun c => compl_mem_ae_iff.mpr (measure_singleton c)
  have hae : ∀ᵐ l : ℝ, A l = g (s * l + r) := by
    filter_upwards [hne (-r / s), hne ((Pm - r) / s)] with l k1 k2
    have k1 : s * l + r ≠ 0 := fun hh => k1 (by field_simp; linarith)
    have k2 : s * l + r ≠ Pm := fun hh => k2 (by field_simp; linarith)
    by_cases hm : s * l + r ∈ Set.Ioo 0 Pm
    · rw [h1 l hm.1 hm.2]
      simp only [g, Set.indicator_of_mem hm]
    · simp only [g, Set.indicator_of_notMem hm]
      refine h2 l ?_
      rcases lt_or_gt_of_ne k1 with k | k
      · exact mul_neg_of_neg_of_pos k (by linarith)
      · have : Pm < s * l + r := lt_of_le_of_ne (not_lt.mp fun hh => hm ⟨k, hh⟩) (Ne.symm k2)
        exact mul_neg_of_pos_of_neg k (by linarith)
  rw [integral_congr_ae hae]
  have hsub : ∫ l : ℝ, g (s * l + r) = ∫ x : ℝ, g x := by
    have h1 := Measure.integral_comp_mul_left (fun x => g (x + r)) s
    have h2 := integral_add_right_eq_self (μ := (volume : Measure ℝ)) g r
    rw [h1, h2]
    rcases hs with rfl | rfl <;> simp
  rw [hsub]
  simp only [g]
  rw [integral_indicator measurableSet_Ioo, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hP.le, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_div, integral_id]
  have cP : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  push_cast
  field_simp
  ring

/-- **[R.15a.3.p3.s38] The `l⁻` integral** [R.15a.3.p3.s08] on either side of the cut. -/
theorem integral_uvLogCoeff_struckLoopS (left : Bool) {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : ℝ → LoopMomenta Γ} {C : ℂ}
    {e : Fin 4 → ℂ} {s r Pm : ℝ} {ρ : ℝ → ℝ} {PT : EuclideanSpace ℝ (Fin 2)} (hs : s = 1 ∨ s = -1)
    (hC : Pm ≤ 0 → C = 0 ∨ e = 0)
    (h : ∀ l v, ∀ η : ℝ, 0 < η →
      uvBarPoint t u (ℓ l) 0 0 v η = C * struckLoopS left e s (ρ l) Pm (s * l + r) PT (s • v) η) :
    ∫ l : ℝ, uvLogCoeff (uvBarInput t u (ℓ l) 0) = C * (sideSg left * (Real.pi * I / 2)) *
      (e 0 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) : ℂ) + e 1 * Pm + e 2 * (PT 0 : ℝ) + e 3 * (PT 1 : ℝ)) := by
  cases left
  · rcases le_or_gt Pm 0 with hP | hP
    · have hz : ∀ l, uvLogCoeff (uvBarInput t u (ℓ l) 0) = 0 := fun l =>
        uvLogCoeff_of_free (G := 0) fun v η hη => by
          rw [h l v η hη]
          rcases hC hP with h0 | h0
          · rw [h0, zero_mul]
          · have h2 : minusValue (fun _ : Unit => true) (fun _ : Unit → ℝ => (0 : ℂ)) = 0 := by
              rw [minusValue_unique (ι := Unit) (fun _ => 0)]
              simp only [mul_zero, integral_zero]
              exact tendsto_const_nhds.limUnder_eq
            simp only [h0, struckLoopS, Pi.zero_apply, zero_mul, add_zero, zero_div, h2, mul_zero]
      rcases hC hP with h0 | h0 <;> simp [hz, h0]
    · have cP : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
      rw [integral_uvLogCoeff_affine (D := C * -(Real.pi * I / Pm) *
        (e 0 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) : ℂ) + e 1 * Pm + e 2 * (PT 0 : ℝ) + e 3 * (PT 1 : ℝ))) hs hP
        (fun l h0 h1 => by rw [uvLogCoeff_struckLoopS_false hs h0 h1 (h l)]; ring)
        fun l h0 => uvLogCoeff_struckLoopS_false_outside hs hP.ne' h0 (h l)]
      generalize e 0 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) : ℂ) + e 1 * Pm + e 2 * (PT 0 : ℝ) + e 3 * (PT 1 : ℝ) = Φ
      simp only [sideSg, Bool.false_eq_true, ite_false]
      field_simp
  · rw [integral_uvLogCoeff_struckLoop hs hC fun l v η hη => (h l v η hη).trans (by rw [struckLoopS_true])]
    simp only [sideSg, ite_true, one_mul]

end GE

end DISFact
