import DISFact.Assembly.LinePolesShell
import DISFact.Assembly.WitnessStruckPole
import DISFact.Assembly.UVCancelVertexFrame
import Mathlib.Analysis.Complex.Poisson

/-!
# [R.15a.3.p3.s01]–[R.15a.3.p3.s08] The struck-line loop: shell average, `A₀` and its `l⁻` integral (B95)

No Feynman rules. The virtual loop of a cut quark line of momentum `P`, `P² = 0`, with the numerator linear in the
gluon momentum `l` (residue rule [GE.E27s]). After the `l⁺` integral the integrand is `N(v)/|v − x P_T|²`,
`x = l⁻/P⁻`. The circle average is exact (Poisson kernel), and `A₀` is the numerator at the collinear point `l = x P`.
So `∫ dl⁻ A₀` is `P⁻/2` times the numerator at `P`, also for `P_T ≠ 0`. The sign of the loop coefficient and the pole
on which the contour closes drop out.
-/

open MeasureTheory Filter Finset Complex
open scoped Topology

namespace DISFact

namespace LF

/-- **[R.15a.3.p3.s01]** The components of the point of the circle. -/
theorem circlePt_apply (tt φ : ℝ) :
    circlePt tt φ 0 = √tt * Real.cos φ ∧ circlePt tt φ 1 = √tt * Real.sin φ := by
  simp [circlePt]

/-- **[R.15a.3.p3.s01]** The square distance in components. -/
theorem norm_sub_sq_two (v c : EuclideanSpace ℝ (Fin 2)) :
    ‖v - c‖ ^ 2 = (v 0 - c 0) ^ 2 + (v 1 - c 1) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- **[R.15a.3.p3.s01]** Points of a large circle are away from `c`. -/
theorem circlePt_sub_ne {c : EuclideanSpace ℝ (Fin 2)} {tt : ℝ} (h : ‖c‖ ^ 2 < tt) (φ : ℝ) :
    ‖circlePt tt φ - c‖ ^ 2 ≠ 0 := by
  intro h0
  have h1 : circlePt tt φ = c := by simpa [sub_eq_zero] using h0
  have h2 := norm_circlePt ((sq_nonneg _).trans h.le) φ
  rw [h1] at h2
  exact h.ne h2

/-- **[R.15a.3.p3.s02] The exact circle average** of a linear function over `|v − c|²` (Poisson kernel). -/
theorem average_linear_div {c : EuclideanSpace ℝ (Fin 2)} {tt : ℝ} (h : ‖c‖ ^ 2 < tt) (a b₀ b₁ : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (a + b₀ * (circlePt tt φ 0 : ℝ) + b₁ * (circlePt tt φ 1 : ℝ)) / ((‖circlePt tt φ - c‖ ^ 2 : ℝ) : ℂ) =
        (a + b₀ * (c 0 : ℝ) + b₁ * (c 1 : ℝ)) / ((tt - ‖c‖ ^ 2 : ℝ) : ℂ) := by
  have ht : 0 ≤ tt := (sq_nonneg _).trans h.le
  have hd : (tt - ‖c‖ ^ 2) ≠ 0 := (sub_pos.mpr h).ne'
  have hcn : ‖c‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  set w : ℂ := ⟨c 0, c 1⟩ with hw
  have hwn : ‖w‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, hcn]; ring
  have hwb : w ∈ Metric.ball (0 : ℂ) (√tt) := by
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [hwn, Real.sq_sqrt ht]; exact h)
  let p : ℝ → ℝ := fun φ => (‖circlePt tt φ - c‖ ^ 2)⁻¹
  have hpc : Continuous p := Continuous.inv₀
    (((continuous_circlePt tt).sub continuous_const).norm.pow 2) (circlePt_sub_ne h)
  have hv : ∀ i : Fin 2, Continuous fun φ => circlePt tt φ i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_circlePt tt)
  have hK : ∀ φ, poissonKernel 0 w (circleMap 0 (√tt) φ) = (tt - ‖c‖ ^ 2) * p φ := by
    intro φ
    have e1 : ‖circleMap 0 (√tt) φ‖ ^ 2 = tt := by
      rw [norm_circleMap_zero, sq_abs, Real.sq_sqrt ht]
    have e2 : ‖circleMap 0 (√tt) φ - w‖ ^ 2 = ‖circlePt tt φ - c‖ ^ 2 := by
      rw [norm_sub_sq_two, (circlePt_apply tt φ).1, (circlePt_apply tt φ).2,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [circleMap, hw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    rw [poissonKernel_def]
    simp only [sub_zero]
    rw [e1, e2, hwn, div_eq_mul_inv]
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  -- the average of `1`
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), p φ = 2 * Real.pi / (tt - ‖c‖ ^ 2) := by
    have := DiffContOnCl.circleAverage_poissonKernel_smul (f := fun _ : ℂ => (1 : ℝ → ℂ) 0)
      (R := √tt) (c := 0) (w := w) diffContOnCl_const hwb
    simp only [Real.circleAverage_def, Pi.smul_apply', hK, Pi.one_apply, Complex.real_smul, mul_one] at this
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at this
    have h2 : (2 * Real.pi)⁻¹ * ((tt - ‖c‖ ^ 2) * ∫ φ in (0 : ℝ)..(2 * Real.pi), p φ) = 1 := by
      exact_mod_cast this
    field_simp at h2 ⊢
    linarith
  -- the average of `z`
  have hz : (∫ φ in (0 : ℝ)..(2 * Real.pi), p φ * circlePt tt φ 0 = 2 * Real.pi / (tt - ‖c‖ ^ 2) * c 0) ∧
      ∫ φ in (0 : ℝ)..(2 * Real.pi), p φ * circlePt tt φ 1 = 2 * Real.pi / (tt - ‖c‖ ^ 2) * c 1 := by
    have := DiffContOnCl.circleAverage_poissonKernel_smul (f := fun z : ℂ => z)
      (R := √tt) (c := 0) (w := w) differentiable_id.diffContOnCl hwb
    simp only [Real.circleAverage_def, Pi.smul_apply', hK] at this
    have e : ∀ φ : ℝ, ((tt - ‖c‖ ^ 2) * p φ) • circleMap 0 (√tt) φ =
        (((tt - ‖c‖ ^ 2) * (p φ * circlePt tt φ 0) : ℝ) : ℂ) +
          (((tt - ‖c‖ ^ 2) * (p φ * circlePt tt φ 1) : ℝ) : ℂ) * I := by
      intro φ
      rw [(circlePt_apply tt φ).1, (circlePt_apply tt φ).2]
      simp only [circleMap, zero_add, Complex.exp_mul_I, Complex.real_smul]
      push_cast
      ring
    simp only [e] at this
    have c0 : Continuous fun φ => (((tt - ‖c‖ ^ 2) * (p φ * circlePt tt φ 0) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.mul (hpc.mul (hv 0)))
    have c1 : Continuous fun φ => (((tt - ‖c‖ ^ 2) * (p φ * circlePt tt φ 1) : ℝ) : ℂ) * I :=
      (Complex.continuous_ofReal.comp (continuous_const.mul (hpc.mul (hv 1)))).mul continuous_const
    rw [intervalIntegral.integral_add (c0.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
    rw [Complex.real_smul] at this
    generalize (∫ φ in (0 : ℝ)..(2 * Real.pi), p φ * circlePt tt φ 0) = X at this ⊢
    generalize (∫ φ in (0 : ℝ)..(2 * Real.pi), p φ * circlePt tt φ 1) = Y at this ⊢
    have r : (2 * Real.pi)⁻¹ * ((tt - ‖c‖ ^ 2) * X) = c 0 := by
      have := congrArg Complex.re this
      simpa only [re_ofReal_mul, add_re, ofReal_re, mul_re, I_re, I_im, mul_zero, ofReal_im, mul_one,
        sub_self, add_zero, zero_mul, sub_zero, hw] using this
    have i : (2 * Real.pi)⁻¹ * ((tt - ‖c‖ ^ 2) * Y) = c 1 := by
      have := congrArg Complex.im this
      simpa only [im_ofReal_mul, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
        zero_add, add_zero, zero_mul, hw] using this
    constructor
    · rw [← r]; field_simp
    · rw [← i]; field_simp
  have e : ∀ φ : ℝ, (a + b₀ * (circlePt tt φ 0 : ℝ) + b₁ * (circlePt tt φ 1 : ℝ)) /
      ((‖circlePt tt φ - c‖ ^ 2 : ℝ) : ℂ) =
        a * (p φ : ℂ) + b₀ * ((p φ * circlePt tt φ 0 : ℝ) : ℂ) + b₁ * ((p φ * circlePt tt φ 1 : ℝ) : ℂ) := by
    intro φ
    simp only [p]
    push_cast
    ring
  simp only [e]
  have k0 : Continuous fun φ => a * (p φ : ℂ) := continuous_const.mul (Complex.continuous_ofReal.comp hpc)
  have k1 : Continuous fun φ => b₀ * ((p φ * circlePt tt φ 0 : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hpc.mul (hv 0)))
  have k2 : Continuous fun φ => b₁ * ((p φ * circlePt tt φ 1 : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hpc.mul (hv 1)))
  have k01 : Continuous fun φ => a * (p φ : ℂ) + b₀ * ((p φ * circlePt tt φ 0 : ℝ) : ℂ) := k0.add k1
  rw [intervalIntegral.integral_add (k01.intervalIntegrable _ _) (k2.intervalIntegrable _ _),
    intervalIntegral.integral_add (k0.intervalIntegrable _ _) (k1.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, h1, hz.1, hz.2]
  have hd' : ((tt - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd
  have hpi' : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast at hd' ⊢
  field_simp

/-- **[R.15a.3.p3.s03] `A₀` of `N(v)/|v − c|²`** with `N = a + b·v + g |v|²`: the numerator at `v = c`. -/
theorem uvLogCoeff_of_average {G : ℝ → ℂ} {c : EuclideanSpace ℝ (Fin 2)} (a b₀ b₁ g : ℂ)
    (hG : ∀ᶠ tt in atTop, G tt = (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (a + b₀ * (circlePt tt φ 0 : ℝ) + b₁ * (circlePt tt φ 1 : ℝ) + g * ((‖circlePt tt φ‖ ^ 2 : ℝ) : ℂ)) /
        ((‖circlePt tt φ - c‖ ^ 2 : ℝ) : ℂ)) :
    uvLogCoeff G = a + b₀ * (c 0 : ℝ) + b₁ * (c 1 : ℝ) + g * ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  set N := a + b₀ * (c 0 : ℝ) + b₁ * (c 1 : ℝ) + g * ((‖c‖ ^ 2 : ℝ) : ℂ) with hN
  have h1 : ∀ᶠ tt in atTop, G tt = g + N * (((tt - ‖c‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    filter_upwards [hG, eventually_gt_atTop (‖c‖ ^ 2)] with tt h ht
    have hd : ((tt - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr ht).ne'
    simp only [norm_circlePt ((sq_nonneg _).trans ht.le)] at h
    have e : ∀ φ, a + b₀ * (circlePt tt φ 0 : ℝ) + b₁ * (circlePt tt φ 1 : ℝ) + g * (tt : ℂ) =
        (a + g * tt) + b₀ * (circlePt tt φ 0 : ℝ) + b₁ * (circlePt tt φ 1 : ℝ) := fun φ => by ring
    simp only [e] at h
    rw [h, average_linear_div ht, hN]
    push_cast at hd ⊢
    field_simp
    ring
  have hinf : Tendsto (fun tt : ℝ => tt - ‖c‖ ^ 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have h0 : Tendsto (fun tt : ℝ => (((tt - ‖c‖ ^ 2 : ℝ) : ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_ofReal_inv_atTop.comp hinf
  have hlead : uvLead G = g := by
    refine Tendsto.limUnder_eq ?_
    have := (h0.const_mul N).const_add g
    rw [mul_zero, add_zero] at this
    exact this.congr' (h1.mono fun tt h => h.symm)
  unfold uvLogCoeff
  rw [hlead]
  refine Tendsto.limUnder_eq ?_
  have h2 := (h0.const_mul (N * ((‖c‖ ^ 2 : ℝ) : ℂ))).const_add N
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1, eventually_gt_atTop (‖c‖ ^ 2)] with tt h ht
  have hd : ((tt - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sub_pos.mpr ht).ne'
  rw [h]
  push_cast at hd ⊢
  field_simp
  ring

/-- **[R.15a.3.p3.s03]** A constant family has `A₀ = 0`. -/
theorem uvLogCoeff_const {G : ℝ → ℂ} {g : ℂ} (hG : ∀ᶠ tt in atTop, G tt = g) : uvLogCoeff G = 0 := by
  have h : uvLead G = g := Tendsto.limUnder_eq (tendsto_const_nhds.congr' (hG.mono fun _ h => h.symm))
  unfold uvLogCoeff
  rw [h]
  exact Tendsto.limUnder_eq (tendsto_const_nhds.congr' (hG.mono fun tt h => by simp [h]))

/-- **[R.15a.3.p3.s04] The struck-line loop integral** over the free plus component `y`, gluon momentum
`l = (κ y + ρ, l⁻, l_T)`, quark line `P − l`, numerator `e₀ l⁺ + e₁ l⁻ + e₂ l¹ + e₃ l²`. -/
noncomputable def struckLoop (e : Fin 4 → ℂ) (κ ρ Pm lm : ℝ) (PT lT : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℂ :=
  minusValue (fun _ : Unit => true) fun m : Unit → ℝ =>
    ((e 1 * lm + e 2 * (lT 0 : ℝ) + e 3 * (lT 1 : ℝ)) + e 0 * ((κ * m default + ρ : ℝ) : ℂ)) /
      ((((2 * (κ * m default + ρ) * lm - ‖lT‖ ^ 2 : ℝ) : ℂ) + η * I) *
        (((2 * (‖PT‖ ^ 2 / (2 * Pm) - (κ * m default + ρ)) * (Pm - lm) - ‖PT - lT‖ ^ 2 : ℝ) : ℂ) + η * I))

end LF

namespace GE

open LF

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.s05]** At `ε = 0` the input [GE.E30a] is the limit `η → 0⁺` of the circle average of the pointwise
input. -/
theorem uvBarInput_zero_eq (t : Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) (tt : ℝ) :
    uvBarInput t u ℓ 0 tt = limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => (2 * Real.pi : ℂ)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), uvBarPoint t u ℓ 0 0 (circlePt tt φ) η := by
  unfold uvBarInput uvBarShell circlePt
  simp only [zero_mul, sub_zero, mul_zero, neg_zero]

/-- **[R.15a.3.p3.s05]** If the pointwise input does not see `v`, `A₀ = 0`. -/
theorem uvLogCoeff_of_free {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {G : ℂ}
    (h : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η = G) : uvLogCoeff (uvBarInput t u ℓ 0) = 0 := by
  refine uvLogCoeff_const (g := (2 * Real.pi : ℂ)⁻¹ * ∫ _ in (0 : ℝ)..(2 * Real.pi), G)
    (Eventually.of_forall fun tt => ?_)
  rw [uvBarInput_zero_eq]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with η hη
  simp only [h _ η hη]

/-- **[R.15a.3.p3.s05] `η → 0⁺` under the circle average** for a numerator `M v η` over one pole
`−P⁻|v − c|² + i η P⁻`, on a circle beyond `c`. -/
theorem uvBarInput_of_pole {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {F : ℂ} {Pm : ℝ} (hP : 0 < Pm)
    {c : EuclideanSpace ℝ (Fin 2)} {M : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ}
    (hM : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => M q.1 q.2)
    (hval : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η =
      F * M v η / (((-(Pm * ‖v - c‖ ^ 2) : ℝ) : ℂ) + (η * Pm : ℝ) * I)) {tt : ℝ} (htt : ‖c‖ ^ 2 < tt) :
    uvBarInput t u ℓ 0 tt = (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      F * M (circlePt tt φ) 0 / (((-(Pm * ‖circlePt tt φ - c‖ ^ 2) : ℝ) : ℂ) + ((0 : ℝ) * Pm : ℝ) * I) := by
  have hcp := continuous_circlePt tt
  have hre : ∀ φ η : ℝ, ((-(Pm * ‖circlePt tt φ - c‖ ^ 2) : ℝ) : ℂ) + (η * Pm : ℝ) * I ≠ 0 := by
    intro φ η h2
    have h3 := congrArg Complex.re h2
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, zero_re] at h3
    exact mul_ne_zero hP.ne' (circlePt_sub_ne htt φ) (neg_eq_zero.mp h3)
  have kM : Continuous fun q : ℝ × ℝ => M (circlePt tt q.2) q.1 :=
    hM.comp ((hcp.comp continuous_snd).prodMk continuous_fst)
  have kn : Continuous fun q : ℝ × ℝ => ‖circlePt tt q.2 - c‖ ^ 2 :=
    (((hcp.comp continuous_snd).sub continuous_const).norm).pow 2
  have kd : Continuous fun q : ℝ × ℝ =>
      ((-(Pm * ‖circlePt tt q.2 - c‖ ^ 2) : ℝ) : ℂ) + (q.1 * Pm : ℝ) * I :=
    (Complex.continuous_ofReal.comp (continuous_const.mul kn).neg).add
      ((Complex.continuous_ofReal.comp (continuous_fst.mul continuous_const)).mul continuous_const)
  have hJ : Continuous (Function.uncurry fun (η φ : ℝ) => F * M (circlePt tt φ) η /
      (((-(Pm * ‖circlePt tt φ - c‖ ^ 2) : ℝ) : ℂ) + (η * Pm : ℝ) * I)) :=
    (continuous_const.mul kM).div kd fun q => hre q.2 q.1
  rw [uvBarInput_zero_eq]
  refine Tendsto.limUnder_eq ?_
  have hI := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hJ 0 (2 * Real.pi)).tendsto 0
  refine ((hI.mono_left nhdsWithin_le_nhds).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  simp only [fun φ => hval (circlePt tt φ) η hη]

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.p3.s06] `A₀` of the struck-line loop**, `0 < l⁻ < P⁻`: the numerator at the collinear point `l = x P`,
`x = l⁻/P⁻`, for every `P_T`. `s = ±1` is the sign of the UV loop on the gluon line. -/
theorem uvLogCoeff_struckLoop {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {C : ℂ} {e : Fin 4 → ℂ}
    {s ρ Pm lm : ℝ} {PT : EuclideanSpace ℝ (Fin 2)} (hs : s = 1 ∨ s = -1) (h0 : 0 < lm) (h1 : lm < Pm)
    (h : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η = C * struckLoop e s ρ Pm lm PT (s • v) η) :
    uvLogCoeff (uvBarInput t u ℓ 0) = C * (Real.pi * I / Pm) * ((lm / Pm : ℝ) : ℂ) *
      (e 0 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) : ℂ) + e 1 * Pm + e 2 * (PT 0 : ℝ) + e 3 * (PT 1 : ℝ)) := by
  have hP : 0 < Pm := h0.trans h1
  have hsm : 0 < Pm - lm := sub_pos.mpr h1
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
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
  -- the value for `η > 0`
  obtain ⟨M, hMd⟩ : ∃ M : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ, ∀ v η, M v η =
    (e 1 * lm + e 2 * ((s • v) 0 : ℝ) + e 3 * ((s • v) 1 : ℝ)) +
      e 0 * struckPole s P0 (‖s • v‖ ^ 2) (‖PT - s • v‖ ^ 2) lm (Pm - lm) η := ⟨_, fun _ _ => rfl⟩
  have hval : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η =
      -(C * (Real.pi * I)) * M v η / (((-(Pm * ‖v - c‖ ^ 2) : ℝ) : ℂ) + (η * Pm : ℝ) * I) := by
    intro v η hη
    rw [h v η hη, struckLoop, minusValue_struck (ι := Unit) _ (e 0) hη hs0 h0 hsm, hsa,
      struck_virtual_denom h0.ne' hsm.ne' hP.ne', hrel, show lm + (Pm - lm) = Pm by ring, hMd, ofReal_one,
      one_mul]
    ring
  have hcomp : ∀ i : Fin 2, Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => (((s • q.1) i : ℝ) : ℂ) :=
    fun i => Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      (continuous_fst.const_smul s))
  have hM : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ => M q.1 q.2 := by
    have k2 : Continuous fun q : EuclideanSpace ℝ (Fin 2) × ℝ =>
        struckPole s P0 (‖s • q.1‖ ^ 2) (‖PT - s • q.1‖ ^ 2) lm (Pm - lm) q.2 := by
      unfold struckPole
      split_ifs <;> fun_prop
    simp only [hMd]
    exact (((continuous_const.add (continuous_const.mul (hcomp 0))).add
      (continuous_const.mul (hcomp 1)))).add (continuous_const.mul k2)
  -- the numerator as a quadratic polynomial in `v`
  have hin2 : ∃ a b₀ b₁ g : ℂ, (∀ v : EuclideanSpace ℝ (Fin 2), M v 0 =
      a + b₀ * (v 0 : ℝ) + b₁ * (v 1 : ℝ) + g * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
    have hq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖PT - s • v‖ ^ 2 =
        ‖PT‖ ^ 2 - 2 * s * (PT 0 * v 0 + PT 1 * v 1) + ‖v‖ ^ 2 := by
      intro v
      rw [norm_sub_sq_two]
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.smul_apply,
        smul_eq_mul]
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * hss
    by_cases hsp : 0 < s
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
  set F : ℂ := C * (Real.pi * I / Pm) with hF
  have cP : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  have key := uvLogCoeff_of_average (G := uvBarInput t u ℓ 0) (c := c) (F * a) (F * b₀) (F * b₁) (F * g) (by
    filter_upwards [eventually_gt_atTop (‖c‖ ^ 2)] with tt hgt
    rw [uvBarInput_of_pole hP hM hval hgt]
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
    field_simp)
  rw [key, show F * a + F * b₀ * (c 0 : ℝ) + F * b₁ * (c 1 : ℝ) + F * g * ((‖c‖ ^ 2 : ℝ) : ℂ) = F * M c 0 by
    rw [hq]; ring]
  -- the numerator at the collinear point
  have hsc : s • c = (lm / Pm) • PT := by rw [hc, smul_smul, ← mul_assoc, hss, one_mul]
  have hpole : struckPole s P0 (‖s • c‖ ^ 2) (‖PT - s • c‖ ^ 2) lm (Pm - lm) 0 = ((lm / Pm * P0 : ℝ) : ℂ) := by
    have n1 : ‖s • c‖ ^ 2 = (lm / Pm) ^ 2 * ‖PT‖ ^ 2 := by
      rw [hsc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have n2 : ‖PT - s • c‖ ^ 2 = (1 - lm / Pm) ^ 2 * ‖PT‖ ^ 2 := by
      rw [hsc, show PT - (lm / Pm) • PT = (1 - lm / Pm) • PT by rw [sub_smul, one_smul], norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    rw [n1, n2, struckPole, hP0]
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

/-- **[R.15a.3.p3.s07]** Outside `0 < l⁻ < P⁻` the loop does not see `v`, so `A₀ = 0`. -/
theorem uvLogCoeff_struckLoop_outside {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : LoopMomenta Γ} {C : ℂ} {e : Fin 4 → ℂ}
    {s ρ Pm lm : ℝ} {PT : EuclideanSpace ℝ (Fin 2)} (hs : s = 1 ∨ s = -1) (hP : Pm ≠ 0) (h0 : lm * (Pm - lm) < 0)
    (h : ∀ v, ∀ η : ℝ, 0 < η → uvBarPoint t u ℓ 0 0 v η = C * struckLoop e s ρ Pm lm PT (s • v) η) :
    uvLogCoeff (uvBarInput t u ℓ 0) = 0 := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  refine uvLogCoeff_of_free (G := C * if s * lm < 0 then
    -(Real.pi * I * e 0) / (2 * s * lm * (Pm - lm : ℝ)) else 0) fun v η hη => ?_
  rw [h v η hη, struckLoop, minusValue_struck_outside (ι := Unit) _ (e 0) hη hs0 h0 (by rwa [add_sub_cancel])]

/-- **[R.15a.3.p3.s08] The `l⁻` integral of `A₀` of the struck-line loop:** `P⁻/2` times the numerator at the momentum
`P` of the cut line, `P⁺ = P_T²/(2P⁻)`, where `C` or `e` vanishes for `P⁻ ≤ 0`. `l⁻ = s l + r` on the gluon line. -/
theorem integral_uvLogCoeff_struckLoop {t : Term Γ} {u : Fin Γ.g.loops} {ℓ : ℝ → LoopMomenta Γ} {C : ℂ}
    {e : Fin 4 → ℂ} {s r Pm : ℝ} {ρ : ℝ → ℝ} {PT : EuclideanSpace ℝ (Fin 2)} (hs : s = 1 ∨ s = -1)
    (hC : Pm ≤ 0 → C = 0 ∨ e = 0)
    (h : ∀ l v, ∀ η : ℝ, 0 < η →
      uvBarPoint t u (ℓ l) 0 0 v η = C * struckLoop e s (ρ l) Pm (s * l + r) PT (s • v) η) :
    ∫ l : ℝ, uvLogCoeff (uvBarInput t u (ℓ l) 0) = C * (Real.pi * I / 2) *
      (e 0 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) : ℂ) + e 1 * Pm + e 2 * (PT 0 : ℝ) + e 3 * (PT 1 : ℝ)) := by
  rcases le_or_gt Pm 0 with hP | hP
  · have hz : ∀ l, uvLogCoeff (uvBarInput t u (ℓ l) 0) = 0 := fun l =>
      uvLogCoeff_of_free (G := 0) fun v η hη => by
        rw [h l v η hη]
        rcases hC hP with h0 | h0
        · rw [h0, zero_mul]
        · have h2 : minusValue (fun _ : Unit => true) (fun _ : Unit → ℝ => (0 : ℂ)) = 0 := by
            rw [minusValue_unique (ι := Unit) (fun _ => 0)]
            simp only [mul_zero, integral_zero]
            exact tendsto_const_nhds.limUnder_eq
          simp only [h0, struckLoop, Pi.zero_apply, zero_mul, add_zero, zero_div, h2, mul_zero]
    rcases hC hP with h0 | h0 <;> simp [hz, h0]
  set Φ := e 0 * ((‖PT‖ ^ 2 / (2 * Pm) : ℝ) : ℂ) + e 1 * Pm + e 2 * (PT 0 : ℝ) + e 3 * (PT 1 : ℝ) with hΦ
  set D : ℂ := C * (Real.pi * I / Pm) * Φ with hD
  let g : ℝ → ℂ := fun x => Set.indicator (Set.Ioo 0 Pm) (fun x => ((x / Pm : ℝ) : ℂ) * D) x
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hne : ∀ c : ℝ, ∀ᵐ l : ℝ, l ≠ c := fun c => compl_mem_ae_iff.mpr (measure_singleton c)
  have hae : ∀ᵐ l : ℝ, uvLogCoeff (uvBarInput t u (ℓ l) 0) = g (s * l + r) := by
    filter_upwards [hne (-r / s), hne ((Pm - r) / s)] with l h1 h2
    have k1 : s * l + r ≠ 0 := fun hh => h1 (by field_simp; linarith)
    have k2 : s * l + r ≠ Pm := fun hh => h2 (by field_simp; linarith)
    by_cases hm : s * l + r ∈ Set.Ioo 0 Pm
    · rw [uvLogCoeff_struckLoop hs hm.1 hm.2 (h l)]
      simp only [g, Set.indicator_of_mem hm, hD, hΦ]
      ring
    · simp only [g, Set.indicator_of_notMem hm]
      refine uvLogCoeff_struckLoop_outside hs hP.ne' ?_ (h l)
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
    intervalIntegral.integral_div, integral_id, hD]
  have cP : (Pm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hP.ne'
  push_cast
  field_simp
  ring

end GE

end DISFact
