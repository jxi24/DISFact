import Mathlib
import DISFact.Graphs.GraphExpr

/-!
# [R.15a.3.p3.A6.1] KH.c: the compensator input up to `O(tt⁻²)` from shell bounds

B62 "After #194", KH rework step KH.c. The compensator input [GE.E30a] is
`limUnder (𝓝[>] 0) (η ↦ S(0) − ε ∫₀¹ σ^(−1−ε) (S(σ) − S(0)) dσ)` with `S` the shell average
[GE.E30c] at `(tt, η)`. Abstractly: if `S(0)` is within `C/tt²` of a reference value `g'(η)` and
`‖S(σ) − S(0)‖ ≤ C σ / tt²` uniformly for small `η`, the `η → 0⁺` limits exist pointwise and
`Re ε < 1`, then the input is within `(C + ‖ε‖ C/(1 − Re ε))/tt²` of `lim g'`. The `η`-limit of
the integral is by dominated convergence with the integrable bound `C/tt² · σ^(−Re ε)`.
-/

open Filter Topology MeasureTheory Set

namespace DISFact

namespace GE

/-- **[R.15a.3.p3.A6.1]** KH.c, pointwise bound: for `σ > 0` and `‖D‖ ≤ B σ`,
`‖σ^(−1−ε) D‖ ≤ B σ^(−Re ε)`. -/
theorem norm_cpow_neg_one_sub_mul_le {D ε : ℂ} {B σ : ℝ} (hσ : 0 < σ) (hD : ‖D‖ ≤ B * σ) :
    ‖(σ : ℂ) ^ (-1 - ε) * D‖ ≤ B * σ ^ (-ε.re) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hσ]
  have hre : (-1 - ε).re = -1 - ε.re := by simp
  rw [hre]
  have hp : 0 < σ ^ (-1 - ε.re) := Real.rpow_pos_of_pos hσ _
  calc σ ^ (-1 - ε.re) * ‖D‖ ≤ σ ^ (-1 - ε.re) * (B * σ) := mul_le_mul_of_nonneg_left hD hp.le
    _ = B * σ ^ (-ε.re) := by
      rw [show -ε.re = (-1 - ε.re) + 1 by ring, Real.rpow_add_one hσ.ne']
      ring

/-- **[R.15a.3.p3.A6.1]** KH.c, integral bound: if `‖D σ‖ ≤ B σ` on `(0, 1]` and `Re ε < 1`, then
`‖∫₀¹ σ^(−1−ε) D σ dσ‖ ≤ B/(1 − Re ε)`. -/
theorem norm_integral_cpow_neg_one_sub_le {D : ℝ → ℂ} {ε : ℂ} (hε : ε.re < 1) {B : ℝ}
    (hD : ∀ σ ∈ Ioc (0 : ℝ) 1, ‖D σ‖ ≤ B * σ) :
    ‖∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * D σ‖ ≤ B / (1 - ε.re) := by
  have hint : IntervalIntegrable (fun σ : ℝ => σ ^ (-ε.re)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : ∫ σ in (0 : ℝ)..1, σ ^ (-ε.re) = 1 / (1 - ε.re) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith : -ε.re + 1 ≠ 0)]
    ring_nf
  calc ‖∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * D σ‖
      ≤ ∫ σ in (0 : ℝ)..1, B * σ ^ (-ε.re) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Eventually.of_forall fun σ hσ => norm_cpow_neg_one_sub_mul_le hσ.1 (hD σ hσ))
          (hint.const_mul B)
    _ = B / (1 - ε.re) := by
      rw [intervalIntegral.integral_const_mul, hval]
      ring

/-- **[R.15a.3.p3.A6.1] KH.c, abstract step** (B62 "After #194"): the `η → 0⁺` limit of
`S(0) − ε ∫₀¹ σ^(−1−ε) (S(σ) − S(0)) dσ` (the form of [GE.E30a]) differs from `g = lim g'` by
`O(tt⁻²)` when, for large `tt`: `S tt η` is a.e.-strongly measurable on `(0, 1]` and converges
pointwise on `[0, 1]` as `η → 0⁺`, `g' tt η → g tt`, and for small `η`:
`‖S(0) − g'‖ ≤ C/tt²`, `‖S(σ) − S(0)‖ ≤ C σ/tt²` on `(0, 1]`; `Re ε < 1`. -/
theorem limUnder_shell_isBigO {S : ℝ → ℝ → ℝ → ℂ} {S₀ : ℝ → ℝ → ℂ} {g' : ℝ → ℝ → ℂ}
    {g : ℝ → ℂ} {ε : ℂ} (hε : ε.re < 1) (C : ℝ)
    (hmeas : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (S tt η) (volume.restrict (Ioc (0 : ℝ) 1)))
    (hlim : ∀ᶠ tt in atTop, ∀ σ ∈ Icc (0 : ℝ) 1,
      Tendsto (fun η => S tt η σ) (𝓝[>] 0) (𝓝 (S₀ tt σ)))
    (hg : ∀ᶠ tt in atTop, Tendsto (g' tt) (𝓝[>] 0) (𝓝 (g tt)))
    (h0 : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖S tt η 0 - g' tt η‖ ≤ C / tt ^ 2)
    (h1 : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ σ ∈ Ioc (0 : ℝ) 1,
      ‖S tt η σ - S tt η 0‖ ≤ C / tt ^ 2 * σ) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ =>
        S tt η 0 - ε * ∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * (S tt η σ - S tt η 0)) - g tt)
      fun tt : ℝ => (tt ^ 2)⁻¹ := by
  have hε' : 1 - ε.re ≠ 0 := by linarith
  refine Asymptotics.IsBigO.of_bound (C + ‖ε‖ * C / (1 - ε.re)) ?_
  filter_upwards [hmeas, hlim, hg, h0, h1, eventually_gt_atTop 0] with tt hm hl hg0 h00 h11 htt
  have hI : Tendsto (fun η => ∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * (S tt η σ - S tt η 0))
      (𝓝[>] 0) (𝓝 (∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * (S₀ tt σ - S₀ tt 0))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun σ => C / tt ^ 2 * σ ^ (-ε.re)) ?_ ?_ ?_ ?_
    · filter_upwards [hm] with η hη
      rw [uIoc_of_le zero_le_one]
      exact ((Complex.continuous_ofReal.measurable.pow_const _).aestronglyMeasurable).mul
        (hη.sub aestronglyMeasurable_const)
    · filter_upwards [h11] with η hη
      refine Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le zero_le_one] at hσ
      exact norm_cpow_neg_one_sub_mul_le hσ.1 (hη σ hσ)
    · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    · refine Eventually.of_forall fun σ hσ => ?_
      rw [uIoc_of_le zero_le_one] at hσ
      exact tendsto_const_nhds.mul
        ((hl σ (Ioc_subset_Icc_self hσ)).sub (hl 0 ⟨le_rfl, zero_le_one⟩))
  have hF := (hl 0 ⟨le_rfl, zero_le_one⟩).sub ((tendsto_const_nhds (x := ε)).mul hI)
  rw [hF.limUnder_eq]
  have hb : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖(S tt η 0 - ε * ∫ σ in (0 : ℝ)..1,
      (σ : ℂ) ^ (-1 - ε) * (S tt η σ - S tt η 0)) - g' tt η‖ ≤
        (C + ‖ε‖ * C / (1 - ε.re)) / tt ^ 2 := by
    filter_upwards [h00, h11] with η ha hb
    have hi := norm_integral_cpow_neg_one_sub_le hε hb
    calc ‖(S tt η 0 - ε * ∫ σ in (0 : ℝ)..1,
          (σ : ℂ) ^ (-1 - ε) * (S tt η σ - S tt η 0)) - g' tt η‖
        = ‖(S tt η 0 - g' tt η) - ε * ∫ σ in (0 : ℝ)..1,
          (σ : ℂ) ^ (-1 - ε) * (S tt η σ - S tt η 0)‖ := by ring_nf
      _ ≤ ‖S tt η 0 - g' tt η‖ + ‖ε‖ * ‖∫ σ in (0 : ℝ)..1,
          (σ : ℂ) ^ (-1 - ε) * (S tt η σ - S tt η 0)‖ := by
        rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ C / tt ^ 2 + ‖ε‖ * (C / tt ^ 2 / (1 - ε.re)) :=
        add_le_add ha (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
      _ = (C + ‖ε‖ * C / (1 - ε.re)) / tt ^ 2 := by
        field_simp
  have hle := le_of_tendsto (hF.sub hg0).norm hb
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
  exact hle
/-- **[R.15a.3.p3.A6.1]** KH.b: the direction function `p cos φ + q sin φ` (`κ · e_φ`) is
bounded by `|p| + |q|`. -/
theorem abs_dirCos_le (p q φ : ℝ) : |p * Real.cos φ + q * Real.sin φ| ≤ |p| + |q| :=
  (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))

/-- **[R.15a.3.p3.A6.1]** KH.b: the square of the direction function is at most `(|p| + |q|)²`. -/
theorem sq_dirCos_le (p q φ : ℝ) :
    (p * Real.cos φ + q * Real.sin φ) ^ 2 ≤ (|p| + |q|) ^ 2 := by
  rw [← sq_abs (p * Real.cos φ + q * Real.sin φ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dirCos_le p q φ) 2

/-- **[R.15a.3.p3.A6.1]** KH.b: the circle average does not see the sign of the direction
function (`φ ↦ φ + π`). -/
theorem integral_dirCos_neg (f : ℝ → ℂ) (p q : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), f (-(p * Real.cos φ + q * Real.sin φ)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos φ + q * Real.sin φ) := by
  have hper : Function.Periodic (fun φ => f (p * Real.cos φ + q * Real.sin φ)) (2 * Real.pi) := by
    intro φ
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), f (-(p * Real.cos φ + q * Real.sin φ)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (fun φ => f (p * Real.cos φ + q * Real.sin φ)) (φ + Real.pi) := by
    congr 1
    funext φ
    simp only [Real.cos_add_pi, Real.sin_add_pi]
    congr 1
    ring
  rw [h1, intervalIntegral.integral_comp_add_right
      (f := fun φ => f (p * Real.cos φ + q * Real.sin φ)) Real.pi, zero_add,
    add_comm (2 * Real.pi) Real.pi, hper.intervalIntegral_add_eq Real.pi 0, zero_add]

/-- **[R.15a.3.p3.A6.1]** KH.b: a complex number of norm `< ‖Q‖` does not cancel `Q`. -/
theorem add_ne_zero_of_norm_lt {Q z : ℂ} (hz : ‖z‖ < ‖Q‖) : Q + z ≠ 0 := by
  intro h
  rw [show z = -Q by linear_combination h, norm_neg] at hz
  exact lt_irrefl _ hz

/-- **[R.15a.3.p3.A6.1] KH.b, exact symmetrization:** if the shift `w r κ·e_φ` stays below `‖Q‖`,
the circle integral of `N₀/(Q + w r κ·e_φ)` equals that of `N₀ Q/(Q² − w² r² (κ·e_φ)²)` (the
linear term in the cross term `κ·v` averages out exactly). -/
theorem integral_twoPole_cross_sym (N₀ Q w : ℂ) (p q r : ℝ)
    (hne : ∀ φ : ℝ, ‖w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)‖ < ‖Q‖) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), N₀ / (Q + w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), N₀ * Q /
        (Q ^ 2 - w ^ 2 * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2) := by
  have hd : Continuous fun φ : ℝ => ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hneg : ∀ φ : ℝ, w * ((r * -(p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) =
      -(w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)) := fun φ => by push_cast; ring
  have hp : ∀ φ : ℝ, Q + w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ≠ 0 :=
    fun φ => add_ne_zero_of_norm_lt (hne φ)
  have hm : ∀ φ : ℝ, Q + w * ((r * -(p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ≠ 0 := fun φ => by
    rw [hneg]; exact add_ne_zero_of_norm_lt (by rw [norm_neg]; exact hne φ)
  have hi₁ : IntervalIntegrable (fun φ : ℝ =>
      N₀ / (Q + w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))) volume 0 (2 * Real.pi) :=
    (continuous_const.div (continuous_const.add (continuous_const.mul hd)) hp).intervalIntegrable _ _
  have hd' : Continuous fun φ : ℝ => ((r * -(p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hi₂ : IntervalIntegrable (fun φ : ℝ =>
      N₀ / (Q + w * ((r * -(p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))) volume 0 (2 * Real.pi) :=
    (continuous_const.div (continuous_const.add (continuous_const.mul hd')) hm).intervalIntegrable _ _
  have hs : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        N₀ / (Q + w * ((r * -(p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        N₀ / (Q + w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)) :=
    integral_dirCos_neg (fun y => N₀ / (Q + w * ((r * y : ℝ) : ℂ))) p q
  have key : (2 : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), N₀ * Q /
        (Q ^ 2 - w ^ 2 * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        N₀ / (Q + w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))) +
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        N₀ / (Q + w * ((r * -(p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_add hi₁ hi₂, ← intervalIntegral.integral_const_mul]
    congr 1
    funext φ
    have h1 := hp φ
    have h2 := hm φ
    rw [hneg] at h2 ⊢
    have h3 : Q ^ 2 - w ^ 2 * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2 =
        (Q + w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)) *
          (Q + -(w * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))) := by ring
    rw [h3]
    field_simp
    ring
  rw [hs] at key
  linear_combination -key / 2

/-- **[R.15a.3.p3.A6.1]** KH.b: the symmetrized denominator stays above `‖Q‖²/2`. -/
theorem norm_sym_den_ge {Q w : ℂ} {x : ℝ} (hx : ‖w‖ ^ 2 * x ^ 2 ≤ ‖Q‖ ^ 2 / 2) :
    ‖Q‖ ^ 2 / 2 ≤ ‖Q ^ 2 - w ^ 2 * (x : ℂ) ^ 2‖ := by
  have h' := norm_sub_norm_le (Q ^ 2) (w ^ 2 * (x : ℂ) ^ 2)
  simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h'
  linarith

/-- **[R.15a.3.p3.A6.1]** KH.b: the symmetrized denominator does not vanish. -/
theorem sym_den_ne_zero {Q w : ℂ} {x : ℝ} (hQ : 0 < ‖Q‖) (hx : ‖w‖ ^ 2 * x ^ 2 ≤ ‖Q‖ ^ 2 / 2) :
    Q ^ 2 - w ^ 2 * (x : ℂ) ^ 2 ≠ 0 := fun h0 => by
  have h := norm_sym_den_ge hx
  rw [h0, norm_zero] at h
  have : 0 < ‖Q‖ ^ 2 := by positivity
  linarith

/-- **[R.15a.3.p3.A6.1]** KH.b: the radius condition keeps the shift below `‖Q‖`. -/
theorem norm_mul_real_lt {Q w : ℂ} {x : ℝ} (hQ : 0 < ‖Q‖) (hx : ‖w‖ ^ 2 * x ^ 2 ≤ ‖Q‖ ^ 2 / 2) :
    ‖w * (x : ℂ)‖ < ‖Q‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hQ2 : 0 < ‖Q‖ ^ 2 := by positivity
  have hsq : (‖w‖ * |x|) ^ 2 < ‖Q‖ ^ 2 := by
    rw [mul_pow, sq_abs]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 hQ.le hsq

/-- **[R.15a.3.p3.A6.1]** KH.b: the radius condition `2‖w‖²(|p|+|q|)² r² ≤ ‖Q‖²` bounds the shift
`‖w‖² (r κ·e_φ)²` by `‖Q‖²/2`. -/
theorem sq_shift_le_half {Q w : ℂ} {p q r : ℝ} (φ : ℝ)
    (hr : 2 * (‖w‖ ^ 2 * (|p| + |q|) ^ 2 * r ^ 2) ≤ ‖Q‖ ^ 2) :
    ‖w‖ ^ 2 * (r * (p * Real.cos φ + q * Real.sin φ)) ^ 2 ≤ ‖Q‖ ^ 2 / 2 := by
  have hd2 := sq_dirCos_le p q φ
  have h : ‖w‖ ^ 2 * r ^ 2 * (p * Real.cos φ + q * Real.sin φ) ^ 2 ≤
      ‖w‖ ^ 2 * r ^ 2 * (|p| + |q|) ^ 2 :=
    mul_le_mul_of_nonneg_left hd2 (by positivity)
  have he : ‖w‖ ^ 2 * (r * (p * Real.cos φ + q * Real.sin φ)) ^ 2 =
      ‖w‖ ^ 2 * r ^ 2 * (p * Real.cos φ + q * Real.sin φ) ^ 2 := by ring
  have he' : ‖w‖ ^ 2 * r ^ 2 * (|p| + |q|) ^ 2 = ‖w‖ ^ 2 * (|p| + |q|) ^ 2 * r ^ 2 := by ring
  rw [he]
  linarith

/-- **[R.15a.3.p3.A6.1]** KH.b: the symmetrized integrand is continuous in `φ`. -/
theorem continuous_sym (N₀ Q w : ℂ) (p q r : ℝ)
    (h : ∀ φ : ℝ, Q ^ 2 - w ^ 2 * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2 ≠ 0) :
    Continuous fun φ : ℝ =>
      N₀ * Q / (Q ^ 2 - w ^ 2 * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2) := by
  have hd : Continuous fun φ : ℝ => ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hg : Continuous fun φ : ℝ =>
      Q ^ 2 - w ^ 2 * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2 :=
    continuous_const.sub (continuous_const.mul (hd.pow 2))
  exact Continuous.div (f := fun _ : ℝ => N₀ * Q)
    (g := fun φ : ℝ => Q ^ 2 - w ^ 2 * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2)
    continuous_const hg h

/-- **[R.15a.3.p3.A6.1]** KH.b, pointwise: two symmetrized integrands at shifts `x₁, x₂` differ by
at most `4‖N₀‖‖w‖² B/‖Q‖³` when `|x₁² − x₂²| ≤ B`. -/
theorem norm_sym_sub_le (N₀ Q w : ℂ) (x₁ x₂ B : ℝ) (hQ : 0 < ‖Q‖)
    (h₁ : ‖w‖ ^ 2 * x₁ ^ 2 ≤ ‖Q‖ ^ 2 / 2) (h₂ : ‖w‖ ^ 2 * x₂ ^ 2 ≤ ‖Q‖ ^ 2 / 2)
    (hB : |x₁ ^ 2 - x₂ ^ 2| ≤ B) :
    ‖N₀ * Q / (Q ^ 2 - w ^ 2 * (x₁ : ℂ) ^ 2) - N₀ * Q / (Q ^ 2 - w ^ 2 * (x₂ : ℂ) ^ 2)‖ ≤
      4 * ‖N₀‖ * ‖w‖ ^ 2 * B / ‖Q‖ ^ 3 := by
  have hD₁ := norm_sym_den_ge h₁
  have hD₂ := norm_sym_den_ge h₂
  have hQ2 : 0 < ‖Q‖ ^ 2 / 2 := by positivity
  have hn₁ := sym_den_ne_zero hQ h₁
  have hn₂ := sym_den_ne_zero hQ h₂
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hid : N₀ * Q / (Q ^ 2 - w ^ 2 * (x₁ : ℂ) ^ 2) - N₀ * Q / (Q ^ 2 - w ^ 2 * (x₂ : ℂ) ^ 2) =
      N₀ * Q * w ^ 2 * ((x₁ ^ 2 - x₂ ^ 2 : ℝ) : ℂ) /
        ((Q ^ 2 - w ^ 2 * (x₁ : ℂ) ^ 2) * (Q ^ 2 - w ^ 2 * (x₂ : ℂ) ^ 2)) := by
    rw [div_sub_div _ _ hn₁ hn₂]
    push_cast
    ring
  rw [hid]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hden : ‖Q‖ ^ 2 / 2 * (‖Q‖ ^ 2 / 2) ≤
      ‖Q ^ 2 - w ^ 2 * (x₁ : ℂ) ^ 2‖ * ‖Q ^ 2 - w ^ 2 * (x₂ : ℂ) ^ 2‖ :=
    mul_le_mul hD₁ hD₂ hQ2.le (hQ2.le.trans hD₁)
  have hnum : ‖N₀‖ * ‖Q‖ * ‖w‖ ^ 2 * |x₁ ^ 2 - x₂ ^ 2| ≤ ‖N₀‖ * ‖Q‖ * ‖w‖ ^ 2 * B :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have hQ0 : ‖Q‖ ≠ 0 := hQ.ne'
  calc ‖N₀‖ * ‖Q‖ * ‖w‖ ^ 2 * |x₁ ^ 2 - x₂ ^ 2| /
        (‖Q ^ 2 - w ^ 2 * (x₁ : ℂ) ^ 2‖ * ‖Q ^ 2 - w ^ 2 * (x₂ : ℂ) ^ 2‖)
      ≤ ‖N₀‖ * ‖Q‖ * ‖w‖ ^ 2 * B / (‖Q‖ ^ 2 / 2 * (‖Q‖ ^ 2 / 2)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * ‖N₀‖ * ‖w‖ ^ 2 * B / ‖Q‖ ^ 3 := by
        field_simp
        ring

/-- **[R.15a.3.p3.A6.1] KH.b, shell bound:** two circle averages of `N₀/(Q + w r κ·e_φ)` at radii
`r₁, r₂` (with `2‖w‖² (|p|+|q|)² rᵢ² ≤ ‖Q‖²`) differ by at most
`4‖N₀‖‖w‖²((|p|+|q|)² |r₁² − r₂²|)/‖Q‖³`. With `Q ≍ tt`, `rᵢ² = tt(1 − σᵢ)` this is the
`O(σ/tt²)` bound of KH.c; at `r₂ = 0` the reference value `N₀/Q` (old frame) is within `O(tt⁻²)`. -/
theorem norm_avg_twoPole_cross_sub_le (N₀ Q w : ℂ) (p q r₁ r₂ : ℝ) (hQ : 0 < ‖Q‖)
    (h₁ : 2 * (‖w‖ ^ 2 * (|p| + |q|) ^ 2 * r₁ ^ 2) ≤ ‖Q‖ ^ 2)
    (h₂ : 2 * (‖w‖ ^ 2 * (|p| + |q|) ^ 2 * r₂ ^ 2) ≤ ‖Q‖ ^ 2) :
    ‖(2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi),
          N₀ / (Q + w * ((r₁ * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))) -
        (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          N₀ / (Q + w * ((r₂ * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))‖ ≤
      4 * ‖N₀‖ * ‖w‖ ^ 2 * ((|p| + |q|) ^ 2 * |r₁ ^ 2 - r₂ ^ 2|) / ‖Q‖ ^ 3 := by
  have hx₁ : ∀ φ : ℝ, ‖w‖ ^ 2 * (r₁ * (p * Real.cos φ + q * Real.sin φ)) ^ 2 ≤ ‖Q‖ ^ 2 / 2 :=
    fun φ => sq_shift_le_half φ h₁
  have hx₂ : ∀ φ : ℝ, ‖w‖ ^ 2 * (r₂ * (p * Real.cos φ + q * Real.sin φ)) ^ 2 ≤ ‖Q‖ ^ 2 / 2 :=
    fun φ => sq_shift_le_half φ h₂
  have hc₁ := continuous_sym N₀ Q w p q r₁ fun φ => sym_den_ne_zero hQ (hx₁ φ)
  have hc₂ := continuous_sym N₀ Q w p q r₂ fun φ => sym_den_ne_zero hQ (hx₂ φ)
  rw [integral_twoPole_cross_sym N₀ Q w p q r₁ (fun φ => norm_mul_real_lt hQ (hx₁ φ)),
    integral_twoPole_cross_sym N₀ Q w p q r₂ (fun φ => norm_mul_real_lt hQ (hx₂ φ)), ← mul_sub,
    ← intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)]
  have hpt : ∀ φ : ℝ, ‖N₀ * Q /
        (Q ^ 2 - w ^ 2 * ((r₁ * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2) -
      N₀ * Q / (Q ^ 2 - w ^ 2 * ((r₂ * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) ^ 2)‖ ≤
      4 * ‖N₀‖ * ‖w‖ ^ 2 * ((|p| + |q|) ^ 2 * |r₁ ^ 2 - r₂ ^ 2|) / ‖Q‖ ^ 3 := by
    intro φ
    refine norm_sym_sub_le N₀ Q w _ _ _ hQ (hx₁ φ) (hx₂ φ) ?_
    have he : (r₁ * (p * Real.cos φ + q * Real.sin φ)) ^ 2 -
        (r₂ * (p * Real.cos φ + q * Real.sin φ)) ^ 2 =
        (p * Real.cos φ + q * Real.sin φ) ^ 2 * (r₁ ^ 2 - r₂ ^ 2) := by ring
    rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (sq_dirCos_le p q φ) (abs_nonneg _)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (fun φ _ => hpt φ)
  have h2π : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, h2π]
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  field_simp

/-- **[R.15a.3.p3.A6.1] KH.c for the compensator input** [GE.E30a]: the abstract step
`limUnder_shell_isBigO` with `S` the shell average [GE.E30c]. -/
theorem uvBarInput_isBigO_of_shell {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) {ε : ℂ} (hε : ε.re < 1) {S₀ : ℝ → ℝ → ℂ} {g' : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (C : ℝ)
    (hmeas : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (uvBarShell t u ℓ ε tt η) (volume.restrict (Ioc (0 : ℝ) 1)))
    (hlim : ∀ᶠ tt in atTop, ∀ σ ∈ Icc (0 : ℝ) 1,
      Tendsto (fun η => uvBarShell t u ℓ ε tt η σ) (𝓝[>] 0) (𝓝 (S₀ tt σ)))
    (hg : ∀ᶠ tt in atTop, Tendsto (g' tt) (𝓝[>] 0) (𝓝 (g tt)))
    (h0 : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ‖uvBarShell t u ℓ ε tt η 0 - g' tt η‖ ≤ C / tt ^ 2)
    (h1 : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ σ ∈ Ioc (0 : ℝ) 1,
      ‖uvBarShell t u ℓ ε tt η σ - uvBarShell t u ℓ ε tt η 0‖ ≤ C / tt ^ 2 * σ) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => uvBarInput t u ℓ ε tt - g tt)
      fun tt : ℝ => (tt ^ 2)⁻¹ :=
  limUnder_shell_isBigO (S := fun tt η σ => uvBarShell t u ℓ ε tt η σ) hε C hmeas hlim hg h0 h1

/-- **[R.15a.3.p3.A6.1] KH.a, cut Jacobian:** [GE.E14a] reads only plus components, so it does not
see loop `u`'s transverse momentum (the `v` of [GE.E30b]). -/
theorem cutJac_update_perp {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) :
    cutJac t (Function.update ℓ u ((ℓ u).1, v)) = cutJac t ℓ := by
  have hpl : ∀ j, (Function.update ℓ u ((ℓ u).1, v) j).1 = (ℓ j).1 := by
    intro j
    by_cases h : j = u
    · subst h; simp
    · simp [Function.update_of_ne h]
  simp [cutJac, lineMomentum, lcAdd, zlin, lcZsmul, fullOf, hpl]

/-- **[R.15a.3.p3.A6.1] KH.a, helper:** a line with no loop-`u` coefficient does not see loop `u`. -/
theorem lineMomentum_update_of_loopCoeff {nf : ℕ} {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC)
    (h : Fin Γ.g.nH) (L : FullLoop Γ) (u : Fin Γ.g.loops) (x : LC) (hu : R.loopCoeff h u = 0) :
    lineMomentum R q h (Function.update L u x) = lineMomentum R q h L := by
  have key : ∀ j, ((R.loopCoeff h j : ℤ) : ℝ) * (Function.update L u x j).plus =
        (R.loopCoeff h j : ℝ) * (L j).plus ∧
      ((R.loopCoeff h j : ℤ) : ℝ) * (Function.update L u x j).minus =
        (R.loopCoeff h j : ℝ) * (L j).minus ∧
      ((R.loopCoeff h j : ℤ) : ℝ) • (Function.update L u x j).perp =
        (R.loopCoeff h j : ℝ) • (L j).perp := by
    intro j
    by_cases hj : j = u
    · subst hj; simp [hu]
    · simp [Function.update_of_ne hj]
  simp only [lineMomentum, zlin, fun j => (key j).1, fun j => (key j).2.1, fun j => (key j).2.2]

/-- **[R.15a.3.p3.A6.1] KH.a, helper:** the free part [GE.E14i] at `ℓ` with loop `u`'s transverse
momentum replaced by `v`. -/
theorem freePart_update_perp {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) (m : FreeLoop t → ℝ) :
    freePart t (Function.update ℓ u ((ℓ u).1, v)) m =
      Function.update (freePart t ℓ m) u
        ⟨(freePart t ℓ m u).plus, (freePart t ℓ m u).minus, v⟩ := by
  funext j
  by_cases hj : j = u
  · subst hj; simp [freePart]
  · simp [freePart, Function.update_of_ne hj]

/-- **[R.15a.3.p3.A6.1] KH.a, helper:** if no cut line has a loop-`u` coefficient, the solved minus
components [GE.E14j] do not see loop `u`'s transverse momentum. -/
theorem cutSolve_update_perp {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2))
    (m : FreeLoop t → ℝ)
    (hu : ∀ i, t.route.loopCoeff ((cutReps (Γ := Γ)).get i) u = 0) :
    cutSolve t dir lsq (Function.update ℓ u ((ℓ u).1, v)) m = cutSolve t dir lsq ℓ m := by
  have hr : ∀ i, (cutTerm t i).route = t.route := fun _ => rfl
  simp only [cutSolve, cutTarget, hr, freePart_update_perp,
    lineMomentum_update_of_loopCoeff _ _ _ _ _ _ (hu _)]

/-- **[R.15a.3.p3.A6.1] KH.a, helper:** under the same condition, the full momenta [GE.E14c] at
`ℓ` with loop `u`'s transverse momentum replaced by `v` are those at `ℓ` with that replacement. -/
theorem assembleD_update_perp {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2))
    (m : FreeLoop t → ℝ)
    (hu : ∀ i, t.route.loopCoeff ((cutReps (Γ := Γ)).get i) u = 0) :
    assembleD t dir lsq (Function.update ℓ u ((ℓ u).1, v)) m =
      Function.update (assembleD t dir lsq ℓ m) u
        ⟨(assembleD t dir lsq ℓ m u).plus, (assembleD t dir lsq ℓ m u).minus, v⟩ := by
  funext j
  by_cases hj : j = u
  · subst hj; simp [assembleD, cutSolve_update_perp t dir lsq ℓ j v m hu]
  · simp [assembleD, cutSolve_update_perp t dir lsq ℓ u v m hu, Function.update_of_ne hj]

/-- **[R.15a.3.p3.A6.1] KH.a, helper:** replacing loop `u`'s transverse momentum commutes with
zeroing loop `k`'s plus component. -/
theorem update_perp_update_plus {nf : ℕ} {Γ : CutGraph nf} (L : FullLoop Γ) (u k : Fin Γ.g.loops)
    (v : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    Function.update (Function.update L u ⟨(L u).plus, (L u).minus, v⟩) k
        ⟨x, (Function.update L u ⟨(L u).plus, (L u).minus, v⟩ k).minus,
          (Function.update L u ⟨(L u).plus, (L u).minus, v⟩ k).perp⟩ =
      Function.update (Function.update L k ⟨x, (L k).minus, (L k).perp⟩) u
        ⟨(Function.update L k ⟨x, (L k).minus, (L k).perp⟩ u).plus,
          (Function.update L k ⟨x, (L k).minus, (L k).perp⟩ u).minus, v⟩ := by
  funext j
  by_cases hj : j = u <;> by_cases hk : j = k
  · subst hj; subst hk; simp
  · subst hj; simp [Function.update_of_ne hk]
  · subst hk; simp [Function.update_of_ne hj]
  · simp [Function.update_of_ne hj, Function.update_of_ne hk]

/-- **[R.15a.3.p3.A6.1] KH.a, hard map:** if no cut line has a loop-`u` coefficient (`hu`) and
the factor term's cut-line momenta do not see loop `u`'s transverse momentum (`hp`), the hard map
[GE.E14m] at `ℓ` with loop `u`'s transverse momentum replaced by `v` is the one at `ℓ` with that
replacement in its momenta (so `k̂⁺` does not see `v`) and the same Jacobian factor. -/
theorem hardMap_update_perp {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2))
    (m : FreeLoop t → ℝ)
    (hu : ∀ i, t.route.loopCoeff ((cutReps (Γ := Γ)).get i) u = 0)
    (hp : ∀ i (L : FullLoop Γ) (w : EuclideanSpace ℝ (Fin 2)),
      t.factorTerm.propMom ((cutReps (Γ := Γ)).get i)
          (Function.update L u ⟨(L u).plus, (L u).minus, w⟩) =
        t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L) :
    hardMap t dir lsq (Function.update ℓ u ((ℓ u).1, v)) m =
      (Function.update (hardMap t dir lsq ℓ m).1 u
          ⟨((hardMap t dir lsq ℓ m).1 u).plus, ((hardMap t dir lsq ℓ m).1 u).minus, v⟩,
        (hardMap t dir lsq ℓ m).2) := by
  have hslope : ∀ (L : FullLoop Γ) (k : Fin Γ.g.loops),
      cutSlope t dir lsq (Function.update L u ⟨(L u).plus, (L u).minus, v⟩) k =
        cutSlope t dir lsq L k := by
    intro L k
    simp only [cutSlope, cutTarget, lineMomentum_update_of_loopCoeff _ _ _ _ _ _ (hu _)]
  unfold hardMap
  rw [assembleD_update_perp t dir lsq ℓ u v m hu]
  rcases hk : t.hardPlus with _ | k
  · simp only
  · rcases hi : hardCut t k with _ | i
    · simp only [hi]
    · simp only [hi, update_perp_update_plus, hp, hslope]


section KHd

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p3.A6.1]** KH.d step 2b: transverse dependence of a line momentum on loop `u`. -/
theorem propMom_update_perp (t : Term Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ) (u : Fin Γ.g.loops)
    (w : EuclideanSpace ℝ (Fin 2)) :
    t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, w⟩) =
      ⟨(t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, 0⟩)).plus,
        (t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, 0⟩)).minus,
        (t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, 0⟩)).perp +
          (∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).perp) • w⟩ := by
  have hk : ∀ k, Function.update L u (⟨(L u).plus, (L u).minus, w⟩ : LC) k =
      ⟨(Function.update L u (⟨(L u).plus, (L u).minus, 0⟩ : LC) k).plus,
        (Function.update L u (⟨(L u).plus, (L u).minus, 0⟩ : LC) k).minus,
        (Function.update L u (⟨(L u).plus, (L u).minus, 0⟩ : LC) k).perp +
          if k = u then w else 0⟩ := by
    intro k
    by_cases hku : k = u
    · subst hku; simp
    · simp [hku]
  simp only [Term.propMom, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply, CompScale.apply]
  rw [funext hk]
  simp only [LC.mk.injEq, true_and]
  simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_smul, smul_smul]
  abel

/-- **[R.15a.3.p3.A6.1]** KH.d step 2b: the regulated coefficient along loop `u`. -/
theorem ltCoeff_single (t : Term Γ) (h : Fin Γ.g.nH) (u : Fin Γ.g.loops) :
    ltCoeff t (Pi.single u 1) h =
      ((∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).perp : ℝ) : ℂ) := by
  simp only [ltCoeff, Term.propMom, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
    CompScale.apply]
  congr 1
  simp [Pi.single_apply, mul_comm]

/-- **[R.15a.3.p3.A6.1]** KH.d step 2b: `sqD` with loop `u`'s transverse momentum `w` and
`l_reg² = lsq` is the value at `w = 0`, `lsq = 0` plus the cross term and the `c²` terms. -/
theorem sqD_update_perp (t : Term Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ) (u : Fin Γ.g.loops)
    (w : EuclideanSpace ℝ (Fin 2)) (lsq : ℝ) (e : Bool) :
    sqD t ⟨Pi.single u 1, Function.update L u ⟨(L u).plus, (L u).minus, w⟩, lsq, e⟩ h =
      sqD t ⟨Pi.single u 1, Function.update L u ⟨(L u).plus, (L u).minus, 0⟩, 0, e⟩ h -
        ((2 * (∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).perp) *
          inner ℝ (t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, 0⟩)).perp w +
          (∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j u).perp) ^ 2 * (‖w‖ ^ 2 - lsq) : ℝ) :
            ℂ) := by
  simp only [sqD]
  rw [propMom_update_perp t h L u w, ltCoeff_single]
  set P := t.propMom h (Function.update L u ⟨(L u).plus, (L u).minus, 0⟩)
  have hc : inner ℝ w P.perp = inner ℝ P.perp w := real_inner_comm _ _
  simp only [LC.dot, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  push_cast
  ring

/-- **[R.15a.3.p3.A6.1]** KH.d step 2b on the hard map: under the hypotheses of
`hardMap_update_perp`, the `d`-dimensional square [GE.E21c] of any factor-term line at the hard map
with loop `u`'s transverse momentum `v` and `l_reg² = lsq` is its value at `v = 0`, `lsq = 0`
minus `2c p_T·v + c²(|v|² − lsq)`, `c` the line's loop-`u` transverse coefficient. -/
theorem sqD_hardMap_update_perp (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq' : ℝ)
    (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) (m : FreeLoop t → ℝ)
    (hu : ∀ i, t.route.loopCoeff ((cutReps (Γ := Γ)).get i) u = 0)
    (hp : ∀ i (L : FullLoop Γ) (w : EuclideanSpace ℝ (Fin 2)),
      t.factorTerm.propMom ((cutReps (Γ := Γ)).get i)
          (Function.update L u ⟨(L u).plus, (L u).minus, w⟩) =
        t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L)
    (lsq : ℝ) (e : Bool) (h : Fin Γ.g.nH) :
    sqD t.factorTerm ⟨Pi.single u 1, (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, v)) m).1,
        lsq, e⟩ h =
      sqD t.factorTerm ⟨Pi.single u 1, (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, 0)) m).1,
          0, e⟩ h -
        ((2 * (∑ j, (t.factorTerm.route.loopCoeff h j : ℝ) * (t.factorTerm.lsub h j u).perp) *
          inner ℝ (t.factorTerm.propMom h
            (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, 0)) m).1).perp v +
          (∑ j, (t.factorTerm.route.loopCoeff h j : ℝ) * (t.factorTerm.lsub h j u).perp) ^ 2 *
            (‖v‖ ^ 2 - lsq) : ℝ) : ℂ) := by
  set ℓ0 := Function.update ℓ u ((ℓ u).1, (0 : EuclideanSpace ℝ (Fin 2))) with hℓ0
  have e1 : ∀ w : EuclideanSpace ℝ (Fin 2),
      Function.update ℓ0 u ((ℓ0 u).1, w) = Function.update ℓ u ((ℓ u).1, w) := by
    intro w; simp [hℓ0]
  have hv := hardMap_update_perp t dir lsq' ℓ0 u v m hu hp
  have h0 := hardMap_update_perp t dir lsq' ℓ0 u 0 m hu hp
  rw [e1] at hv h0
  rw [hv]
  set H := (hardMap t dir lsq' ℓ0 m).1
  have hH : H = Function.update H u ⟨(H u).plus, (H u).minus, 0⟩ := by
    exact congrArg Prod.fst h0
  rw [sqD_update_perp, ← hH]

/-- **[R.15a.3.p3.A6.1]** KH.d step 2b, shell point [GE.E30c]: at `l_reg² = −σ tt`,
`v = √(tt(1 − σ)) (cos φ, sin φ)` the square is the `v = 0`, `lsq = 0` value minus
`2c √(tt(1 − σ)) (κ₀ cos φ + κ₁ sin φ) + c² tt` (`κ` the line's transverse momentum at `v = 0`). -/
theorem sqD_hardMap_shell (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq' : ℝ)
    (ℓ : LoopMomenta Γ) (u : Fin Γ.g.loops) (m : FreeLoop t → ℝ)
    (hu : ∀ i, t.route.loopCoeff ((cutReps (Γ := Γ)).get i) u = 0)
    (hp : ∀ i (L : FullLoop Γ) (w : EuclideanSpace ℝ (Fin 2)),
      t.factorTerm.propMom ((cutReps (Γ := Γ)).get i)
          (Function.update L u ⟨(L u).plus, (L u).minus, w⟩) =
        t.factorTerm.propMom ((cutReps (Γ := Γ)).get i) L)
    {tt σ : ℝ} (htt : 0 ≤ tt) (hσ : σ ≤ 1) (φ : ℝ) (e : Bool) (h : Fin Γ.g.nH) :
    sqD t.factorTerm ⟨Pi.single u 1, (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1,
        Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ])) m).1, -(tt * σ), e⟩ h =
      sqD t.factorTerm ⟨Pi.single u 1, (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, 0)) m).1,
          0, e⟩ h -
        ((2 * (∑ j, (t.factorTerm.route.loopCoeff h j : ℝ) * (t.factorTerm.lsub h j u).perp) *
          Real.sqrt (tt * (1 - σ)) *
            ((t.factorTerm.propMom h
                (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, 0)) m).1).perp 0 * Real.cos φ +
              (t.factorTerm.propMom h
                (hardMap t dir lsq' (Function.update ℓ u ((ℓ u).1, 0)) m).1).perp 1 * Real.sin φ) +
          (∑ j, (t.factorTerm.route.loopCoeff h j : ℝ) * (t.factorTerm.lsub h j u).perp) ^ 2 * tt :
            ℝ) : ℂ) := by
  rw [sqD_hardMap_update_perp t dir lsq' ℓ u _ m hu hp]
  have hr : 0 ≤ tt * (1 - σ) := mul_nonneg htt (by linarith)
  have hn : ‖Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]‖ ^ 2 = tt * (1 - σ) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr, EuclideanSpace.norm_eq]
    rw [Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  have hi : ∀ x : EuclideanSpace ℝ (Fin 2),
      inner ℝ x (Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]) =
        Real.sqrt (tt * (1 - σ)) * (x 0 * Real.cos φ + x 1 * Real.sin φ) := by
    intro x
    rw [real_inner_smul_right]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hn, hi]
  congr 2
  ring

end KHd

end GE

end DISFact
