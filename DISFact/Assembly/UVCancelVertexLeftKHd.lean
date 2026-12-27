import Mathlib
import DISFact.Assembly.UVCancelVertexLeftKHAvg
import DISFact.Assembly.UVCancelVertexLeftA6Res

/-!
# [R.15a.3.p3.A6.1] KH.d (abstract): the compensator input of a cross-pole shell average

B62 "After #194", KH.d step 3. If, for large `tt` and small `η > 0`, the shell average [GE.E30c] is
`K α(η) (2π)⁻¹ ∫ φ, ∑_{j ∈ T} Nⱼ / (Qⱼ(tt, η) + w √(tt(1−σ)) κⱼ·e_φ)` with
`Qⱼ = (Aⱼ tt + Bⱼ) + i η Cⱼ`, `Aⱼ ≠ 0`, then `S(0) − ε ∫₀¹ σ^(−1−ε)(S(σ) − S(0)) dσ` (its
`η → 0⁺` limit) is `K α₀ ∑_{j ∈ T} Nⱼ/(Aⱼ tt + Bⱼ) + O(tt⁻²)`: KH.b gives the two shell bounds of
KH.c (`‖Qⱼ‖ ≥ |Aⱼ| tt/2`), the integrand is jointly continuous (measurability, `η`-limits).
-/

open Filter Topology MeasureTheory Set

namespace DISFact

namespace GE

/-- **[R.15a.3.p3.A6.1]** KH.d: for large `tt`, `|A| tt/2 ≤ |A tt + B|` and `2 W tt ≤ (|A| tt/2)²`. -/
theorem eventually_crossQ_bounds {A : ℝ} (hA : A ≠ 0) (B W : ℝ) :
    ∀ᶠ tt : ℝ in atTop,
      0 < tt ∧ |A| * tt / 2 ≤ |A * tt + B| ∧ 2 * (W * tt) ≤ (|A| * tt / 2) ^ 2 := by
  have hA' : 0 < |A| := abs_pos.mpr hA
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * |B| / |A|),
    eventually_ge_atTop (8 * |W| / |A| ^ 2)] with tt h0 h1 h2
  refine ⟨h0, ?_, ?_⟩
  · rw [div_le_iff₀ hA'] at h1
    have h := abs_sub_abs_le_abs_sub (A * tt) (-B)
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos h0] at h
    linarith
  · rw [div_le_iff₀ (by positivity)] at h2
    have hW := le_abs_self W
    nlinarith [mul_le_mul_of_nonneg_left h2 h0.le]

/-- **[R.15a.3.p3.A6.1]** KH.d: `‖(A tt + B) + i η C‖ ≥ |A tt + B|`. -/
theorem norm_crossQ_ge (A B Cc tt η : ℝ) :
    |A * tt + B| ≤ ‖((A * tt + B : ℝ) : ℂ) + ((η * Cc : ℝ) : ℂ) * Complex.I‖ := by
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  simp

/-- **[R.15a.3.p3.A6.1]** KH.d: the KH.b smallness condition at radius `r` with `r² ≤ tt`. -/
theorem crossQ_cond {Q : ℂ} {w p q tt c r : ℝ} (hc : 0 ≤ c) (hQ : c ≤ ‖Q‖)
    (h2 : 2 * (w ^ 2 * (|p| + |q|) ^ 2 * tt) ≤ c ^ 2) (hr : r ^ 2 ≤ tt) :
    2 * (‖(w : ℂ)‖ ^ 2 * (|p| + |q|) ^ 2 * r ^ 2) ≤ ‖Q‖ ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : c ^ 2 ≤ ‖Q‖ ^ 2 := pow_le_pow_left₀ hc hQ 2
  have h4 : w ^ 2 * (|p| + |q|) ^ 2 * r ^ 2 ≤ w ^ 2 * (|p| + |q|) ^ 2 * tt :=
    mul_le_mul_of_nonneg_left hr (by positivity)
  linarith

/-- **[R.15a.3.p3.A6.1]** KH.d: the cross-pole term is continuous in `φ` under the KH.b condition. -/
theorem continuous_crossTerm (N Q : ℂ) (w p q r : ℝ) (hQ : 0 < ‖Q‖)
    (h : 2 * (‖(w : ℂ)‖ ^ 2 * (|p| + |q|) ^ 2 * r ^ 2) ≤ ‖Q‖ ^ 2) :
    Continuous fun φ : ℝ =>
      N / (Q + (w : ℂ) * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)) :=
by
  have hd : Continuous fun φ : ℝ =>
      Q + (w : ℂ) * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ) := by
    have h1 : Continuous fun φ : ℝ => r * (p * Real.cos φ + q * Real.sin φ) := by
      fun_prop
    exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp h1))
  refine Continuous.div (f := fun _ : ℝ => N)
    (g := fun φ : ℝ => Q + (w : ℂ) * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))
    continuous_const hd fun φ => ?_
  have hs : ‖(w : ℂ)‖ ^ 2 * (r * (p * Real.cos φ + q * Real.sin φ)) ^ 2 ≤ ‖Q‖ ^ 2 / 2 :=
    sq_shift_le_half (Q := Q) (w := (w : ℂ)) (p := p) (q := q) (r := r) φ h
  have hlt : ‖(w : ℂ) * ((r * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ)‖ < ‖Q‖ :=
    norm_mul_real_lt hQ hs
  exact add_ne_zero_of_norm_lt hlt

/-- **[R.15a.3.p3.A6.1]** KH.d: `√(tt(1 − σ))² ≤ tt` for `0 ≤ σ`, `0 ≤ tt`. -/
theorem sq_sqrt_shell_le {tt σ : ℝ} (htt : 0 ≤ tt) (hσ : 0 ≤ σ) :
    Real.sqrt (tt * (1 - σ)) ^ 2 ≤ tt := by
  rcases le_total σ 1 with h | h
  · rw [Real.sq_sqrt (mul_nonneg htt (by linarith))]
    nlinarith
  · rw [Real.sqrt_eq_zero'.mpr (mul_nonpos_of_nonneg_of_nonpos htt (by linarith))]
    simpa using htt

/-- **[R.15a.3.p3.A6.1]** KH.d, one term of the shell bound: for `σ ∈ [0, 1]` the circle averages
of `N/(Q + w √(tt(1−σ)) κ·e_φ)` at `σ` and at `0` differ by `≤ 32‖N‖w²(|p|+|q|)²/|A|³ · σ/tt²`. -/
theorem norm_crossAvg_sub_le (N Q : ℂ) {A w p q tt σ : ℝ} (hA : A ≠ 0) (htt : 0 < tt)
    (hQ : |A| * tt / 2 ≤ ‖Q‖) (h2 : 2 * (w ^ 2 * (|p| + |q|) ^ 2 * tt) ≤ (|A| * tt / 2) ^ 2)
    (hσ : σ ∈ Icc (0 : ℝ) 1) :
    ‖(2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), N / (Q + (w : ℂ) *
          ((Real.sqrt (tt * (1 - σ)) * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))) -
        (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), N / (Q + (w : ℂ) *
          ((Real.sqrt (tt * (1 - 0)) * (p * Real.cos φ + q * Real.sin φ) : ℝ) : ℂ))‖ ≤
      32 * ‖N‖ * w ^ 2 * (|p| + |q|) ^ 2 / |A| ^ 3 / tt ^ 2 * σ := by
  have hA' : 0 < |A| := abs_pos.mpr hA
  have hc : 0 < |A| * tt / 2 := by positivity
  have hQ0 : 0 < ‖Q‖ := hc.trans_le hQ
  have hb := norm_avg_twoPole_cross_sub_le N Q w p q _ _ hQ0
    (crossQ_cond hc.le hQ h2 (sq_sqrt_shell_le htt.le hσ.1))
    (crossQ_cond hc.le hQ h2 (sq_sqrt_shell_le htt.le le_rfl))
  refine hb.trans ?_
  have hr1 : Real.sqrt (tt * (1 - σ)) ^ 2 = tt * (1 - σ) :=
    Real.sq_sqrt (mul_nonneg htt.le (by linarith [hσ.2]))
  have hr2 : Real.sqrt (tt * (1 - 0)) ^ 2 = tt := by rw [sub_zero, mul_one, Real.sq_sqrt htt.le]
  rw [hr1, hr2, show tt * (1 - σ) - tt = -(tt * σ) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg htt.le hσ.1), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h3 : (|A| * tt / 2) ^ 3 ≤ ‖Q‖ ^ 3 := pow_le_pow_left₀ hc.le hQ 3
  calc 4 * ‖N‖ * w ^ 2 * ((|p| + |q|) ^ 2 * (tt * σ)) / ‖Q‖ ^ 3
      ≤ 4 * ‖N‖ * w ^ 2 * ((|p| + |q|) ^ 2 * (tt * σ)) / (|A| * tt / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by have := hσ.1; positivity) (by positivity) h3
    _ = 32 * ‖N‖ * w ^ 2 * (|p| + |q|) ^ 2 / |A| ^ 3 / tt ^ 2 * σ := by
        field_simp
        ring

/-- **[R.15a.3.p3.A6.1]** KH.d: the cross-pole term with clamped `σ` is jointly continuous in
`((η, σ), φ)` (its denominator never vanishes: real part `≥ |A| tt/2 − |w|(|p|+|q|)√tt > 0`). -/
theorem continuous_crossIntegrand (N : ℂ) (A B Cc p q w tt c : ℝ) (htt : 0 ≤ tt) (hc : 0 < c)
    (hQ : ∀ η : ℝ, c ≤ ‖((A * tt + B : ℝ) : ℂ) + ((η * Cc : ℝ) : ℂ) * Complex.I‖)
    (h2 : 2 * (w ^ 2 * (|p| + |q|) ^ 2 * tt) ≤ c ^ 2) :
    Continuous fun z : (ℝ × ℝ) × ℝ => N / ((((A * tt + B : ℝ) : ℂ) +
      ((z.1.1 * Cc : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
        ((Real.sqrt (tt * (1 - max z.1.2 0)) * (p * Real.cos z.2 + q * Real.sin z.2) : ℝ) : ℂ)) := by
  have h1 : Continuous fun z : (ℝ × ℝ) × ℝ => z.1.1 * Cc := by fun_prop
  have h3 : Continuous fun z : (ℝ × ℝ) × ℝ =>
      Real.sqrt (tt * (1 - max z.1.2 0)) * (p * Real.cos z.2 + q * Real.sin z.2) := by fun_prop
  have hd : Continuous fun z : (ℝ × ℝ) × ℝ => (((A * tt + B : ℝ) : ℂ) +
      ((z.1.1 * Cc : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
        ((Real.sqrt (tt * (1 - max z.1.2 0)) * (p * Real.cos z.2 + q * Real.sin z.2) : ℝ) : ℂ) :=
    (continuous_const.add ((Complex.continuous_ofReal.comp h1).mul continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp h3))
  simp only [div_eq_mul_inv]
  refine continuous_const.mul (hd.inv₀ fun z => ?_)
  have hr := sq_sqrt_shell_le (σ := max z.1.2 0) htt (le_max_right _ _)
  have hQ0 : 0 < ‖((A * tt + B : ℝ) : ℂ) + ((z.1.1 * Cc : ℝ) : ℂ) * Complex.I‖ :=
    hc.trans_le (hQ _)
  exact add_ne_zero_of_norm_lt (norm_mul_real_lt hQ0
    (sq_shift_le_half (w := (w : ℂ)) z.2 (crossQ_cond hc.le (hQ _) h2 hr)))

/-- **[R.15a.3.p3.A6.1] KH.d (abstract):** if for large `tt` and `η ∈ (0, η₀)` the shell average is
`S tt η σ = K α(η) (2π)⁻¹ ∫ φ, ∑_{j ∈ T} Nⱼ/(Qⱼ + w √(tt(1−σ)) κⱼ·e_φ)`, `Qⱼ = (Aⱼ tt + Bⱼ) + iηCⱼ`,
`Aⱼ ≠ 0`, `α → α₀`, then the continued average [GE.E30a] is `K α₀ ∑_{j ∈ T} Nⱼ/(Aⱼ tt + Bⱼ)`
(the old-frame value) up to `O(tt⁻²)` (`Re ε < 1`). -/
theorem limUnder_crossShell_isBigO {S : ℝ → ℝ → ℝ → ℂ} {ε : ℂ} (hε : ε.re < 1)
    (K : ℂ) {α : ℝ → ℂ} {α₀ : ℂ} (hα : Tendsto α (𝓝[>] 0) (𝓝 α₀))
    (T : Finset (Fin 2)) (N : Fin 2 → ℂ) (A B Cc p q : Fin 2 → ℝ) (hA : ∀ j, A j ≠ 0) (w : ℝ)
    {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hS : ∀ᶠ tt in atTop, ∀ η ∈ Ioo 0 η₀, ∀ σ ∈ Icc (0 : ℝ) 1, S tt η σ =
      K * α η * ((2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ j ∈ T, N j /
        ((((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
          ((Real.sqrt (tt * (1 - σ)) * (p j * Real.cos φ + q j * Real.sin φ) : ℝ) : ℂ)))) :
    Asymptotics.IsBigO atTop (fun tt : ℝ => limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ =>
        S tt η 0 - ε * ∫ σ in (0 : ℝ)..1, (σ : ℂ) ^ (-1 - ε) * (S tt η σ - S tt η 0)) -
        K * α₀ * ∑ j ∈ T, N j / ((A j * tt + B j : ℝ) : ℂ))
      fun tt : ℝ => (tt ^ 2)⁻¹ := by
  set f : ℝ → ℝ × ℝ → ℝ → ℂ := fun tt x φ => ∑ j ∈ T, N j /
    ((((A j * tt + B j : ℝ) : ℂ) + ((x.1 * Cc j : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
      ((Real.sqrt (tt * (1 - max x.2 0)) * (p j * Real.cos φ + q j * Real.sin φ) : ℝ) : ℂ)) with hf
  have hB : ∀ᶠ tt in atTop, ∀ j, 0 < tt ∧ |A j| * tt / 2 ≤ |A j * tt + B j| ∧
      2 * (w ^ 2 * (|p j| + |q j|) ^ 2 * tt) ≤ (|A j| * tt / 2) ^ 2 :=
    eventually_all.2 fun j => eventually_crossQ_bounds (hA j) (B j) (w ^ 2 * (|p j| + |q j|) ^ 2)
  have hcpos : ∀ tt j, 0 < tt → 0 < |A j| * tt / 2 := fun tt j h => by
    have := abs_pos.mpr (hA j); positivity
  have hQn : ∀ tt j η, |A j| * tt / 2 ≤ |A j * tt + B j| →
      |A j| * tt / 2 ≤ ‖((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I‖ :=
    fun tt j η h => h.trans (norm_crossQ_ge _ _ _ _ _)
  have hcont : ∀ tt, (∀ j, 0 < tt ∧ |A j| * tt / 2 ≤ |A j * tt + B j| ∧
      2 * (w ^ 2 * (|p j| + |q j|) ^ 2 * tt) ≤ (|A j| * tt / 2) ^ 2) →
      Continuous fun x : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), f tt x φ := by
    intro tt hb
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    simp only [hf, Function.uncurry_def]
    exact continuous_finsetSum _ fun j _ => continuous_crossIntegrand (N j) (A j) (B j) (Cc j)
      (p j) (q j) w tt _ (hb j).1.le (hcpos tt j (hb j).1) (fun η => hQn tt j η (hb j).2.1)
      (hb j).2.2
  have hFI : ∀ tt η σ, σ ∈ Icc (0 : ℝ) 1 → (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ j ∈ T, N j /
        ((((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
          ((Real.sqrt (tt * (1 - σ)) * (p j * Real.cos φ + q j * Real.sin φ) : ℝ) : ℂ))) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f tt (η, σ) φ := by
    intro tt η σ hσ
    simp only [hf, max_eq_left hσ.1]
  have hαb : ∀ᶠ η in 𝓝[>] (0 : ℝ), ‖α η‖ ≤ ‖α₀‖ + 1 :=
    (hα.norm.eventually (gt_mem_nhds (lt_add_one ‖α₀‖))).mono fun η h => h.le
  have hηs : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 η₀ := Ioo_mem_nhdsGT hη₀
  set C : ℝ := ‖K‖ * (‖α₀‖ + 1) *
    ∑ j ∈ T, 32 * ‖N j‖ * w ^ 2 * (|p j| + |q j|) ^ 2 / |A j| ^ 3 with hC
  have hbd : ∀ᶠ tt in atTop, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖S tt η σ - S tt η 0‖ ≤ C / tt ^ 2 * σ := by
    filter_upwards [hS, hB] with tt hS' hb
    filter_upwards [hαb, hηs] with η hαη hη σ hσ
    have hii : ∀ σ' ∈ Icc (0 : ℝ) 1, ∀ j, Continuous fun φ : ℝ => N j /
        ((((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
          ((Real.sqrt (tt * (1 - σ')) * (p j * Real.cos φ + q j * Real.sin φ) : ℝ) : ℂ)) :=
      fun σ' hσ' j => continuous_crossTerm _ _ _ _ _ _
        ((hcpos tt j (hb j).1).trans_le (hQn tt j η (hb j).2.1))
        (crossQ_cond (hcpos tt j (hb j).1).le (hQn tt j η (hb j).2.1) (hb j).2.2
          (sq_sqrt_shell_le (hb j).1.le hσ'.1))
    rw [hS' η hη σ hσ, hS' η hη 0 ⟨le_rfl, zero_le_one⟩,
      intervalIntegral.integral_finsetSum fun j _ => (hii σ hσ j).intervalIntegrable _ _,
      intervalIntegral.integral_finsetSum fun j _ =>
        (hii 0 ⟨le_rfl, zero_le_one⟩ j).intervalIntegrable _ _,
      ← mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, norm_mul, norm_mul]
    have hsum : ‖∑ j ∈ T, ((2 * Real.pi : ℂ)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), N j /
        ((((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
          ((Real.sqrt (tt * (1 - σ)) * (p j * Real.cos φ + q j * Real.sin φ) : ℝ) : ℂ))) -
        (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), N j /
        ((((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I) + (w : ℂ) *
          ((Real.sqrt (tt * (1 - 0)) * (p j * Real.cos φ + q j * Real.sin φ) : ℝ) : ℂ)))‖ ≤
        (∑ j ∈ T, 32 * ‖N j‖ * w ^ 2 * (|p j| + |q j|) ^ 2 / |A j| ^ 3) / tt ^ 2 * σ := by
      rw [Finset.sum_div, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        norm_crossAvg_sub_le (N j) _ (hA j) (hb j).1 (hQn tt j η (hb j).2.1) (hb j).2.2 hσ)
    calc ‖K‖ * ‖α η‖ * ‖_‖ ≤ ‖K‖ * (‖α₀‖ + 1) *
          ((∑ j ∈ T, 32 * ‖N j‖ * w ^ 2 * (|p j| + |q j|) ^ 2 / |A j| ^ 3) / tt ^ 2 * σ) := by
          gcongr
      _ = C / tt ^ 2 * σ := by rw [hC]; ring
  refine limUnder_shell_isBigO (S := S)
    (S₀ := fun tt σ => K * α₀ * ((2 * Real.pi : ℂ)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f tt (0, σ) φ))
    (g' := fun tt η => K * α η * ∑ j ∈ T, N j /
      (((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I))
    (g := fun tt => K * α₀ * ∑ j ∈ T, N j / ((A j * tt + B j : ℝ) : ℂ)) hε C ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hS, hB] with tt hS' hb
    filter_upwards [hηs] with η hη
    have hcη : Continuous fun σ : ℝ => K * α η * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f tt (η, σ) φ) :=
      continuous_const.mul (continuous_const.mul ((hcont tt hb).comp
        (by fun_prop : Continuous fun σ : ℝ => ((η, σ) : ℝ × ℝ))))
    refine hcη.aestronglyMeasurable.congr ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun σ hσ => ?_
    rw [hS' η hη σ (Ioc_subset_Icc_self hσ), hFI tt η σ (Ioc_subset_Icc_self hσ)]
  · filter_upwards [hS, hB] with tt hS' hb σ hσ
    have ht : Tendsto (fun η => K * α η * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f tt (η, σ) φ)) (𝓝[>] 0)
        (𝓝 (K * α₀ * ((2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f tt (0, σ) φ))) :=
      (tendsto_const_nhds.mul hα).mul (tendsto_const_nhds.mul
        ((((hcont tt hb).comp (by fun_prop : Continuous fun η : ℝ => ((η, σ) : ℝ × ℝ))).tendsto
          0).mono_left nhdsWithin_le_nhds))
    refine ht.congr' ?_
    filter_upwards [hηs] with η hη
    rw [hS' η hη σ hσ, hFI tt η σ hσ]
  · filter_upwards [hB] with tt hb
    have hd : Continuous fun η : ℝ => ∑ j ∈ T, N j *
        (((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I)⁻¹ := by
      refine continuous_finsetSum _ fun j _ => continuous_const.mul (Continuous.inv₀ ?_ ?_)
      · have h1 : Continuous fun η : ℝ => η * Cc j := by fun_prop
        exact continuous_const.add ((Complex.continuous_ofReal.comp h1).mul continuous_const)
      · exact fun η => norm_pos_iff.mp
          ((hcpos tt j (hb j).1).trans_le (hQn tt j η (hb j).2.1))
    have h := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [zero_mul, Complex.ofReal_zero, add_zero, ← div_eq_mul_inv] at h
    exact (tendsto_const_nhds.mul hα).mul h
  · filter_upwards [hS, hbd] with tt hS' hb'
    filter_upwards [hb', hηs] with η hb'' hη
    have h1' : S tt η 1 = K * α η * ∑ j ∈ T, N j /
        (((A j * tt + B j : ℝ) : ℂ) + ((η * Cc j : ℝ) : ℂ) * Complex.I) := by
      rw [hS' η hη 1 ⟨zero_le_one, le_rfl⟩]
      simp only [sub_self, mul_zero, Real.sqrt_zero, zero_mul, Complex.ofReal_zero, add_zero,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      congr 1
      have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
    rw [← h1', norm_sub_rev]
    simpa using hb'' 1 ⟨zero_le_one, le_rfl⟩
  · filter_upwards [hbd] with tt h
    filter_upwards [h] with η h' σ hσ
    exact h' σ (Ioc_subset_Icc_self hσ)

/-- **[R.15a.3.p3.A6.1]** KH.d step 4, old-frame value: with `β = γ = 0`, `twoPoleG` at `y = 1/tt`
is the cross-pole sum `∑_{j ∈ T} 2xⱼxₖc/((xₖ − xⱼ) tt + aⱼxₖ − aₖxⱼ)` (`k = rev j`), the
reference value of `limUnder_crossShell_isBigO` with `Aⱼ = xₖ − xⱼ`, `Bⱼ = aⱼxₖ − aₖxⱼ`. -/
theorem twoPoleG_inv_eq_cross (x a : Fin 2 → ℝ) (c : ℂ) (T : Finset (Fin 2)) {tt : ℝ}
    (htt : tt ≠ 0) (hden : ∀ j, (x j.rev - x j) * tt + (a j * x j.rev - a j.rev * x j) ≠ 0) :
    twoPoleG (fun j => (x j : ℂ)) (fun j => (a j : ℂ)) c 0 0 T (tt : ℂ)⁻¹ =
      ∑ j ∈ T, (2 * x j * x j.rev : ℂ) * c /
        (((x j.rev - x j) * tt + (a j * x j.rev - a j.rev * x j) : ℝ) : ℂ) := by
  unfold twoPoleG
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (((x j.rev - x j) * tt + (a j * x j.rev - a j.rev * x j) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hden j)
  have ht : (tt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htt
  have he : ((a j : ℂ) * x j.rev - a j.rev * x j) * (tt : ℂ)⁻¹ + (x j.rev - x j) =
      (((x j.rev - x j) * tt + (a j * x j.rev - a j.rev * x j) : ℝ) : ℂ) / tt := by
    push_cast
    field_simp
    ring
  rw [he]
  field_simp
  ring

end GE

end DISFact
