import DISFact.DimReg.RadialProduct
import DISFact.DimReg.Endpoint

/-!
# Chapter 2 — Dimensional regularization: isotropic integrands at `r ≥ 1` (P0.I)

B3 repair, consequences for `r ≥ 1` parallel dimensions. When the transverse continuation
depends on `v` only through `‖v‖` ("isotropic"), both pieces of the split ([P0.d32], [P0.d33]) are
one-dimensional radial integrals in `t = ‖v‖` (polar coordinates in `ℝʳ`, [P0.I1]):

* [P0.I3] **generic isotropic value**: if the transverse continuation is
  `A(s) ‖v‖^{2j} (‖v‖² + μ)^{(s−r)/2 − c₀}` with `μ` in the slit plane, every radius is stable and
  the value is `A(s) Ω_r μ^{…} Γ Γ / Γ`, the continuation of the full `v`-integral;
* [P0.I4] the complex-mass tadpole at `r ≥ 1`;
* [P0.I5] the `r ≥ 1` moments `‖v‖²` and `k_⊥²` of the tadpole, and the moment identities
  `⟨‖v‖²⟩ = (r/s) T`, `⟨k_⊥²⟩ = ((s − r)/s) T` that N.E5 `same_scheme` takes as inputs at `r = 2`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-! ### Polar coordinates on balls and their complements -/

/-- **[P0.I1a]** On `ℝʳ`, `r ≥ 1`, the integral of a radial function over the ball `|v| < R` is
`Ω_r ∫₀^R t^{r−1} g(t) dt`. -/
theorem integral_ball_fun_norm {r : ℕ} (hr : 1 ≤ r) (R : ℝ) (g : ℝ → ℂ) :
    ∫ v in Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R, g ‖v‖ =
      sphereArea r * ∫ t in Ioo 0 R, (t : ℂ) ^ ((r : ℂ) - 1) * g t := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  have e : (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R).indicator (fun v => g ‖v‖) =
      fun v => (Iio R).indicator g ‖v‖ := by
    funext v
    simp only [indicator, Metric.mem_ball, dist_zero_right, mem_Iio]
  rw [e, integral_fun_norm_eq r hr, radialIntegral]
  congr 1
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  by_cases h0 : 0 < t <;> by_cases h1 : t < R <;> simp [indicator, h0, h1]

/-- **[P0.I1b]** The integral of a radial function over `|v| ≥ R > 0` is
`Ω_r ∫_R^∞ t^{r−1} g(t) dt`. -/
theorem integral_compl_ball_fun_norm {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R) (g : ℝ → ℂ) :
    ∫ v in (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)ᶜ, g ‖v‖ =
      sphereArea r * ∫ t in Ici R, (t : ℂ) ^ ((r : ℂ) - 1) * g t := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl]
  have e : (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)ᶜ.indicator (fun v => g ‖v‖) =
      fun v => (Ici R).indicator g ‖v‖ := by
    funext v
    simp only [indicator, mem_compl_iff, Metric.mem_ball, dist_zero_right, mem_Ici, not_lt]
  rw [e, integral_fun_norm_eq r hr, radialIntegral]
  congr 1
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext t
  by_cases h0 : 0 < t <;> by_cases h1 : R ≤ t <;> simp [indicator, h0, h1]
  linarith

/-- **[P0.I1c]** `t^{r−1} • z = t^{r−1} z` with the complex power, for `t > 0`. -/
theorem rpow_smul_eq_cpow_mul {r : ℕ} (hr : 1 ≤ r) {t : ℝ} (_ht : 0 < t) (z : ℂ) :
    t ^ (r - 1) • z = (t : ℂ) ^ ((r : ℂ) - 1) * z := by
  rw [real_smul, show (r : ℂ) - 1 = ((r - 1 : ℕ) : ℂ) by push_cast [Nat.cast_sub hr]; ring,
    cpow_natCast]
  push_cast; rfl

/-- **[P0.I1d]** A radial function on `ℝʳ` is integrable if `t^{r−1} g(t)` is integrable on
`(0, ∞)`. -/
theorem integrable_fun_norm_of {r : ℕ} (hr : 1 ≤ r) {g : ℝ → ℂ}
    (h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g t) (Ioi 0)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin r) => g ‖v‖) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [integrable_fun_norm_addHaar (μ := volume) (f := g), finrank_euclideanSpace_fin]
  exact h.congr_fun (fun t ht => (rpow_smul_eq_cpow_mul hr ht _).symm) measurableSet_Ioi

/-- **[P0.I1e]** Integrability on a ball from the radial integrand on `(0, R)`. -/
theorem integrableOn_ball_fun_norm {r : ℕ} (hr : 1 ≤ r) {R : ℝ} {g : ℝ → ℂ}
    (h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g t) (Ioo 0 R)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin r) => g ‖v‖) (Metric.ball 0 R) := by
  rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
  have e : (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R).indicator (fun v => g ‖v‖) =
      fun v => (Iio R).indicator g ‖v‖ := by
    funext v
    simp only [indicator, Metric.mem_ball, dist_zero_right, mem_Iio]
  rw [e]
  refine integrable_fun_norm_of hr ?_
  refine ((integrable_indicator_iff measurableSet_Ioo).mpr h).integrableOn.congr_fun
    (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  by_cases h1 : t < R <;> simp [indicator, ht, h1]

/-- **[P0.I1f]** Integrability on `|v| ≥ R` from the radial integrand on `[R, ∞)`. -/
theorem integrableOn_compl_ball_fun_norm {r : ℕ} (hr : 1 ≤ r) {R : ℝ} {g : ℝ → ℂ}
    (h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g t) (Ici R)) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin r) => g ‖v‖) (Metric.ball 0 R)ᶜ := by
  rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl]
  have e : (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)ᶜ.indicator (fun v => g ‖v‖) =
      fun v => (Ici R).indicator g ‖v‖ := by
    funext v
    simp only [indicator, mem_compl_iff, Metric.mem_ball, dist_zero_right, mem_Ici, not_lt]
  rw [e]
  refine integrable_fun_norm_of hr ?_
  refine ((integrable_indicator_iff measurableSet_Ici).mpr h).integrableOn.congr_fun
    (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  by_cases h1 : R ≤ t <;> simp [indicator, h1]

/-! ### The radial integral over `(0, R)` is entire in the exponent -/

/-- **[P0.I2a]** Uniform bound of `t^{a−1} (t² + μ)^w` on `t ∈ (0, R)`, `w` near `w₀`. -/
theorem exists_bound_ballRadial {a : ℕ} (ha : 1 ≤ a) {R : ℝ} (hR : 0 < R) {μ : ℂ}
    (hμ : μ ∈ slitPlane) (w₀ : ℂ) :
    ∃ C : ℝ, ∀ t ∈ Ioo (0 : ℝ) R, ∀ w ∈ Metric.ball w₀ 1,
      ‖(t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ w‖ ≤ C := by
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_norm_ofReal_add hμ
  set M := R ^ 2 + ‖μ‖
  set t₁ := w₀.re - 1
  set t₂ := w₀.re + 1
  refine ⟨R ^ ((a : ℝ) - 1) * ((m ^ t₁ + m ^ t₂ + M ^ t₁ + M ^ t₂) *
    Real.exp (Real.pi * (|w₀.im| + 1))), fun t ht w hw => ?_⟩
  have ht0 : 0 < t := ht.1
  have hd : ‖w - w₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hw
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0]
  have h1 : t ^ (((a : ℂ) - 1).re) ≤ R ^ ((a : ℝ) - 1) := by
    have : ((a : ℂ) - 1).re = (a : ℝ) - 1 := by simp
    rw [this]
    exact Real.rpow_le_rpow ht0.le ht.2.le (by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      linarith)
  have hz := norm_cpow_neg_le ((t : ℂ) ^ 2 + μ) (-w)
  simp only [neg_neg, neg_re, neg_im, abs_neg] at hz
  have hzlo : m ≤ ‖(t : ℂ) ^ 2 + μ‖ := by
    have := hmle (t ^ 2) (sq_nonneg t)
    rwa [ofReal_pow] at this
  have hzhi : ‖(t : ℂ) ^ 2 + μ‖ ≤ M := by
    calc ‖(t : ℂ) ^ 2 + μ‖ ≤ ‖(t : ℂ) ^ 2‖ + ‖μ‖ := norm_add_le _ _
      _ = t ^ 2 + ‖μ‖ := by rw [norm_pow, norm_real, Real.norm_of_nonneg ht0.le]
      _ ≤ M := by
        have : t ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ht0.le ht.2.le 2
        linarith
  have hre : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
    rw [← sub_re]; exact abs_re_le_norm _
  have him : |w.im| ≤ |w₀.im| + 1 := by
    have : |w.im - w₀.im| ≤ ‖w - w₀‖ := by rw [← sub_im]; exact abs_im_le_norm _
    have := abs_sub_abs_le_abs_sub w.im w₀.im
    linarith
  have h2 : ‖(t : ℂ) ^ 2 + μ‖ ^ w.re ≤ m ^ t₁ + m ^ t₂ + M ^ t₁ + M ^ t₂ :=
    rpow_le_of_mem_Icc hm ⟨hzlo, hzhi⟩ ⟨by
      have := abs_le.mp hre; simp only [t₁]; linarith [this.1], by
      have := abs_le.mp hre; simp only [t₂]; linarith [this.2]⟩
  have h3 : Real.exp (Real.pi * |w.im|) ≤ Real.exp (Real.pi * (|w₀.im| + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
  have hz' : ‖((t : ℂ) ^ 2 + μ) ^ w‖ ≤ (m ^ t₁ + m ^ t₂ + M ^ t₁ + M ^ t₂) *
      Real.exp (Real.pi * (|w₀.im| + 1)) :=
    hz.trans (mul_le_mul h2 h3 (Real.exp_pos _).le
      (by positivity))
  exact mul_le_mul h1 hz' (norm_nonneg _) (Real.rpow_nonneg hR.le _)

/-- **[P0.I2b]** `t^{a−1} (t² + μ)^w` is integrable on `(0, R)`. -/
theorem integrableOn_ballRadial {a : ℕ} (ha : 1 ≤ a) {R : ℝ} (hR : 0 < R) {μ : ℂ}
    (hμ : μ ∈ slitPlane) (w : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ w) (Ioo 0 R) := by
  obtain ⟨C, hC⟩ := exists_bound_ballRadial ha hR hμ w
  have hc := continuousOn_radialC ((a : ℂ) - 1) (-w) hμ
  simp only [neg_neg] at hc
  refine (integrableOn_const (C := C) measure_Ioo_lt_top.ne).mono'
    ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t ht w (Metric.mem_ball_self one_pos)

/-- **[P0.I2] The radial integral over `(0, R)` is entire in the exponent:**
`w ↦ ∫₀^R t^{a−1} (t² + μ)^w dt`, for `a ≥ 1` and `μ` in the slit plane. -/
theorem differentiable_ballRadial {a : ℕ} (ha : 1 ≤ a) {R : ℝ} (hR : 0 < R) {μ : ℂ}
    (hμ : μ ∈ slitPlane) :
    Differentiable ℂ fun w : ℂ =>
      ∫ t in Ioo 0 R, (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ w := by
  intro w₀
  obtain ⟨C, hC⟩ := exists_bound_ballRadial ha hR hμ w₀
  refine differentiableAt_setIntegral_of_holo measurableSet_Ioo one_pos (bound := fun _ => C)
    (integrableOn_const measure_Ioo_lt_top.ne) (fun w _ => ?_) (fun t ht => ?_) hC
  · have hc := continuousOn_radialC ((a : ℂ) - 1) (-w) hμ
    simp only [neg_neg] at hc
    exact (hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
  · have hne : (t : ℂ) ^ 2 + μ ≠ 0 := slitPlane_ne_zero (sq_add_mem_slitPlane hμ t)
    exact fun w _ => ((differentiableAt_id.const_cpow (Or.inl hne)).const_mul
      _).differentiableWithinAt


/-! ### The generic isotropic value -/

/-- **[P0.I3a]** The closed form `μ^{z/2−c} Γ(z/2) Γ(c − z/2)/(2Γ(c))`, with `c = c₀ − (s − r)/2`
moving with `s`, is meromorphic in `s`. -/
theorem meromorphicOn_closedFormC_shift (z c₀ : ℂ) (r : ℕ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    MeromorphicOn (fun s => propagatorClosedFormC z (c₀ - (s - r) / 2) μ) univ := fun s _ => by
  unfold propagatorClosedFormC
  have h1 : AnalyticAt ℂ (fun s : ℂ => μ ^ (z / 2 - (c₀ - (s - r) / 2))) s :=
    analyticAt_const.cpow (by fun_prop) hμ
  have h2 : MeromorphicAt (fun s : ℂ => Gamma (c₀ - (s - r) / 2 - z / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have h3 : MeromorphicAt (fun s : ℂ => Gamma (c₀ - (s - r) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  exact ((h1.meromorphicAt.mul (MeromorphicAt.const _ s)).mul h2).div
    ((MeromorphicAt.const 2 s).mul h3)

/-- **[P0.I3] Isotropic integrands at `r ≥ 1`.** Suppose that off a discrete set of `s` the
transverse continuation is `A(s) ‖v‖^{2j} (‖v‖² + μ)^{−c(s)}`, `c(s) = c₀ − (s − r)/2`, with `A`
meromorphic and `μ` in the slit plane. Then every radius `R ≥ 1` is stable, and the regulated
value is `A(s) Ω_r μ^{(r+2j)/2 − c} Γ((r+2j)/2) Γ(c − (r+2j)/2)/(2Γ(c))`: the continuation of
the full `v`-integral (which converges for `Re s < 2 Re c₀ − 2j`). The IR piece is entire up to
`A`; the UV piece is the full integral minus the IR piece. -/
theorem splitDR_isotropic {r : ℕ} (hr : 1 ≤ r) {f : DRIntegrand r} {A : ℂ → ℂ}
    (hA : MeromorphicOn A univ) {μ : ℂ} (hμ : μ ∈ slitPlane) (j : ℕ) (c₀ : ℂ)
    (hf : ∀ᶠ s in codiscrete ℂ, ∀ v, transverseDR s r f v =
      A s * ((‖v‖ : ℂ) ^ (2 * j) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-(c₀ - (s - r) / 2)))) :
    StableRadius r f 1 ∧ splitDR r f =ᶠ[codiscrete ℂ] fun s =>
      A s * (sphereArea r * propagatorClosedFormC ((r + 2 * j : ℕ) : ℂ) (c₀ - (s - r) / 2) μ) := by
  set a : ℕ := r + 2 * j with ha_def
  have ha : 1 ≤ a := by omega
  set c : ℂ → ℂ := fun s => c₀ - (s - r) / 2 with hc_def
  set g : ℂ → ℝ → ℂ := fun s t => (t : ℂ) ^ (2 * j) * ((t : ℂ) ^ 2 + μ) ^ (-c s) with hg_def
  have hkey : ∀ s (t : ℝ), 0 < t → (t : ℂ) ^ ((r : ℂ) - 1) * g s t =
      (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c s) := by
    intro s t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [g, ← mul_assoc]
    congr 1
    rw [← cpow_natCast, ← cpow_add _ _ ht0]
    congr 1
    simp only [a]; push_cast; ring
  set J : ℝ → ℂ → ℂ := fun R s =>
    ∫ t in Ioo 0 R, (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c s) with hJ_def
  have hJ : ∀ R, 0 < R → Differentiable ℂ (J R) := fun R hR =>
    (differentiable_ballRadial ha hR hμ).comp (by fun_prop : Differentiable ℂ fun s => -c s)
  set Gfull : ℂ → ℂ := fun s => A s * (sphereArea r * propagatorClosedFormC (a : ℂ) (c s) μ)
    with hGfull_def
  have hGfull : MeromorphicOn Gfull univ := fun s hs =>
    (hA s hs).mul ((MeromorphicAt.const _ s).mul (meromorphicOn_closedFormC_shift a c₀ r hμ s hs))
  have hf' : ∀ᶠ s in codiscrete ℂ, transverseDR s r f = fun v => A s * g s ‖v‖ := by
    filter_upwards [hf] with s hs
    funext v
    rw [hs v]
  have hball : ∀ R s, 0 < R → transverseDR s r f = (fun v => A s * g s ‖v‖) →
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R) ∧
        A s * (sphereArea r * J R s) = pieceIntegral r f (Metric.ball 0 R) s := by
    intro R s hR hs
    have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g s t) (Ioo 0 R) :=
      (integrableOn_ballRadial ha hR hμ (-c s)).congr_fun (fun t ht => (hkey s t ht.1).symm)
        measurableSet_Ioo
    refine ⟨?_, ?_⟩
    · rw [hs]; exact (integrableOn_ball_fun_norm hr hint).const_mul (A s)
    · have e : ∫ t in Ioo 0 R, (t : ℂ) ^ ((r : ℂ) - 1) * g s t = J R s :=
        setIntegral_congr_fun measurableSet_Ioo (fun t ht => hkey s t ht.1)
      rw [pieceIntegral, hs, integral_const_mul, integral_ball_fun_norm hr R (g s), e]
  have hcompl : ∀ R s, 0 < R → s.re < 2 * c₀.re - 2 * j →
      transverseDR s r f = (fun v => A s * g s ‖v‖) →
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R)ᶜ ∧
        Gfull s - A s * (sphereArea r * J R s) = pieceIntegral r f (Metric.ball 0 R)ᶜ s := by
    intro R s hR hsre hs
    have h₁ : 0 < (a : ℂ).re := by simp; omega
    have h₂ : (a : ℂ).re < 2 * (c s).re := by
      simp only [c, a, sub_re, div_re, natCast_re]
      push_cast
      norm_num
      linarith
    have hI := integrableOn_radialC hμ h₁ h₂
    have hV := radialIntegralC_eq hμ h₁ h₂
    have hIci : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g s t) (Ici R) :=
      (hI.mono_set (Ici_subset_Ioi.mpr hR)).congr_fun
        (fun t ht => (hkey s t (lt_of_lt_of_le hR ht)).symm) measurableSet_Ici
    refine ⟨?_, ?_⟩
    · rw [hs]; exact (integrableOn_compl_ball_fun_norm hr hIci).const_mul (A s)
    · rw [pieceIntegral, hs, integral_const_mul, integral_compl_ball_fun_norm hr hR (g s)]
      rw [← Ioo_union_Ici_eq_Ioi hR, setIntegral_union (Set.disjoint_left.mpr fun t (ht : t ∈ Ioo 0 R) (ht' : t ∈ Ici R) =>
          absurd (mem_Ici.mp ht') (not_le.mpr ht.2)) measurableSet_Ici
        (hI.mono_set Ioo_subset_Ioi_self) (hI.mono_set (Ici_subset_Ioi.mpr hR))] at hV
      have hci : ∫ t in Ici R, (t : ℂ) ^ ((r : ℂ) - 1) * g s t =
          ∫ t in Ici R, (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c s) :=
        setIntegral_congr_fun measurableSet_Ici
          (fun t ht => hkey s t (lt_of_lt_of_le hR ht))
      rw [hci]
      simp only [Gfull, J]
      rw [← hV]
      ring
  refine splitDR_of_pieces one_pos fun R hR => ?_
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hIRmer : MeromorphicOn (fun s => A s * (sphereArea r * J R s)) univ := fun s hs =>
    (hA s hs).mul ((MeromorphicAt.const _ s).mul ((hJ R hR0).analyticAt s).meromorphicAt)
  refine ⟨fun s => A s * (sphereArea r * J R s), fun s => Gfull s - A s * (sphereArea r * J R s),
    ⟨0, hIRmer, ?_⟩, ⟨2 * c₀.re - 2 * j, hGfull.sub hIRmer, ?_⟩,
    Eventually.of_forall fun s => by simp⟩
  · filter_upwards [hf'.filter_mono (codiscreteWithin_mono (subset_univ _))] with s hs
    exact hball R s hR0 hs
  · have hmem : leftHalf (2 * c₀.re - 2 * j) ∈ codiscreteWithin (leftHalf (2 * c₀.re - 2 * j)) :=
      by simp
    filter_upwards [hf'.filter_mono (codiscreteWithin_mono (subset_univ _)), hmem] with s hs hsl
    exact hcompl R s hR0 hsl hs

end DISFact.DR
