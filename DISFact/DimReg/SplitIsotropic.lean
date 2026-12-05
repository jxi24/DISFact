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

/-- **[P0.I3b]** `t^{r−1} · t^{2j} (t² + μ)^{−c} = t^{(r+2j)−1} (t² + μ)^{−c}` for `t > 0`. -/
theorem cpow_mul_isotropic (r j : ℕ) (μ c : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ ((r : ℂ) - 1) * ((t : ℂ) ^ (2 * j) * ((t : ℂ) ^ 2 + μ) ^ (-c)) =
      (t : ℂ) ^ (((r + 2 * j : ℕ) : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c) := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [← mul_assoc]
  congr 1
  rw [← cpow_natCast, ← cpow_add _ _ ht0]
  congr 1
  push_cast; ring

/-- **[P0.I3c] The IR piece of an isotropic integrand.** If at `s` the transverse continuation is
`a ‖v‖^{2j} (‖v‖² + μ)^{−c}`, the ball integral converges and equals
`a Ω_r ∫₀^R t^{r+2j−1} (t² + μ)^{−c} dt`. -/
theorem pieceIntegral_ball_isotropic {r : ℕ} (hr : 1 ≤ r) {f : DRIntegrand r} {μ : ℂ}
    (hμ : μ ∈ slitPlane) (j : ℕ) {s a c : ℂ} {R : ℝ} (hR : 0 < R)
    (hs : transverseDR s r f = fun v => a * ((‖v‖ : ℂ) ^ (2 * j) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-c))) :
    IntegrableOn (transverseDR s r f) (Metric.ball 0 R) ∧
      pieceIntegral r f (Metric.ball 0 R) s = a * (sphereArea r *
        ∫ t in Ioo 0 R, (t : ℂ) ^ (((r + 2 * j : ℕ) : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c)) := by
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (2 * j) * ((t : ℂ) ^ 2 + μ) ^ (-c)
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g t) (Ioo 0 R) :=
    (integrableOn_ballRadial (by omega) hR hμ (-c)).congr_fun
      (fun t ht => (cpow_mul_isotropic r j μ c ht.1).symm) measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · rw [hs]; exact (integrableOn_ball_fun_norm hr hint).const_mul a
  · have e : ∫ t in Ioo 0 R, (t : ℂ) ^ ((r : ℂ) - 1) * g t =
        ∫ t in Ioo 0 R, (t : ℂ) ^ (((r + 2 * j : ℕ) : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c) :=
      setIntegral_congr_fun measurableSet_Ioo (fun t ht => cpow_mul_isotropic r j μ c ht.1)
    rw [pieceIntegral, hs, integral_const_mul, integral_ball_fun_norm hr R g, e]

/-- **[P0.I3d] The UV piece of an isotropic integrand.** If at `s` the transverse continuation is
`a ‖v‖^{2j} (‖v‖² + μ)^{−c}` with `r + 2j < 2 Re c`, the outer integral converges and equals
`a Ω_r (closed form − ∫₀^R t^{r+2j−1} (t² + μ)^{−c} dt)`. -/
theorem pieceIntegral_compl_ball_isotropic {r : ℕ} (hr : 1 ≤ r) {f : DRIntegrand r} {μ : ℂ}
    (hμ : μ ∈ slitPlane) (j : ℕ) {s a c : ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ((r + 2 * j : ℕ) : ℝ) < 2 * c.re)
    (hs : transverseDR s r f = fun v => a * ((‖v‖ : ℂ) ^ (2 * j) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-c))) :
    IntegrableOn (transverseDR s r f) (Metric.ball 0 R)ᶜ ∧
      pieceIntegral r f (Metric.ball 0 R)ᶜ s = a * (sphereArea r *
        (propagatorClosedFormC ((r + 2 * j : ℕ) : ℂ) c μ -
          ∫ t in Ioo 0 R, (t : ℂ) ^ (((r + 2 * j : ℕ) : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c))) := by
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (2 * j) * ((t : ℂ) ^ 2 + μ) ^ (-c)
  have h₁ : 0 < (((r + 2 * j : ℕ) : ℂ)).re := by
    rw [natCast_re]; exact_mod_cast (show 0 < r + 2 * j by omega)
  have h₂ : (((r + 2 * j : ℕ) : ℂ)).re < 2 * c.re := by rw [natCast_re]; exact hc
  have hI := integrableOn_radialC hμ h₁ h₂
  have hV := radialIntegralC_eq hμ h₁ h₂
  have hIci : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((r : ℂ) - 1) * g t) (Ici R) :=
    (hI.mono_set (Ici_subset_Ioi.mpr hR)).congr_fun
      (fun t ht => (cpow_mul_isotropic r j μ c (lt_of_lt_of_le hR ht)).symm) measurableSet_Ici
  refine ⟨?_, ?_⟩
  · rw [hs]; exact (integrableOn_compl_ball_fun_norm hr hIci).const_mul a
  · rw [pieceIntegral, hs, integral_const_mul, integral_compl_ball_fun_norm hr hR g]
    rw [← Ioo_union_Ici_eq_Ioi hR, setIntegral_union
        (Set.disjoint_left.mpr fun t (ht : t ∈ Ioo 0 R) (ht' : t ∈ Ici R) =>
        absurd (mem_Ici.mp ht') (not_le.mpr ht.2)) measurableSet_Ici
      (hI.mono_set Ioo_subset_Ioi_self) (hI.mono_set (Ici_subset_Ioi.mpr hR))] at hV
    have hci : ∫ t in Ici R, (t : ℂ) ^ ((r : ℂ) - 1) * g t =
        ∫ t in Ici R, (t : ℂ) ^ (((r + 2 * j : ℕ) : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c) :=
      setIntegral_congr_fun measurableSet_Ici
        (fun t ht => cpow_mul_isotropic r j μ c (lt_of_lt_of_le hR ht))
    rw [hci, ← hV]
    ring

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
  set J : ℝ → ℂ → ℂ := fun R s =>
    ∫ t in Ioo 0 R, (t : ℂ) ^ ((a : ℂ) - 1) * ((t : ℂ) ^ 2 + μ) ^ (-c s) with hJ_def
  have hJ : ∀ R, 0 < R → Differentiable ℂ (J R) := fun R hR =>
    (differentiable_ballRadial ha hR hμ).comp (by fun_prop : Differentiable ℂ fun s => -c s)
  set Gfull : ℂ → ℂ := fun s => A s * (sphereArea r * propagatorClosedFormC (a : ℂ) (c s) μ)
    with hGfull_def
  have hGfull : MeromorphicOn Gfull univ := fun s hs =>
    (hA s hs).mul ((MeromorphicAt.const _ s).mul (meromorphicOn_closedFormC_shift a c₀ r hμ s hs))
  have hf' : ∀ᶠ s in codiscrete ℂ, transverseDR s r f = fun v =>
      A s * ((‖v‖ : ℂ) ^ (2 * j) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-c s)) := by
    filter_upwards [hf] with s hs
    funext v
    rw [hs v]
  have hball : ∀ R s, 0 < R → transverseDR s r f = (fun v =>
      A s * ((‖v‖ : ℂ) ^ (2 * j) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-c s))) →
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R) ∧
        A s * (sphereArea r * J R s) = pieceIntegral r f (Metric.ball 0 R) s := by
    intro R s hR hs
    obtain ⟨h1, h2⟩ := pieceIntegral_ball_isotropic hr hμ j hR hs
    exact ⟨h1, h2.symm⟩
  have hcompl : ∀ R s, 0 < R → s.re < 2 * c₀.re - 2 * j →
      transverseDR s r f = (fun v =>
        A s * ((‖v‖ : ℂ) ^ (2 * j) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-c s))) →
      IntegrableOn (transverseDR s r f) (Metric.ball 0 R)ᶜ ∧
        Gfull s - A s * (sphereArea r * J R s) = pieceIntegral r f (Metric.ball 0 R)ᶜ s := by
    intro R s hR hsre hs
    have hc : ((r + 2 * j : ℕ) : ℝ) < 2 * (c s).re := by
      simp only [c, sub_re, div_re, natCast_re]
      push_cast
      norm_num
      linarith
    obtain ⟨h1, h2⟩ := pieceIntegral_compl_ball_isotropic hr hμ j hR hc hs
    refine ⟨h1, ?_⟩
    rw [h2]
    simp only [Gfull, J, a]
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

/-! ### Codiscrete bookkeeping -/

/-- **[P0.I4a]** Off a discrete set of `s`, `s − r` is not a pole of the radial closed form
`propagatorClosedFormC (· + a) b`. -/
theorem eventually_sub_not_mem_propagatorPoles (a b : ℂ) (r : ℕ) :
    ∀ᶠ s in codiscrete ℂ, s - (r : ℂ) ∉ propagatorPoles a b := by
  filter_upwards [gamma_ne_zero_codiscrete_shift (a - r) b] with s hs
  simp only [propagatorPoles, mem_ofPred_eq, not_or]
  rw [show s - (r : ℂ) + a = s + (a - r) by ring]
  exact hs

/-- **[P0.I4b]** Off a discrete set of `s`, `s ≠ c`. -/
theorem eventually_ne_codiscrete (c : ℂ) : ∀ᶠ s in codiscrete ℂ, s ≠ c := by
  change {c}ᶜ ∈ codiscrete ℂ
  rw [mem_codiscrete_iff_forall_mem_nhdsNE]
  intro x
  by_cases hx : x = c
  · subst hx; exact self_mem_nhdsWithin
  · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hx)

/-- **[P0.I4c]** Codiscrete statements are invariant under translation `s = d − c`. -/
theorem eventually_codiscrete_comp_sub {P : ℂ → Prop} (c : ℂ) (h : ∀ᶠ s in codiscrete ℂ, P s) :
    ∀ᶠ d in codiscrete ℂ, P (d - c) := by
  change {d | P (d - c)} ∈ codiscrete ℂ
  change {s | P s} ∈ codiscrete ℂ at h
  rw [mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro x
  have ht : Tendsto (fun d : ℂ => d - c) (𝓝[≠] x) (𝓝[≠] (x - c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right c).tendsto x).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun d (hd : d ≠ x) => by
        simpa [mem_compl_iff, mem_singleton_iff, sub_left_inj] using hd)
  exact ht (h (x - c))

/-- **[P0.I4d]** `Γ(r/2) ≠ 0` for `r ≥ 1`. -/
theorem gamma_half_natCast_ne_zero {r : ℕ} (hr : 1 ≤ r) : Gamma ((r : ℂ) / 2) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by
    simp only [div_ofNat_re, natCast_re]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith)

/-- **[P0.I4e]** `π^{s/2} = π^{(s−r)/2} π^{r/2}`. -/
theorem pi_cpow_split (s : ℂ) (r : ℕ) :
    (Real.pi : ℂ) ^ (s / 2) = (Real.pi : ℂ) ^ ((s - r) / 2) * (Real.pi : ℂ) ^ ((r : ℂ) / 2) := by
  rw [← cpow_add _ _ (by exact_mod_cast Real.pi_pos.ne')]
  congr 1; ring

/-- **[P0.I4f]** `π^{(s−r)/2}` is meromorphic in `s`. -/
theorem meromorphicOn_pi_cpow (r : ℕ) :
    MeromorphicOn (fun s : ℂ => (Real.pi : ℂ) ^ ((s - r) / 2)) univ := fun s _ =>
  (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)).meromorphicAt

/-! ### The radial profiles at fixed `v` -/

/-- **[P0.I4g]** At fixed `v`, the isotropic propagator `(‖v‖² + k_⊥² + μ)^{−b}` is the radial
profile `k_⊥^0 (k_⊥² + μ_v)^{−b}` with `μ_v = ‖v‖² + μ`. -/
theorem propagatorIntegrandC_eqOn (r : ℕ) (μ b : ℂ) (v : EuclideanSpace ℝ (Fin r)) :
    EqOn (propagatorRadialC 0 b (((‖v‖ ^ 2 : ℝ) : ℂ) + μ)) (propagatorIntegrandC r 0 μ b v)
      (Ioi 0) := by
  intro ρ _
  simp only [propagatorRadialC, propagatorIntegrandC, add_zero, cpow_zero, one_mul]
  push_cast; ring_nf

/-- **[P0.I4h]** The isotropic propagator profile is radially admissible at every `v`. -/
theorem nonempty_radialAdmissible_propagatorIntegrandC (r : ℕ) {μ : ℂ} (hμ : μ ∈ slitPlane)
    (b : ℂ) (v : EuclideanSpace ℝ (Fin r)) :
    Nonempty (RadialAdmissible (propagatorIntegrandC r 0 μ b v)) :=
  ⟨(propagatorAdmissibleC 0 b (ofReal_add_mem_slitPlane hμ (sq_nonneg ‖v‖))).congr
    (propagatorIntegrandC_eqOn r μ b v)⟩

/-- **[P0.I4i]** The radial continuation commutes with a constant factor. -/
theorem radialDRAny_const_mul {f : ℝ → ℂ} (hf : Nonempty (RadialAdmissible f)) (c s : ℂ) :
    radialDRAny (fun ρ => c * f ρ) s = c * radialDRAny f s := by
  have h := radialDRAny_add_smul hf nonempty_radialAdmissible_zero c s
  simp only [add_zero, radialDRAny_zero] at h
  exact h

/-- **[P0.I4j] Transverse continuation of the isotropic propagator:** the `(s − r)`-dimensional
tadpole with mass `‖v‖² + μ`. -/
theorem transverseDR_propagatorIntegrandC {r : ℕ} {μ : ℂ} (hμ : μ ∈ slitPlane) (b : ℂ) {s : ℂ}
    (hs : s - (r : ℂ) ∉ propagatorPoles 0 b) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (propagatorIntegrandC r 0 μ b) v =
      tadpoleC (s - r) b (((‖v‖ ^ 2 : ℝ) : ℂ) + μ) := by
  have hμv := ofReal_add_mem_slitPlane hμ (sq_nonneg ‖v‖)
  rw [transverseDR, ← radialDRAny_congr (propagatorIntegrandC_eqOn r μ b v),
    radialDRAny_eq (propagatorAdmissibleC 0 b hμv), radialDR_propagatorC 0 b hμv one_pos hs,
    sphereArea_mul_propagatorClosedFormC hs]

/-! ### The massive tadpole at `r ≥ 1` -/

/-- **[P0.I4k]** Algebra: `A(s) Ω_r · closed form = tadpoleC s b μ` (dimension consistency). -/
theorem tadpole_parallel_alg {r : ℕ} (hr : 1 ≤ r) (b μ s : ℂ)
    (hc : Gamma (b - (s - r) / 2) ≠ 0) :
    (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b *
        (sphereArea r * propagatorClosedFormC ((r + 2 * 0 : ℕ) : ℂ) (b - (s - r) / 2) μ) =
      tadpoleC s b μ := by
  have hr2 := gamma_half_natCast_ne_zero hr
  simp only [sphereArea, propagatorClosedFormC, tadpoleC]
  push_cast
  rw [pi_cpow_split s r, show (r + 0 : ℂ) / 2 - (b - (s - r) / 2) = s / 2 - b by ring,
    show b - (s - r) / 2 - (r + 0 : ℂ) / 2 = b - s / 2 by ring, add_zero]
  generalize Gamma (b - (s - r) / 2) = G at *
  field_simp

/-- **[P0.I4] Complex-mass tadpole at `r ≥ 1` parallel dimensions.** For `μ` in the slit plane,
`(‖v‖² + k_⊥² + μ)^{−b}` has a stable radius, and off a discrete set of `s` its regulated value
is the `s`-dimensional tadpole `π^{s/2} Γ(b − s/2)/Γ(b) μ^{s/2−b}`: the same as at `r = 0`
([P0.E1.11]), so the split into `r` explicit and `s − r` continued dimensions does not change the
value. -/
theorem tadpoleC_parallel {r : ℕ} (hr : 1 ≤ r) (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    StableRadius r (propagatorIntegrandC r 0 μ b) 1 ∧
      (fun s => radialDimReg.integral s r (propagatorIntegrandC r 0 μ b)) =ᶠ[codiscrete ℂ]
        fun s => tadpoleC s b μ := by
  set A : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b
  have hA : MeromorphicOn A univ := fun s hs =>
    ((meromorphicOn_pi_cpow r s hs).mul
      ((Meromorphic.Gamma _).comp_analyticAt (by fun_prop))).div (MeromorphicAt.const _ s)
  have hf : ∀ᶠ s in codiscrete ℂ, ∀ v, transverseDR s r (propagatorIntegrandC r 0 μ b) v =
      A s * ((‖v‖ : ℂ) ^ (2 * 0) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-(b - (s - r) / 2))) := by
    filter_upwards [eventually_sub_not_mem_propagatorPoles 0 b r] with s hs v
    rw [transverseDR_propagatorIntegrandC hμ b hs v, tadpoleC,
      show (s - r) / 2 - b = -(b - (s - r) / 2) by ring]
    simp only [A]
    push_cast; ring
  obtain ⟨hst, heq⟩ := splitDR_isotropic hr hA hμ 0 b hf
  refine ⟨hst, ?_⟩
  filter_upwards [heq, gamma_ne_zero_codiscrete_shift (-r) b] with s hs hg
  change splitDR r _ s = _
  rw [hs]
  refine tadpole_parallel_alg hr b μ s ?_
  rw [show b - (s - r) / 2 = b - (s + -r) / 2 by ring]
  exact hg.2

/-! ### Moments of the tadpole: `‖v‖²` and `k_⊥²` -/

/-- **[P0.I5a] Parallel moment** `‖v‖² (‖v‖² + k_⊥² + μ)^{−b}`. -/
noncomputable def parallelMomentC (r : ℕ) (μ b : ℂ) : DRIntegrand r :=
  fun v ρ => ((‖v‖ ^ 2 : ℝ) : ℂ) * propagatorIntegrandC r 0 μ b v ρ

/-- **[P0.I5b] Transverse moment** `k_⊥² (‖v‖² + k_⊥² + μ)^{−b}`. -/
noncomputable def transverseMomentC (r : ℕ) (μ b : ℂ) : DRIntegrand r :=
  fun v ρ => ((ρ ^ 2 : ℝ) : ℂ) * propagatorIntegrandC r 0 μ b v ρ

/-- **[P0.I5c]** The common factor of the moments,
`K(s) = π^{s/2} Γ(b − 1 − s/2) μ^{s/2+1−b}/Γ(b)`. -/
noncomputable def momentK (s b μ : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s / 2) * Gamma (b - 1 - s / 2) * μ ^ (s / 2 + 1 - b) / Gamma b

/-- **[P0.I5d]** Algebra for the parallel moment. -/
theorem parallelMoment_alg {r : ℕ} (hr : 1 ≤ r) (b μ s : ℂ) (hc : Gamma (b - (s - r) / 2) ≠ 0) :
    (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b *
        (sphereArea r * propagatorClosedFormC ((r + 2 * 1 : ℕ) : ℂ) (b - (s - r) / 2) μ) =
      (r / 2) * momentK s b μ := by
  have hr2 := gamma_half_natCast_ne_zero hr
  have hr0 : (r : ℂ) / 2 ≠ 0 :=
    div_ne_zero (by exact_mod_cast (show r ≠ 0 by omega)) two_ne_zero
  simp only [sphereArea, propagatorClosedFormC, momentK]
  push_cast
  rw [pi_cpow_split s r, show ((r : ℂ) + 2) / 2 - (b - (s - r) / 2) = s / 2 + 1 - b by ring,
    show b - (s - r) / 2 - ((r : ℂ) + 2) / 2 = b - 1 - s / 2 by ring,
    show ((r : ℂ) + 2) / 2 = (r : ℂ) / 2 + 1 by ring, Gamma_add_one _ hr0]
  generalize Gamma (b - (s - r) / 2) = G at *
  generalize Gamma ((r : ℂ) / 2) = G' at *
  field_simp

/-- **[P0.I5e]** Algebra for the transverse moment. -/
theorem transverseMoment_alg {r : ℕ} (hr : 1 ≤ r) (b μ s : ℂ)
    (hc : Gamma (b - 1 - (s - r) / 2) ≠ 0) (hz : Gamma ((s - r) / 2) ≠ 0) :
    sphereArea (s - r) * Gamma ((s - r + 2) / 2) * Gamma (b - (s - r + 2) / 2) / (2 * Gamma b) *
        (sphereArea r * propagatorClosedFormC ((r + 2 * 0 : ℕ) : ℂ) (b - 1 - (s - r) / 2) μ) =
      ((s - r) / 2) * momentK s b μ := by
  have hr2 := gamma_half_natCast_ne_zero hr
  have hz0 : (s - r) / 2 ≠ 0 := by
    intro h; rw [h, Gamma_zero] at hz; exact hz rfl
  simp only [sphereArea, propagatorClosedFormC, momentK]
  push_cast
  rw [pi_cpow_split s r, show ((r : ℂ) + 0) / 2 - (b - 1 - (s - r) / 2) = s / 2 + 1 - b by ring,
    show b - 1 - (s - r) / 2 - ((r : ℂ) + 0) / 2 = b - 1 - s / 2 by ring,
    show (s - r + 2) / 2 = (s - r) / 2 + 1 by ring, Gamma_add_one _ hz0,
    show b - ((s - r) / 2 + 1) = b - 1 - (s - r) / 2 by ring, add_zero]
  generalize Gamma (b - 1 - (s - r) / 2) = G at *
  generalize Gamma ((s - r) / 2) = G' at *
  field_simp

/-- **[P0.I5f] Parallel moment at `r ≥ 1`:** off a discrete set of `s`, the regulated
`∫ dʳv d^{s−r}k_⊥ ‖v‖² (‖v‖² + k_⊥² + μ)^{−b} = (r/2) K(s)`. -/
theorem parallelMomentC_parallel {r : ℕ} (hr : 1 ≤ r) (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    StableRadius r (parallelMomentC r μ b) 1 ∧
      (fun s => radialDimReg.integral s r (parallelMomentC r μ b)) =ᶠ[codiscrete ℂ]
        fun s => (r / 2) * momentK s b μ := by
  set A : ℂ → ℂ := fun s => (Real.pi : ℂ) ^ ((s - r) / 2) * Gamma (b - (s - r) / 2) / Gamma b
  have hA : MeromorphicOn A univ := fun s hs =>
    ((meromorphicOn_pi_cpow r s hs).mul
      ((Meromorphic.Gamma _).comp_analyticAt (by fun_prop))).div (MeromorphicAt.const _ s)
  have hf : ∀ᶠ s in codiscrete ℂ, ∀ v, transverseDR s r (parallelMomentC r μ b) v =
      A s * ((‖v‖ : ℂ) ^ (2 * 1) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-(b - (s - r) / 2))) := by
    filter_upwards [eventually_sub_not_mem_propagatorPoles 0 b r] with s hs v
    have e : transverseDR s r (parallelMomentC r μ b) v =
        ((‖v‖ ^ 2 : ℝ) : ℂ) * transverseDR s r (propagatorIntegrandC r 0 μ b) v := by
      simp only [transverseDR]
      rw [show parallelMomentC r μ b v = fun ρ =>
          ((‖v‖ ^ 2 : ℝ) : ℂ) * propagatorIntegrandC r 0 μ b v ρ from rfl,
        radialDRAny_const_mul (nonempty_radialAdmissible_propagatorIntegrandC r hμ b v)]
      ring
    rw [e, transverseDR_propagatorIntegrandC hμ b hs v, tadpoleC,
      show (s - r) / 2 - b = -(b - (s - r) / 2) by ring]
    simp only [A]
    push_cast; ring
  obtain ⟨hst, heq⟩ := splitDR_isotropic hr hA hμ 1 b hf
  refine ⟨hst, ?_⟩
  filter_upwards [heq, gamma_ne_zero_codiscrete_shift (-r) b] with s hs hg
  change splitDR r _ s = _
  rw [hs]
  refine parallelMoment_alg hr b μ s ?_
  rw [show b - (s - r) / 2 = b - (s + -r) / 2 by ring]
  exact hg.2

/-- **[P0.I5g]** At fixed `v`, the transverse moment is the radial profile
`k_⊥² (k_⊥² + μ_v)^{−b}`. -/
theorem transverseMomentC_eqOn (r : ℕ) (μ b : ℂ) (v : EuclideanSpace ℝ (Fin r)) :
    EqOn (propagatorRadialC 2 b (((‖v‖ ^ 2 : ℝ) : ℂ) + μ)) (transverseMomentC r μ b v)
      (Ioi 0) := by
  intro ρ _
  simp only [propagatorRadialC, transverseMomentC, propagatorIntegrandC, add_zero]
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  push_cast; ring_nf

/-- **[P0.I5h]** Transverse continuation of the transverse moment. -/
theorem transverseDR_transverseMomentC {r : ℕ} {μ : ℂ} (hμ : μ ∈ slitPlane) (b : ℂ) {s : ℂ}
    (hs : s - (r : ℂ) ∉ propagatorPoles 2 b) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (transverseMomentC r μ b) v =
      sphereArea (s - r) * propagatorClosedFormC (s - r + 2) b (((‖v‖ ^ 2 : ℝ) : ℂ) + μ) := by
  have hμv := ofReal_add_mem_slitPlane hμ (sq_nonneg ‖v‖)
  rw [transverseDR, ← radialDRAny_congr (transverseMomentC_eqOn r μ b v),
    radialDRAny_eq (propagatorAdmissibleC 2 b hμv), radialDR_propagatorC 2 b hμv one_pos hs]

/-- **[P0.I5i] Transverse moment at `r ≥ 1`:** off a discrete set of `s`, the regulated
`∫ dʳv d^{s−r}k_⊥ k_⊥² (‖v‖² + k_⊥² + μ)^{−b} = ((s − r)/2) K(s)`. -/
theorem transverseMomentC_parallel {r : ℕ} (hr : 1 ≤ r) (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    StableRadius r (transverseMomentC r μ b) 1 ∧
      (fun s => radialDimReg.integral s r (transverseMomentC r μ b)) =ᶠ[codiscrete ℂ]
        fun s => ((s - r) / 2) * momentK s b μ := by
  set A : ℂ → ℂ := fun s => sphereArea (s - r) * Gamma ((s - r + 2) / 2) *
    Gamma (b - (s - r + 2) / 2) / (2 * Gamma b)
  have hA : MeromorphicOn A univ := fun s _ =>
    (((((analyticAt_sphereArea _).comp (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s - r) s)
      ).meromorphicAt.mul ((Meromorphic.Gamma _).comp_analyticAt (by fun_prop))).mul
        ((Meromorphic.Gamma _).comp_analyticAt (by fun_prop))).div (MeromorphicAt.const _ s))
  have hf : ∀ᶠ s in codiscrete ℂ, ∀ v, transverseDR s r (transverseMomentC r μ b) v =
      A s * ((‖v‖ : ℂ) ^ (2 * 0) * ((‖v‖ : ℂ) ^ 2 + μ) ^ (-(b - 1 - (s - r) / 2))) := by
    filter_upwards [eventually_sub_not_mem_propagatorPoles 2 b r] with s hs v
    rw [transverseDR_transverseMomentC hμ b hs v, propagatorClosedFormC,
      show (s - r + 2) / 2 - b = -(b - 1 - (s - r) / 2) by ring]
    simp only [A]
    push_cast; ring
  obtain ⟨hst, heq⟩ := splitDR_isotropic hr hA hμ 0 (b - 1) hf
  refine ⟨hst, ?_⟩
  filter_upwards [heq, gamma_ne_zero_codiscrete_shift (-r) (b - 1)] with s hs hg
  change splitDR r _ s = _
  rw [hs]
  refine transverseMoment_alg hr b μ s ?_ ?_
  · rw [show b - 1 - (s - r) / 2 = b - 1 - (s + -r) / 2 by ring]; exact hg.2
  · rw [show (s - r) / 2 = (s + -r) / 2 by ring]; exact hg.1

/-- **[P0.I5j] Transverse moment at `r = 0`:** the `s`-dimensional
`∫ dˢk k² (k² + μ)^{−b} = (s/2) K(s)`, off a discrete set of `s`. This is `T = ⟨l_T²⟩` in the
`r = 0` scheme. -/
theorem transverseMomentC_zero (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    (fun s => radialDimReg.integral s 0 (transverseMomentC 0 μ b)) =ᶠ[codiscrete ℂ]
      fun s => (s / 2) * momentK s b μ := by
  filter_upwards [radialDimReg_zero (transverseMomentC 0 μ b),
    eventually_sub_not_mem_propagatorPoles 2 b 0, gamma_ne_zero_codiscrete_shift 0 (b - 1)]
    with s hs hp hg
  rw [hs]
  have e := transverseDR_transverseMomentC hμ b hp 0
  simp only [transverseDR, Nat.cast_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ofReal_zero, zero_add] at e
  rw [e]
  have hz : Gamma (s / 2) ≠ 0 := by simpa using hg.1
  have hz0 : s / 2 ≠ 0 := by intro h; rw [h, Gamma_zero] at hz; exact hz rfl
  simp only [sphereArea, propagatorClosedFormC, momentK]
  rw [show (s + 2) / 2 = s / 2 + 1 by ring, Gamma_add_one _ hz0,
    show b - (s / 2 + 1) = b - 1 - s / 2 by ring]
  generalize Gamma (s / 2) = G at *
  field_simp

/-- **[P0.I5] Moment identities.** For `r ≥ 1` explicit parallel dimensions and the tadpole
denominator `(‖v‖² + k_⊥² + μ)^{−b}` (`μ` in the slit plane), off a discrete set of `s`:
`⟨‖v‖²⟩_r = (r/s) T` and `⟨k_⊥²⟩_r = ((s − r)/s) T`, where `T = ⟨k²⟩_0` is the full transverse
moment computed with no parallel dimensions ([P0.I5j]). -/
theorem moment_identities {r : ℕ} (hr : 1 ≤ r) (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    ∀ᶠ s in codiscrete ℂ,
      radialDimReg.integral s r (parallelMomentC r μ b) =
          (r / s) * radialDimReg.integral s 0 (transverseMomentC 0 μ b) ∧
        radialDimReg.integral s r (transverseMomentC r μ b) =
          ((s - r) / s) * radialDimReg.integral s 0 (transverseMomentC 0 μ b) := by
  filter_upwards [(parallelMomentC_parallel hr b hμ).2, (transverseMomentC_parallel hr b hμ).2,
    transverseMomentC_zero b hμ, eventually_ne_codiscrete 0] with s h1 h2 h3 h0
  rw [h1, h2, h3]
  constructor <;> field_simp

/-- **[P0.I5k] The `r = 2` moment identities** for the hard-loop scheme
`D.integral (2 − 2ε) 2` (Q-G9 (b)), with `s = d − 2` transverse dimensions:
`⟨‖v‖²⟩ = (2/(d − 2)) T` and `⟨ρ²⟩ = ((d − 4)/(d − 2)) T`, off a discrete set of `d`. Euclidean
signs; the Minkowski moments `v² = −‖v‖²`, `l_ε² = −ρ²`, `l_T² = −k²` all flip sign together,
so the same identities hold for them. -/
theorem moment_identities_two (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    ∀ᶠ d in codiscrete ℂ,
      radialDimReg.integral (d - 2) 2 (parallelMomentC 2 μ b) =
          (2 / (d - 2)) * radialDimReg.integral (d - 2) 0 (transverseMomentC 0 μ b) ∧
        radialDimReg.integral (d - 2) 2 (transverseMomentC 2 μ b) =
          ((d - 4) / (d - 2)) * radialDimReg.integral (d - 2) 0 (transverseMomentC 0 μ b) := by
  filter_upwards [eventually_codiscrete_comp_sub 2 (moment_identities (r := 2) (by norm_num) b hμ)]
    with d h
  obtain ⟨h1, h2⟩ := h
  push_cast at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, show d - 2 - 2 = d - 4 by ring]

end DISFact.DR
