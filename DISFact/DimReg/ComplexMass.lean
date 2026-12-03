import DISFact.DimReg.MasterIntegrals

/-!
# Chapter 2 — Dimensional regularization: complex masses (E1)

Design `NOTES/design-dimreg-dis-class.md` §3 E1, decisions (a)–(c) of the project lead
(2026-12-03). Propagators `((v + p)² + k_⊥² + μ)^{−b}` with `μ` in the open lower half plane or
`μ ≥ 0` (`complexMassDomain`). The Feynman `i0` is the boundary value `μ = B − iη`, `η → 0⁺`,
taken last, on the principal branch reached from below.

Plan of the proofs (radial part, `r = 0`):
* the radial integrand `r^a (r² + μ)^{−b}` is admissible for `μ` in the slit plane: the base
  `r² + μ` never meets the cut `(−∞, 0]` for `r ≥ 0`, and binomial expansions hold at `0` and `∞`;
* in the convergence strip `0 < Re(s+a) < 2 Re b` the radial integral is holomorphic in `μ` on the
  slit plane (differentiation under the integral sign) and equals the closed form
  `μ^{(s+a)/2−b} Γ((s+a)/2) Γ(b − (s+a)/2)/(2Γ(b))` for `μ > 0` (P0.2), hence everywhere on the slit
  plane by the identity theorem in `μ`;
* the identity theorem in `s` and the recursion in `b` then give the continuation, as in P0.13.

**Branch warning (E1(c)).** Mathlib's `cpow` takes `arg ∈ (−π, π]`, so at an exactly negative real
`μ` it returns the value from above. Never evaluate at a negative real `μ`; use the boundary-value
lemma [P0.E1.13].
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

/-! ### The slit plane and lower bounds -/

/-- **[P0.E1.s1]** Adding a non-negative real keeps a point in the slit plane. -/
theorem ofReal_add_mem_slitPlane {μ : ℂ} (hμ : μ ∈ slitPlane) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + μ ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hμ ⊢
  simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
  rcases hμ with h | h
  · left; linarith
  · right; exact h

/-- **[P0.E1.s2]** Nonzero points of the complex-mass domain lie in the slit plane. -/
theorem mem_slitPlane_of_mem_complexMassDomain {μ : ℂ} (hμ : μ ∈ complexMassDomain)
    (h0 : μ ≠ 0) : μ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hμ with h | ⟨h1, h2⟩
  · right; exact h.ne
  · left
    rcases h2.lt_or_eq with h | h
    · exact h
    · exact absurd (Complex.ext h.symm (by simp [h1])) h0

/-- **[P0.E1.s3]** The open lower half plane lies in the complex-mass domain. -/
theorem mem_complexMassDomain_of_im_neg {μ : ℂ} (h : μ.im < 0) : μ ∈ complexMassDomain :=
  Or.inl h

/-- **[P0.E1.s4]** For `μ` in the slit plane, `‖x + μ‖` is bounded below on `x ≥ 0`. -/
theorem exists_pos_le_norm_ofReal_add {μ : ℂ} (hμ : μ ∈ slitPlane) :
    ∃ d > 0, ∀ x : ℝ, 0 ≤ x → d ≤ ‖(x : ℂ) + μ‖ := by
  rcases mem_slitPlane_iff.mp hμ with h | h
  · refine ⟨μ.re, h, fun x hx => ?_⟩
    calc μ.re ≤ ((x : ℂ) + μ).re := by simp; linarith
      _ ≤ ‖(x : ℂ) + μ‖ := re_le_norm _
  · refine ⟨|μ.im|, abs_pos.mpr h, fun x _ => ?_⟩
    calc |μ.im| = |((x : ℂ) + μ).im| := by simp
      _ ≤ ‖(x : ℂ) + μ‖ := abs_im_le_norm _

/-- **[P0.E1.s5]** For `μ` in the slit plane, `‖x + μ‖ ≥ k (x + 1)` on `x ≥ 0` for some `k > 0`. -/
theorem exists_pos_mul_le_norm_ofReal_add {μ : ℂ} (hμ : μ ∈ slitPlane) :
    ∃ k > 0, ∀ x : ℝ, 0 ≤ x → k * (x + 1) ≤ ‖(x : ℂ) + μ‖ := by
  obtain ⟨d, hd, h⟩ := exists_pos_le_norm_ofReal_add hμ
  have hm : 0 ≤ ‖μ‖ := norm_nonneg _
  refine ⟨d / (d + ‖μ‖ + 1), by positivity, fun x hx => ?_⟩
  have h1 := h x hx
  have h2 : x ≤ ‖(x : ℂ) + μ‖ + ‖μ‖ := by
    have := norm_sub_le ((x : ℂ) + μ) μ
    rw [add_sub_cancel_right, norm_real, Real.norm_of_nonneg hx] at this
    exact this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h2 hd.le, mul_le_mul_of_nonneg_right h1
    (show (0 : ℝ) ≤ ‖μ‖ + 1 by positivity)]

/-- **[P0.E1.s6]** A uniform version on a ball: near `μ₀` in the slit plane,
`‖x + μ‖ ≥ k (x + 1)` with one `k > 0`, and the ball stays in the slit plane. -/
theorem exists_ball_pos_mul_le_norm_ofReal_add {μ₀ : ℂ} (hμ₀ : μ₀ ∈ slitPlane) :
    ∃ ε > 0, ∃ k > 0, Metric.ball μ₀ ε ⊆ slitPlane ∧
      ∀ μ ∈ Metric.ball μ₀ ε, ∀ x : ℝ, 0 ≤ x → k * (x + 1) ≤ ‖(x : ℂ) + μ‖ := by
  obtain ⟨k, hk, h⟩ := exists_pos_mul_le_norm_ofReal_add hμ₀
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.mp isOpen_slitPlane μ₀ hμ₀
  refine ⟨min ε₁ (k / 2), by positivity, k / 2, by positivity,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball, fun μ hμ x hx => ?_⟩
  have hd : ‖μ - μ₀‖ < k / 2 := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hμ (min_le_right _ _)
  have h1 := h x hx
  have h2 : ‖(x : ℂ) + μ₀‖ ≤ ‖(x : ℂ) + μ‖ + ‖μ - μ₀‖ := by
    have := norm_add_le ((x : ℂ) + μ) (μ₀ - μ)
    rw [show (x : ℂ) + μ + (μ₀ - μ) = (x : ℂ) + μ₀ by ring, norm_sub_rev] at this
    exact this
  nlinarith

/-- **[P0.E1.s7]** Norm bound for a power with negative exponent:
`‖w^{−c}‖ ≤ ‖w‖^{−Re c} e^{π |Im c|}`. -/
theorem norm_cpow_neg_le (w c : ℂ) :
    ‖w ^ (-c)‖ ≤ ‖w‖ ^ (-c.re) * Real.exp (Real.pi * |c.im|) := by
  refine (norm_cpow_le w (-c)).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_re]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg _) _)
  · simp only [neg_im, mul_neg, neg_neg]
    calc arg w * c.im ≤ |arg w * c.im| := le_abs_self _
      _ = |arg w| * |c.im| := abs_mul _ _
      _ ≤ Real.pi * |c.im| := by
        gcongr; exact abs_arg_le_pi w

/-! ### The convergent radial integral with a complex mass -/

/-- **[P0.E1.d4] Radial integrand with a complex mass** `r^a (r² + μ)^{−b}`. -/
noncomputable def propagatorRadialC (a b μ : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ a * ((r : ℂ) ^ 2 + μ) ^ (-b)

/-- **[P0.E1.d5] Closed form with a complex mass**
`μ^{z/2−b} Γ(z/2) Γ(b − z/2)/(2Γ(b))` (principal branch of `μ^{z/2−b}`). -/
noncomputable def propagatorClosedFormC (z b μ : ℂ) : ℂ :=
  μ ^ (z / 2 - b) * Gamma (z / 2) * Gamma (b - z / 2) / (2 * Gamma b)

/-- **[P0.E1.4a]** `r² + μ` lies in the slit plane for `μ` in the slit plane. -/
theorem sq_add_mem_slitPlane {μ : ℂ} (hμ : μ ∈ slitPlane) (r : ℝ) :
    (r : ℂ) ^ 2 + μ ∈ slitPlane := by
  rw [← ofReal_pow]; exact ofReal_add_mem_slitPlane hμ (sq_nonneg r)

/-- **[P0.E1.4b]** `r^e (r² + μ)^{−c}` is continuous on `(0, ∞)` for `μ` in the slit plane. -/
theorem continuousOn_radialC (e c : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    ContinuousOn (fun r : ℝ => (r : ℂ) ^ e * ((r : ℂ) ^ 2 + μ) ^ (-c)) (Ioi 0) := by
  intro r hr
  have hr' : (0 : ℝ) < r := hr
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_ofReal_cpow_const r e (Or.inr hr'.ne')).mul
    (ContinuousAt.cpow (by fun_prop) continuousAt_const (sq_add_mem_slitPlane hμ r))

/-- **[P0.E1.4c]** The real majorant `r^{a−1} (r² + 1)^{−c}` is integrable on `(0, ∞)` for
`0 < a < 2c`. -/
theorem integrableOn_radial_majorant {a c : ℝ} (h₁ : 0 < a) (h₂ : a < 2 * c) :
    IntegrableOn (fun r : ℝ => r ^ (a - 1) * (r ^ 2 + 1) ^ (-c)) (Ioi 0) := by
  have h := (unit_radial (c := (a : ℂ)) (b := (c : ℂ)) (by simpa using h₁)
    (by simpa using h₂)).1.norm
  refine IntegrableOn.congr_fun h (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  simp only [norm_mul]
  rw [show ((r : ℂ) ^ 2 + 1) = ((r ^ 2 + 1 : ℝ) : ℂ) by push_cast; ring,
    norm_cpow_eq_rpow_re_of_pos hr, norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

/-- **[P0.E1.4d]** Pointwise domination of the complex-mass radial integrand by the real
majorant, given `‖x + μ‖ ≥ k (x + 1)`. -/
theorem norm_radialC_le {z c μ : ℂ} {k : ℝ} (hk : 0 < k) (hc : 0 ≤ c.re)
    (hμ : ∀ x : ℝ, 0 ≤ x → k * (x + 1) ≤ ‖(x : ℂ) + μ‖) {r : ℝ} (hr : 0 < r) :
    ‖(r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + μ) ^ (-c)‖ ≤
      k ^ (-c.re) * Real.exp (Real.pi * |c.im|) * (r ^ (z.re - 1) * (r ^ 2 + 1) ^ (-c.re)) := by
  have h1 := hμ (r ^ 2) (by positivity)
  rw [← ofReal_pow, norm_mul, norm_cpow_eq_rpow_re_of_pos hr]
  have h2 := norm_cpow_neg_le (((r ^ 2 : ℝ) : ℂ) + μ) c
  have h3 : ‖((r ^ 2 : ℝ) : ℂ) + μ‖ ^ (-c.re) ≤ (k * (r ^ 2 + 1)) ^ (-c.re) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  rw [Real.mul_rpow hk.le (by positivity)] at h3
  simp only [sub_re, one_re]
  have hr' : 0 ≤ r ^ (z.re - 1) := Real.rpow_nonneg hr.le _
  have hE : 0 ≤ Real.exp (Real.pi * |c.im|) := (Real.exp_pos _).le
  calc r ^ (z.re - 1) * ‖(((r ^ 2 : ℝ) : ℂ) + μ) ^ (-c)‖
      ≤ r ^ (z.re - 1) * (‖((r ^ 2 : ℝ) : ℂ) + μ‖ ^ (-c.re) * Real.exp (Real.pi * |c.im|)) :=
        mul_le_mul_of_nonneg_left h2 hr'
    _ ≤ r ^ (z.re - 1) * ((k ^ (-c.re) * (r ^ 2 + 1) ^ (-c.re)) *
          Real.exp (Real.pi * |c.im|)) := by gcongr
    _ = _ := by ring

/-- **[P0.E1.4] Convergence with a complex mass.** For `μ` in the slit plane and
`0 < Re z < 2 Re c`, `r^{z−1} (r² + μ)^{−c}` is integrable on `(0, ∞)`. -/
theorem integrableOn_radialC {z c μ : ℂ} (hμ : μ ∈ slitPlane) (h₁ : 0 < z.re)
    (h₂ : z.re < 2 * c.re) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + μ) ^ (-c)) (Ioi 0) := by
  obtain ⟨k, hk, hμk⟩ := exists_pos_mul_le_norm_ofReal_add hμ
  refine Integrable.mono' ((integrableOn_radial_majorant h₁ h₂).const_mul
    (k ^ (-c.re) * Real.exp (Real.pi * |c.im|)))
    ((continuousOn_radialC _ c hμ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact norm_radialC_le hk (by linarith) hμk hr

/-- **[P0.E1.5] Holomorphy in the mass.** In the strip `0 < Re z < 2 Re c`, the radial integral
`∫₀^∞ r^{z−1} (r² + μ)^{−c} dr` is complex-differentiable in `μ` on the slit plane
(differentiation under the integral sign). -/
theorem differentiableOn_radialIntegralC {z c : ℂ} (h₁ : 0 < z.re) (h₂ : z.re < 2 * c.re) :
    DifferentiableOn ℂ
      (fun μ => ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + μ) ^ (-c)) slitPlane := by
  intro μ₀ hμ₀
  obtain ⟨ε, hε, k, hk, hball, hbd⟩ := exists_ball_pos_mul_le_norm_ofReal_add hμ₀
  have hc1 : 0 ≤ (c + 1).re := by simp only [add_re, one_re]; linarith
  have h₂' : z.re < 2 * (c + 1).re := by simp only [add_re, one_re]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun μ (r : ℝ) => (r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + μ) ^ (-c))
    (F' := fun μ (r : ℝ) => -c * ((r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + μ) ^ (-(c + 1))))
    (bound := fun r => ‖c‖ * (k ^ (-(c + 1).re) * Real.exp (Real.pi * |(c + 1).im|) *
      (r ^ (z.re - 1) * (r ^ 2 + 1) ^ (-(c + 1).re))))
    (x₀ := μ₀) (Metric.ball_mem_nhds μ₀ hε) ?_ (integrableOn_radialC hμ₀ h₁ h₂) ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt.differentiableWithinAt
  · filter_upwards [isOpen_slitPlane.mem_nhds hμ₀] with μ hμ
    exact (continuousOn_radialC _ c hμ).aestronglyMeasurable measurableSet_Ioi
  · exact ((continuousOn_radialC _ (c + 1) hμ₀).const_smul (-c)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr μ hμ
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_radialC_le hk hc1 (hbd μ hμ) hr) (norm_nonneg _)
  · exact ((integrableOn_radial_majorant h₁ h₂').const_mul _).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr μ hμ
    have hs := sq_add_mem_slitPlane (hball hμ) r
    have h := (((hasDerivAt_id μ).const_add ((r : ℂ) ^ 2)).cpow_const (c := -c) hs).const_mul
      ((r : ℂ) ^ (z - 1))
    convert h using 1
    · funext y; simp
    · rw [show -c - 1 = -(c + 1) by ring]
      simp only [id, mul_one]
      ring

/-- **[P0.E1.6a]** The closed form is analytic in `μ` on the slit plane. -/
theorem analyticOnNhd_propagatorClosedFormC (z b : ℂ) :
    AnalyticOnNhd ℂ (fun μ => propagatorClosedFormC z b μ) slitPlane := fun μ hμ => by
  unfold propagatorClosedFormC
  exact (((analyticAt_id.cpow analyticAt_const hμ).mul analyticAt_const).mul
    analyticAt_const).div_const

/-- **[P0.E1.6b]** At a positive real `μ = M²` the closed form is the real-mass one. -/
theorem propagatorClosedFormC_ofReal_sq (z b : ℂ) {M : ℝ} (hM : 0 < M) :
    propagatorClosedFormC z b ((M : ℂ) ^ 2) = propagatorClosedForm z b M := by
  unfold propagatorClosedFormC propagatorClosedForm
  rw [← ofReal_pow, ← sqrt_cpow_two_mul (by positivity : 0 < M ^ 2), Real.sqrt_sq hM.le,
    show 2 * (z / 2 - b) = z - 2 * b by ring]

/-- **[P0.E1.6] Closed form of the convergent radial integral with a complex mass.** For `μ` in
the slit plane and `0 < Re z < 2 Re c`,
`∫₀^∞ r^{z−1} (r² + μ)^{−c} dr = μ^{z/2−c} Γ(z/2) Γ(c − z/2)/(2Γ(c))`.
Proof: both sides are holomorphic in `μ` on the (connected) slit plane and agree for `μ > 0`
(P0.2c). -/
theorem radialIntegralC_eq {z c μ : ℂ} (hμ : μ ∈ slitPlane) (h₁ : 0 < z.re)
    (h₂ : z.re < 2 * c.re) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + μ) ^ (-c) =
      propagatorClosedFormC z c μ := by
  have hF := (differentiableOn_radialIntegralC h₁ h₂).analyticOnNhd isOpen_slitPlane
  have hG := analyticOnNhd_propagatorClosedFormC z c
  have hU : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
  have hpos : ∀ t : ℝ, 0 < t →
      (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + (t : ℂ)) ^ (-c)) =
        propagatorClosedFormC z c (t : ℂ) := by
    intro t ht
    have hM : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have e : (t : ℂ) = ((Real.sqrt t : ℝ) : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt ht.le]
    rw [e, (radial_core hM h₁ h₂).2, propagatorClosedFormC_ofReal_sq z c hM, propagatorClosedForm]
  have hT : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      simp only [mem_compl_iff, mem_singleton_iff]
      exact_mod_cast ht.ne'
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ),
      (fun μ => ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) * ((r : ℂ) ^ 2 + μ) ^ (-c)) (t : ℂ) =
        (fun μ => propagatorClosedFormC z c μ) (t : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    exact hpos t (by linarith)
  exact hF.eqOn_of_preconnected_of_frequently_eq hG hU one_mem_slitPlane
    (hT.frequently hev.frequently) hμ

/-! ### Admissibility data for `r^a (r² + μ)^{−b}` -/

/-- **[P0.E1.7a]** A positive real factor splits off a complex power:
`(x w)^c = x^c w^c` for `x > 0`. -/
theorem ofReal_mul_cpow_of_pos {x : ℝ} (hx : 0 < x) (w c : ℂ) :
    ((x : ℂ) * w) ^ c = (x : ℂ) ^ c * w ^ c :=
  mul_cpow (by rw [arg_ofReal_of_nonneg hx.le, zero_add]; exact ⟨neg_pi_lt_arg w, arg_le_pi w⟩) c

/-- **[P0.E1.7b]** Near `r = 0`, `(r² + μ)^{−b} = μ^{−b} (1 + r²/μ)^{−b}` for `μ` in the slit
plane (the two arguments add without crossing the cut). -/
theorem eventually_cpow_split_ir {μ : ℂ} (hμ : μ ∈ slitPlane) (b : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ((r : ℂ) ^ 2 + μ) ^ (-b) = μ ^ (-b) * (1 + (r : ℂ) ^ 2 / μ) ^ (-b) := by
  have hμ0 : μ ≠ 0 := fun h => zero_notMem_slitPlane (h ▸ hμ)
  have hx : Tendsto (fun r : ℝ => 1 + (r : ℂ) ^ 2 / μ) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun r : ℝ => 1 + (r : ℂ) ^ 2 / μ) := by fun_prop
    simpa using this.tendsto 0
  have harg : Tendsto (fun r : ℝ => arg (1 + (r : ℂ) ^ 2 / μ)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_arg one_mem_slitPlane).tendsto.comp hx
    rw [arg_one] at this
    exact this
  have h1 : -Real.pi < arg μ := neg_pi_lt_arg μ
  have h2 : arg μ < Real.pi := lt_of_le_of_ne (arg_le_pi μ) (slitPlane_arg_ne_pi hμ)
  have hδ : (0 : ℝ) ∈ Ioo (-(arg μ + Real.pi)) (Real.pi - arg μ) := ⟨by linarith, by linarith⟩
  filter_upwards [harg.eventually (Ioo_mem_nhds hδ.1 hδ.2)] with r hr
  rw [show (r : ℂ) ^ 2 + μ = μ * (1 + (r : ℂ) ^ 2 / μ) by field_simp; ring]
  exact mul_cpow ⟨by linarith [hr.1], by linarith [hr.2]⟩ _

/-- **[P0.E1.d6]** IR expansion terms of `r^a (r² + μ)^{−b}`:
`∑_{k<K} (−b choose k) μ^{−b} μ^{−k} r^{a+2k}`. -/
noncomputable def propagatorIRTermsC (a b μ : ℂ) (K : ℕ) : List (ℂ × ℂ) :=
  (List.range K).map fun k => (binomC (-b) k * (μ ^ (-b) / μ ^ k), a + 2 * k)

/-- **[P0.E1.d7]** UV expansion terms of `r^a (r² + μ)^{−b}`:
`∑_{k<K} (−b choose k) μ^k r^{a−2b−2k}`. -/
noncomputable def propagatorUVTermsC (a b μ : ℂ) (K : ℕ) : List (ℂ × ℂ) :=
  (List.range K).map fun k => (binomC (-b) k * μ ^ k, a - 2 * b - 2 * k)

/-- **[P0.E1.7c]** IR pointwise factorization of the remainder (where the power splits). -/
theorem propagatorC_ir_pointwise (a b : ℂ) {μ : ℂ} (hμ0 : μ ≠ 0) (K : ℕ) {r : ℝ} (hr : 0 < r)
    (hsplit : ((r : ℂ) ^ 2 + μ) ^ (-b) = μ ^ (-b) * (1 + (r : ℂ) ^ 2 / μ) ^ (-b)) :
    propagatorRadialC a b μ r - powerSum (propagatorIRTermsC a b μ K) r =
      (r : ℂ) ^ a * μ ^ (-b) *
        ((1 + (r : ℂ) ^ 2 / μ) ^ (-b) -
          ∑ k ∈ Finset.range K, binomC (-b) k * ((r : ℂ) ^ 2 / μ) ^ k) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [propagatorIRTermsC, powerSum_range, propagatorRadialC, mul_sub, Finset.mul_sum, hsplit]
  refine congrArg₂ (· - ·) (by ring) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only
  rw [show a + 2 * (k : ℂ) = a + ((2 * k : ℕ) : ℂ) by push_cast; ring,
    cpow_add _ _ hrc, cpow_natCast, div_pow, ← pow_mul]
  field_simp

/-- **[P0.E1.7] IR remainder bound** of the complex-mass integrand with `K` terms. -/
theorem propagatorC_ir_bound (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) (K : ℕ) :
    (fun r => propagatorRadialC a b μ r - powerSum (propagatorIRTermsC a b μ K) r)
      =O[𝓝[>] 0] fun r : ℝ => r ^ (a.re + 2 * K) := by
  have hμ0 : μ ≠ 0 := fun h => zero_notMem_slitPlane (h ▸ hμ)
  have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
  have hx : Tendsto (fun r : ℝ => (r : ℂ) ^ 2 / μ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun r : ℝ => (r : ℂ) ^ 2 / μ) := by fun_prop
    simpa using this.tendsto 0
  have h1 := (binom_remainder b K).comp_tendsto hx
  have h1' : (fun r : ℝ => ‖(r : ℂ) ^ 2 / μ‖ ^ K) =O[𝓝[>] 0]
      fun r : ℝ => r ^ ((2 * K : ℕ) : ℝ) := by
    refine IsBigO.of_bound (‖μ‖⁻¹ ^ K) ?_
    filter_upwards [hpos] with r (hr : 0 < r)
    have e : ‖(r : ℂ) ^ 2 / μ‖ = r ^ 2 / ‖μ‖ := by
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hr.le]
    have hr2 : (0 : ℝ) ≤ r ^ (2 * K) := pow_nonneg hr.le _
    rw [norm_pow, norm_norm, e, Real.rpow_natCast, Real.norm_of_nonneg hr2]
    apply le_of_eq
    rw [div_pow, ← pow_mul, div_eq_mul_inv, mul_comm, inv_pow]
  have h := (cpow_mul_const_isBigO hpos a (μ ^ (-b))).mul (h1.trans h1')
  refine (h.congr' ?_ ?_)
  · filter_upwards [hpos, eventually_cpow_split_ir hμ b] with r hr hs
    exact (propagatorC_ir_pointwise a b hμ0 K hr hs).symm
  · filter_upwards [hpos] with r hr
    rw [← Real.rpow_add hr]; push_cast; ring_nf

/-- **[P0.E1.8a]** UV pointwise factorization of the remainder. -/
theorem propagatorC_uv_pointwise (a b μ : ℂ) (K : ℕ) {r : ℝ} (hr : 0 < r) :
    propagatorRadialC a b μ r - powerSum (propagatorUVTermsC a b μ K) r =
      (r : ℂ) ^ (a - 2 * b) *
        ((1 + μ / (r : ℂ) ^ 2) ^ (-b) -
          ∑ k ∈ Finset.range K, binomC (-b) k * (μ / (r : ℂ) ^ 2) ^ k) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [propagatorUVTermsC, powerSum_range, propagatorRadialC, mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · have e : (r : ℂ) ^ 2 + μ = ((r ^ 2 : ℝ) : ℂ) * (1 + μ / (r : ℂ) ^ 2) := by
      push_cast; field_simp
    rw [e, ofReal_mul_cpow_of_pos (by positivity), ofReal_pow, sq_cpow_ofReal hr.le, ← mul_assoc,
      ← cpow_add _ _ hrc]
    ring_nf
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only
    have er : (r : ℂ) ^ (a - 2 * b - 2 * (k : ℂ)) =
        (r : ℂ) ^ (a - 2 * b) / (r : ℂ) ^ (2 * k) := by
      rw [show a - 2 * b - 2 * (k : ℂ) = (a - 2 * b) - ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_sub _ _ hrc, cpow_natCast]
    rw [er, div_pow, ← pow_mul]
    field_simp

/-- **[P0.E1.8] UV remainder bound** of the complex-mass integrand with `K` terms. -/
theorem propagatorC_uv_bound (a b μ : ℂ) (K : ℕ) :
    (fun r => propagatorRadialC a b μ r - powerSum (propagatorUVTermsC a b μ K) r)
      =O[atTop] fun r : ℝ => r ^ (-(2 * b.re - a.re + 2 * K)) := by
  have hpos : Ioi (0 : ℝ) ∈ (atTop : Filter ℝ) := Ioi_mem_atTop 0
  have hx : Tendsto (fun r : ℝ => μ / (r : ℂ) ^ 2) atTop (𝓝 0) := by
    have h3 : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    have h4 := ((continuous_ofReal.tendsto 0).comp h3).const_mul μ
    rw [ofReal_zero, mul_zero] at h4
    refine h4.congr fun r => ?_
    simp [div_eq_mul_inv]
  have h1 := (binom_remainder b K).comp_tendsto hx
  have h1' : (fun r : ℝ => ‖μ / (r : ℂ) ^ 2‖ ^ K) =O[atTop]
      fun r : ℝ => r ^ (-((2 * K : ℕ) : ℝ)) := by
    refine IsBigO.of_bound (‖μ‖ ^ K) ?_
    filter_upwards [hpos] with r (hr : 0 < r)
    have h2 : (0 : ℝ) ≤ (r ^ (2 * K))⁻¹ := by positivity
    rw [norm_pow, norm_norm, Real.rpow_neg hr.le, Real.rpow_natCast, norm_div, norm_pow,
      norm_real, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg h2]
    apply le_of_eq
    rw [div_pow, ← pow_mul, div_eq_mul_inv]
  have h := (cpow_mul_const_isBigO hpos (a - 2 * b) 1).mul (h1.trans h1')
  refine (h.congr' ?_ ?_)
  · filter_upwards [hpos] with r hr
    rw [mul_one]
    exact (propagatorC_uv_pointwise a b μ K hr).symm
  · filter_upwards [hpos] with r hr
    rw [← Real.rpow_add hr]; push_cast; simp only [sub_re, mul_re]; norm_num; ring_nf

/-- **[P0.E1.9] Radial admissibility data of `r^a (r² + μ)^{−b}`** for `μ` in the slit plane
(E1, item 3(i)): the base `r² + μ` does not vanish (nor meet the cut) on the real contour, and the
binomial expansions hold at `0` and `∞` to every order. -/
noncomputable def propagatorAdmissibleC (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    RadialAdmissible (propagatorRadialC a b μ) where
  cont := continuousOn_radialC a b hμ
  ir N := ⟨propagatorIRTermsC a b μ (propagatorIRCount a N), _,
    propagatorC_ir_bound a b hμ (propagatorIRCount a N)⟩
  ir_order N := propagatorIRCount_order a N
  uv N := ⟨propagatorUVTermsC a b μ (propagatorUVCount a b N), _,
    propagatorC_uv_bound a b μ (propagatorUVCount a b N)⟩
  uv_order N := propagatorUVCount_order a b N

/-! ### The continuation is the closed form -/

/-- **[P0.E1.10a]** The candidate poles of the complex-mass continuation lie in the pole set of
the closed form (the exponents are those of the real-mass case). -/
theorem poles_propagatorAdmissibleC_subset (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) :
    (propagatorAdmissibleC a b hμ).poles ⊆ propagatorPoles a b := by
  rintro s ⟨α, ⟨N, t, ht, rfl⟩, hs⟩
  simp only [propagatorAdmissibleC, propagatorIRTermsC, propagatorUVTermsC, List.mem_append,
    List.mem_map, List.mem_range] at ht
  rcases ht with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
  · left
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨k, by simp only at hs; linear_combination hs / 2⟩
  · right
    rw [Complex.Gamma_eq_zero_iff]
    exact ⟨k, by simp only at hs; linear_combination -hs / 2⟩

/-- **[P0.E1.10b]** The complex-mass closed form is analytic in `s` off the pole set. -/
theorem analyticAt_propagatorClosedFormC (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) {s : ℂ}
    (hs : s ∉ propagatorPoles a b) :
    AnalyticAt ℂ (fun s => propagatorClosedFormC (s + a) b μ) s := by
  simp only [propagatorPoles, mem_ofPred_eq, not_or] at hs
  have h1 : AnalyticAt ℂ (fun z : ℂ => μ ^ ((z + a) / 2 - b)) s :=
    analyticAt_const.cpow (by fun_prop) hμ
  have h2 : AnalyticAt ℂ (fun z : ℂ => Gamma ((z + a) / 2)) s :=
    analyticAt_Gamma_comp (by fun_prop) hs.1
  have h3 : AnalyticAt ℂ (fun z : ℂ => Gamma (b - (z + a) / 2)) s :=
    analyticAt_Gamma_comp (by fun_prop) hs.2
  exact ((h1.mul h2).mul h3).div_const

/-- **[P0.E1.10c]** On `(0, ∞)`, `r^{s−1} r^a (r² + μ)^{−b} = r^{(s+a)−1} (r² + μ)^{−b}`. -/
theorem propagatorC_pointwise (a b s μ : ℂ) (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
    (r : ℂ) ^ (s - 1) * propagatorRadialC a b μ r =
      (r : ℂ) ^ (s + a - 1) * ((r : ℂ) ^ 2 + μ) ^ (-b) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < r from hr).ne'
  rw [propagatorRadialC, ← mul_assoc, ← cpow_add _ _ hr0]
  ring_nf

/-- **[P0.E1.10d] [P0.E1.10] for `Re b > 0`**, by the identity theorem in `s` from the
convergence strip `0 < Re(s+a) < 2 Re b`, where P0.3 and [P0.E1.6] give the closed form. -/
theorem radialDR_propagatorC_of_re_pos (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hb : 0 < b.re) {s : ℂ} (hs : s ∉ propagatorPoles a b) :
    radialDR (propagatorAdmissibleC a b hμ) ρ₀ s = propagatorClosedFormC (s + a) b μ := by
  set A := propagatorAdmissibleC a b hμ
  set P := propagatorPoles a b
  have hcl : closure A.poles ⊆ P :=
    closure_minimal (poles_propagatorAdmissibleC_subset a b hμ) (isClosed_propagatorPoles a b)
  have hF : AnalyticOnNhd ℂ (radialDR A ρ₀) Pᶜ := fun z hz =>
    analyticAt_radialDR A hρ₀ (fun h => hz (hcl h))
  have hG : AnalyticOnNhd ℂ (fun s => propagatorClosedFormC (s + a) b μ) Pᶜ := fun z hz =>
    analyticAt_propagatorClosedFormC a b hμ hz
  have hU : IsPreconnected Pᶜ :=
    ((countable_propagatorPoles a b).isConnected_compl_of_one_lt_rank
      (by simp)).isPreconnected
  set z₀ : ℂ := (b.re : ℂ) - a
  have hz₀a : z₀ + a = (b.re : ℂ) := by simp [z₀]
  have hz₀ : z₀ ∈ Pᶜ := by
    simp only [P, propagatorPoles, mem_compl_iff, mem_ofPred_eq, not_or, hz₀a]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    · intro h
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
  have hstrip : {z : ℂ | 0 < (z + a).re ∧ (z + a).re < 2 * b.re} ∈ 𝓝 z₀ := by
    refine IsOpen.mem_nhds ?_ ?_
    · have hc : Continuous fun z : ℂ => (z + a).re :=
        continuous_re.comp (continuous_id.add continuous_const)
      rw [ofPred_and]; exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    · simp only [mem_ofPred_eq, hz₀a, ofReal_re]
      constructor <;> linarith
  have heq : radialDR A ρ₀ =ᶠ[𝓝 z₀] fun s => propagatorClosedFormC (s + a) b μ := by
    filter_upwards [hstrip] with z hz
    have hint : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (z - 1) * propagatorRadialC a b μ r)
        (Ioi 0) := by
      rw [integrableOn_congr_fun (propagatorC_pointwise a b z μ) measurableSet_Ioi]
      exact integrableOn_radialC hμ hz.1 hz.2
    rw [radialDR_eq_radialIntegral A hρ₀ hint, radialIntegral,
      setIntegral_congr_fun measurableSet_Ioi (propagatorC_pointwise a b z μ)]
    exact radialIntegralC_eq hμ hz.1 hz.2
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG hU hz₀ heq hs

/-- **[P0.E1.10e]** The recursion `(r²+μ)^{−b} = r²(r²+μ)^{−b−1} + μ(r²+μ)^{−b−1}` on `(0, ∞)`. -/
theorem propagatorRadialC_recursion (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) {r : ℝ}
    (hr : 0 < r) :
    propagatorRadialC a b μ r =
      propagatorRadialC (a + 2) (b + 1) μ r + μ * propagatorRadialC a (b + 1) μ r := by
  simp only [propagatorRadialC]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hX : (r : ℂ) ^ 2 + μ ≠ 0 := fun h => zero_notMem_slitPlane (h ▸ sq_add_mem_slitPlane hμ r)
  have e1 : (r : ℂ) ^ (a + 2) = (r : ℂ) ^ a * (r : ℂ) ^ 2 := by
    rw [cpow_add _ _ hr0, cpow_two]
  have e2 : ((r : ℂ) ^ 2 + μ) ^ (-b) =
      ((r : ℂ) ^ 2 + μ) ^ (-(b + 1)) * ((r : ℂ) ^ 2 + μ) := by
    rw [show -b = -(b + 1) + 1 by ring, cpow_add _ _ hX, cpow_one]
  rw [e1, e2]; ring

/-- **[P0.E1.10f]** The complex-mass closed form obeys the same recursion, off its poles. -/
theorem propagatorClosedFormC_recursion (z b : ℂ) {μ : ℂ} (hμ0 : μ ≠ 0)
    (h₁ : Gamma (z / 2) ≠ 0) (h₂ : Gamma (b - z / 2) ≠ 0) :
    propagatorClosedFormC z b μ = propagatorClosedFormC (z + 2) (b + 1) μ +
      μ * propagatorClosedFormC z (b + 1) μ := by
  have hz : z / 2 ≠ 0 := fun h => h₁ (by rw [h, Gamma_zero])
  have hbz : b - z / 2 ≠ 0 := fun h => h₂ (by rw [h, Gamma_zero])
  simp only [propagatorClosedFormC]
  have g1 : Gamma ((z + 2) / 2) = z / 2 * Gamma (z / 2) := by
    rw [show (z + 2) / 2 = z / 2 + 1 by ring, Gamma_add_one _ hz]
  have g2 : Gamma (b + 1 - (z + 2) / 2) = Gamma (b - z / 2) := by
    congr 1; ring
  have g3 : Gamma (b + 1 - z / 2) = (b - z / 2) * Gamma (b - z / 2) := by
    rw [show b + 1 - z / 2 = (b - z / 2) + 1 by ring, Gamma_add_one _ hbz]
  have m1 : μ ^ ((z + 2) / 2 - (b + 1)) = μ ^ (z / 2 - b) := by
    congr 1; ring
  have m2 : μ * μ ^ (z / 2 - (b + 1)) = μ ^ (z / 2 - b) := by
    rw [show z / 2 - b = (z / 2 - (b + 1)) + 1 by ring, cpow_add _ _ hμ0, cpow_one]; ring
  rw [g1, g2, g3, m1]
  set K := μ ^ (z / 2 - b)
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [zero_add, Gamma_one, Gamma_zero, mul_zero, div_zero] at m2 ⊢
    rw [show μ * (μ ^ (z / 2 - 1) * Gamma (z / 2) * ((0 - z / 2) *
      Gamma (0 - z / 2)) / (2 * 1)) = (μ * μ ^ (z / 2 - 1)) *
      Gamma (z / 2) * ((0 - z / 2) * Gamma (0 - z / 2)) / (2 * 1) by ring, m2]
    ring
  · rw [Gamma_add_one _ hb]
    rw [show μ * (μ ^ (z / 2 - (b + 1)) * Gamma (z / 2) * ((b - z / 2) *
      Gamma (b - z / 2)) / (2 * (b * Gamma b))) = (μ * μ ^ (z / 2 - (b + 1))) *
      Gamma (z / 2) * ((b - z / 2) * Gamma (b - z / 2)) / (2 * (b * Gamma b)) by ring, m2]
    have : K * Gamma (z / 2) * Gamma (b - z / 2) / (2 * Gamma b) =
        K * Gamma (z / 2) * Gamma (b - z / 2) / (2 * Gamma b) * (b * b⁻¹) := by
      rw [mul_inv_cancel₀ hb, mul_one]
    rw [this]
    ring

/-- **[P0.E1.10g]** The recursion for the continuation (any `s`). -/
theorem radialDR_propagatorC_recursion (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (s : ℂ) :
    radialDR (propagatorAdmissibleC a b hμ) ρ₀ s =
      radialDR (propagatorAdmissibleC (a + 2) (b + 1) hμ) ρ₀ s +
        μ * radialDR (propagatorAdmissibleC a (b + 1) hμ) ρ₀ s := by
  rw [← radialDR_addSmul _ _ _ hρ₀]
  exact radialDR_eq_of_eqOn _ _ (fun r hr => propagatorRadialC_recursion a b hμ hr) hρ₀ s

/-- **[P0.E1.10h]** [P0.E1.10] by induction on how far `Re b` is from positive. -/
theorem radialDR_propagatorC_aux {μ : ℂ} (hμ : μ ∈ slitPlane) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (k : ℕ) :
    ∀ (a b s : ℂ), 0 < b.re + k → s ∉ propagatorPoles a b →
      radialDR (propagatorAdmissibleC a b hμ) ρ₀ s = propagatorClosedFormC (s + a) b μ := by
  have hμ0 : μ ≠ 0 := fun h => zero_notMem_slitPlane (h ▸ hμ)
  induction k with
  | zero =>
    intro a b s hb hs
    exact radialDR_propagatorC_of_re_pos a b hμ hρ₀ (by simpa using hb) hs
  | succ k ih =>
    intro a b s hb hs
    have hs' := hs
    simp only [propagatorPoles, mem_ofPred_eq, not_or] at hs'
    obtain ⟨h₁, h₂⟩ := hs'
    have hb' : 0 < (b + 1).re + k := by simp only [add_re, one_re]; push_cast at hb; linarith
    have p1 : s ∉ propagatorPoles (a + 2) (b + 1) := by
      simp only [propagatorPoles, mem_ofPred_eq, not_or]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
        exact h₁ ((Complex.Gamma_eq_zero_iff _).mpr ⟨n + 1, by push_cast; linear_combination hn⟩)
      · rw [show b + 1 - (s + (a + 2)) / 2 = b - (s + a) / 2 by ring]; exact h₂
    have p2 : s ∉ propagatorPoles a (b + 1) := by
      simp only [propagatorPoles, mem_ofPred_eq, not_or]
      refine ⟨h₁, fun h => ?_⟩
      obtain ⟨n, hn⟩ := (Complex.Gamma_eq_zero_iff _).mp h
      exact h₂ ((Complex.Gamma_eq_zero_iff _).mpr ⟨n + 1, by push_cast; linear_combination hn⟩)
    rw [radialDR_propagatorC_recursion a b hμ hρ₀ s, ih _ _ _ hb' p1, ih _ _ _ hb' p2,
      propagatorClosedFormC_recursion (s + a) b hμ0 h₁ h₂, show s + (a + 2) = s + a + 2 by ring]

/-- **[P0.E1.10] The continuation of the complex-mass propagator class is the closed form.**
For `μ` in the slit plane (in particular the open lower half plane or `μ > 0`), any split point
`ρ₀ > 0`, and `s` off the poles of `Γ((s+a)/2)` and `Γ(b − (s+a)/2)`:
`radialDR = μ^{(s+a)/2−b} Γ((s+a)/2) Γ(b − (s+a)/2)/(2Γ(b))`. -/
theorem radialDR_propagatorC (a b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {s : ℂ} (hs : s ∉ propagatorPoles a b) :
    radialDR (propagatorAdmissibleC a b hμ) ρ₀ s = propagatorClosedFormC (s + a) b μ := by
  refine radialDR_propagatorC_aux hμ hρ₀ (⌈-b.re⌉₊ + 1) a b s ?_ hs
  have := Nat.le_ceil (-b.re)
  push_cast
  linarith

/-! ### The complex-mass tadpole at `r = 0` (E1, item 3(ii)–(iv)) -/

/-- **[P0.E1.11a] Pointwise value of radial dim reg with no parallel dimensions.** Where
`s ↦ Ω_s · [radial continuation of f(0, ·)](s)` is analytic, the regulated value at `s` is its
value there (not only off a discrete set, as in P0.M4a). -/
theorem radialDimReg_zero_apply (f : DRIntegrand 0) {s : ℂ}
    (hs : AnalyticAt ℂ (fun s => sphereArea s * radialDRAny (f 0) s) s) :
    radialDimReg.integral s 0 f = sphereArea s * radialDRAny (f 0) s := by
  have hfv : ∀ v, f v = f 0 := fun v => by rw [Subsingleton.elim v 0]
  set g : ℂ → ℂ := fun s => sphereArea s * radialDRAny (f 0) s
  have hconst : ∀ s, (fun v => sphereArea (s - ((0 : ℕ) : ℂ)) *
      radialDRAny (f v) (s - ((0 : ℕ) : ℂ))) = fun _ => g s := fun s => by
    funext v; rw [hfv v, Nat.cast_zero, sub_zero]
  have hsplit : (fun s => splitIntegral s 0 f) = g := by
    funext s
    rw [splitIntegral, hconst s, MeasureTheory.integral_const, volume_real_univ_fin_zero,
      one_smul]
  have hU : splitConvergence 0 f = Set.univ := by
    have : {s : ℂ | MeasureTheory.Integrable fun v => sphereArea (s - ((0 : ℕ) : ℂ)) *
        radialDRAny (f v) (s - ((0 : ℕ) : ℂ))} = Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hconst s]
      exact MeasureTheory.integrable_const _
    rw [splitConvergence, this, interior_univ]
  have hR : MeromorphicOn (radialDRAny (f 0)) Set.univ := by
    by_cases h : Nonempty (RadialAdmissible (f 0))
    · have e : radialDRAny (f 0) = radialDR h.some 1 := funext (radialDRAny_eq h.some)
      rw [e]; exact meromorphicOn_radialDR _ one_pos
    · have e : radialDRAny (f 0) = fun _ => 0 := by
        funext s; unfold radialDRAny; rw [dite_eq_right h]
      rw [e]; exact fun z _ => MeromorphicAt.const 0 z
  have hmer : MeromorphicOn g Set.univ := fun s _ =>
    (analyticAt_sphereArea s).meromorphicAt.mul (hR s trivial)
  change merContinuation (fun s => splitIntegral s 0 f) (splitConvergence 0 f) s = g s
  rw [hsplit, hU]
  have hex : ∃ G : ℂ → ℂ, MeromorphicOn G univ ∧ IsOpen (univ : Set ℂ) ∧
      (univ : Set ℂ).Nonempty ∧ EqOn G g univ :=
    ⟨g, hmer, isOpen_univ, univ_nonempty, fun _ _ => rfl⟩
  unfold merContinuation
  rw [dite_eq_left hex]
  have hG : hex.choose = g := funext fun z => hex.choose_spec.2.2.2 (mem_univ z)
  rw [hG, toMeromorphicNFOn_eq_toMeromorphicNFAt hmer (mem_univ s),
    toMeromorphicNFAt_eq_self.mpr hs.meromorphicNFAt]

/-- **[P0.E1.11b]** The radial profile of the complex-mass tadpole integrand. -/
theorem propagatorIntegrandC_zero_eqOn (μ b : ℂ) :
    EqOn (propagatorRadialC 0 b μ) (propagatorIntegrandC 0 0 μ b 0) (Ioi 0) := by
  intro ρ _
  simp only [propagatorRadialC, propagatorIntegrandC, add_zero, norm_zero, cpow_zero, one_mul]
  push_cast; ring_nf

/-- **[P0.E1.11c]** The tadpole closed form `π^{s/2} Γ(b − s/2)/Γ(b) · μ^{s/2−b}`. -/
noncomputable def tadpoleC (s b μ : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b * μ ^ (s / 2 - b)

/-- **[P0.E1.11d]** Off the poles, `Ω_s` times the radial closed form is the tadpole closed
form. -/
theorem sphereArea_mul_propagatorClosedFormC {s b μ : ℂ} (hs : s ∉ propagatorPoles 0 b) :
    sphereArea s * propagatorClosedFormC (s + 0) b μ = tadpoleC s b μ := by
  simp only [propagatorPoles, mem_ofPred_eq, not_or, add_zero] at hs
  have hG := mul_inv_cancel₀ hs.1
  simp only [sphereArea, propagatorClosedFormC, tadpoleC, add_zero]
  calc 2 * (Real.pi : ℂ) ^ (s / 2) / Gamma (s / 2) *
        (μ ^ (s / 2 - b) * Gamma (s / 2) * Gamma (b - s / 2) / (2 * Gamma b))
      = (Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b * μ ^ (s / 2 - b) *
          (Gamma (s / 2) * (Gamma (s / 2))⁻¹) := by ring
    _ = _ := by rw [hG, mul_one]

/-- **[P0.E1.11e] Complex-mass tadpole, pointwise.** For `μ` in the slit plane (in particular the
open lower half plane, or `μ > 0`) and every `s` off the poles of `Γ(s/2)` and `Γ(b − s/2)`:
`∫ dˢk (k² + μ)^{−b} = π^{s/2} Γ(b − s/2)/Γ(b) · μ^{s/2−b}` (principal branch). The exceptional
set does not depend on `μ`. -/
theorem tadpoleC_apply (b : ℂ) {μ : ℂ} (hμ : μ ∈ slitPlane) {s : ℂ}
    (hs : s ∉ propagatorPoles 0 b) :
    radialDimReg.integral s 0 (propagatorIntegrandC 0 0 μ b) = tadpoleC s b μ := by
  set f := propagatorIntegrandC 0 0 μ b
  set A := propagatorAdmissibleC 0 b hμ
  have hrad : radialDRAny (f 0) = radialDR A 1 := by
    rw [← radialDRAny_congr (propagatorIntegrandC_zero_eqOn μ b)]
    exact funext (radialDRAny_eq A)
  have hP : (propagatorPoles 0 b)ᶜ ∈ 𝓝 s :=
    (isClosed_propagatorPoles 0 b).isOpen_compl.mem_nhds hs
  have heq : (fun s => sphereArea s * radialDRAny (f 0) s) =ᶠ[𝓝 s]
      fun s => sphereArea s * propagatorClosedFormC (s + 0) b μ := by
    filter_upwards [hP] with z hz
    rw [hrad, radialDR_propagatorC 0 b hμ one_pos hz]
  have han : AnalyticAt ℂ (fun s => sphereArea s * radialDRAny (f 0) s) s :=
    ((analyticAt_sphereArea s).mul (analyticAt_propagatorClosedFormC 0 b hμ hs)).congr heq.symm
  rw [radialDimReg_zero_apply f han, heq.eq_of_nhds, sphereArea_mul_propagatorClosedFormC hs]

/-- **[P0.E1.11f]** The pole set of the tadpole is discrete: its complement is codiscrete. -/
theorem compl_propagatorPoles_zero_mem_codiscrete (b : ℂ) :
    (propagatorPoles 0 b)ᶜ ∈ codiscrete ℂ := by
  filter_upwards [gamma_ne_zero_codiscrete b] with s hs
  simp only [propagatorPoles, mem_compl_iff, mem_ofPred_eq, not_or, add_zero]
  exact hs

/-- **[P0.E1.11] Complex-mass tadpole** (E1, item 3(ii); extends P0.M1). For `μ` in the
complex-mass domain (open lower half plane or `μ ≥ 0`) with `μ ≠ 0`, off a discrete set of `s`:
`radialDimReg.integral s 0 (propagatorIntegrandC 0 0 μ b) = π^{s/2} Γ(b − s/2)/Γ(b) · μ^{s/2−b}`.
For `μ = 0` the integral is scaleless and vanishes (P0.M3 with [P0.E1.1]).

**Branch warning (E1(c)).** `μ^{s/2−b}` is Mathlib's principal `cpow`. Do not use this at a
negative real `μ` (excluded here): there `cpow` gives the value from above. The Feynman value at
`μ = B < 0` is the limit from below, [P0.E1.13]. -/
theorem tadpoleC_eq (b : ℂ) {μ : ℂ} (hμ : μ ∈ complexMassDomain) (hμ0 : μ ≠ 0) :
    (fun s => radialDimReg.integral s 0 (propagatorIntegrandC 0 0 μ b)) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b * μ ^ (s / 2 - b) := by
  filter_upwards [compl_propagatorPoles_zero_mem_codiscrete b] with s hs
  exact tadpoleC_apply b (mem_slitPlane_of_mem_complexMassDomain hμ hμ0) hs

/-- **[P0.E1.11g]** Consistency with the real-mass tadpole: for `M > 0` the complex-mass tadpole
at `μ = M²` is P0.M1's `π^{s/2} Γ(b − s/2)/Γ(b) · M^{s−2b}`. -/
theorem tadpoleC_ofReal_sq (s b : ℂ) {M : ℝ} (hM : 0 < M) :
    tadpoleC s b ((M : ℂ) ^ 2) =
      (Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b * (M : ℂ) ^ (s - 2 * b) := by
  unfold tadpoleC
  rw [← ofReal_pow, ← sqrt_cpow_two_mul (by positivity : 0 < M ^ 2), Real.sqrt_sq hM.le,
    show 2 * (s / 2 - b) = s - 2 * b by ring]

/-- **[P0.E1.12] Analyticity in the mass** (E1, item 3(iii)). For every `s` off the poles of
`Γ(s/2)` and `Γ(b − s/2)` (a set independent of `μ`), the regulated tadpole is analytic in `μ`
on the slit plane, in particular on the open lower half plane ([P0.E1.12a]). -/
theorem analyticOnNhd_tadpoleC (b : ℂ) {s : ℂ} (hs : s ∉ propagatorPoles 0 b) :
    AnalyticOnNhd ℂ (fun μ => radialDimReg.integral s 0 (propagatorIntegrandC 0 0 μ b))
      slitPlane := by
  intro μ hμ
  have han : AnalyticAt ℂ (fun μ => tadpoleC s b μ) μ := by
    unfold tadpoleC
    exact analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hμ)
  refine han.congr ?_
  filter_upwards [isOpen_slitPlane.mem_nhds hμ] with ν hν
  exact (tadpoleC_apply b hν hs).symm

/-- **[P0.E1.12a]** [P0.E1.12] on the open lower half plane. -/
theorem analyticOnNhd_tadpoleC_lowerHalfPlane (b : ℂ) {s : ℂ} (hs : s ∉ propagatorPoles 0 b) :
    AnalyticOnNhd ℂ (fun μ => radialDimReg.integral s 0 (propagatorIntegrandC 0 0 μ b))
      {μ | μ.im < 0} := fun μ hμ =>
  analyticOnNhd_tadpoleC b hs μ (mem_slitPlane_iff.mpr (Or.inr (ne_of_lt hμ)))

/-- **[P0.E1.13a] Boundary value of a power from below** (E1(b),(c)). For real `B < 0`,
`(B − iη)^w → |B|^w e^{−iπw}` as `η → 0⁺`: the principal branch reached from below
(`arg → −π`). Mathlib's `cpow` at `B` itself would give `|B|^w e^{+iπw}` instead. -/
theorem tendsto_cpow_sub_mul_I {B : ℝ} (hB : B < 0) (w : ℂ) :
    Tendsto (fun η : ℝ => ((B : ℂ) - η * I) ^ w) (𝓝[>] 0)
      (𝓝 (((|B| : ℝ) : ℂ) ^ w * exp (-(Real.pi : ℂ) * I * w))) := by
  set z : ℝ → ℂ := fun η => (B : ℂ) - η * I
  have hcont : Continuous z := by fun_prop
  have hz : Tendsto z (𝓝[>] 0) (𝓝[{x : ℂ | x.im < 0}] (B : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [z] using this
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      simp [z, hη]
  have harg := (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
    (z := (B : ℂ)) (by simpa using hB) (by simp)).comp hz
  have hnorm : Tendsto (fun η => Real.log ‖z η‖) (𝓝[>] 0) (𝓝 (Real.log |B|)) := by
    have h1 : Tendsto (fun η => ‖z η‖) (𝓝[>] 0) (𝓝 ‖(B : ℂ)‖) := by
      have := ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).norm
      simpa [z] using this
    rw [norm_real, Real.norm_eq_abs] at h1
    exact h1.log (abs_pos.mpr hB.ne).ne'
  have hlog : Tendsto (fun η => log (z η)) (𝓝[>] 0)
      (𝓝 (((Real.log |B| : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * I)) :=
    ((continuous_ofReal.tendsto _).comp hnorm).add
      (((continuous_ofReal.tendsto _).comp harg).mul tendsto_const_nhds)
  have hexp := ((continuous_exp.tendsto _).comp (hlog.mul_const w))
  have hlim : exp ((((Real.log |B| : ℝ) : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) * w) =
      ((|B| : ℝ) : ℂ) ^ w * exp (-(Real.pi : ℂ) * I * w) := by
    have hB0 : ((|B| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hB.ne).ne'
    rw [cpow_def_of_ne_zero hB0, ← ofReal_log (abs_nonneg B), ← exp_add]
    congr 1; push_cast; ring
  rw [← hlim]
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hz0 : z η ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp [z] at this
    linarith
  simp only [Function.comp_apply]
  rw [cpow_def_of_ne_zero hz0]

/-- **[P0.E1.13] The `i0` boundary value of the complex-mass tadpole** (E1, item 3(iv);
decision E1(b)). For real `B < 0` and every `s` off the poles of `Γ(s/2)` and `Γ(b − s/2)`, the
regulated tadpole at `μ = B − iη` has a limit as `η → 0⁺`:
`π^{s/2} Γ(b − s/2)/Γ(b) · |B|^{s/2−b} e^{−iπ(s/2−b)}`
(principal branch reached from below, `arg μ → −π`).

**Branch warning (E1(c)).** This is *not* the value of [P0.E1.11e]'s formula at `μ = B`: Mathlib's
`cpow` at a negative real takes `arg = π`, the value from above, `|B|^{s/2−b} e^{+iπ(s/2−b)}`.
Never evaluate at a negative real `μ`; take this limit. -/
theorem tendsto_tadpoleC_boundary (b : ℂ) {B : ℝ} (hB : B < 0) {s : ℂ}
    (hs : s ∉ propagatorPoles 0 b) :
    Tendsto (fun η : ℝ => radialDimReg.integral s 0 (propagatorIntegrandC 0 0 ((B : ℂ) - η * I) b))
      (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b *
        (((|B| : ℝ) : ℂ) ^ (s / 2 - b) * exp (-(Real.pi : ℂ) * I * (s / 2 - b))))) := by
  refine ((tendsto_cpow_sub_mul_I hB (s / 2 - b)).const_mul
    ((Real.pi : ℂ) ^ (s / 2) * Gamma (b - s / 2) / Gamma b)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hμ : (B : ℂ) - η * I ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp [hη.ne']
  rw [tadpoleC_apply b hμ hs, tadpoleC]

end DISFact.DR
