import DISFact.DimReg.Endpoint

/-!
# Chapter 2 — Dimensional regularization: model check of the `ε`-continued endpoint integral

E2(b) model check (`NOTES/design-dimreg-dis-class.md` §3): the `ε`-continued
`∫₀¹ x^{−1−ε}(1 − x)^{−ε} dx` equals the Beta-function value `Γ(−ε)Γ(1−ε)/Γ(1−2ε)` for
`Re ε < 1`, `ε ≠ 0` (the soft/collinear pole at `ε = 0` included in the domain). This is the shape
of the `l⁺` (here `x = l⁺/K⁺`) integral of a one-loop real-emission graph after the sphere
integral: `(l⁺)^{−1−ε}` at the IR endpoint and `(K⁺ − l⁺)^{−ε}` from `a(l⁺)^{−ε}`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[P0.E2.m0] Model `l⁺` integrand** `x^{−1−ε}(1 − x)^{−ε}`. -/
noncomputable def betaModel (ε : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-1 - ε) * (1 - (x : ℂ)) ^ (-ε)

/-- **[P0.E2.m1]** `eᵗ − 1 ≤ t eᵗ`. -/
theorem exp_sub_one_le_mul_exp (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 := Real.add_one_le_exp (-t)
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos t]

/-- **[P0.E2.m2]** For `0 < x ≤ 1/2`: `‖(1 − x)^w − 1‖ ≤ 2‖w‖ e^{‖w‖} x`. -/
theorem norm_one_sub_cpow_sub_one_le {x : ℝ} (hx : x ∈ Ioc 0 (1 / 2)) (w : ℂ) :
    ‖((1 - x : ℝ) : ℂ) ^ w - 1‖ ≤ 2 * ‖w‖ * Real.exp ‖w‖ * x := by
  obtain ⟨hx0, hx1⟩ := hx
  have hpos : 0 < 1 - x := by linarith
  have hlog : |Real.log (1 - x)| ≤ 2 * x := by
    have hu := Real.log_le_sub_one_of_pos hpos
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'), ← ofReal_log hpos.le]
  set z : ℂ := (Real.log (1 - x) : ℂ) * w
  have hz : ‖z‖ ≤ 2 * x * ‖w‖ := by
    simp only [z, norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
  have hz1 : ‖z‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have he : ‖exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
    simpa using norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  have hexp : Real.exp ‖z‖ ≤ Real.exp ‖w‖ := Real.exp_le_exp.mpr hz1
  calc ‖exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := he.trans (exp_sub_one_le_mul_exp _)
    _ ≤ (2 * x * ‖w‖) * Real.exp ‖w‖ :=
        mul_le_mul hz hexp (Real.exp_pos _).le (by positivity)
    _ = 2 * ‖w‖ * Real.exp ‖w‖ * x := by ring

/-- **[P0.E2.m3]** Remainder bound `‖x^a ((1 − x)^w − 1)‖ ≤ 2B e^B x^m` for `0 < x ≤ 1/2`,
`‖w‖ ≤ B`, `m ≤ Re a + 1`. -/
theorem model_remainder_bound {x : ℝ} (hx : x ∈ Ioc 0 (1 / 2)) (a w : ℂ) {B m : ℝ}
    (hw : ‖w‖ ≤ B) (hm : m ≤ a.re + 1) :
    ‖(x : ℂ) ^ a * (((1 - x : ℝ) : ℂ) ^ w - 1)‖ ≤ 2 * B * Real.exp B * x ^ m := by
  have hx0 := hx.1
  have hx1 : x ≤ 1 := by linarith [hx.2]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
  have h1 := norm_one_sub_cpow_sub_one_le hx w
  have hB : 2 * ‖w‖ * Real.exp ‖w‖ ≤ 2 * B * Real.exp B :=
    mul_le_mul (by linarith) (Real.exp_le_exp.mpr hw) (Real.exp_pos _).le
      (by linarith [norm_nonneg w])
  have hpow : x ^ a.re * x = x ^ (a.re + 1) := by rw [Real.rpow_add hx0, Real.rpow_one]
  have hmono : x ^ (a.re + 1) ≤ x ^ m := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hm
  calc x ^ a.re * ‖((1 - x : ℝ) : ℂ) ^ w - 1‖
      ≤ x ^ a.re * (2 * ‖w‖ * Real.exp ‖w‖ * x) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx0.le _)
    _ = 2 * ‖w‖ * Real.exp ‖w‖ * (x ^ a.re * x) := by ring
    _ ≤ 2 * B * Real.exp B * x ^ m := by
        rw [hpow]
        exact mul_le_mul hB hmono (Real.rpow_nonneg hx0.le _)
          (by have := Real.exp_pos B; nlinarith [norm_nonneg w])

/-- **[P0.E2.m4]** The remainder at `0`: `betaModel ε x − x^{−1−ε} = x^{−1−ε}((1 − x)^{−ε} − 1)`. -/
theorem betaModel_lo (ε : ℂ) (x : ℝ) :
    betaModel ε x - powerSum (evalTerms [(fun _ => 1, fun ε => -1 - ε)] ε) x =
      (x : ℂ) ^ (-1 - ε) * (((1 - x : ℝ) : ℂ) ^ (-ε) - 1) := by
  simp only [betaModel, evalTerms, List.map_cons, List.map_nil, powerSum_cons, powerSum_nil]
  push_cast; ring

/-- **[P0.E2.m5]** The remainder at `1`, in `y = 1 − x`:
`betaModel ε (1 − y) − y^{−ε} = y^{−ε}((1 − y)^{−1−ε} − 1)`. -/
theorem betaModel_hi (ε : ℂ) (y : ℝ) :
    betaModel ε (1 - y) - powerSum (evalTerms [(fun _ => 1, fun ε => -ε)] ε) y =
      (y : ℂ) ^ (-ε) * (((1 - y : ℝ) : ℂ) ^ (-1 - ε) - 1) := by
  simp only [betaModel, evalTerms, List.map_cons, List.map_nil, powerSum_cons, powerSum_nil]
  push_cast
  rw [show (1 : ℂ) - (1 - (y : ℂ)) = y by ring]
  ring

/-- **[P0.E2.m6]** The convergence/expansion domain `Re ε < 1`. -/
def betaDomain : Set ℂ := {ε | ε.re < 1}

/-- **[P0.E2.m7]** Radius of the neighbourhood of `ε₀` used for the expansions. -/
noncomputable def betaRadius (ε₀ : ℂ) : ℝ := (1 - ε₀.re) / 2

/-- **[P0.E2.m8]** On `B(ε₀, (1 − Re ε₀)/2)`: `Re ε < (1 + Re ε₀)/2` and
`‖ε‖ ≤ ‖ε₀‖ + (1 − Re ε₀)/2`. -/
theorem betaBall_bounds {ε₀ ε : ℂ} (h : ε ∈ Metric.ball ε₀ (betaRadius ε₀)) :
    ε.re < (1 + ε₀.re) / 2 ∧ ‖ε‖ ≤ ‖ε₀‖ + betaRadius ε₀ := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have hre : |(ε - ε₀).re| ≤ ‖ε - ε₀‖ := abs_re_le_norm _
  rw [sub_re] at hre
  refine ⟨?_, ?_⟩
  · have := (abs_le.mp hre).2; unfold betaRadius at h; linarith
  · calc ‖ε‖ = ‖ε₀ + (ε - ε₀)‖ := by ring_nf
      _ ≤ ‖ε₀‖ + ‖ε - ε₀‖ := norm_add_le _ _
      _ ≤ ‖ε₀‖ + betaRadius ε₀ := by linarith

/-- **[P0.E2.m9] Uniform endpoint expansions of the model** on `B(ε₀, (1 − Re ε₀)/2)`, with the
leading terms `x^{−1−ε}` at `0` and `y^{−ε}` at `1`, of order `−(1 + Re ε₀)/2 > −1`. -/
noncomputable def betaExpansion (ε₀ : ℂ) (hε₀ : ε₀ ∈ betaDomain) :
    EndpointExpansion betaModel 1 (Metric.ball ε₀ (betaRadius ε₀)) where
  lo := [(fun _ => 1, fun ε => -1 - ε)]
  hi := [(fun _ => 1, fun ε => -ε)]
  lo_diff := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨differentiableOn_const _, (differentiableOn_const _).sub differentiableOn_id⟩
  hi_diff := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨differentiableOn_const _, differentiableOn_id.neg⟩
  order := -(1 + ε₀.re) / 2
  order_gt := by
    have : ε₀.re < 1 := hε₀
    linarith
  C := 2 * (‖ε₀‖ + betaRadius ε₀ + 1) * Real.exp (‖ε₀‖ + betaRadius ε₀ + 1)
  lo_bound := by
    intro ε hε x hx
    obtain ⟨hre, hn⟩ := betaBall_bounds hε
    rw [betaModel_lo]
    refine model_remainder_bound hx _ _ ?_ ?_
    · rw [norm_neg]; linarith
    · simp only [sub_re, neg_re, one_re]; linarith
  hi_bound := by
    intro ε hε y hy
    obtain ⟨hre, hn⟩ := betaBall_bounds hε
    rw [betaModel_hi]
    refine model_remainder_bound hy _ _ ?_ ?_
    · calc ‖-1 - ε‖ ≤ ‖(-1 : ℂ)‖ + ‖ε‖ := norm_sub_le _ _
        _ ≤ ‖ε₀‖ + betaRadius ε₀ + 1 := by rw [norm_neg, norm_one]; linarith
    · simp only [neg_re]
      have : ε₀.re < 1 := hε₀
      linarith

/-- **[P0.E2.m10]** `Re ε < 1` is open. -/
theorem isOpen_betaDomain : IsOpen betaDomain := isOpen_lt continuous_re continuous_const

/-- **[P0.E2.m11] The model is an admissible family** on `Re ε < 1`. -/
noncomputable def betaFamily : EndpointFamily betaModel 1 betaDomain where
  L_pos := one_pos
  isOpen := isOpen_betaDomain
  cont := by
    intro ε _ x hx
    have hs : (1 - (x : ℂ)) ∈ slitPlane := by
      rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (by linarith [hx.2])
    exact ((continuousAt_ofReal_cpow_const x _ (Or.inr hx.1.ne')).mul
      ((continuousAt_const.sub continuous_ofReal.continuousAt).cpow continuousAt_const hs)
      ).continuousWithinAt
  holo := by
    intro x hx
    have h1 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have h2 : (1 - (x : ℂ)) ≠ 0 := by
      rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (show (1 - x : ℝ) ≠ 0 by linarith [hx.2])
    exact (((differentiableOn_const (-1 : ℂ)).sub differentiableOn_id).const_cpow
      (Or.inl h1)).mul (differentiableOn_id.neg.const_cpow (Or.inl h2))
  nbhd ε₀ := Metric.ball ε₀ (betaRadius ε₀)
  nbhd_open _ _ := Metric.isOpen_ball
  mem_nbhd ε₀ h := Metric.mem_ball_self (by
    have : ε₀.re < 1 := h
    unfold betaRadius; linarith)
  nbhd_sub ε₀ h ε hε := by
    have : ε₀.re < 1 := h
    have := (betaBall_bounds hε).1
    change ε.re < 1
    linarith
  exp ε₀ h := betaExpansion ε₀ h

/-- **[P0.E2.m12]** The only candidate pole of the model in `Re ε < 1` is `ε = 0` (soft/collinear
pole from `x^{−1−ε}`). -/
theorem not_mem_betaFamily_poles {ε : ℂ} (h0 : ε ≠ 0) : ε ∉ betaFamily.poles := by
  rintro ⟨h, t, ht, heq⟩
  have hre : ε.re < 1 := h
  simp only [betaFamily, betaExpansion, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact h0 (by linear_combination -heq)
  · have : ε = 1 := by linear_combination -heq
    rw [this] at hre; simp at hre

/-- **[P0.E2.m13] The model integral where it converges** (`Re ε < 0`):
`∫₀¹ x^{−1−ε}(1 − x)^{−ε} dx = Γ(−ε)Γ(1−ε)/Γ(1−2ε)`, with integrability. -/
theorem betaModel_integral {ε : ℂ} (hε : ε.re < 0) :
    IntervalIntegrable (betaModel ε) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, betaModel ε x = Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) := by
  have e : betaModel ε = fun x : ℝ => (x : ℂ) ^ (-ε - 1) * (1 - (x : ℂ)) ^ ((1 - ε) - 1) := by
    funext x
    simp only [betaModel]
    rw [show -ε - 1 = -1 - ε by ring, show 1 - ε - 1 = -ε by ring]
  have hu : 0 < (-ε).re := by simp; linarith
  have hv : 0 < (1 - ε).re := by simp; linarith
  refine ⟨e ▸ betaIntegral_convergent hu hv, ?_⟩
  rw [e]
  change betaIntegral (-ε) (1 - ε) = _
  have h := Gamma_mul_Gamma_eq_betaIntegral hu hv
  rw [show -ε + (1 - ε) = 1 - 2 * ε by ring] at h
  have hΓ : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [eq_div_iff hΓ, h]; ring

/-- **[P0.E2.m14]** The Beta value is continuous at every `ε ≠ 0` with `Re ε < 1`. -/
theorem continuousAt_betaValue {ε₁ : ℂ} (hε : ε₁.re < 1) (h0 : ε₁ ≠ 0) :
    ContinuousAt (fun ε : ℂ => Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) ε₁ := by
  have e : (fun ε : ℂ => Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε)) =
      fun ε : ℂ => Gamma (-ε) * Gamma (1 - ε) * (Gamma (1 - 2 * ε))⁻¹ := by
    funext ε; rw [div_eq_mul_inv]
  rw [e]
  have h1 : ContinuousAt (fun ε : ℂ => Gamma (-ε)) ε₁ := by
    refine ContinuousAt.comp (g := Gamma) (f := fun ε : ℂ => -ε)
      (differentiableAt_Gamma _ fun m hm => ?_).continuousAt continuous_neg.continuousAt
    have hm' : ε₁ = m := by linear_combination -hm
    rcases m with _ | m
    · exact h0 (by simpa using hm')
    · rw [hm'] at hε; simp at hε; linarith
  have h2 : ContinuousAt (fun ε : ℂ => Gamma (1 - ε)) ε₁ := by
    refine ContinuousAt.comp (g := Gamma) (f := fun ε : ℂ => 1 - ε)
      (differentiableAt_Gamma _ fun m hm => ?_).continuousAt
      (continuous_const.sub continuous_id).continuousAt
    have hm' : ε₁ = 1 + m := by linear_combination -hm
    rw [hm'] at hε; simp at hε; linarith
  have h3 : ContinuousAt (fun ε : ℂ => (Gamma (1 - 2 * ε))⁻¹) ε₁ :=
    (differentiable_one_div_Gamma.continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
  exact (h1.mul h2).mul h3

/-- **[P0.E2.m] Model check of E2(b).** For `Re ε < 1`, `ε ≠ 0`, the `ε`-continued
`∫₀¹ x^{−1−ε}(1 − x)^{−ε} dx` is the Beta-function value `Γ(−ε)Γ(1−ε)/Γ(1−2ε)`. On `Re ε < 0`
this is the convergent integral ([P0.E2.m13]); elsewhere it follows from meromorphy of the
continuation ([P0.E2.b9]) and uniqueness ([P0.E2.b10]). -/
theorem endpointDR_betaModel {ε : ℂ} (hε : ε.re < 1) (h0 : ε ≠ 0) :
    endpointDR betaModel 1 ε = Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) := by
  have hG : MeromorphicOn (fun ε : ℂ => Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε))
      betaDomain := by
    fun_prop
  refine betaFamily.endpointDR_eq_of_eqOn (convex_halfSpace_re_lt (r := 1)).isPreconnected hG
    (W := {z : ℂ | z.re < 0}) (isOpen_lt continuous_re continuous_const)
    (fun z (hz : z.re < 0) => show z.re < 1 by linarith) ⟨-1, by simp⟩ (fun z hz => ?_) hε
    (not_mem_betaFamily_poles h0) (continuousAt_betaValue hε h0)
  have hz' : z.re < 0 := hz
  obtain ⟨hi, hv⟩ := betaModel_integral hz'
  rw [endpointDR_eq_integral betaFamily (show z.re < 1 by linarith) hi, hv]

end DISFact.DR
