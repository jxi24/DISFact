import DISFact.DimReg.Continuation

/-!
# Chapter 2 — Dimensional regularization: `ε`-continued endpoint integrals (E2(b))

Design note `NOTES/design-dimreg-dis-class.md` §3, decision E2(b) (project lead, 2026-12-03),
phase C (collinear limit), `r = 0`.

With the order of integration `l⁻ → l_T → l⁺` (§2), the last integral of a one-loop real or virtual
graph is over `l⁺ ∈ (0, K⁺)`. After the sphere integral (E2(a), `DimReg/Sphere.lean`) or the
transverse loop integral, the IR singularities (initial-state collinear, soft, `ŝ → 0`) sit at the
endpoints of this range, as powers `(l⁺)^{−1−ε}` or `(K⁺ − l⁺)^{−1−ε}`. The `l⁺` integral is
**defined by meromorphic continuation in `ε`** from the region where it converges.

The construction reuses the IR-piece machinery of P0 (`DimReg/Continuation.lean`) at `s = 1`:
split `(0, L)` at `x₀`, subtract a power expansion `∑ cᵢ x^{αᵢ}` at `0` and `∑ dⱼ (L − x)^{βⱼ}` at
`L`, and integrate the subtracted powers in closed form, `∫₀^{x₀} x^{α} dx = x₀^{α+1}/(α+1)`:

`∫₀ᴸ f := irPart(f, lo, x₀)(1) + irPart(f(L − ·), hi, L − x₀)(1)`.

* Fixed `ε` (`EndpointData`, `endpointReg`): independence of the expansions (**P0.E2.b2**) and of
  the split point (**P0.E2.b3**), agreement with the Lebesgue integral (**P0.E2.b4**).
* Family in `ε` (`EndpointFamily`, `endpointDR`): coefficients and exponents holomorphic in `ε`,
  remainder bounds locally uniform in `ε`. Analyticity off the poles (**P0.E2.b8**) and meromorphy
  (**P0.E2.b9**); with agreement on the convergence region, this makes `endpointDR` the meromorphic
  continuation (**P0.E2.b10**).
* Model check (**P0.E2.m**): `∫₀¹ x^{−1−ε}(1 − x)^{−ε} dx = Γ(−ε)Γ(1−ε)/Γ(1−2ε)` for `Re ε < 1`,
  `ε ≠ 0`.

Values exactly at a pole (`αᵢ(ε) = −1`) are junk values (division by zero), as in P0.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

/-! ### Clamping: reusing the `(0, ∞)` lemmas of P0 on `(0, L)` -/

/-- **[P0.E2.c1]** An IR expansion of `f` is also one of `r ↦ f (min r c)` (`c > 0`). -/
def IRExpansion.clamp {f : ℝ → ℂ} (E : IRExpansion f) {c : ℝ} (hc : 0 < c) :
    IRExpansion fun r => f (min r c) where
  terms := E.terms
  order := E.order
  bound := E.bound.congr'
    (by filter_upwards [Ioo_mem_nhdsGT hc] with r hr; rw [min_eq_left hr.2.le])
    EventuallyEq.rfl

/-- **[P0.E2.c2]** If `f` is continuous on `(0, L)` and `0 < c < L`, then `r ↦ f (min r c)` is
continuous on `(0, ∞)`. -/
theorem continuousOn_clamp {f : ℝ → ℂ} {L c : ℝ} (hf : ContinuousOn f (Ioo 0 L)) (hc : 0 < c)
    (hcL : c < L) : ContinuousOn (fun r => f (min r c)) (Ioi 0) :=
  hf.comp (continuous_id.min continuous_const).continuousOn
    fun r (hr : 0 < r) => ⟨lt_min hr hc, (min_le_right _ _).trans_lt hcL⟩

/-- **[P0.E2.c3]** Clamping at `c ≥ ρ` does not change the IR piece on `(0, ρ)`. -/
theorem irPart_clamp {f : ℝ → ℂ} (E : IRExpansion f) {ρ c : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hρc : ρ ≤ c) (s : ℂ) : irPart (E.clamp hc) ρ s = irPart E ρ s := by
  simp only [irPart, IRExpansion.clamp]
  congr 1
  rw [intervalIntegral.integral_of_le hρ, intervalIntegral.integral_of_le hρ]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    rw [min_eq_left (hr.2.trans hρc)]

/-- **[P0.E2.c4]** Difference of two IR pieces: `∫_{ρ₁}^{ρ₀} r^{s−1} f`, off the poles. -/
theorem irPart_sub_irPart {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : IRExpansion f) {s : ℂ}
    (hE : 0 < s.re + E.order) {ρ₀ ρ₁ : ℝ} (h₀ : 0 < ρ₀) (h₁ : 0 < ρ₁)
    (hs : ∀ t ∈ E.terms, s + t.2 ≠ 0) :
    irPart E ρ₀ s - irPart E ρ₁ s = ∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * f r := by
  have hIR : irPart E ρ₀ s - irPart E ρ₁ s =
      (∫ r in ρ₁..ρ₀, (r : ℂ) ^ (s - 1) * (f r - powerSum E.terms r)) +
        (powerSumIntegral E.terms ρ₀ s - powerSumIntegral E.terms ρ₁ s) := by
    simp only [irPart]
    rw [← intervalIntegral.integral_interval_sub_left (intervalIntegrable_ir hf E hE h₀)
      (intervalIntegrable_ir hf E hE h₁)]
    ring
  rw [hIR, ← integral_powerSum E.terms h₀ h₁ hs,
    ← intervalIntegral.integral_add (intervalIntegrable_remainder hf _ s h₀ h₁)
      (intervalIntegrable_powerSum _ s h₀ h₁)]
  congr 1; funext r; ring

/-- **[P0.E2.c5]** Where `r^{s−1} f` is interval integrable on `[0, ρ]`, the IR piece is the
integral (the IR part of P0.3). -/
theorem irPart_eq_integral {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) (E : IRExpansion f) {s : ℂ}
    (hE : 0 < s.re + E.order) {ρ : ℝ} (hρ : 0 < ρ)
    (hi : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * f r) volume 0 ρ) :
    irPart E ρ s = ∫ r in (0 : ℝ)..ρ, (r : ℂ) ^ (s - 1) * f r := by
  have hrem := intervalIntegrable_ir hf E hE hρ
  have hP : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * powerSum E.terms r)
      volume 0 ρ := by
    convert hi.sub hrem using 1; funext r; ring
  simp only [irPart]
  rw [← integral_powerSum_ir_of_coef E.terms
    (coefOf_eq_zero_of_integrable E.terms hρ hP) hρ,
    ← intervalIntegral.integral_add hrem hP]
  congr 1; funext r; ring

/-- **[P0.E2.c6]** `r^{1−1} = 1`. -/
theorem cpow_one_sub_one (r : ℝ) : (r : ℂ) ^ ((1 : ℂ) - 1) = 1 := by
  rw [sub_self, cpow_zero]

/-- **[P0.E2.c7]** [P0.5a] at `s = 1` for `f` continuous on `(0, L)` only. -/
theorem irPart_indep_Ioo {f : ℝ → ℂ} {L : ℝ} (hf : ContinuousOn f (Ioo 0 L))
    (E E' : IRExpansion f) (hE : -1 < E.order) (hE' : -1 < E'.order) {ρ : ℝ} (hρ : 0 < ρ)
    (hρL : ρ < L) : irPart E ρ 1 = irPart E' ρ 1 := by
  rw [← irPart_clamp E hρ hρ.le le_rfl, ← irPart_clamp E' hρ hρ.le le_rfl]
  exact irPart_indep (continuousOn_clamp hf hρ hρL) _ _
    (by change 0 < (1 : ℂ).re + E.order; simp; linarith)
    (by change 0 < (1 : ℂ).re + E'.order; simp; linarith) hρ

/-- **[P0.E2.c8]** [P0.E2.c4] at `s = 1` for `f` continuous on `(0, L)` only. -/
theorem irPart_sub_irPart_Ioo {f : ℝ → ℂ} {L : ℝ} (hf : ContinuousOn f (Ioo 0 L))
    (E : IRExpansion f) (hE : -1 < E.order) {ρ₀ ρ₁ : ℝ} (h₀ : ρ₀ ∈ Ioo 0 L) (h₁ : ρ₁ ∈ Ioo 0 L)
    (hs : ∀ t ∈ E.terms, 1 + t.2 ≠ 0) :
    irPart E ρ₀ 1 - irPart E ρ₁ 1 = ∫ r in ρ₁..ρ₀, f r := by
  set c := max ρ₀ ρ₁
  have hc : 0 < c := lt_max_of_lt_left h₀.1
  have hcL : c < L := max_lt h₀.2 h₁.2
  rw [← irPart_clamp E hc h₀.1.le (le_max_left _ _), ← irPart_clamp E hc h₁.1.le (le_max_right _ _),
    irPart_sub_irPart (continuousOn_clamp hf hc hcL) _
      (by change 0 < (1 : ℂ).re + E.order; simp; linarith) h₀.1 h₁.1 hs]
  refine intervalIntegral.integral_congr fun r hr => ?_
  have hrc : r ≤ c := by
    rcases mem_uIcc.mp hr with h | h
    · exact h.2.trans (le_max_left _ _)
    · exact h.2.trans (le_max_right _ _)
  simp only [cpow_one_sub_one, one_mul, min_eq_left hrc]

/-- **[P0.E2.c9]** [P0.E2.c5] at `s = 1` for `f` continuous on `(0, L)` only. -/
theorem irPart_eq_integral_Ioo {f : ℝ → ℂ} {L : ℝ} (hf : ContinuousOn f (Ioo 0 L))
    (E : IRExpansion f) (hE : -1 < E.order) {ρ : ℝ} (hρ : 0 < ρ) (hρL : ρ < L)
    (hi : IntervalIntegrable f volume 0 ρ) : irPart E ρ 1 = ∫ r in (0 : ℝ)..ρ, f r := by
  have heq : EqOn (fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) * f (min r ρ)) f (Ioc 0 ρ) :=
    fun r hr => by simp only [cpow_one_sub_one, one_mul, min_eq_left hr.2]
  rw [← irPart_clamp E hρ hρ.le le_rfl, irPart_eq_integral (continuousOn_clamp hf hρ hρL) _
    (by change 0 < (1 : ℂ).re + E.order; simp; linarith) hρ]
  · rw [intervalIntegral.integral_of_le hρ.le, intervalIntegral.integral_of_le hρ.le]
    exact setIntegral_congr_fun measurableSet_Ioc heq
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le] at hi ⊢
    exact hi.congr_fun heq.symm measurableSet_Ioc

/-! ### Fixed `ε`: the regulated endpoint integral -/

/-- **[P0.E2.d2] Endpoint data at fixed `ε`** for `∫₀ᴸ g`: `g` continuous on `(0, L)`, with power
expansions `g(x) ~ ∑ cᵢ x^{αᵢ}` at `0` and `g(L − y) ~ ∑ dⱼ y^{βⱼ}` at `L` (`y = L − x`) whose
remainders are integrable (order `> −1`). The exponents may be arbitrary complex numbers; this is
how the `(l⁺)^{−1−ε}`, `(K⁺ − l⁺)^{−1−ε}` endpoint singularities of the `l⁺` integrals of one-loop
real and virtual graphs are described (design note §3 E2(b)). -/
structure EndpointData (g : ℝ → ℂ) (L : ℝ) where
  /-- the range is nonempty -/
  L_pos : 0 < L
  /-- continuity inside the range -/
  cont : ContinuousOn g (Ioo 0 L)
  /-- expansion at `0` -/
  lo : IRExpansion g
  /-- its remainder is integrable at `0` -/
  lo_order : -1 < lo.order
  /-- expansion at `L`, in `y = L − x` -/
  hi : IRExpansion fun y => g (L - y)
  /-- its remainder is integrable at `L` -/
  hi_order : -1 < hi.order

/-- **[P0.E2.b0]** The reflected integrand `y ↦ g(L − y)` is continuous on `(0, L)`. -/
theorem continuousOn_reflect {g : ℝ → ℂ} {L : ℝ} (hg : ContinuousOn g (Ioo 0 L)) :
    ContinuousOn (fun y => g (L - y)) (Ioo 0 L) :=
  hg.comp (continuous_const.sub continuous_id).continuousOn
    fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- **[P0.E2.d3] Regulated endpoint integral at fixed `ε`**, split at `x₀ ∈ (0, L)`:
`∫₀^{x₀} (g − ∑ cᵢ x^{αᵢ}) + ∑ cᵢ x₀^{αᵢ+1}/(αᵢ+1)` plus the same at `L` in `y = L − x` over
`(0, L − x₀)`. This is the IR piece `irPart` of P0 at `s = 1`, at both endpoints. Used for the
`l⁺` integrals of one-loop real and virtual graphs, with the IR singularities at the `l⁺` endpoints
(design note §3 E2(b)). -/
noncomputable def endpointReg {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (x₀ : ℝ) : ℂ :=
  irPart D.lo x₀ 1 + irPart D.hi (L - x₀) 1

/-- **[P0.E2.b2] Independence of the expansions** (at every `ε`, poles included). -/
theorem endpointReg_indep {g : ℝ → ℂ} {L : ℝ} (D D' : EndpointData g L) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 L) : endpointReg D x₀ = endpointReg D' x₀ := by
  simp only [endpointReg]
  rw [irPart_indep_Ioo D.cont D.lo D'.lo D.lo_order D'.lo_order hx₀.1 hx₀.2,
    irPart_indep_Ioo (continuousOn_reflect D.cont) D.hi D'.hi D.hi_order D'.hi_order
      (by linarith [hx₀.2]) (by linarith [hx₀.1])]

/-- **[P0.E2.b3] Independence of the split point**, off the poles (`αᵢ ≠ −1`, `βⱼ ≠ −1`). -/
theorem endpointReg_indep_split {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) {x₀ x₁ : ℝ}
    (h₀ : x₀ ∈ Ioo 0 L) (h₁ : x₁ ∈ Ioo 0 L) (hlo : ∀ t ∈ D.lo.terms, 1 + t.2 ≠ 0)
    (hhi : ∀ t ∈ D.hi.terms, 1 + t.2 ≠ 0) : endpointReg D x₀ = endpointReg D x₁ := by
  have e1 := irPart_sub_irPart_Ioo D.cont D.lo D.lo_order h₀ h₁ hlo
  have e2 := irPart_sub_irPart_Ioo (continuousOn_reflect D.cont) D.hi D.hi_order
    (ρ₀ := L - x₀) (ρ₁ := L - x₁) ⟨by linarith [h₀.2], by linarith [h₀.1]⟩
    ⟨by linarith [h₁.2], by linarith [h₁.1]⟩ hhi
  rw [intervalIntegral.integral_comp_sub_left (fun x => g x), sub_sub_cancel,
    sub_sub_cancel] at e2
  have e3 : (∫ r in x₁..x₀, g r) + ∫ r in x₀..x₁, g r = 0 := by
    rw [intervalIntegral.integral_symm x₀ x₁]; ring
  have : endpointReg D x₀ - endpointReg D x₁ = 0 := by
    simp only [endpointReg]; linear_combination e1 + e2 + e3
  exact sub_eq_zero.mp this

/-- **[P0.E2.b4] Agreement with the Lebesgue integral** where `g` is integrable on `(0, L)`. -/
theorem endpointReg_eq_integral {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 L) (hint : IntervalIntegrable g volume 0 L) :
    endpointReg D x₀ = ∫ x in (0 : ℝ)..L, g x := by
  have hL := D.L_pos
  have h0 : IntervalIntegrable g volume 0 x₀ :=
    hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hx₀.1.le, hx₀.2.le⟩)))
  have h1 : IntervalIntegrable g volume x₀ L :=
    hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hx₀.1.le, hx₀.2.le⟩)))
  have h1' : IntervalIntegrable (fun y => g (L - y)) volume 0 (L - x₀) := by
    have := (h1.comp_sub_left L).symm
    simpa using this
  simp only [endpointReg]
  rw [irPart_eq_integral_Ioo D.cont D.lo D.lo_order hx₀.1 hx₀.2 h0,
    irPart_eq_integral_Ioo (continuousOn_reflect D.cont) D.hi D.hi_order
      (by linarith [hx₀.2]) (by linarith [hx₀.1]) h1',
    intervalIntegral.integral_comp_sub_left (fun x => g x), sub_sub_cancel, sub_zero,
    intervalIntegral.integral_add_adjacent_intervals h0 h1]

/-- **[P0.E2.d4] Regulated endpoint integral of `g` on `(0, L)`**, choosing endpoint data if they
exist (split at `L/2`; by [P0.E2.b2] the choice does not matter). Junk value `0` without data. -/
noncomputable def endpointRegAny (g : ℝ → ℂ) (L : ℝ) : ℂ :=
  open Classical in
  if h : Nonempty (EndpointData g L) then endpointReg h.some (L / 2) else 0

/-- **[P0.E2.b5]** `endpointRegAny` is the value built from any endpoint data. -/
theorem endpointRegAny_eq {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) :
    endpointRegAny g L = endpointReg D (L / 2) := by
  have hL := D.L_pos
  unfold endpointRegAny
  split_ifs with h
  · exact endpointReg_indep _ _ ⟨by linarith, by linarith⟩
  · exact absurd ⟨D⟩ h

/-! ### Holomorphy of parametric integrals -/

/-- **[P0.E2.h1] Holomorphy of a parametric integral.** If `z ↦ F z x` is holomorphic on the ball
`B(z₀, R)` for every `x ∈ S`, with a bound `‖F z x‖ ≤ bound x` uniform on the ball and `bound`
integrable on `S`, then `z ↦ ∫_S F z x dx` is complex differentiable at `z₀`. (Dominated
differentiation, with the derivative bounded by the Cauchy estimate on a ball of radius `R/4`.) -/
theorem differentiableAt_setIntegral_of_holo {F : ℂ → ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {bound : ℝ → ℝ} (hb : IntegrableOn bound S)
    (hmeas : ∀ z ∈ Metric.ball z₀ R, AEStronglyMeasurable (F z) (volume.restrict S))
    (hdiff : ∀ x ∈ S, DifferentiableOn ℂ (fun z => F z x) (Metric.ball z₀ R))
    (hbd : ∀ x ∈ S, ∀ z ∈ Metric.ball z₀ R, ‖F z x‖ ≤ bound x) :
    DifferentiableAt ℂ (fun z => ∫ x in S, F z x) z₀ := by
  set r := R / 4 with hr
  have hr0 : 0 < r := by positivity
  set F' : ℂ → ℝ → ℂ := fun z x => deriv (fun w => F w x) z
  have hball : ∀ z ∈ Metric.ball z₀ (R / 2), Metric.closedBall z r ⊆ Metric.ball z₀ R := by
    intro z hz w hw
    rw [Metric.mem_ball] at hz ⊢
    rw [Metric.mem_closedBall] at hw
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < R := by linarith
  have hderiv : ∀ x ∈ S, ∀ z ∈ Metric.ball z₀ (R / 2),
      HasDerivAt (fun w => F w x) (F' z x) z := fun x hx z hz =>
    ((hdiff x hx).differentiableAt (Metric.isOpen_ball.mem_nhds
      (hball z hz (Metric.mem_closedBall_self hr0.le)))).hasDerivAt
  have hF'bd : ∀ x ∈ S, ∀ z ∈ Metric.ball z₀ (R / 2), ‖F' z x‖ ≤ bound x / r := by
    intro x hx z hz
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0
    · refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z hr0.ne']
      exact (hdiff x hx).mono (hball z hz)
    · intro w hw
      exact hbd x hx w (hball z hz (Metric.sphere_subset_closedBall hw))
  have hz₀ : z₀ ∈ Metric.ball z₀ (R / 2) := Metric.mem_ball_self (by positivity)
  have hF'meas : AEStronglyMeasurable (F' z₀) (volume.restrict S) := by
    set δ : ℕ → ℂ := fun n => ((r / n : ℝ) : ℂ)
    have hδR : ∀ n, z₀ + δ n ∈ Metric.ball z₀ R := fun n => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp only [δ, norm_real, Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h, hR]
      · rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by exact_mod_cast h)]
        have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    have hδlim : Tendsto δ atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (continuous_ofReal.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat r)
        simpa [δ, Function.comp_def] using this
      · filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [δ, mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
        exact (div_pos hr0 (by exact_mod_cast hn)).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (δ n)⁻¹ • (F (z₀ + δ n) x - F z₀ x)) (fun n => ?_) ?_
    · exact ((hmeas _ (hδR n)).sub (hmeas z₀ (Metric.mem_ball_self hR))).const_smul ((δ n)⁻¹ : ℂ)
    · filter_upwards [ae_restrict_mem hS] with x hx
      exact (hderiv x hx z₀ hz₀).tendsto_slope_zero.comp hδlim
  have hF_int : Integrable (F z₀) (volume.restrict S) :=
    hb.mono' (hmeas z₀ (Metric.mem_ball_self hR)) (by
      filter_upwards [ae_restrict_mem hS] with x hx
      exact hbd x hx z₀ (Metric.mem_ball_self hR))
  obtain ⟨-, h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
    (F := F) (F' := F') (x₀ := z₀) (bound := fun x => bound x / r)
    (Metric.ball_mem_nhds z₀ (by positivity : 0 < R / 2))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hR) hmeas) hF_int hF'meas
    (by filter_upwards [ae_restrict_mem hS] with x hx; exact hF'bd x hx)
    (hb.div_const r)
    (by filter_upwards [ae_restrict_mem hS] with x hx; exact hderiv x hx)
  exact h.differentiableAt

/-- **[P0.E2.h2]** [P0.E2.h1] on an open set: with the hypotheses on an open `V`, the parametric
integral is analytic at every point of `V`. -/
theorem analyticAt_setIntegral_of_holo {F : ℂ → ℝ → ℂ} {S : Set ℝ} (hS : MeasurableSet S)
    {V : Set ℂ} (hV : IsOpen V) {bound : ℝ → ℝ} (hb : IntegrableOn bound S)
    (hmeas : ∀ z ∈ V, AEStronglyMeasurable (F z) (volume.restrict S))
    (hdiff : ∀ x ∈ S, DifferentiableOn ℂ (fun z => F z x) V)
    (hbd : ∀ x ∈ S, ∀ z ∈ V, ‖F z x‖ ≤ bound x) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    AnalyticAt ℂ (fun z => ∫ x in S, F z x) z₀ := by
  refine DifferentiableOn.analyticAt (fun z hz => ?_) (hV.mem_nhds hz₀)
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV z hz
  exact (differentiableAt_setIntegral_of_holo hS hR hb (fun w hw => hmeas w (hRV hw))
    (fun x hx => (hdiff x hx).mono hRV) (fun x hx w hw => hbd x hx w (hRV hw))
    ).differentiableWithinAt

/-! ### Families in `ε`: the `ε`-continued endpoint integral -/

/-- **[P0.E2.d5]** Evaluate a list of `ε`-dependent terms `(c(ε), α(ε))` at `ε`. -/
def evalTerms (l : List ((ℂ → ℂ) × (ℂ → ℂ))) (ε : ℂ) : List (ℂ × ℂ) :=
  l.map fun t => (t.1 ε, t.2 ε)

/-- **[P0.E2.d6] Endpoint expansions of a family, uniform on an open set `V` of `ε`.**
Coefficients `cᵢ(ε)` and exponents `αᵢ(ε)` holomorphic on `V`, with
`‖f ε x − ∑ cᵢ(ε) x^{αᵢ(ε)}‖ ≤ C x^m` on `(0, L/2]` and
`‖f ε (L − y) − ∑ dⱼ(ε) y^{βⱼ(ε)}‖ ≤ C y^m` on `(0, L/2]`, for all `ε ∈ V`, with `m > −1`. For the
`l⁺` integrals of one-loop graphs the leading exponents are `−1 − ε` (soft and collinear endpoints,
design note §3 E2(b)). -/
structure EndpointExpansion (f : ℂ → ℝ → ℂ) (L : ℝ) (V : Set ℂ) where
  /-- terms `(c, α)` at `0` -/
  lo : List ((ℂ → ℂ) × (ℂ → ℂ))
  /-- terms `(d, β)` at `L`, in `y = L − x` -/
  hi : List ((ℂ → ℂ) × (ℂ → ℂ))
  /-- holomorphy of the terms at `0` -/
  lo_diff : ∀ t ∈ lo, DifferentiableOn ℂ t.1 V ∧ DifferentiableOn ℂ t.2 V
  /-- holomorphy of the terms at `L` -/
  hi_diff : ∀ t ∈ hi, DifferentiableOn ℂ t.1 V ∧ DifferentiableOn ℂ t.2 V
  /-- order of the remainders -/
  order : ℝ
  /-- the remainders are integrable -/
  order_gt : -1 < order
  /-- the constant of the remainder bounds -/
  C : ℝ
  /-- remainder bound at `0`, uniform in `ε ∈ V` -/
  lo_bound : ∀ ε ∈ V, ∀ x ∈ Ioc 0 (L / 2),
    ‖f ε x - powerSum (evalTerms lo ε) x‖ ≤ C * x ^ order
  /-- remainder bound at `L`, uniform in `ε ∈ V` -/
  hi_bound : ∀ ε ∈ V, ∀ y ∈ Ioc 0 (L / 2),
    ‖f ε (L - y) - powerSum (evalTerms hi ε) y‖ ≤ C * y ^ order

/-- **[P0.E2.d7] Admissible family for the `ε`-continued endpoint integral** on an open set `U` of
`ε`: `f ε` continuous on `(0, L)`, `f · x` holomorphic on `U`, and around every `ε ∈ U` an open
neighbourhood with uniform endpoint expansions. Example: the `l⁺` integrand of a one-loop real or
virtual DIS graph, `x^{−1−ε}(L − x)^{−ε} × (smooth)` (design note §3 E2(b)). -/
structure EndpointFamily (f : ℂ → ℝ → ℂ) (L : ℝ) (U : Set ℂ) where
  /-- the range is nonempty -/
  L_pos : 0 < L
  /-- the parameter domain is open -/
  isOpen : IsOpen U
  /-- continuity in `x` -/
  cont : ∀ ε ∈ U, ContinuousOn (f ε) (Ioo 0 L)
  /-- holomorphy in `ε` -/
  holo : ∀ x ∈ Ioo 0 L, DifferentiableOn ℂ (fun ε => f ε x) U
  /-- the neighbourhoods -/
  nbhd : ℂ → Set ℂ
  /-- they are open -/
  nbhd_open : ∀ ε ∈ U, IsOpen (nbhd ε)
  /-- they contain their point -/
  mem_nbhd : ∀ ε ∈ U, ε ∈ nbhd ε
  /-- they lie in `U` -/
  nbhd_sub : ∀ ε ∈ U, nbhd ε ⊆ U
  /-- the uniform expansions -/
  exp : ∀ ε ∈ U, EndpointExpansion f L (nbhd ε)

/-- **[P0.E2.d8]** Candidate poles: `ε ∈ U` where an exponent of the expansion at `ε` is `−1`. -/
def EndpointFamily.poles {f : ℂ → ℝ → ℂ} {L : ℝ} {U : Set ℂ} (F : EndpointFamily f L U) :
    Set ℂ :=
  {ε | ∃ h : ε ∈ U, ∃ t ∈ (F.exp ε h).lo ++ (F.exp ε h).hi, 1 + t.2 ε = 0}

/-- **[P0.E2.d9] The `ε`-continued endpoint integral** `∫₀ᴸ f(ε, x) dx` (E2(b)): the regulated
endpoint integral of `f ε` at each `ε`. It depends only on `f` and `L`. For an admissible family it
is meromorphic on `U` ([P0.E2.b9]) and equals the Lebesgue integral where that converges
([P0.E2.b6]), so it is the meromorphic continuation in `ε` from the convergence region
([P0.E2.b10]). Used for the `l⁺` integrals of one-loop real and virtual graphs, whose IR
singularities sit at the `l⁺` endpoints (design note §3 E2(b)). -/
noncomputable def endpointDR (f : ℂ → ℝ → ℂ) (L : ℝ) (ε : ℂ) : ℂ :=
  endpointRegAny (f ε) L

/-- **[P0.E2.b1a]** A pointwise bound on `(0, L/2]` gives a big-O bound at `0⁺`. -/
theorem isBigO_of_bound_Ioc {g : ℝ → ℂ} {L C m : ℝ} (hL : 0 < L)
    (h : ∀ x ∈ Ioc 0 (L / 2), ‖g x‖ ≤ C * x ^ m) : g =O[𝓝[>] 0] fun x : ℝ => x ^ m :=
  IsBigO.of_bound C (by
    filter_upwards [Ioc_mem_nhdsGT (half_pos hL)] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact h x hx)

/-- **[P0.E2.b1b]** The fixed-`ε` endpoint data of a family, at `ε ∈ V`. -/
def EndpointExpansion.dataAt {f : ℂ → ℝ → ℂ} {L : ℝ} {V : Set ℂ} (E : EndpointExpansion f L V)
    (hL : 0 < L) {ε : ℂ} (hε : ε ∈ V) (hc : ContinuousOn (f ε) (Ioo 0 L)) :
    EndpointData (f ε) L where
  L_pos := hL
  cont := hc
  lo := ⟨evalTerms E.lo ε, E.order, isBigO_of_bound_Ioc hL (E.lo_bound ε hε)⟩
  lo_order := E.order_gt
  hi := ⟨evalTerms E.hi ε, E.order,
    isBigO_of_bound_Ioc hL (g := fun y => f ε (L - y) - powerSum (evalTerms E.hi ε) y)
      (E.hi_bound ε hε)⟩
  hi_order := E.order_gt

/-- **[P0.E2.d10]** The continued piece at one endpoint, from `ε`-dependent terms `l` and
integrand `k ε`: `∫_{(0, L/2]} (k ε − ∑ c(ε) x^{α(ε)}) + ∑ c(ε) (L/2)^{α(ε)+1}/(α(ε)+1)`. -/
noncomputable def endPiece (k : ℂ → ℝ → ℂ) (l : List ((ℂ → ℂ) × (ℂ → ℂ))) (L : ℝ) (ε : ℂ) :
    ℂ :=
  (∫ x in Ioc 0 (L / 2), (k ε x - powerSum (evalTerms l ε) x)) +
    powerSumIntegral (evalTerms l ε) (L / 2) 1

/-- **[P0.E2.b1c]** `irPart` at `s = 1` and `ρ = L/2` is an `endPiece`. -/
theorem irPart_half_eq {g : ℝ → ℂ} (E : IRExpansion g) {L : ℝ} (hL : 0 < L) :
    irPart E (L / 2) 1 = (∫ x in Ioc 0 (L / 2), (g x - powerSum E.terms x)) +
      powerSumIntegral E.terms (L / 2) 1 := by
  simp only [irPart, cpow_one_sub_one, one_mul, intervalIntegral.integral_of_le (half_pos hL).le]

/-- **[P0.E2.b1]** On `V`, the `ε`-continued endpoint integral is the sum of the two end pieces
built from the uniform expansion. -/
theorem endpointDR_eq_endPiece {f : ℂ → ℝ → ℂ} {L : ℝ} {U V : Set ℂ} (F : EndpointFamily f L U)
    (E : EndpointExpansion f L V) (hVU : V ⊆ U) {ε : ℂ} (hε : ε ∈ V) :
    endpointDR f L ε = endPiece f E.lo L ε + endPiece (fun ε y => f ε (L - y)) E.hi L ε := by
  have hL := F.L_pos
  rw [endpointDR, endpointRegAny_eq (E.dataAt hL hε (F.cont ε (hVU hε))), endpointReg,
    show L - L / 2 = L / 2 by ring, irPart_half_eq _ hL, irPart_half_eq _ hL]
  rfl

/-- **[P0.E2.b6] Agreement with the Lebesgue integral** where `f ε` is integrable on `(0, L)`. -/
theorem endpointDR_eq_integral {f : ℂ → ℝ → ℂ} {L : ℝ} {U : Set ℂ} (F : EndpointFamily f L U)
    {ε : ℂ} (hε : ε ∈ U) (hint : IntervalIntegrable (f ε) volume 0 L) :
    endpointDR f L ε = ∫ x in (0 : ℝ)..L, f ε x := by
  have hL := F.L_pos
  rw [endpointDR, endpointRegAny_eq ((F.exp ε hε).dataAt hL (F.mem_nbhd ε hε) (F.cont ε hε)),
    endpointReg_eq_integral _ ⟨by linarith, by linarith⟩ hint]

/-- **[P0.E2.b7a]** A power sum with holomorphic terms is holomorphic in `ε` (at fixed `x > 0`). -/
theorem differentiableOn_powerSum_evalTerms {V : Set ℂ} (l : List ((ℂ → ℂ) × (ℂ → ℂ)))
    (hl : ∀ t ∈ l, DifferentiableOn ℂ t.1 V ∧ DifferentiableOn ℂ t.2 V) {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (fun ε => powerSum (evalTerms l ε) x) V := by
  induction l with
  | nil => simp [evalTerms, powerSum]
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    simp only [evalTerms, List.map_cons, powerSum_cons] at ih ⊢
    exact (ht.1.mul (ht.2.const_cpow (Or.inl (by exact_mod_cast hx.ne')))).add
      (ih fun u hu => hl u (List.mem_cons_of_mem _ hu))

/-- **[P0.E2.b7b]** The closed-form sum `∑ c(ε) ρ^{α(ε)+1}/(α(ε)+1)` is meromorphic in `ε`, and
analytic where no `α(ε₀) = −1`. -/
theorem analyticAt_powerSumIntegral_evalTerms (l : List ((ℂ → ℂ) × (ℂ → ℂ))) {ρ : ℝ} (hρ : 0 < ρ)
    {ε₀ : ℂ} (hl : ∀ t ∈ l, AnalyticAt ℂ t.1 ε₀ ∧ AnalyticAt ℂ t.2 ε₀) :
    MeromorphicAt (fun ε => powerSumIntegral (evalTerms l ε) ρ 1) ε₀ ∧
      ((∀ t ∈ l, 1 + t.2 ε₀ ≠ 0) →
        AnalyticAt ℂ (fun ε => powerSumIntegral (evalTerms l ε) ρ 1) ε₀) := by
  induction l with
  | nil => simp [evalTerms, powerSumIntegral, analyticAt_const, MeromorphicAt.const]
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    obtain ⟨ihm, iha⟩ := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
    simp only [evalTerms, List.map_cons, powerSumIntegral_cons] at ihm iha ⊢
    have hden : AnalyticAt ℂ (fun ε => 1 + t.2 ε) ε₀ := analyticAt_const.add ht.2
    have hnum : AnalyticAt ℂ (fun ε => t.1 ε * (ρ : ℂ) ^ (1 + t.2 ε)) ε₀ :=
      ht.1.mul ((analyticAt_const (v := (ρ : ℂ))).cpow hden (ofReal_mem_slitPlane.mpr hρ))
    refine ⟨(hnum.meromorphicAt.div hden.meromorphicAt).add ihm, fun h => ?_⟩
    exact (hnum.div hden (h t List.mem_cons_self)).add
      (iha fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- **[P0.E2.b7]** An end piece is analytic in `ε` on `V` off the poles of its terms, and
meromorphic on `V`. The integrand `k` must be holomorphic in `ε` and continuous in `x` on
`(0, L/2]`, with the uniform remainder bound `C x^m`, `m > −1`. -/
theorem endPiece_analytic {k : ℂ → ℝ → ℂ} {l : List ((ℂ → ℂ) × (ℂ → ℂ))} {L : ℝ} (hL : 0 < L)
    {V : Set ℂ} (hV : IsOpen V)
    (hl : ∀ t ∈ l, DifferentiableOn ℂ t.1 V ∧ DifferentiableOn ℂ t.2 V)
    (hk : ∀ x ∈ Ioc 0 (L / 2), DifferentiableOn ℂ (fun ε => k ε x) V)
    (hc : ∀ ε ∈ V, ContinuousOn (k ε) (Ioc 0 (L / 2))) {C m : ℝ} (hm : -1 < m)
    (hb : ∀ ε ∈ V, ∀ x ∈ Ioc 0 (L / 2), ‖k ε x - powerSum (evalTerms l ε) x‖ ≤ C * x ^ m)
    {ε₀ : ℂ} (hε₀ : ε₀ ∈ V) :
    MeromorphicAt (endPiece k l L) ε₀ ∧
      ((∀ t ∈ l, 1 + t.2 ε₀ ≠ 0) → AnalyticAt ℂ (endPiece k l L) ε₀) := by
  have hint : AnalyticAt ℂ
      (fun ε => ∫ x in Ioc 0 (L / 2), (k ε x - powerSum (evalTerms l ε) x)) ε₀ := by
    refine analyticAt_setIntegral_of_holo measurableSet_Ioc hV (bound := fun x => C * x ^ m)
      ?_ (fun ε hε => ?_) (fun x hx => ?_) (fun x hx ε hε => hb ε hε x hx) hε₀
    · refine Integrable.const_mul ?_ C
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hL).le).mp
        (intervalIntegral.intervalIntegrable_rpow' hm)
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact (hc ε hε).sub ((continuousOn_powerSum _).mono fun x hx => hx.1)
    · exact (hk x hx).sub (differentiableOn_powerSum_evalTerms l hl hx.1)
  have hla : ∀ t ∈ l, AnalyticAt ℂ t.1 ε₀ ∧ AnalyticAt ℂ t.2 ε₀ := fun t ht =>
    ⟨(hl t ht).1.analyticAt (hV.mem_nhds hε₀), (hl t ht).2.analyticAt (hV.mem_nhds hε₀)⟩
  obtain ⟨hm', ha'⟩ := analyticAt_powerSumIntegral_evalTerms l (half_pos hL) hla
  exact ⟨hint.meromorphicAt.fun_add hm', fun h => hint.add (ha' h)⟩

/-- **[P0.E2.b8a]** The two end pieces of a family, at `ε₀`, are meromorphic, and analytic off
the poles. -/
theorem EndpointFamily.endPieces_analytic {f : ℂ → ℝ → ℂ} {L : ℝ} {U : Set ℂ}
    (F : EndpointFamily f L U) {ε₀ : ℂ} (hε₀ : ε₀ ∈ U) :
    (MeromorphicAt (endPiece f (F.exp ε₀ hε₀).lo L) ε₀ ∧
      ((∀ t ∈ (F.exp ε₀ hε₀).lo, 1 + t.2 ε₀ ≠ 0) →
        AnalyticAt ℂ (endPiece f (F.exp ε₀ hε₀).lo L) ε₀)) ∧
    (MeromorphicAt (endPiece (fun ε y => f ε (L - y)) (F.exp ε₀ hε₀).hi L) ε₀ ∧
      ((∀ t ∈ (F.exp ε₀ hε₀).hi, 1 + t.2 ε₀ ≠ 0) →
        AnalyticAt ℂ (endPiece (fun ε y => f ε (L - y)) (F.exp ε₀ hε₀).hi L) ε₀)) := by
  have hL := F.L_pos
  set V := F.nbhd ε₀
  set E := F.exp ε₀ hε₀
  have hsub : ∀ x ∈ Ioc 0 (L / 2), x ∈ Ioo 0 L := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hsub' : ∀ x ∈ Ioc 0 (L / 2), L - x ∈ Ioo 0 L := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨endPiece_analytic hL (F.nbhd_open ε₀ hε₀) E.lo_diff
      (fun x hx => (F.holo x (hsub x hx)).mono (F.nbhd_sub ε₀ hε₀))
      (fun ε hε => (F.cont ε (F.nbhd_sub ε₀ hε₀ hε)).mono hsub) E.order_gt E.lo_bound
      (F.mem_nbhd ε₀ hε₀),
    endPiece_analytic hL (F.nbhd_open ε₀ hε₀) E.hi_diff
      (fun x hx => (F.holo (L - x) (hsub' x hx)).mono (F.nbhd_sub ε₀ hε₀))
      (fun ε hε => (continuousOn_reflect (F.cont ε (F.nbhd_sub ε₀ hε₀ hε))).mono hsub)
      E.order_gt E.hi_bound (F.mem_nbhd ε₀ hε₀)⟩

/-- **[P0.E2.b8b]** Near `ε₀ ∈ U`, `endpointDR` is the sum of the end pieces of the expansion
at `ε₀`. -/
theorem EndpointFamily.endpointDR_eventuallyEq {f : ℂ → ℝ → ℂ} {L : ℝ} {U : Set ℂ}
    (F : EndpointFamily f L U) {ε₀ : ℂ} (hε₀ : ε₀ ∈ U) :
    endpointDR f L =ᶠ[𝓝 ε₀] fun ε => endPiece f (F.exp ε₀ hε₀).lo L ε +
      endPiece (fun ε y => f ε (L - y)) (F.exp ε₀ hε₀).hi L ε := by
  filter_upwards [(F.nbhd_open ε₀ hε₀).mem_nhds (F.mem_nbhd ε₀ hε₀)] with ε hε
  exact endpointDR_eq_endPiece F (F.exp ε₀ hε₀) (F.nbhd_sub ε₀ hε₀) hε

/-- **[P0.E2.b8] Analyticity off the poles.** -/
theorem EndpointFamily.analyticAt_endpointDR {f : ℂ → ℝ → ℂ} {L : ℝ} {U : Set ℂ}
    (F : EndpointFamily f L U) {ε₀ : ℂ} (hε₀ : ε₀ ∈ U) (hp : ε₀ ∉ F.poles) :
    AnalyticAt ℂ (endpointDR f L) ε₀ := by
  obtain ⟨⟨-, hlo⟩, ⟨-, hhi⟩⟩ := F.endPieces_analytic hε₀
  have hne : ∀ t ∈ (F.exp ε₀ hε₀).lo ++ (F.exp ε₀ hε₀).hi, 1 + t.2 ε₀ ≠ 0 := fun t ht h =>
    hp ⟨hε₀, t, ht, h⟩
  refine AnalyticAt.congr ?_ (F.endpointDR_eventuallyEq hε₀).symm
  exact (hlo fun t ht => hne t (List.mem_append_left _ ht)).add
    (hhi fun t ht => hne t (List.mem_append_right _ ht))

/-- **[P0.E2.b9] Meromorphy** on `U`. -/
theorem EndpointFamily.meromorphicOn_endpointDR {f : ℂ → ℝ → ℂ} {L : ℝ} {U : Set ℂ}
    (F : EndpointFamily f L U) : MeromorphicOn (endpointDR f L) U := by
  intro ε₀ hε₀
  obtain ⟨⟨hlo, -⟩, ⟨hhi, -⟩⟩ := F.endPieces_analytic hε₀
  exact (hlo.fun_add hhi).congr (Filter.EventuallyEq.filter_mono
    (F.endpointDR_eventuallyEq hε₀).symm nhdsWithin_le_nhds)

/-- **[P0.E2.b10] Uniqueness of the continuation.** Let `U` be preconnected and `G` meromorphic on
`U`, equal to `endpointDR` on a nonempty open `W ⊆ U` (e.g. `G` = the Lebesgue integral on its
convergence region, by [P0.E2.b6]). Then `endpointDR = G` at every `ε₁ ∈ U` off the poles where
`G` is continuous. So `endpointDR` is the meromorphic continuation in `ε` from the convergence
region. -/
theorem EndpointFamily.endpointDR_eq_of_eqOn {f : ℂ → ℝ → ℂ} {L : ℝ} {U : Set ℂ}
    (F : EndpointFamily f L U) (hU : IsPreconnected U) {G : ℂ → ℂ} (hG : MeromorphicOn G U)
    {W : Set ℂ} (hW : IsOpen W) (hWU : W ⊆ U) (hWne : W.Nonempty)
    (hEq : EqOn (endpointDR f L) G W) {ε₁ : ℂ} (h₁ : ε₁ ∈ U) (hp : ε₁ ∉ F.poles)
    (hGc : ContinuousAt G ε₁) : endpointDR f L ε₁ = G ε₁ := by
  set H : ℂ → ℂ := fun ε => endpointDR f L ε - G ε
  have hH : MeromorphicOn H U := F.meromorphicOn_endpointDR.sub hG
  obtain ⟨w, hw⟩ := hWne
  have htop : meromorphicOrderAt H w = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds hw)] with z hz
    simp [H, hEq hz]
  have h1 := hH.meromorphicOrderAt_eq_top_of_isPreconnected hU (hWU hw) h₁ htop
  rw [meromorphicOrderAt_eq_top_iff] at h1
  have hc : ContinuousAt H ε₁ := (F.analyticAt_endpointDR h₁ hp).continuousAt.sub hGc
  have hlim : Tendsto H (𝓝[≠] ε₁) (𝓝 (H ε₁)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto H (𝓝[≠] ε₁) (𝓝 0) := tendsto_const_nhds.congr' (h1.mono fun z hz => hz.symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim hlim0)

end DISFact.DR
