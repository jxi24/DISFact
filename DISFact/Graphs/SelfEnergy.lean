import DISFact.Graphs.FeynmanRules
import DISFact.DimReg.FeynmanE1Limit
import DISFact.Ward.CurrentWard

/-!
# Chapter 3 — The one-loop quark self-energy [G.34a] with `radialDimReg`

Evaluation of `quarkSelfEnergy` for `D = radialDimReg` (phase C, `r = 0` products):
* [G.34a.1] the transverse tadpole with positive mass, pointwise in `s`;
* [G.34a.2] the light-front `l⁺` integrand and its `ε`-continued endpoint integral, a Beta
  function, for `0 < ‖ε‖ < 1`;
* [G.34a.3] the closed form `ξ A(ε) Γ(ε) − ct(ε)` with `A` analytic at `0`, `A(0) = −C_F`;
* [G.34a.4] `se_finite` holds for the MS-bar `δ₂ = −ξ C_F S_ε/ε`;
* [G.34a.5] conversely, under H2 (`Valid`) and `se_finite`, `ct (ctQuark f 1)` equals that `δ₂`
  on a punctured neighbourhood of `0` (the self-energy pins the one-loop field counterterm).
-/

namespace DISFact

open Complex Filter Topology MeasureTheory Set

namespace SE

/-- **[G.34a.0]** With no parallel dimensions, `radialDimReg` only sees the integrand on
`k_⊥ > 0`: equality at every `s` (not only off a discrete set, cf. [P0.M4d]). -/
theorem radialDimReg_zero_congr_eq {f g : DRIntegrand 0} (h : EqOn (f 0) (g 0) (Ioi 0))
    (s : ℂ) : radialDimReg.integral s 0 f = radialDimReg.integral s 0 g := by
  have hfg : ∀ v, DR.radialDRAny (f v) = DR.radialDRAny (g v) := fun v => by
    rw [Subsingleton.elim v 0]; exact DR.radialDRAny_congr h
  change DR.merContinuation _ _ s = DR.merContinuation _ _ s
  simp only [DR.splitIntegral, DR.splitConvergence, hfg]

/-- **[G.34a.1] Transverse tadpole with positive mass, pointwise.** For `m > 0` and every `s`
with `Γ(s/2) ≠ 0` and `Γ(1 − s/2) ≠ 0`:
`radialDimReg[(l² + m)^{−1}](s) = π^{s/2} Γ(1 − s/2) m^{s/2 − 1}`. -/
theorem tadpole_apply {m : ℝ} (hm : 0 < m) {s : ℂ} (h1 : Gamma (s / 2) ≠ 0)
    (h2 : Gamma (1 - s / 2) ≠ 0) :
    radialDimReg.integral s 0 (DR.propagatorIntegrandC 0 0 (m : ℂ) 1) =
      (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * (m : ℂ) ^ (s / 2 - 1) := by
  have hmD : (m : ℂ) ∈ DR.complexMassDomain ∧ (m : ℂ) ≠ 0 :=
    ⟨Or.inr ⟨by simp, by simp [hm.le]⟩, by exact_mod_cast hm.ne'⟩
  have hcongr : EqOn (DR.propagatorIntegrandC 0 0 (m : ℂ) 1 0)
      ((fun _ ρ => DR.radialProductC 0 (fun _ : Fin 1 => (m : ℂ)) (fun _ => 1) ρ :
        DRIntegrand 0) 0) (Ioi 0) := by
    intro ρ _
    simp [DR.propagatorIntegrandC, DR.radialProductC]
  rw [radialDimReg_zero_congr_eq (g := fun _ ρ =>
      DR.radialProductC 0 (fun _ : Fin 1 => (m : ℂ)) (fun _ => 1) ρ) hcongr,
    DR.radialDimReg_radialProductC_apply 0 (fun _ => hmD) (fun _ => by simp)
      (by simpa using h1) (by simpa using h2)]
  have hF : DR.feynMassIntegralC (s + 0) (fun _ : Fin 1 => (m : ℂ)) (fun _ => 1) =
      (m : ℂ) ^ (s / 2 - 1) := by
    simp [DR.feynMassIntegralC, DR.simplexMeasure, DR.feynWeight, DR.feynMassC]
  rw [hF]
  simp only [add_zero, Gamma_one]
  rw [mul_div_assoc ((Real.pi : ℂ) ^ (s / 2)), div_self h1, mul_one]
  simp

/-- **[G.34a.2a]** For `t ∈ [1/2, 1]` and real `a`, `t^a ≤ 2^{|a|}`. -/
theorem rpow_le_two_pow_abs {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) (a : ℝ) :
    t ^ a ≤ (2 : ℝ) ^ |a| := by
  have ht0 : 0 < t := by linarith [ht.1]
  rcases le_or_gt 0 a with ha | ha
  · calc t ^ a ≤ 1 := Real.rpow_le_one ht0.le ht.2 ha
      _ ≤ (2 : ℝ) ^ |a| := Real.one_le_rpow (by norm_num) (abs_nonneg a)
  · calc t ^ a ≤ (1 / 2 : ℝ) ^ a := Real.rpow_le_rpow_of_nonpos (by norm_num) ht.1 ha.le
      _ = (2 : ℝ) ^ |a| := by
        rw [abs_of_neg ha, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

/-- **[G.34a.2b]** Near `0`, `‖c x^{α−1} (1 − x)^{β−1}‖ ≤ C x^{Re α − 1}`. -/
theorem beta_isBigO_zero (c α β : ℂ) :
    (fun x : ℝ => c * (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ (β - 1)) =O[𝓝[>] 0]
      fun x : ℝ => x ^ (α.re - 1) := by
  refine Asymptotics.IsBigO.of_bound (‖c‖ * (2 : ℝ) ^ |β.re - 1|) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring, norm_mul, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hx0, norm_cpow_eq_rpow_re_of_pos h1x,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
  simp only [sub_re, one_re]
  have hb := rpow_le_two_pow_abs (t := 1 - x) ⟨by linarith [hx.2], by linarith⟩ (β.re - 1)
  have := Real.rpow_nonneg hx0.le (α.re - 1)
  calc ‖c‖ * x ^ (α.re - 1) * (1 - x) ^ (β.re - 1)
      ≤ ‖c‖ * x ^ (α.re - 1) * (2 : ℝ) ^ |β.re - 1| :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ‖c‖ * (2 : ℝ) ^ |β.re - 1| * x ^ (α.re - 1) := by ring

/-- **[G.34a.2c]** The function `c x^{α−1}(1 − x)^{β−1}` is continuous on `(0, 1)`. -/
theorem continuousOn_beta (c α β : ℂ) :
    ContinuousOn (fun x : ℝ => c * (x : ℂ) ^ (α - 1) * (1 - (x : ℂ)) ^ (β - 1)) (Ioo 0 1) := by
  refine continuousOn_of_forall_continuousAt fun x hx => ?_
  have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (α - 1)) x :=
    continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.2 hx.1)
  have h2 : ContinuousAt (fun x : ℝ => (1 - (x : ℂ)) ^ (β - 1)) x := by
    refine (continuousAt_const.sub continuous_ofReal.continuousAt).cpow continuousAt_const ?_
    change (1 - (x : ℂ)) ∈ slitPlane
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
    exact ofReal_mem_slitPlane.2 (by linarith [hx.2])
  exact (continuousAt_const.mul h1).mul h2

/-- **[G.34a.2] The `ε`-continued endpoint integral of a Beta integrand.** If `g` agrees on
`(0, 1)` with `c x^{u−1}(1 − x)^{v−1}`, `Re u, Re v > 0`, then its regulated endpoint integral is
`c B(u, v)`. -/
theorem endpointRegAny_beta {g : ℝ → ℂ} {c u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re)
    (hg : EqOn g (fun x => c * (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) (Ioo 0 1)) :
    DR.endpointRegAny g 1 = c * betaIntegral u v := by
  set h : ℝ → ℂ := fun x => c * (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)
  have hloc : g =ᶠ[𝓝[>] 0] h :=
    eventuallyEq_of_mem (Ioo_mem_nhdsGT one_pos) hg
  have hrefl : (fun y => g (1 - y)) =ᶠ[𝓝[>] 0]
      fun y : ℝ => c * (y : ℂ) ^ (v - 1) * (1 - (y : ℂ)) ^ (u - 1) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    rw [hg ⟨by linarith [hy.2], by linarith [hy.1]⟩]
    simp only [h]
    push_cast
    rw [show (1 : ℂ) - (1 - y) = y by ring]
    ring
  let D : DR.EndpointData g 1 :=
    { L_pos := one_pos
      cont := (continuousOn_beta c u v).congr hg
      lo := ⟨[], u.re - 1, by
        simpa using (beta_isBigO_zero c u v).congr' hloc.symm EventuallyEq.rfl⟩
      lo_order := by linarith
      hi := ⟨[], v.re - 1, by
        simpa using (beta_isBigO_zero c v u).congr' hrefl.symm EventuallyEq.rfl⟩
      hi_order := by linarith }
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → g x = h x := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [(Measure.ae_ne volume (1 : ℝ))] with x hx hx'
    exact hg ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩
  have hint : IntervalIntegrable g volume 0 1 := by
    have h0 : IntervalIntegrable h volume 0 1 := by
      have := (betaIntegral_convergent hu hv).const_mul c
      simpa only [h, mul_assoc] using this
    rw [intervalIntegrable_iff] at h0 ⊢
    refine h0.congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with x hx hx'
    exact (hx hx').symm
  rw [DR.endpointRegAny_eq D, DR.endpointReg_eq_integral D ⟨by norm_num, by norm_num⟩ hint,
    intervalIntegral.integral_congr_ae hae, betaIntegral, ← intervalIntegral.integral_const_mul]
  simp only [h, mul_assoc]

/-- **[G.34a.2d]** `Γ(ε) ≠ 0` for `0 < ‖ε‖ < 1`. -/
theorem Gamma_ne_zero_of_norm_lt_one {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) : Gamma ε ≠ 0 := by
  refine Gamma_ne_zero fun m hm => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact h0 (by simpa using hm)
  · have : ‖ε‖ = m := by rw [hm, norm_neg, Complex.norm_natCast]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    linarith

/-- **[G.34a.2e]** `Re ε < 1` for `‖ε‖ < 1`. -/
theorem re_lt_one_of_norm_lt_one {ε : ℂ} (h1 : ‖ε‖ < 1) : ε.re < 1 :=
  (re_le_norm ε).trans_lt h1

/-- **[G.34a.2f] The light-front integrand of [G.34a.d1] with `radialDimReg`.** For `p² < 0`,
`0 < ‖ε‖ < 1` and `x ∈ (0, 1)`:
`seIntegrand = π^{1−ε} Γ(ε) (−p²)^{−ε} · x^{−ε} (1 − x)^{1−ε}`. -/
theorem seIntegrand_radialDimReg {p2 : ℝ} (hp : p2 < 0) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    seIntegrand radialDimReg p2 ε x =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * ((-p2 : ℝ) : ℂ) ^ (-ε) *
        ((x : ℂ) ^ ((1 - ε) - 1) * (1 - (x : ℂ)) ^ ((2 - ε) - 1)) := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hp' : 0 < -p2 := by linarith
  have hm : 0 < x * (1 - x) * (-p2) := by positivity
  have hre := re_lt_one_of_norm_lt_one h1
  have hG1 : Gamma (FR.transverseDim ε / 2) ≠ 0 := by
    rw [show FR.transverseDim ε / 2 = 1 - ε by simp [FR.transverseDim]; ring]
    exact Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG2 : Gamma (1 - FR.transverseDim ε / 2) ≠ 0 := by
    rw [show 1 - FR.transverseDim ε / 2 = ε by simp [FR.transverseDim]; ring]
    exact Gamma_ne_zero_of_norm_lt_one h0 h1
  rw [seIntegrand, tadpole_apply hm hG1 hG2]
  rw [show FR.transverseDim ε / 2 = 1 - ε by simp [FR.transverseDim]; ring,
    show (1 : ℂ) - (1 - ε) = ε by ring, show (1 : ℂ) - ε - 1 = -ε by ring,
    show (2 : ℂ) - ε - 1 = 1 + -ε by ring]
  rw [ofReal_mul (x * (1 - x)) (-p2), mul_cpow_ofReal_nonneg (by positivity) hp'.le,
    ofReal_mul x (1 - x), mul_cpow_ofReal_nonneg hx0.le h1x.le,
    show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
    cpow_add _ _ (by exact_mod_cast h1x.ne'), cpow_one]
  push_cast
  ring

/-- **[G.34a.2g] The `l⁺` integral of [G.34a] with `radialDimReg`.** For `p² < 0` and
`0 < ‖ε‖ < 1`: `endpointDR (seIntegrand radialDimReg p²) 1 ε
  = π^{1−ε} Γ(ε) (−p²)^{−ε} B(1 − ε, 2 − ε)`. -/
theorem endpointDR_seIntegrand {p2 : ℝ} (hp : p2 < 0) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    DR.endpointDR (seIntegrand radialDimReg p2) 1 ε =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * ((-p2 : ℝ) : ℂ) ^ (-ε) *
        betaIntegral (1 - ε) (2 - ε) := by
  have hre := re_lt_one_of_norm_lt_one h1
  rw [DR.endpointDR, endpointRegAny_beta (u := 1 - ε) (v := 2 - ε)
    (c := (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * ((-p2 : ℝ) : ℂ) ^ (-ε))
    (by rw [sub_re, one_re]; linarith) (by rw [sub_re, re_ofNat]; linarith)]
  intro x hx
  rw [seIntegrand_radialDimReg hp h0 h1 hx]
  beta_reduce
  ring

/-- **[G.34a.3d]** `Γ(2) = 1` (complex). -/
theorem Gamma_two' : Gamma (2 : ℂ) = 1 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]

/-- **[G.34a.3a] The prefactor `A(ε)` of the self-energy loop:**
`Σ_loop = ξ A(ε) Γ(ε)` with
`A(ε) = −π (μ^{2ε}/S_ε) (4π)²/(2π)^{4−2ε} C_F (2 − 2ε) π^{1−ε} (−p²)^{−ε} Γ(1−ε)Γ(2−ε)/Γ(3−2ε)`. -/
noncomputable def seA (μ p2 : ℝ) (ε : ℂ) : ℂ :=
  -(Real.pi : ℂ) * FR.couplingSqFactor μ ε * FR.loopFactor ε * FR.CF * FR.transverseDim ε *
    ((Real.pi : ℂ) ^ (1 - ε) * ((-p2 : ℝ) : ℂ) ^ (-ε) *
      (Gamma (1 - ε) * Gamma (2 - ε) / Gamma (3 - 2 * ε)))

/-- **[G.34a.3] Closed form of the self-energy with `radialDimReg`.** For `p² < 0` and
`0 < ‖ε‖ < 1`: `quarkSelfEnergy = ξ A(ε) Γ(ε) − ct(ctQuark f 1)(ε)`. -/
theorem quarkSelfEnergy_radialDimReg (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    {p2 : ℝ} (hp : p2 < 0) (μ : ℝ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    quarkSelfEnergy th radialDimReg ct f p2 μ ε =
      (th.gaugeParam : ℂ) * (seA μ p2 ε * Gamma ε) - ct (.ctQuark f 1) ε := by
  have hre := re_lt_one_of_norm_lt_one h1
  rw [quarkSelfEnergy, endpointDR_seIntegrand hp h0 h1,
    betaIntegral_eq_Gamma_mul_div _ _ (by rw [sub_re, one_re]; linarith)
      (by rw [sub_re, re_ofNat]; linarith),
    show (1 - ε) + (2 - ε) = 3 - 2 * ε by ring, seA, FR.ctQuarkSigma]
  ring

/-- **[G.34a.3b]** `A` is analytic at `ε = 0` (for `μ > 0`, `p² < 0`). -/
theorem analyticAt_seA {μ p2 : ℝ} (hμ : 0 < μ) (hp : p2 < 0) : AnalyticAt ℂ (seA μ p2) 0 := by
  have hpi : (Real.pi : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 Real.pi_pos
  have h4pi : (4 * Real.pi : ℂ) ∈ slitPlane := by
    have : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
  have h2pi : (2 * Real.pi : ℂ) ∈ slitPlane := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
  have hμs : (μ : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hμ
  have hps : ((-p2 : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith)
  have hS : AnalyticAt ℂ msbarFactor 0 := by
    have e : msbarFactor = fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε * (Gamma (1 - ε))⁻¹ := by
      funext ε; simp [msbarFactor, div_eq_mul_inv]
    rw [e]
    exact (analyticAt_const.cpow analyticAt_id h4pi).mul
      ((differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop))
  have hS0 : msbarFactor 0 ≠ 0 := by simp [msbarFactor]
  have hc : AnalyticAt ℂ (fun ε => FR.couplingSqFactor μ ε) 0 :=
    (analyticAt_const.cpow (by fun_prop) hμs).div hS hS0
  have hl : AnalyticAt ℂ FR.loopFactor 0 := by
    refine analyticAt_const.div (analyticAt_const.cpow (by fun_prop) h2pi) ?_
    exact (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2
      (by simp [Real.pi_pos.ne'])
  have hG1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 - ε)) 0 :=
    DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 1 - ε) (by fun_prop) (by simp)
  have hG2 : AnalyticAt ℂ (fun ε : ℂ => Gamma (2 - ε)) 0 :=
    DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 2 - ε) (by fun_prop) (by simp)
  have hG3 : AnalyticAt ℂ (fun ε : ℂ => (Gamma (3 - 2 * ε))⁻¹) 0 :=
    (differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  have e : seA μ p2 = fun ε => -(Real.pi : ℂ) * FR.couplingSqFactor μ ε * FR.loopFactor ε *
      FR.CF * (2 - 2 * ε) * ((Real.pi : ℂ) ^ (1 - ε) * ((-p2 : ℝ) : ℂ) ^ (-ε) *
        (Gamma (1 - ε) * Gamma (2 - ε) * (Gamma (3 - 2 * ε))⁻¹)) := by
    funext ε; simp [seA, FR.transverseDim, div_eq_mul_inv]
  rw [e]
  exact ((((analyticAt_const.mul hc).mul hl).mul analyticAt_const).mul (by fun_prop)).mul
    (((analyticAt_const.cpow (by fun_prop) hpi).mul (analyticAt_const.cpow (by fun_prop) hps)).mul
      ((hG1.mul hG2).mul hG3))

/-- **[G.34a.3c]** `A(0) = −C_F`: the self-energy pole is `−ξ C_F/ε`. -/
theorem seA_zero (μ p2 : ℝ) : seA μ p2 0 = -FR.CF := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hG3 : Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = 2 + 1 by norm_num, Gamma_add_one _ (by norm_num), Gamma_two']; norm_num
  simp only [seA, FR.couplingSqFactor, FR.loopFactor, FR.transverseDim, mul_zero, cpow_zero,
    sub_zero, neg_zero, cpow_one, Gamma_one, Gamma_two', hG3]
  have hS : msbarFactor 0 = 1 := by simp [msbarFactor]
  rw [hS, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, cpow_natCast]
  field_simp
  ring

/-- **[G.34a.4a] MS-bar one-loop quark field counterterm** `δ₂ = −ξ C_F S_ε/ε` (Collins
normalization, Q8; Feynman rule Q-H1), as a function of `ε`. -/
noncomputable def msbarDelta2 (ξ : ℝ) (ε : ℂ) : ℂ := -(ξ : ℂ) * FR.CF * msbarFactor ε / ε

/-- **[G.34a.4b]** The loop part minus the MS-bar counterterm has a limit at `ε → 0`. -/
theorem tendsto_seLoop_sub_msbarDelta2 (ξ : ℝ) {μ p2 : ℝ} (hμ : 0 < μ) (hp : p2 < 0) :
    ∃ L, Tendsto (fun ε => (ξ : ℂ) * (seA μ p2 ε * Gamma ε) - msbarDelta2 ξ ε) (𝓝[≠] 0)
      (𝓝 L) := by
  set N : ℂ → ℂ := fun ε => seA μ p2 ε * Gamma (ε + 1) + FR.CF * msbarFactor ε
  have hS : AnalyticAt ℂ msbarFactor 0 := by
    have h4pi : (4 * Real.pi : ℂ) ∈ slitPlane := by
      have : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
    have e : msbarFactor = fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε * (Gamma (1 - ε))⁻¹ := by
      funext ε; simp [msbarFactor, div_eq_mul_inv]
    rw [e]
    exact (analyticAt_const.cpow analyticAt_id h4pi).mul
      ((differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop))
  have hN : AnalyticAt ℂ N 0 :=
    ((analyticAt_seA hμ hp).mul (DR.analyticAt_Gamma_comp (g := fun ε : ℂ => ε + 1)
      (by fun_prop) (by simp))).add (analyticAt_const.mul hS)
  have hN0 : N 0 = 0 := by
    simp only [N, zero_add, Gamma_one, mul_one, seA_zero]
    simp [msbarFactor]
  have hd := (hasDerivAt_iff_tendsto_slope.mp hN.differentiableAt.hasDerivAt)
  refine ⟨(ξ : ℂ) * deriv N 0, (hd.const_mul (ξ : ℂ)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (h0 : ε ≠ 0)
  rw [slope_def_field, hN0, sub_zero, sub_zero]
  simp only [N, msbarDelta2]
  rw [Gamma_add_one ε h0]
  field_simp
  ring

/-- **[G.34a.4] `se_finite` holds for the MS-bar `δ₂`.** If `ct (ctQuark f 1) = −ξ C_F S_ε/ε`
near `ε = 0`, the renormalized one-loop quark self-energy [G.34a] with `radialDimReg` has a
finite limit as `ε → 0`, for every `p² < 0` and `μ > 0`. -/
theorem quarkSelfEnergy_finite (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (hct : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ct (.ctQuark f 1) ε = msbarDelta2 th.gaugeParam ε)
    {p2 μ : ℝ} (hp : p2 < 0) (hμ : 0 < μ) :
    ∃ L, Tendsto (fun ε => quarkSelfEnergy th radialDimReg ct f p2 μ ε) (𝓝[≠] 0) (𝓝 L) := by
  obtain ⟨L, hL⟩ := tendsto_seLoop_sub_msbarDelta2 th.gaugeParam hμ hp
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [hct, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε hε h0 h1
  rw [Metric.mem_ball, dist_zero_right] at h1
  rw [quarkSelfEnergy_radialDimReg th ct f hp μ h0 h1, hε]

/-- **[G.34a.5] The self-energy pins the one-loop quark field counterterm.** For a valid MS-bar
scheme (H2) whose renormalized self-energy has a limit at one point `p² < 0`, `μ > 0`, the
counterterm `ct (ctQuark f 1)` equals `−ξ C_F S_ε/ε` on a punctured neighbourhood of `0`. -/
theorem ct_ctQuark_eq_msbarDelta2 {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (f : Fin th.nf) {p2 μ : ℝ} (hp : p2 < 0) (hμ : 0 < μ)
    (hse : ∃ L, Tendsto (fun ε => quarkSelfEnergy th radialDimReg ren.ct f p2 μ ε) (𝓝[≠] 0)
      (𝓝 L)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ren.ct (.ctQuark f 1) ε = msbarDelta2 th.gaugeParam ε := by
  obtain ⟨L, hL⟩ := hse
  obtain ⟨L', hL'⟩ := tendsto_seLoop_sub_msbarDelta2 th.gaugeParam hμ hp
  set Δ : ℂ → ℂ := fun ε => ren.ct (.ctQuark f 1) ε - msbarDelta2 th.gaugeParam ε
  have hball : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with ε h
    rwa [Metric.mem_ball, dist_zero_right] at h
  have hΔ : Tendsto Δ (𝓝[≠] 0) (𝓝 (L' - L)) := by
    refine (hL'.sub hL).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hball] with ε h0 h1
    rw [quarkSelfEnergy_radialDimReg th ren.ct f hp μ h0 h1]
    simp only [Δ]
    ring
  obtain ⟨c, hc, hce⟩ := hren.ct_msbar (.ctQuark f 1) 1 rfl
  obtain ⟨P, hP0, hP⟩ := hc.exists_poly
  have hpole : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Δ ε / msbarFactor ε ^ 1 =
      (P + Polynomial.C ((th.gaugeParam : ℂ) * FR.CF) * Polynomial.X).eval ε⁻¹ := by
    filter_upwards [hce, self_mem_nhdsWithin,
      (msbarFactor_ne_zero_near.filter_mono nhdsWithin_le_nhds)] with ε hε h0 hS
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      ← hP, Δ, msbarDelta2, pow_one]
    rw [← hε, pow_one]
    field_simp
    ring
  have := eventually_eq_zero_of_poly_of_tendsto (by simp [hP0]) hpole hΔ
  filter_upwards [this] with ε h
  exact sub_eq_zero.1 h

end SE

end DISFact
