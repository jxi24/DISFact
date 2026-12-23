import DISFact.Assembly.UVCancelTwo

/-!
# [R.15a.3.E.h2l] Scheme part of the cat's-ears residue identity (B67, "E.h2 h2k/h2l")

An ordinary cat's-ears UV subgraph (N1 vertex, N4 target-leg self-energy) has dim-reg value
`P̃(ε)/ε · a + o(1)` with `P̃(ε) = π (4π)^ε Γ(1 + ε)` and `a = ∫A₀` ([R.15a.3.h13] times the
coupling factor `μ^{2ε}`, [R.15a.3.E.h2l0]); its counterterm partner is `δ(ε) · T(ε)` with
`δ = msbarDelta2` ([R.15a.3.E.h3], [R.15a.3.E.h2i6], [R.15a.3.E.h2i10]). This file proves the
`ε`-algebra of the pair, with `a`, `T` abstract:
* [R.15a.3.E.h2l1] the pole residue of the pair is `π a − ξ C_F T(0)`;
* [R.15a.3.E.h2l2] under the residue identity `π a = ξ C_F T(0)` the pair tends to `−ξ C_F T'(0)`
  (the scheme factors `Γ(1+ε)(4π)^ε` and `S_ε` agree to first order);
* [R.15a.3.E.h2l3] the same with the ordinary value known only up to `o(1)`.
The identity itself (`a` = `∫A₀` of the actual [GE.E30a] input) is [R.15a.3.E.h2l] (TODO, B67).
-/

namespace DISFact

open Complex Filter Topology

namespace CatEarsResidue

/-- **[R.15a.3.E.h2l0] Scheme factor of an ordinary UV entry:** the pole prefactor of
[R.15a.3.h13] times the coupling factor `μ^{2ε}` [H.1] is `π (4π)^ε Γ(1 + ε)` for `μ > 0`. -/
theorem h13_prefactor_mul_coupling (μ : ℝ) (hμ : 0 < μ) (ε : ℂ) :
    (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) * ((μ : ℂ) ^ 2) ^ (-ε) *
        (Real.pi : ℂ) * Gamma (1 + ε) * (μ : ℂ) ^ (2 * ε) =
      (Real.pi : ℂ) * (4 * Real.pi : ℂ) ^ ε * Gamma (1 + ε) := by
  have key : ∀ x : ℝ, 0 < x → ∀ s : ℂ, (x : ℂ) ^ s = exp ((Real.log x : ℂ) * s) := fun x hx s => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ofReal_log hx.le]
  have e2 : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have e4 : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have eμ : ((μ : ℂ) ^ 2) = ((μ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e2, e4, eμ, key (2 * Real.pi) (by positivity), key Real.pi Real.pi_pos,
    key (μ ^ 2) (by positivity), key μ hμ, key (4 * Real.pi) (by positivity)]
  have l2 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) Real.pi_ne_zero
  have l4 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast; ring
  have lμ : Real.log (μ ^ 2) = 2 * Real.log μ := by rw [Real.log_pow]; push_cast; ring
  rw [l2, l4, lμ]
  have h : exp (((Real.log 2 + Real.log Real.pi : ℝ) : ℂ) * (2 * ε)) *
      exp ((Real.log Real.pi : ℂ) * -ε) * exp (((2 * Real.log μ : ℝ) : ℂ) * -ε) *
      exp ((Real.log μ : ℂ) * (2 * ε)) =
      exp (((2 * Real.log 2 + Real.log Real.pi : ℝ) : ℂ) * ε) := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; push_cast; ring
  linear_combination ((Real.pi : ℂ) * Gamma (1 + ε)) * h

/-- **[R.15a.3.E.h2l4] Pole factor** `P̃(ε) = π (4π)^ε Γ(1 + ε)` of an ordinary UV entry
([R.15a.3.E.h2l0]). -/
noncomputable def poleFactor (ε : ℂ) : ℂ := (Real.pi : ℂ) * (4 * Real.pi : ℂ) ^ ε * Gamma (1 + ε)

/-- **[R.15a.3.E.h2l5] Gamma ratio** `R(ε) = Γ(1 + ε) Γ(1 − ε)`, so that `P̃ = π S_ε R`. -/
noncomputable def schemeR (ε : ℂ) : ℂ := Gamma (1 + ε) * Gamma (1 - ε)

/-- **[R.15a.3.E.h2l6]** `R` is analytic at `0`. -/
theorem analyticAt_schemeR : AnalyticAt ℂ schemeR 0 :=
  (DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 1 + ε) (by fun_prop) (by simp)).mul
    (DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 1 - ε) (by fun_prop) (by simp))

/-- **[R.15a.3.E.h2l7]** `R(0) = 1`. -/
theorem schemeR_zero : schemeR 0 = 1 := by simp [schemeR]

/-- **[R.15a.3.E.h2l8]** `R'(0) = 0` (`R` is even). -/
theorem deriv_schemeR_zero : deriv schemeR 0 = 0 := by
  have h1 := analyticAt_schemeR.differentiableAt.hasDerivAt
  have h1' : HasDerivAt schemeR (deriv schemeR 0) (-0) := by rw [neg_zero]; exact h1
  have h2 := h1'.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
  have e : schemeR ∘ (fun x : ℂ => -x) = schemeR := by
    funext x; simp only [Function.comp, schemeR, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  rw [e] at h2
  have := h1.unique h2
  linear_combination this / 2

/-- **[R.15a.3.E.h2l9]** `S_ε` is analytic at `0`, with `S_0 = 1`. -/
theorem analyticAt_msbarFactor : AnalyticAt ℂ msbarFactor 0 := by
  have h4pi : (4 * Real.pi : ℂ) ∈ slitPlane := by
    have : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
  have e : msbarFactor = fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε * (Gamma (1 - ε))⁻¹ := by
    funext ε; simp [msbarFactor, div_eq_mul_inv]
  rw [e]
  exact (analyticAt_const.cpow analyticAt_id h4pi).mul
    ((differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop))

/-- **[R.15a.3.E.h2l11]** `S_0 = 1`. -/
theorem msbarFactor_zero : msbarFactor 0 = 1 := by simp [msbarFactor]

/-- **[R.15a.3.E.h2l10]** Near `0`, `P̃(ε) = π S_ε R(ε)`. -/
theorem poleFactor_eventually_eq : ∀ᶠ ε in 𝓝 (0 : ℂ),
    poleFactor ε = (Real.pi : ℂ) * msbarFactor ε * schemeR ε := by
  have hc : ContinuousAt (fun ε : ℂ => Gamma (1 - ε)) 0 :=
    (DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 1 - ε) (by fun_prop) (by simp)).continuousAt
  have hne : ∀ᶠ ε in 𝓝 (0 : ℂ), Gamma (1 - ε) ≠ 0 := hc.eventually_ne (by simp)
  filter_upwards [hne] with ε hε
  simp only [poleFactor, msbarFactor, schemeR]
  field_simp

/-- **[R.15a.3.E.h2l1] Pole residue of an ordinary/counterterm pair:** for an ordinary pole
`P̃(ε)/ε · a` and a counterterm value `δ₂(ε) T(ε)` (`δ₂ = msbarDelta2`) with `T` continuous at `0`,
`ε · (sum) → π a − ξ C_F T(0)`. -/
theorem tendsto_mul_pair (ξ : ℝ) (a : ℂ) {T : ℂ → ℂ} (hT : ContinuousAt T 0) :
    Tendsto (fun ε => ε * (poleFactor ε / ε * a + SE.msbarDelta2 ξ ε * T ε)) (𝓝[≠] 0)
      (𝓝 ((Real.pi : ℂ) * a - (ξ : ℂ) * FR.CF * T 0)) := by
  have hP : ContinuousAt poleFactor 0 := by
    have hc : ContinuousAt (fun ε : ℂ => Gamma (1 + ε)) 0 :=
      (DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 1 + ε) (by fun_prop) (by simp)).continuousAt
    have h4pi : (4 * Real.pi : ℂ) ∈ slitPlane := by
      have : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
    exact (continuousAt_const.mul
      (analyticAt_const.cpow analyticAt_id h4pi).continuousAt).mul hc
  have hS := analyticAt_msbarFactor.continuousAt
  have hlim : Tendsto (fun ε => poleFactor ε * a - (ξ : ℂ) * FR.CF * msbarFactor ε * T ε)
      (𝓝[≠] 0) (𝓝 ((Real.pi : ℂ) * a - (ξ : ℂ) * FR.CF * T 0)) := by
    have hc : ContinuousAt (fun ε => poleFactor ε * a - (ξ : ℂ) * FR.CF * msbarFactor ε * T ε) 0 :=
      (hP.mul continuousAt_const).sub ((continuousAt_const.mul hS).mul hT)
    have := hc.tendsto
    have h0 : poleFactor 0 = Real.pi := by simp [poleFactor]
    simp only [h0, msbarFactor_zero, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (h0 : ε ≠ 0)
  simp only [SE.msbarDelta2]
  field_simp
  ring

/-- **[R.15a.3.E.h2l2] Finite part of an ordinary/counterterm pair:** under the residue identity
`π a = ξ C_F T(0)`, `P̃(ε)/ε · a + δ₂(ε) T(ε) → −ξ C_F T'(0)` (`T` differentiable at `0`): the
scheme factors `(4π)^ε Γ(1+ε)` and `S_ε` agree to first order, so only the tree's slope is left. -/
theorem tendsto_pair (ξ : ℝ) (a : ℂ) {T : ℂ → ℂ} (hT : DifferentiableAt ℂ T 0)
    (hres : (Real.pi : ℂ) * a = (ξ : ℂ) * FR.CF * T 0) :
    Tendsto (fun ε => poleFactor ε / ε * a + SE.msbarDelta2 ξ ε * T ε) (𝓝[≠] 0)
      (𝓝 (-(ξ : ℂ) * FR.CF * deriv T 0)) := by
  set h : ℂ → ℂ := fun ε => (Real.pi : ℂ) * schemeR ε * a - (ξ : ℂ) * FR.CF * T ε with hh
  have hH : HasDerivAt h ((Real.pi : ℂ) * deriv schemeR 0 * a - (ξ : ℂ) * FR.CF * deriv T 0) 0 :=
    ((analyticAt_schemeR.differentiableAt.hasDerivAt.const_mul (Real.pi : ℂ)).mul_const a).sub
      (hT.hasDerivAt.const_mul ((ξ : ℂ) * FR.CF))
  have h0 : h 0 = 0 := by simp only [hh, schemeR_zero, mul_one]; rw [hres]; ring
  have hd := hasDerivAt_iff_tendsto_slope.mp hH
  have hS : Tendsto msbarFactor (𝓝[≠] 0) (𝓝 1) := by
    have := analyticAt_msbarFactor.continuousAt.tendsto
    rw [msbarFactor_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := hS.mul hd
  rw [deriv_schemeR_zero, one_mul, mul_zero, zero_mul, zero_sub, ← neg_mul, ← neg_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds poleFactor_eventually_eq]
    with ε (hε : ε ≠ 0) hP
  rw [slope_def_field, h0, sub_zero, sub_zero, hP]
  simp only [hh, SE.msbarDelta2]
  field_simp
  ring

/-- **[R.15a.3.E.h2l3] Pair limit with the ordinary value up to `o(1)`:** if the ordinary value
`O` is `P̃(ε)/ε · a + o(1)` ([R.15a.3.h13] with [R.15a.3.E.h2l0]), the counterterm value is
`δ₂(ε) T(ε)` near `0` ([R.15a.3.E.h3], [R.15a.3.E.h2i6]) and `π a = ξ C_F T(0)`, then
`O + C → −ξ C_F T'(0)`. -/
theorem tendsto_pair_of_isLittleO (ξ : ℝ) (a : ℂ) {T O C : ℂ → ℂ} (hT : DifferentiableAt ℂ T 0)
    (hres : (Real.pi : ℂ) * a = (ξ : ℂ) * FR.CF * T 0)
    (hO : Tendsto (fun ε => O ε - poleFactor ε / ε * a) (𝓝[≠] 0) (𝓝 0))
    (hC : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), C ε = SE.msbarDelta2 ξ ε * T ε) :
    Tendsto (fun ε => O ε + C ε) (𝓝[≠] 0) (𝓝 (-(ξ : ℂ) * FR.CF * deriv T 0)) := by
  have := hO.add (tendsto_pair ξ a hT hres)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hC] with ε hε
  rw [hε]; ring

/-- **[R.15a.3.E.h2k0] Ordinary value with its coupling factor:** if a value `V` is the pole of
[R.15a.3.h13] up to `o(1)`, then `μ^{2ε} V` ([H.1]) is `P̃(ε)/ε · A + o(1)` with
`P̃ = poleFactor` ([R.15a.3.E.h2l0]). -/
theorem tendsto_coupling_mul_sub_poleFactor (μ : ℝ) (hμ : 0 < μ) (V : ℂ → ℂ) (A : ℂ)
    (h : Tendsto (fun ε => V ε - (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) *
        ((μ : ℂ) ^ 2) ^ (-ε) * (Real.pi : ℂ) * Gamma (1 + ε) / ε * A) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun ε => FR.couplingSqFactor μ ε * V ε - poleFactor ε / ε * A) (𝓝[≠] 0) (𝓝 0) := by
  have hslit : (μ : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hμ
  have hc : ContinuousAt (fun ε : ℂ => (μ : ℂ) ^ (2 * ε)) 0 :=
    (analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) hslit).continuousAt
  have hc1 : Tendsto (fun ε : ℂ => (μ : ℂ) ^ (2 * ε)) (𝓝[≠] 0) (𝓝 1) := by
    have := hc.tendsto
    simp only [mul_zero, cpow_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have := hc1.mul h
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards with ε
  have e := h13_prefactor_mul_coupling μ hμ ε
  simp only [FR.couplingSqFactor, poleFactor]
  rw [← e]
  ring

/-- **[R.15a.3.E.h2k1] Ordinary UV entry for a finite separable `ε`-dependence:** under the
hypotheses of [R.15a.3.p3.h5c], `μ^{2ε}` times the dim-reg value [R.15a.d1a] of the UV subtraction
is `P̃(ε)/ε · ∫A₀ + o(1)` ([R.15a.3.E.h2k0]); input of [R.15a.3.E.h2l3] with `a = ∫A₀`. -/
theorem uvSubValueD_coupling_sub_poleFactor {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) {n : ℕ} (f : Fin n → ℂ → ℂ)
    (c : Fin n → ({k // k ≠ u} → LF.Momentum) × ℝ → ℂ) (hf : ∀ j, DifferentiableAt ℂ (f j) 0)
    (hc : ∀ j, MeasureTheory.Integrable (c j)
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    {r : ℝ} (hr : 0 < r)
    (hA : ∀ᵐ z ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume), ∀ ε : ℂ, ‖ε‖ < r →
        uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) = ∑ j, f j ε * c j z) :
    Tendsto (fun ε => FR.couplingSqFactor t.kin.μ ε * uvSubValueD radialDimReg t u ε -
        poleFactor ε / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)
            ∂((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
      (𝓝[≠] 0) (𝓝 0) :=
  tendsto_coupling_mul_sub_poleFactor _ hμ _ _
    (uvSubValueD_sub_pole_tendsto_of_sum t u hμ f c hf hc hr hA)

/-- **[R.15a.3.E.h2k3] Ordinary UV value with the loop's `l⁻` integrated first:** if the `l⁻` integral
of the UV coefficient `A₀` ([G.35s.d6] at `ε = 0`) is `c · B(b)` for almost every outer point `b`, then
near `ε = 0` `μ^{2ε}` times the dim-reg value [R.15a.d1a] is exactly `P̃(ε)/ε · c ∫B`
([R.15a.3.h10] with [R.15a.3.E.h2l0]). Only the iterated integral enters: `A₀` need not be integrable
in `(b, l⁻)` (B103, "N1e check"), nor `B` (both sides then use the same integral). -/
theorem uvSubValueD_coupling_eventually_eq {th : QCDTheory} {Γ : CutGraph th.nf}
    (t : GE.Term Γ) (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) (c : ℂ)
    (B : ({k // k ≠ u} → LF.Momentum) → ℂ)
    (hB : ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1),
      ∫ lm : ℝ, uvLogCoeff (GE.uvBarInput t u (GE.withHard u b lm 0) 0) = c * B b) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      FR.couplingSqFactor t.kin.μ ε * uvSubValueD radialDimReg t u ε =
        poleFactor ε / ε *
          (c * ∫ b, B b ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1)) := by
  filter_upwards [uvSubValueD_radialDimReg_eventually t u hμ] with ε hε
  rw [hε, MeasureTheory.integral_congr_ae hB, MeasureTheory.integral_const_mul]
  have e := h13_prefactor_mul_coupling t.kin.μ hμ ε
  simp only [FR.couplingSqFactor, poleFactor]
  rw [← e]
  ring

/-- **[R.15a.3.E.h2k4] Limit of ordinary UV entries plus the counterterm:** for finitely many UV entries
`j` with weights `w_j`, `l⁻` integrals `c_j · B_j(b)` ([R.15a.3.E.h2k3]) and a counterterm value
`δ₂(ε) V(ε)` near `0`, if the poles match, `π Σ_j w_j c_j ∫B_j = ξ C_F V(0)`, the sum tends to
`−ξ C_F V'(0)` ([R.15a.3.E.h2l2]). -/
theorem tendsto_sum_uvSubValueD_add_ct {th : QCDTheory} {ι : Type*} (s : Finset ι)
    {Γ : ι → CutGraph th.nf} (t : ∀ j, GE.Term (Γ j)) (u : ∀ j, Fin (Γ j).g.loops)
    (hμ : ∀ j ∈ s, 0 < (t j).kin.μ) (w c : ι → ℂ)
    (B : ∀ j, ({k // k ≠ u j} → LF.Momentum) → ℂ)
    (hB : ∀ j ∈ s, ∀ᵐ b ∂(GE.pinMeasure fun k : {k // k ≠ u j} => GE.pinPlus (t j) k.1),
      ∫ lm : ℝ, uvLogCoeff (GE.uvBarInput (t j) (u j) (GE.withHard (u j) b lm 0) 0) = c j * B j b)
    (ξ : ℝ) {V C : ℂ → ℂ} (hV : DifferentiableAt ℂ V 0)
    (hC : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), C ε = SE.msbarDelta2 ξ ε * V ε)
    (hres : (Real.pi : ℂ) * ∑ j ∈ s, w j * (c j *
        ∫ b, B j b ∂(GE.pinMeasure fun k : {k // k ≠ u j} => GE.pinPlus (t j) k.1)) =
      (ξ : ℂ) * FR.CF * V 0) :
    Tendsto (fun ε => (∑ j ∈ s, w j * (FR.couplingSqFactor (t j).kin.μ ε *
        uvSubValueD radialDimReg (t j) (u j) ε)) + C ε) (𝓝[≠] 0)
      (𝓝 (-(ξ : ℂ) * FR.CF * deriv V 0)) := by
  refine (tendsto_pair ξ _ hV hres).congr' ?_
  have hO := (Filter.eventually_all_finset s).2 fun j hj =>
    uvSubValueD_coupling_eventually_eq (t j) (u j) (hμ j hj) (c j) (B j) (hB j hj)
  filter_upwards [hO, hC] with ε h1 h2
  rw [h2, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h1 j hj]
  ring

end CatEarsResidue

end DISFact
