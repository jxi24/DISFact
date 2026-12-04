import DISFact.Ward.CurrentWard
import DISFact.DimReg.MasterIntegrals

/-!
# Chapter 3 — The tuned one-loop UV subtractions of `disIntegrand` (B12 option (iii))

Decision of the project lead, 2026-12-03 (B12 option (iii), Q-M3): each one-loop UV-divergent
subgraph `γ` of [G.35] is subtracted by its large-`l_T` asymptote at fixed `x = l⁺/k⁺`,
`a_γ(x, ε)/(l_T² + μ_γ²)`, with `d`-dimensional Dirac algebra in `a_γ`, and the IR mass `μ_γ` is
tuned so that the dim-reg value of the subtraction equals the MS-bar counterterm (times the
reduced graph) up to `O(ε)`. This file gives the closed-form constants
(`NOTES/report-agent-M-B12-constants.md`; check script `scripts/b12_dtrace.py`).

**Mechanism.** At fixed `x` the transverse integral of the subtraction is the tadpole [P0.M1],
`∫ dⁿl_T (l_T² + μ²)⁻¹ = π^{1−ε} Γ(ε) μ^{−2ε}` (`n = 2 − 2ε`). With the loop measure
`dᵈl/(2π)ᵈ` and the coupling `g² μ_r^{2ε}`, the `ε`-dependent factors combine into
`(4π)^ε Γ(ε) (μ_r²/μ²)^ε`. Write `ρ(ε) = ∫₀¹ a_γ(x, ε) dx / (counterterm structure)`
`= ρ₀ + ρ₁ ε + O(ε²)`. Then the subtraction's value is a constant times
`(4π)^ε Γ(ε) (μ_r²/μ²)^ε ρ(ε) = S_ε ρ₀/ε + (ρ₁ + ρ₀ ln(μ_r²/μ²)) + O(ε)`, and the finite part
vanishes for `μ² = μ_r² e^{ρ₁/ρ₀}` ([G.35s.1]).

**Compensator form (option (iii′), decision of the project lead, 2026-12-04).** For real targets
the vertex coefficient is not `∝ γ^μ` at `O(ε)`, so no single tuned mass works
(`NOTES/report-agent-M-phaseT-vertex.md`). [G.35] therefore subtracts at `μ = μ_r` and adds the
finite compensator `−∂_ε ā_ε · b(l_T²)`; [G.35s.5] proves it reproduces MS-bar entrywise. The
tuned masses below remain correct for the integrands they describe, but [G.35] does not use them.

**The constants** (Feynman gauge, massless quarks, phase C; normalized to the counterterm
structure, i.e. to the `d`-dimensional reduced graph; the vertex value is for the exact phase-C
integrand only, `K⁺ = 0`, `k_T = 0`):
* current vertex: `a_V(x, ε)/tree_d = 2(1 − x) + 2ε` ([G.35s.d2]), so `ρ = 1 + 2ε`,
  `μ_V² = μ_r² e²` ([G.35s.3]);
* quark self-energy: `a_Σ(x, ε) ∝ (d − 2)[(1 − x) k̸_on + x γ⁺ k²/(2k⁺)]`, whose `x`-integral is
  `(1 − ε) k̸` up to an `ε`-independent factor ([G.35s.d3]), so `ρ = 1 − ε`, `μ_Σ² = μ_r² e^{−1}`
  ([G.35s.4]).
-/

namespace DISFact

open Filter Topology Complex

/-- **[G.35s.d1] Tuned IR mass squared** of an option-(iii) subtraction:
`μ_γ² = μ_r² e^{ρ₁/ρ₀}`, where `ρ₀ + ρ₁ ε` is the expansion of the `x`-integrated UV coefficient
of the subtraction, normalized to the counterterm structure. -/
noncomputable def tunedMassSq (μr ρ₀ ρ₁ : ℝ) : ℝ := μr ^ 2 * Real.exp (ρ₁ / ρ₀)

/-- **[G.35s.d2] UV coefficient of the current vertex, phase C** — for the exact phase-C integrand
only (`K⁺ = 0`, `k_T = 0`; decision of the project lead, 2026-12-04). It is not the `K⁺ → 0`
limit of the real-target integrand, which carries an extra zero mode from `0 < l⁺ < K⁺`
(`NOTES/report-agent-M-phaseT-vertex.md`); [G.35] uses the compensator [G.35s.5] instead.
Feynman gauge, massless, `−g_{μν}` projection; the `P_μP_ν` projection vanishes in phase C
because `P̸ ∝ k̸` and `k̸k̸ = 0`. The large-`l_T` coefficient at fixed `x = l⁺/k⁺` of the
residue-evaluated, traced vertex graph, divided by the `d`-dimensional tree `4(d − 2) k·K`:
`2(1 − x) + 2ε`. From the numerator
`N = [8(d − 2) + 4(4 − d)(d − 2)/(1 − x)] l_T² + 16(1 − x)(d − 2)` (units `Q² = 2`, `k⁺ = 1`; at
`d = 4` it is Agent G's `8Q²(l_T² + (1 − x)Q²)`) and the factor `(1 − x)` of the residue. Checked
in exact arithmetic, also for an off-shell collinear target leg (`scripts/b12_dtrace.py`). -/
def vertexUVRatio (ε : ℂ) (x : ℝ) : ℂ := 2 * (1 - (x : ℂ)) + 2 * ε

/-- **[G.35s.d3] `x`-integrated UV coefficient of the quark self-energy**, normalized to the
counterterm structure `k̸`: `1 − ε`. The residue-evaluated on-shell part (instantaneous term
dropped, Q-G2) is `−(d − 2)(πi/k⁺)[(1 − x)k̸_on + γ⁺ v²/(2(1 − x)k⁺)]/(v² + M²)` with
`v = l_T − x k_T`, `M² = −x(1 − x)k²`; its `1/v²` coefficient is
`−(d − 2)(πi/k⁺)[(1 − x)k̸_on + x γ⁺ k²/(2k⁺)]`, whose `x`-integral is `−(1 − ε)(πi/k⁺) k̸`
(`k̸ = k̸_on + γ⁺k²/(2k⁺)`). The constant (`v`-independent) and odd terms of the asymptote have
dim-reg value `0`. -/
def selfEnergyUVRatio (ε : ℂ) : ℂ := 1 - ε

/-- **[G.35s.2]** `∫₀¹ (2(1 − x) + 2ε) dx = 1 + 2ε`. -/
theorem integral_vertexUVRatio (ε : ℂ) :
    ∫ x in (0 : ℝ)..1, vertexUVRatio ε x = 1 + 2 * ε := by
  simp only [vertexUVRatio]
  have h1 : IntervalIntegrable (fun x : ℝ => 2 * (1 - (x : ℂ))) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ => 2 * (1 - (x : ℂ))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add h1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Complex.continuous_ofReal.intervalIntegrable 0 1),
    intervalIntegral.integral_const,
    show (∫ x in (0 : ℝ)..1, (x : ℂ)) = ((∫ x in (0 : ℝ)..1, x : ℝ) : ℂ) from
      intervalIntegral.integral_ofReal, integral_id, intervalIntegral.integral_const]
  simp
  ring

/-- **[G.35s.1] Tuning kills the finite part.** For `ρ₀ ≠ 0`, with `c = ρ₁/ρ₀`,
`(4π)^ε Γ(ε) e^{−cε}(ρ₀ + ρ₁ε) − S_ε ρ₀/ε → 0` as `ε → 0`. Here `e^{−cε} = (μ_r²/μ_γ²)^ε` for
`μ_γ² = tunedMassSq μ_r ρ₀ ρ₁`, and `S_ε ρ₀/ε` is the MS-bar counterterm (pure pole times `S_ε`).
So the dim-reg value of the tuned subtraction equals the MS-bar counterterm up to `O(ε)`. -/
theorem tendsto_tuned_sub_msbar {ρ₀ ρ₁ : ℂ} (hρ₀ : ρ₀ ≠ 0) :
    Tendsto (fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε * Gamma ε * exp (-(ρ₁ / ρ₀) * ε) *
        (ρ₀ + ρ₁ * ε) - msbarFactor ε * ρ₀ / ε) (𝓝[≠] 0) (𝓝 0) := by
  set c := ρ₁ / ρ₀
  set G : ℂ → ℂ := fun ε => Gamma (1 - ε) * Gamma (1 + ε) * exp (-c * ε) * (ρ₀ + ρ₁ * ε)
  -- `G` is differentiable at `0` with derivative `0`
  have hγ : HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 := Complex.hasDerivAt_Gamma_one
  have h1 : HasDerivAt (fun ε : ℂ => Gamma (1 - ε)) (Real.eulerMascheroniConstant : ℂ) 0 := by
    have h := (show HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) (1 - 0) by
      rwa [sub_zero]).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_sub 1)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun ε : ℂ => Gamma (1 + ε)) (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have h := (show HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) (1 + 0) by
      rwa [add_zero]).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add 1)
    exact h.congr_deriv (by ring)
  have h3 : HasDerivAt (fun ε : ℂ => exp (-c * ε)) (-c) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul (-c)).cexp
    simpa using h
  have h4 : HasDerivAt (fun ε : ℂ => ρ₀ + ρ₁ * ε) ρ₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul ρ₁).const_add ρ₀
  have hG : HasDerivAt G 0 0 := by
    have h := ((h1.mul h2).mul h3).mul h4
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, sub_zero, add_zero, Complex.Gamma_one, mul_zero, exp_zero, mul_one,
      one_mul, c]
    field_simp
    ring
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hG
  have hG0 : G 0 = ρ₀ := by simp [G]
  -- the expression equals `S_ε · ε⁻¹ (G(ε) − G(0))` near `0`
  have hS : Tendsto msbarFactor (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
    tendsto_msbarFactor_zero.mono_left nhdsWithin_le_nhds
  have hlim := hS.mul hslope
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  have hne : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Gamma (1 - ε) ≠ 0 := by
    have : ∀ᶠ ε in 𝓝 (0 : ℂ), 0 < (1 - ε).re := by
      have hc : Continuous fun ε : ℂ => (1 - ε).re := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simp))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε h => Gamma_ne_zero_of_re_pos h
  filter_upwards [hne, self_mem_nhdsWithin] with ε hΓ (hε : ε ≠ 0)
  simp only [zero_add, hG0, smul_eq_mul, G, msbarFactor]
  have hΓε : Gamma (1 + ε) = ε * Gamma ε := by
    rw [add_comm]; exact Complex.Gamma_add_one ε hε
  rw [hΓε]
  field_simp

/-- **[G.35s.3] Tuned IR mass of the current vertex, exact phase-C integrand only** (`K⁺ = 0`,
`k_T = 0`; decision of the project lead, 2026-12-04): `μ_V² = μ_r² e²` (`ρ = 1 + 2ε`,
[G.35s.2]). For real targets no scalar mass works at `O(ε)`; [G.35] uses the compensator
[G.35s.5]. -/
theorem tunedMassSq_vertex (μr : ℝ) : tunedMassSq μr 1 2 = μr ^ 2 * Real.exp 2 := by
  simp [tunedMassSq]

/-- **[G.35s.4] Tuned IR mass of the quark self-energy:** `μ_Σ² = μ_r² e^{−1}` (`ρ = 1 − ε`,
[G.35s.d3]). -/
theorem tunedMassSq_selfEnergy (μr : ℝ) : tunedMassSq μr 1 (-1) = μr ^ 2 * Real.exp (-1) := by
  simp [tunedMassSq]


/-- **[G.35s.5] Generic finite compensator** (option (iii′), proposed by Agent M, 2026-12-03,
`NOTES/report-agent-M-phaseT-vertex.md`). If the `x`-integrated UV coefficient of a subtraction is
`ρ(ε)` with `ρ` differentiable at `0`, then subtracting at `μ = μ_r` and adding the finite term
`−ρ′(0) · B(ε)`, where `B(ε) → 1` is the dim-reg value of a normalized bump, reproduces the
MS-bar counterterm: `(4π)^ε Γ(ε) ρ(ε) − ρ′(0) B(ε) − S_ε ρ(0)/ε → 0`. It applies entrywise to
matrix-valued coefficients, so it needs no proportionality to `γ^μ` (which fails at `O(ε)` in
phase T for the vertex) and no closed form. With `ρ(ε) = e^{−cε}(ρ₀ + ρ₁ε)` and `c = ρ₁/ρ₀`, so
that `ρ′(0) = 0`, it is the tuned-mass lemma [G.35s.1]. -/
theorem tendsto_compensated_sub_msbar {ρ : ℂ → ℂ} {ρ₁ : ℂ} (hρ : HasDerivAt ρ ρ₁ 0)
    {B : ℂ → ℂ} (hB : Tendsto B (𝓝[≠] 0) (𝓝 1)) :
    Tendsto (fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε * Gamma ε * ρ ε - ρ₁ * B ε -
        msbarFactor ε * ρ 0 / ε) (𝓝[≠] 0) (𝓝 0) := by
  set G : ℂ → ℂ := fun ε => Gamma (1 - ε) * Gamma (1 + ε) * ρ ε
  have h1 : HasDerivAt (fun ε : ℂ => Gamma (1 - ε)) (Real.eulerMascheroniConstant : ℂ) 0 := by
    have h := (show HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) (1 - 0) by
      rw [sub_zero]; exact Complex.hasDerivAt_Gamma_one).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_sub 1)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun ε : ℂ => Gamma (1 + ε)) (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have h := (show HasDerivAt Gamma (-(Real.eulerMascheroniConstant : ℂ)) (1 + 0) by
      rw [add_zero]; exact Complex.hasDerivAt_Gamma_one).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_add 1)
    exact h.congr_deriv (by ring)
  have hG : HasDerivAt G ρ₁ 0 := by
    have h := (h1.mul h2).mul hρ
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, sub_zero, add_zero, Complex.Gamma_one]
    ring
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hG
  have hS : Tendsto msbarFactor (𝓝[≠] (0 : ℂ)) (𝓝 1) :=
    tendsto_msbarFactor_zero.mono_left nhdsWithin_le_nhds
  have hlim := (hS.mul hslope).sub (hB.const_mul ρ₁)
  rw [one_mul, mul_one, sub_self] at hlim
  refine hlim.congr' ?_
  have hne : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Gamma (1 - ε) ≠ 0 := by
    have : ∀ᶠ ε in 𝓝 (0 : ℂ), 0 < (1 - ε).re := by
      have hc : Continuous fun ε : ℂ => (1 - ε).re := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simp))
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε h => Gamma_ne_zero_of_re_pos h
  filter_upwards [hne, self_mem_nhdsWithin] with ε hΓ (hε : ε ≠ 0)
  have hG0 : G 0 = ρ 0 := by simp [G]
  simp only [zero_add, hG0, smul_eq_mul, G, msbarFactor]
  have hΓε : Gamma (1 + ε) = ε * Gamma ε := by
    rw [add_comm]; exact Complex.Gamma_add_one ε hε
  rw [hΓε]
  field_simp
  ring


/-! ### The option (iii′) subtraction as a definition (decision of the project lead, 2026-12-04)

For one `UVSub` entry, at fixed `l⁺` of its loop and at `r = 0` (after the CDR word reduction the
reduced integrand depends on `l_T` only through `t = l_T²`, and there is no odd term), the
subgraph's integrand is given as `F : ℂ → ℝ → ℂ`, `F ε t` with `d = 4 − 2ε` numerators (`ε = 0`
for the 4-dimensional `termEval`). The subtraction is the degree-0 term, the `t⁻¹` term at the
renormalization scale, and the finite compensator. -/

/-- **[G.35s.d4] Normalized bump** `b(t) = μ²/(π(t + μ²)²)`: `∫_{ℝ²} b = 1`, and its dim-reg value
tends to `1` ([G.35s.6]). -/
noncomputable def uvBump (μ t : ℝ) : ℂ := ((μ ^ 2 / (Real.pi * (t + μ ^ 2) ^ 2) : ℝ) : ℂ)

/-- **[G.35s.d5] Degree-0 coefficient** of the large-`t` expansion: `F₀ = lim_{t→∞} F t`. -/
noncomputable def uvLead (F : ℝ → ℂ) : ℂ := limUnder atTop F

/-- **[G.35s.d6] `t⁻¹` coefficient** of the large-`t` expansion: `A = lim_{t→∞} t (F t − F₀)`. -/
noncomputable def uvLogCoeff (F : ℝ → ℂ) : ℂ :=
  limUnder atTop fun t : ℝ => (t : ℂ) * (F t - uvLead F)

/-- **[G.35s.d7] Compensator coefficient** `C = ∂_ε A_ε|_{ε=0}` (option (iii′)). -/
noncomputable def uvCompensator (F : ℂ → ℝ → ℂ) : ℂ := deriv (fun ε => uvLogCoeff (F ε)) 0

/-- **[G.35s.d8] The option (iii′) subtraction term** of one UV subgraph at fixed `l⁺`, `r = 0`
(decision of the project lead, 2026-12-04):
`s(ε, t) = F₀(ε) + A(ε)/(t + μ²) − C · b(t)`, with `C` independent of `ε`. `termEval` uses
`ε = 0`; `termEvalD` uses the same formula at `ε`. By [G.35s.5], [G.35s.6] and [G.35s.7], its
dim-reg value is the MS-bar counterterm up to `O(ε)`, when `ε ↦ A(ε)` is differentiable at `0`.
Valid for the real-target integrand (`K⁺ > 0`); see `NOTES/report-agent-M-phaseT-vertex.md` §5
for exact `K⁺ = 0` kinematics. For `r = 0` integrands that depend on `t` only; the
4-dimensional `termEval` with `k_T ≠ 0` uses the ray version [G.35s.d9]. -/
noncomputable def uvSubtraction (F : ℂ → ℝ → ℂ) (μ : ℝ) (ε : ℂ) (t : ℝ) : ℂ :=
  uvLead (F ε) + uvLogCoeff (F ε) / ((t : ℂ) + (μ : ℂ) ^ 2) - uvCompensator F * uvBump μ t

/-- **[G.35s.6] The bump has dim-reg value `→ 1`** (obligation 1 of the lead's review of #22): with
`radialDimReg` in `s` transverse dimensions, `(M²/π) ∫ dˢk (k² + M²)^{−2} → 1` as `s → 2`. -/
theorem tendsto_uvBump_radialDimReg {M : ℝ} (hM : 0 < M) :
    Tendsto (fun s : ℂ => ((M ^ 2 / Real.pi : ℝ) : ℂ) *
        radialDimReg.integral s 0 (DR.propagatorIntegrand 0 0 M 2)) (𝓝[≠] (2 : ℂ)) (𝓝 1) := by
  have hev := (mem_codiscrete_iff_forall_mem_nhdsNE.mp (DR.tadpole (2 : ℂ) hM)) 2
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set g : ℂ → ℂ := fun s => ((M ^ 2 / Real.pi : ℝ) : ℂ) *
    ((Real.pi : ℂ) ^ (s / 2) * Gamma (2 - s / 2) / Gamma 2 * (M : ℂ) ^ (s - 2 * 2))
  have hcont : ContinuousAt g 2 := by
    have h1 : ContinuousAt (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) 2 :=
      (continuousAt_const_cpow hπ).comp (by fun_prop)
    have h2 : ContinuousAt (fun s : ℂ => Gamma (2 - s / 2)) 2 :=
      (DR.analyticAt_Gamma_comp (g := fun s : ℂ => 2 - s / 2) (by fun_prop)
        (by norm_num)).continuousAt
    have h3 : ContinuousAt (fun s : ℂ => (M : ℂ) ^ (s - 2 * 2)) 2 :=
      (continuousAt_const_cpow hMc).comp (by fun_prop)
    exact continuousAt_const.mul (((h1.mul h2).div_const _).mul h3)
  have hg2 : g 2 = 1 := by
    simp only [g]
    norm_num
    rw [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
    field_simp
  have h : Tendsto g (𝓝[≠] (2 : ℂ)) (𝓝 1) := by
    rw [← hg2]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [hev] with s hs
  simp only [g]
  rw [← hs]

/-- **[G.35s.7] Dim-reg value of the asymptote** (obligation 2 of the lead's review of #22): near
`s = 2` (punctured), `∫ dˢk (k² + M²)^{−1} = π^{s/2} Γ(1 − s/2) M^{s−2}`, i.e. at `s = 2 − 2ε` it is
`(4π)^ε Γ(ε) ρ_M(ε)` with `ρ_M(ε) = π^{1−ε} M^{−2ε}/(4π)^ε` analytic. Multiplied by an
`ε`-differentiable coefficient `A(ε)` this is the form `(4π)^ε Γ(ε) ρ(ε)` of [G.35s.5]. -/
theorem radialDimReg_asymptote_eventually {M : ℝ} (hM : 0 < M) :
    ∀ᶠ s in 𝓝[≠] (2 : ℂ), radialDimReg.integral s 0 (DR.propagatorIntegrand 0 0 M 1) =
      (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * (M : ℂ) ^ (s - 2) := by
  have hev := (mem_codiscrete_iff_forall_mem_nhdsNE.mp (DR.tadpole (1 : ℂ) hM)) 2
  filter_upwards [hev] with s hs
  rw [hs]
  simp [Complex.Gamma_one]

/-- **[G.35s.8] Self-energy cross-check** (item 3 of the lead's review of #22): for
`ρ(ε) = ρ₀(1 − ε)` ([G.35s.d3]) the compensator `ρ′(0)` equals `ρ₀ log(μ_Σ²/μ_r²)` with the tuned
mass `μ_Σ² = μ_r² e^{−1}` [G.35s.4], so the compensator and the tuned mass agree for the
self-energy. -/
theorem selfEnergy_compensator_eq_log {μr : ℝ} (hμ : μr ≠ 0) (ρ₀ : ℂ) :
    deriv (fun ε => ρ₀ * selfEnergyUVRatio ε) 0 =
      ρ₀ * (Real.log (tunedMassSq μr 1 (-1) / μr ^ 2) : ℂ) := by
  have h : HasDerivAt (fun ε => ρ₀ * selfEnergyUVRatio ε) (ρ₀ * (-1)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_sub 1).const_mul ρ₀
    simpa [selfEnergyUVRatio] using this
  have hl : Real.log (tunedMassSq μr 1 (-1) / μr ^ 2) = -1 := by
    rw [tunedMassSq, show μr ^ 2 * Real.exp (-1 / 1) / μr ^ 2 = Real.exp (-1) by
      field_simp, Real.log_exp]
  rw [h.deriv, hl]
  push_cast
  ring


/-! ### Angle-dependent (ray) version for the 4-dimensional integrand

For `k_T ≠ 0` (real targets) the 4-dimensional integrand depends on the direction of `l_T`, not
only on `t = l_T²`. Subtracting only the angular average would leave the traceless angular part of
the `|l_T|⁻²` term in the remainder, which is only conditionally integrable (Agent G, #22). So
`termEval` subtracts the asymptote along rays; the compensator is still computed from the
angle-averaged `ε`-family (the dim-reg value only sees the average). -/

/-- **[G.35s.d9a] Ray coefficients** of `F : ℝ² → ℂ` along the ray `λ ŵ`, `λ → ∞`:
`F(λŵ) = F₀(ŵ) + F₋₁(ŵ)/λ + A(ŵ)/λ² + o(λ⁻²)`. -/
noncomputable def rayLead (F : EuclideanSpace ℝ (Fin 2) → ℂ) (w : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  limUnder atTop fun lam : ℝ => F (lam • w)

/-- **[G.35s.d9b]** The `λ⁻¹` ray coefficient `F₋₁(ŵ)`. -/
noncomputable def rayLin (F : EuclideanSpace ℝ (Fin 2) → ℂ) (w : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  limUnder atTop fun lam : ℝ => (lam : ℂ) * (F (lam • w) - rayLead F w)

/-- **[G.35s.d9c]** The `λ⁻²` ray coefficient `A(ŵ)`. -/
noncomputable def rayLog (F : EuclideanSpace ℝ (Fin 2) → ℂ) (w : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  limUnder atTop fun lam : ℝ =>
    (lam : ℂ) ^ 2 * (F (lam • w) - rayLead F w - rayLin F w / (lam : ℂ))

/-- **[G.35s.d9] The option (iii′) subtraction for the 4-dimensional integrand, along rays**
(decision of the project lead, 2026-12-04; Agent G's question on #22). For the term's integrand
`F` at fixed `l⁺` as a function of `v = l_T ∈ ℝ²`, and its angle-averaged `d`-dimensional family
`Fbar ε t` (the input of [G.35s.d8]):
`s(v) = F₀(v̂) + F₋₁(v̂)/|v| + A(v̂)/(|v|² + μ²) − C · b(|v|²)`, `C = uvCompensator Fbar`.
Then `F − s = o(|v|⁻²)` along every ray, with no leftover angular `|v|⁻²` term; the extra terms
are bounded or `O(|v|⁻¹)` near `v = 0`, hence locally integrable in 2 dimensions, and in dim reg
the `F₀`, `F₋₁` terms are scaleless while the `A` term sees only the angular average, so the
dim-reg value is the one of [G.35s.d8] (at `v = 0` the junk value is irrelevant: a null set). -/
noncomputable def uvSubtractionRay (F : EuclideanSpace ℝ (Fin 2) → ℂ) (Fbar : ℂ → ℝ → ℂ)
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  rayLead F (‖v‖⁻¹ • v) + rayLin F (‖v‖⁻¹ • v) / (‖v‖ : ℂ) +
    rayLog F (‖v‖⁻¹ • v) / ((‖v‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2) -
    uvCompensator Fbar * uvBump μ (‖v‖ ^ 2)

end DISFact
