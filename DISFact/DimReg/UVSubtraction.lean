import DISFact.DimReg.MasterIntegrals

/-!
# The option (iii′) UV subtraction: generic definitions (B12, decision of 2026-12-04)

Physics-free part of `DISFact/Graphs/SchemeConstants.lean`, moved upstream so that
`GraphExpr` (GE.14 `termEval`) and `GraphValues` can import it without an import cycle (Agent G,
PR #22). It contains the large-`l_T` asymptote, the normalized bump and the compensator
([G.35s.d4]–[G.35s.d9]) and their `radialDimReg` lemmas ([G.35s.6], [G.35s.7]). The MS-bar
exactness lemma [G.35s.5] and the constants stay in `SchemeConstants`.
-/

namespace DISFact

open Filter Topology Complex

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
`s(ε, t) = F₀(ε) + (A(0) + ε C)/(t + μ²) − π C · b(t)`, with `C = ∂_ε A|₀` independent of `ε`. Old
→ new (project lead, 2026-12-23, B105): the asymptote's coefficient was the full `A(ε)`; it is now
its first-order part `A(0) + ε C`. Reason (B103): the `ε²` rest `A(ε) − A(0) − ε C` depends on the
outer momenta as `k_T²/(k⁻p⁻)` and is not integrable over them, so at order two the dim-reg value
was junk `0` and the poles did not cancel. Now the dim-reg value is (scheme factor)`/ε · A(0)`
exactly ([R.15a.3.h9]), a pole with `ε`-independent coefficient, as MS-bar requires (Collins,
*Foundations of Perturbative QCD* (2011), §3.2.6, pp. 43–44; §9.5.1, eq. (9.26), p. 294: the
`ε`-dependent asymptote plus a correction exact in `ε`). The value at `ε = 0` is unchanged
([G.35s.9]). The factor `π` is the angular factor of the pole term (B38 fallback, project lead
2026-12-07; old: `− C · b(t)`). The 4-dimensional `termEval` subtracts it at `ε = 0` (in the ray
form [G.35s.d9]). `termEvalD` does not use it: it gives the bare dim-reg value (B21 (b); decision
of the project lead, 2026-12-04, on #24), and the dim-reg value `DR[s]` of this term at `ε` is a
separate quantity, used by R.15's scheme lemma. By [G.35s.5], [G.35s.6] and [G.35s.7], its dim-reg
value is the MS-bar counterterm up to `O(ε)`. Valid for the real-target integrand (`K⁺ > 0`); see
`NOTES/report-agent-M-phaseT-vertex.md` §5 for exact `K⁺ = 0` kinematics. For `r = 0` integrands
that depend on `t` only; the 4-dimensional `termEval` with `k_T ≠ 0` uses the ray version
[G.35s.d9].

**All-orders:** one subtraction per subgraph at `r = 0`; forests needed beyond one loop (#49). -/
noncomputable def uvSubtraction (F : ℂ → ℝ → ℂ) (μ : ℝ) (ε : ℂ) (t : ℝ) : ℂ :=
  uvLead (F ε) + (uvLogCoeff (F 0) + ε * uvCompensator F) / ((t : ℂ) + (μ : ℂ) ^ 2) -
    (Real.pi : ℂ) * uvCompensator F * uvBump μ t

/-- **[G.35s.9]** At `ε = 0` the subtraction [G.35s.d8] is the 4-dimensional asymptote with the
compensator, `F₀(0) + A(0)/(t + μ²) − π C · b(t)`: the change of 2026-12-23 (`A(ε)` → `A(0) + ε C`)
does not alter it. -/
theorem uvSubtraction_zero (F : ℂ → ℝ → ℂ) (μ t : ℝ) :
    uvSubtraction F μ 0 t = uvLead (F 0) + uvLogCoeff (F 0) / ((t : ℂ) + (μ : ℂ) ^ 2) -
      (Real.pi : ℂ) * uvCompensator F * uvBump μ t := by
  simp [uvSubtraction]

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
`s(v) = F₀(v̂) + F₋₁(v̂)/|v| + A(v̂)/(|v|² + μ²) − π C · b(|v|²)`, `C = uvCompensator Fbar`
(factor `π`: B38 fallback, project lead 2026-12-07; old: `− C · b(|v|²)`).
Then `F − s = o(|v|⁻²)` along every ray, with no leftover angular `|v|⁻²` term; the extra terms are
bounded or `O(|v|⁻¹)` near `v = 0`, hence locally integrable in 2 dimensions, and in dim reg the
`F₀`, `F₋₁` terms are scaleless while the `A` term sees only the angular average, so the dim-reg
value is the one of [G.35s.d8], whose coefficient at `ε` is the first-order part `A(0) + ε C` of
the averaged family (2026-12-23, B105; at `ε = 0`, here, nothing changes) (at `v = 0` the junk
value is irrelevant: a null set). -/
noncomputable def uvSubtractionRay (F : EuclideanSpace ℝ (Fin 2) → ℂ) (Fbar : ℂ → ℝ → ℂ)
    (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  rayLead F (‖v‖⁻¹ • v) + rayLin F (‖v‖⁻¹ • v) / (‖v‖ : ℂ) +
    rayLog F (‖v‖⁻¹ • v) / ((‖v‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2) -
    (Real.pi : ℂ) * uvCompensator Fbar * uvBump μ (‖v‖ ^ 2)

end DISFact
