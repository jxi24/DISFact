import DISFact.DimReg.MasterIntegrals

/-!
# Chapter 2 — Dimensional regularization: the sphere integral of emission phase space (E2(a))

Design note `NOTES/design-dimreg-dis-class.md` §3, decision E2(a) (project lead, 2026-12-03),
phase C (collinear limit), `r = 0`.

For a real emission, e.g. `γ*q → qg` with gluon momentum `l` and final quark `p = K − l`, the
order of integration of §2 is `l⁻ → l_T → l⁺`. The cut `δ⁺(l²)` fixes `l⁻`; at fixed `l⁺` the
second cut `δ⁺(p²)` puts the transverse momentum on a sphere `|l_T|² = a(l⁺)` (in phase C the
centre is `c = 0`). The transverse integral is then the **sphere integral**

`∫ dˢl δ(l² − a) g(|l|) = Ω_s · a^{(s−2)/2} / 2 · g(√a)`, `Ω_s = 2π^{s/2}/Γ(s/2)`,

with the same `sphereArea` (P0.d1) as the radial convention of `radialDimReg`. Its `a`-dependence
`a(l⁺)^{(s−2)/2} = a(l⁺)^{−ε}` (for `s = 2 − 2ε`) is what produces the `(l⁺)^{−ε}`,
`(K⁺ − l⁺)^{−ε}` endpoint factors of the `l⁺` integral, which is regulated by E2(b)
(`DISFact/DimReg/Endpoint.lean`).

What `δ(l² − a)` means, at integer dimension, is the statement **P0.E2.a2**: the sphere integral
is the density in `a` of the push-forward of `g(|l|) dⁿl` under `l ↦ l²`, i.e. for every `h`,
`∫_{ℝⁿ} h(|l|²) g(|l|) dⁿl = ∫_0^∞ da h(a) · sphereIntegral n a g`.
(A smoothed delta `h = φ_η(· − a₀)` gives the usual coarea limit.) **P0.E2.a1** is the same
identity at every complex `s`, with the left side in the radial convention
`Ω_s ∫₀^∞ r^{s−1} f(r) dr` of `radialDimReg`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set

/-- **[P0.E2.d1] Sphere integral** (E2(a), phase C, `r = 0`): the regulated value of
`∫ dˢl δ(l² − a) g(|l|)`, defined as `Ω_s · a^{(s−2)/2} / 2 · g(√a)` with `Ω_s = sphereArea s`.
Meaningful for `a > 0`. Used for the transverse integral of one-loop real-emission graphs at fixed
`l⁺`, where the second cut delta `δ⁺(p²)` fixes `|l_T|² = a(l⁺)`
(`NOTES/design-dimreg-dis-class.md` §3 E2(a)). -/
noncomputable def sphereIntegral (s : ℂ) (a : ℝ) (g : ℝ → ℂ) : ℂ :=
  sphereArea s * (a : ℂ) ^ ((s - 2) / 2) / 2 * g (Real.sqrt a)

/-- **[P0.E2.a0]** Pointwise identity for the substitution `a = r²`:
`2r · h(r²) (r²)^{(s−2)/2}/2 · g(√(r²)) = r^{s−1} h(r²) g(r)` for `r > 0`. -/
theorem sphere_pointwise (s : ℂ) (h g : ℝ → ℂ) (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
    (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
        (h (x ^ (2 : ℝ)) * ((((x ^ (2 : ℝ) : ℝ)) : ℂ) ^ ((s - 2) / 2) / 2 *
          g (Real.sqrt (x ^ (2 : ℝ))))) =
      (x : ℂ) ^ (s - 1) * (h (x ^ 2) * g x) := by
  have hx0 : 0 < x := hx
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  rw [Real.rpow_two, Real.sqrt_sq hx0.le, abs_of_pos two_pos,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, real_smul]
  have e1 : (((x ^ 2 : ℝ)) : ℂ) ^ ((s - 2) / 2) = (x : ℂ) ^ (s - 2) := by
    rw [ofReal_pow, sq_cpow_ofReal hx0.le]; ring_nf
  have e2 : (x : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 2) * x := by
    rw [show s - 1 = (s - 2) + 1 by ring, cpow_add _ _ hxc, cpow_one]
  rw [e1, e2]
  push_cast
  ring

/-- **[P0.E2.a1] Sphere integral as the density of the radial convention, at every `s`.**
For all `s ∈ ℂ` and all `h, g`,
`Ω_s ∫₀^∞ r^{s−1} h(r²) g(r) dr = ∫₀^∞ da h(a) · sphereIntegral s a g`.
This is the compatibility of E2(a) with `radialDimReg`: the same `sphereArea` normalization, and
`δ(l² − a)` is the density of the radial integral in `a = l²`. Both sides use Mathlib's junk value
`0` when not integrable (the substitution `a = r²` preserves integrability). -/
theorem sphereArea_mul_radialIntegral (s : ℂ) (h g : ℝ → ℂ) :
    sphereArea s * radialIntegral s (fun r => h (r ^ 2) * g r) =
      ∫ a in Ioi (0 : ℝ), h a * sphereIntegral s a g := by
  have hsub := integral_comp_rpow_Ioi
    (fun a : ℝ => h a * ((a : ℂ) ^ ((s - 2) / 2) / 2 * g (Real.sqrt a)))
    (show (2 : ℝ) ≠ 0 by norm_num)
  rw [setIntegral_congr_fun measurableSet_Ioi (sphere_pointwise s h g)] at hsub
  have hrhs : (fun a : ℝ => h a * sphereIntegral s a g) =
      fun a : ℝ => sphereArea s * (h a * ((a : ℂ) ^ ((s - 2) / 2) / 2 * g (Real.sqrt a))) := by
    funext a; simp only [sphereIntegral]; ring
  rw [hrhs, integral_const_mul, ← hsub, radialIntegral]

/-- **[P0.E2.a2] Agreement with the Lebesgue integral at integer dimension.** For `n ≥ 1` and all
`h, g`: `∫_{ℝⁿ} h(|l|²) g(|l|) dⁿl = ∫₀^∞ da h(a) · sphereIntegral n a g`. So
`sphereIntegral n a g` is the density at `a` of the push-forward of `g(|l|) dⁿl` under `l ↦ l²`:
this is the precise meaning of `∫ dⁿl δ(l² − a) g(|l|)` (coarea formula for `|l|²`). Both sides use
Mathlib's junk value `0` when not integrable. -/
theorem integral_sphereIntegral (n : ℕ) (hn : 1 ≤ n) (h g : ℝ → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin n), h (‖x‖ ^ 2) * g ‖x‖ =
      ∫ a in Ioi (0 : ℝ), h a * sphereIntegral n a g := by
  rw [integral_fun_norm_eq n hn (fun r => h (r ^ 2) * g r), sphereArea_mul_radialIntegral]

/-- **[P0.E2.a3] Analyticity in `s`.** For `a > 0` the sphere integral is an entire function of
`s` (`1/Γ` is entire). -/
theorem analyticAt_sphereIntegral {a : ℝ} (ha : 0 < a) (g : ℝ → ℂ) (s : ℂ) :
    AnalyticAt ℂ (fun s => sphereIntegral s a g) s := by
  have hcp : AnalyticAt ℂ (fun s : ℂ => (a : ℂ) ^ ((s - 2) / 2)) s :=
    (analyticAt_const (v := (a : ℂ))).cpow
      ((analyticAt_id.sub analyticAt_const).div_const) (ofReal_mem_slitPlane.mpr ha)
  exact (((analyticAt_sphereArea s).mul hcp).div_const).mul analyticAt_const

/-- **[P0.E2.a4] Compatibility with the radial continuation.** If `f(r) = h(r²) g(r)` is radially
admissible (P0.d8) and `r^{s−1} f` is integrable on `(0, ∞)`, then the `r = 0` value of
`radialDimReg` (`Ω_s · radialDRAny f s`, P0.M4a) is the `a`-integral of the sphere integral:
`Ω_s · radialDRAny f s = ∫₀^∞ da h(a) · sphereIntegral s a g`. -/
theorem sphereArea_mul_radialDRAny {h g : ℝ → ℂ} (A : RadialAdmissible fun r => h (r ^ 2) * g r)
    {s : ℂ} (hint : IntegrableOn (fun r : ℝ => (r : ℂ) ^ (s - 1) * (h (r ^ 2) * g r)) (Ioi 0)) :
    sphereArea s * radialDRAny (fun r => h (r ^ 2) * g r) s =
      ∫ a in Ioi (0 : ℝ), h a * sphereIntegral s a g := by
  rw [radialDRAny_eq A, radialDR_eq_radialIntegral A one_pos hint, sphereArea_mul_radialIntegral]

end DISFact.DR
