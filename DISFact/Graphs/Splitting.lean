import DISFact.Graphs.FeynmanHelpers

/-!
# Chapter 8 — One-loop splitting kernel and the expected MS-bar `Z⁽¹⁾_qq` (check targets)

Decision Q-H3 (project lead, 2026-12-03): with `a_s = α_s/(4π)`, evolution in `ln μ²`, and the
renormalized PDF `Z ⊗ f_bare` ([R.13]), the one-loop MS-bar kernel is
`Z⁽¹⁾_qq(z, ε) = −S_ε P⁽⁰⁾_qq(z)/ε` with `P⁽⁰⁾_qq = 2 C_F [(1 + z²)/(1 − z)]₊`. The check that
`ren.Z 1` takes this value (G.38 / textbook checks) is stated once the G.37/G.38 bodies exist
(`evalD` of G's partonic expressions); the oracle `scripts/oracle/real_qg.py` confirms the value.
-/

namespace DISFact

namespace FR

/-- **[H.P1] One-loop quark–quark splitting kernel** `P⁽⁰⁾_qq = 2 C_F [(1 + z²)/(1 − z)]₊`
(coefficient of `a_s`, `d/d ln μ²`; Q-H3). In `CoeffFn` form the plus prescription is the one of
[R.5]: `∫ [g]₊ φ = ∫ g (φ(z) − φ(1))`, so the `δ(1 − z)` coefficient is `0`. -/
noncomputable def P0qq : CoeffFn :=
  ⟨0, fun z => 2 * CF * (1 + (z : ℂ) ^ 2) / (1 - (z : ℂ)), 0⟩

/-- **[H.P2] Expected MS-bar `Z⁽¹⁾_qq`** (Q-H3): `−S_ε P⁽⁰⁾_qq/ε`, componentwise. -/
noncomputable def expectedZ1qq (ε : ℂ) : CoeffFn :=
  ⟨-msbarFactor ε / ε * P0qq.delta, fun z => -msbarFactor ε / ε * P0qq.plus z,
    fun z => -msbarFactor ε / ε * P0qq.reg z⟩

open MeasureTheory

/-- **[H.C1] Pairing of a coefficient function with a test function** `φ` on `[0, 1]`
(the distribution of [R.5]): `c φ(1) + ∫₀¹ g (φ − φ(1)) + ∫₀¹ h φ`. -/
noncomputable def pair (C : CoeffFn) (φ : ℝ → ℂ) : ℂ :=
  C.delta * φ 1 + (∫ z in (0 : ℝ)..1, C.plus z * (φ z - φ 1)) + ∫ z in (0 : ℝ)..1, C.reg z * φ z

/-- **[H.C2] A function as a plus distribution plus its integral times `δ(1 − z)`.** If `g` is
integrable on `(0, 1)` and `φ` is continuous on `[0, 1]`, then `⟨∫₀¹ g, g, 0⟩` pairs with `φ` to
`∫₀¹ g φ`. This is how the real-emission factor `(1 − z)^{−1−ε} h(z)` of [G.37] is written as a
`CoeffFn` at fixed `ε` (convergent for `Re ε < 0`; the `δ` coefficient is then continued in `ε`
by the endpoint integral, E2(b)). -/
theorem pair_ofIntegrable {g φ : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 1)
    (hφ : ContinuousOn φ (Set.uIcc 0 1)) :
    pair ⟨∫ z in (0 : ℝ)..1, g z, g, 0⟩ φ = ∫ z in (0 : ℝ)..1, g z * φ z := by
  have h1 : IntervalIntegrable (fun z => g z * φ z) volume 0 1 := hg.mul_continuousOn hφ
  have h2 : IntervalIntegrable (fun z => g z * φ 1) volume 0 1 := hg.mul_const _
  simp only [pair, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero]
  rw [show (fun z => g z * (φ z - φ 1)) = fun z => g z * φ z - g z * φ 1 by
      funext z; ring, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const]
  ring

/-- **[H.C3] The soft factor** `∫₀¹ (1 − z)^{−1−ε} dz = −1/ε` for `Re ε < 0`: in [H.C2] the
`δ(1 − z)` coefficient of `(1 − z)^{−1−ε}` is `−1/ε`. -/
theorem integral_one_sub_cpow {ε : ℂ} (hε : ε.re < 0) :
    ∫ z in (0 : ℝ)..1, ((1 - z : ℝ) : ℂ) ^ (-1 - ε) = -1 / ε := by
  have hne : ε ≠ 0 := fun h => by simp [h] at hε
  have h := integral_cpow (a := (0 : ℝ)) (b := 1) (r := -1 - ε)
    (Or.inl (by simp; linarith))
  rw [intervalIntegral.integral_comp_sub_left (fun z : ℝ => ((z : ℝ) : ℂ) ^ (-1 - ε)) 1]
  simp only [sub_self, sub_zero]
  rw [h]
  have : (-1 - ε + 1) = -ε := by ring
  rw [this]
  simp [hne]
  field_simp

end FR

end DISFact
