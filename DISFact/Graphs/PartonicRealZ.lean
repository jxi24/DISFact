import DISFact.Graphs.PartonicReal
import DISFact.DimReg.Sphere
import DISFact.Graphs.Splitting

/-!
# Chapter 3 — Phase-C library: real emission `γ*q → qg` at fixed `z` (G.37, check)

Continues `DISFact/Graphs/PartonicReal.lean` (Agent H's [G.37.R0]–[G.37.R4]). There the `y`
integral of the projected matrix element was done against `(y(1 − y))^{−ε}`. Here the phase-space
prefactor is put back, and the result is the real-emission contribution to the partonic `F₂` of a
quark target at fixed `z`, as the coefficient of `a_s e_q²`.

Conventions (as in the oracle `scripts/oracle/real_qg.py`, which reproduces the textbook
`C⁽¹⁾_{2,q}`): phase C, massless quark target `p`, `q⁺ = −z p⁺`, `K = p + q`,
`ŝ = K² = Q²(1 − z)/z`, gluon `l` with `l⁺ = yK⁺`.
* Hadronic tensor `(1/4π)` (Q9), spin average `1/2`, colour average `C_F` (Q17), bare coupling
  `g₀² = (4π)² a_s μ^{2ε}` (Q3 as amended, B20 (a); [H.1]).
* Two-body phase space `∫ dᵈl/(2π)ᵈ 2πδ⁺(l²) 2πδ⁺((K − l)²)`: `δ⁺(l²)` fixes `l⁻` with Jacobian
  `1/(2l⁺)`, and `δ⁺((K − l)²) = y δ(l_T² − ŝ y(1 − y))` puts `l_T` on the E2(a) sphere
  (`DR.sphereIntegral`, transverse dimension `d − 2 = 2 − 2ε`, [H.3]). So the phase space is
  `(2π)^{2−d} (1/2) ∫₀¹ dy sphere(ŝ y(1 − y))`, and the `y` integral is the `ε`-continued endpoint
  integral `DR.endpointDR` (E2(b)).
* Together: `W = (π/4) C_F μ^{2ε} (4π)²/(2π)^d ∫₀¹ dy sphere(ŝ y(1 − y)) · L(y, z)`, with
  `L` the projected squared matrix element of [G.37.R0]/[G.37.R3].
* `d`-dimensional projectors (Q9) for a massless target: `F_L = 8z³ W_pp/Q²` and
  `F₂ = (2z W_g + (d − 1) F_L)/(d − 2)`, `W_g = −g_{μν}W^{μν}`, `W_pp = p_μ p_ν W^{μν}`.

Main results: [G.37.R9] and [G.37.R10], the two projections in closed form,
`W_g = 2 C_F S_ε μ^{2ε} ŝ^{−ε}/(1 − z) · [N(1, z) B(1 − ε, −ε) + (2z − 1)(ε² − 1) B(1 − ε, 1 − ε)
  − (ε − 1)² B(2 − ε, 1 − ε)]` and `W_pp = −C_F S_ε μ^{2ε} ŝ^{−ε} Q² (ε − 1)/z · B(2 − ε, 1 − ε)`.
Then [G.37.R12]–[G.37.R16]: the coefficient integrand `C₂ = F₂/z` is
`realPref · z^ε(1 − z)^{−1−ε} P(z)` with `P` quadratic, its `δ(1 − z)` coefficient is the
`ε`-continued `z` integral (three Beta functions), and the `CoeffFn` `⟨∫C₂, C₂, 0⟩` is regular
(Q15) and pairs with a test function to `∫ C₂ φ` for `Re ε < 0`. [G.37.G5]–[G.37.G10] do the same
for a gluon target (`γ*g → qq̄`), whose coefficient integrand `∝ z^ε(1 − z)^{−ε}P_g(z)` is a
regular part only. The Mellin moments `N = 2, 3` of both closed forms agree with the oracles
`real_qg.py` and `real_gq.py` at `ε = −0.3` to 14 digits.
-/

namespace DISFact

open Complex Filter Topology MeasureTheory Set

namespace DR

/-- **[H.E3m] `endpointRegAny` commutes with a nonzero constant factor**, with no assumption on
`g`: if `g` has no endpoint data, neither has `c · g`, and both sides are `0`. -/
theorem endpointRegAny_const_mul {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (L : ℝ) :
    endpointRegAny (fun x => c * g x) L = c * endpointRegAny g L := by
  by_cases h : Nonempty (EndpointData g L)
  · exact endpointRegAny_smul h.some c
  · have h' : ¬ Nonempty (EndpointData (fun x => c * g x) L) := by
      rintro ⟨D⟩
      exact h ⟨(D.smul c⁻¹).congr fun x _ => by simp only; field_simp⟩
    unfold endpointRegAny
    simp only [h, h', ↓reduceDIte, mul_zero]

/-- **[H.E3n] A Beta integrand is integrable away from `x = 1`:** for `Re p(ε) > 0` and
`0 ≤ b < 1`, `x^{p(ε)−1}(1 − x)^{q(ε)−1}` is integrable on `[0, b]` (any `q`). -/
theorem betaGen_intervalIntegrable_left {p₀ p₁ q₀ q₁ ε : ℂ} (hp : 0 < (affExp p₀ p₁ ε).re)
    {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    IntervalIntegrable (betaGen p₀ p₁ q₀ q₁ ε) volume 0 b := by
  apply IntervalIntegrable.mul_continuousOn
  · refine intervalIntegral.intervalIntegrable_cpow' ?_
    rw [sub_re, one_re]; linarith
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [uIcc_of_le hb₀] at hx
    apply ContinuousAt.cpow (by fun_prop) (by fun_prop)
    norm_cast
    exact ofReal_mem_slitPlane.2 <| by linarith only [hx.2, hb₁]

end DR

namespace PartonicR

/-- **[G.37.R5] Partonic centre-of-mass energy squared** `ŝ = Q²(1 − z)/z` of `γ*q → qg`. -/
noncomputable def shat (Q2 z : ℝ) : ℝ := Q2 * (1 - z) / z

/-- **[G.37.R6a] The `y`-integrand of real emission with the phase-space sphere**, `−g`
projection: `sphere(ŝ y(1 − y)) · 8 N(y, z)/((1 − y)(1 − z))`, transverse dimension `2 − 2ε`. -/
noncomputable def realPSYIntegrand (Q2 z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  DR.sphereIntegral (FR.transverseDim ε) (shat Q2 z * (y * (1 - y))) (fun _ => 1) *
    (8 * realNum ε z y / ((1 - (y : ℂ)) * (1 - (z : ℂ))))

/-- **[G.37.R6b] The same, `p_μp_ν` projection:** `sphere(ŝ y(1 − y)) · (−4y(ε − 1)Q²/z)`
(`L_pp` of [G.37.R3] with its `Q²` restored). -/
noncomputable def realPSYIntegrandPP (Q2 z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  DR.sphereIntegral (FR.transverseDim ε) (shat Q2 z * (y * (1 - y))) (fun _ => 1) *
    (-4 * (y : ℂ) * (ε - 1) * (Q2 : ℂ) / (z : ℂ))

/-- **[G.37.R7a] `−g_{μν}W^{μν}` of real emission** at fixed `z`, coefficient of `a_s e_q²`:
`(π/4) C_F μ^{2ε} (4π)²/(2π)^{4−2ε} ∫₀¹ dy` [G.37.R6a] (`ε`-continued). -/
noncomputable def realWg (μ Q2 z : ℝ) (ε : ℂ) : ℂ :=
  (Real.pi : ℂ) / 4 * FR.CF * FR.couplingSqFactor μ ε * FR.loopFactor ε *
    DR.endpointDR (realPSYIntegrand Q2 z) 1 ε

/-- **[G.37.R7b] `p_μp_νW^{μν}` of real emission** at fixed `z`, coefficient of `a_s e_q²`. -/
noncomputable def realWpp (μ Q2 z : ℝ) (ε : ℂ) : ℂ :=
  (Real.pi : ℂ) / 4 * FR.CF * FR.couplingSqFactor μ ε * FR.loopFactor ε *
    DR.endpointDR (realPSYIntegrandPP Q2 z) 1 ε

/-- **[G.37.R8] Real-emission partonic `F₂`** of a quark target at fixed `z`, coefficient of
`a_s e_q²`, from the `d`-dimensional projectors of Q9 for a massless target:
`F₂ = (2z W_g + (d − 1) F_L)/(d − 2)` with `F_L = 8z³ W_pp/Q²`. -/
noncomputable def realF2 (μ Q2 z : ℝ) (ε : ℂ) : ℂ :=
  (2 * (z : ℂ) * realWg μ Q2 z ε +
      (FR.transverseDim ε + 1) * (8 * (z : ℂ) ^ 3 / (Q2 : ℂ) * realWpp μ Q2 z ε)) /
    FR.transverseDim ε

/-- **[G.37.R6c] The sphere of the real-emission phase space.** For `a ≥ 0`,
`sphere_{2−2ε}(a) = π^{1−ε} a^{−ε}/Γ(1 − ε)`. -/
theorem sphereIntegral_transverseDim (ε : ℂ) (a : ℝ) :
    DR.sphereIntegral (FR.transverseDim ε) a (fun _ => 1) =
      (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * (a : ℂ) ^ (-ε) := by
  simp only [DR.sphereIntegral, DR.sphereArea, FR.transverseDim]
  rw [show (2 - 2 * ε) / 2 = 1 - ε by ring, show (2 - 2 * ε - 2) / 2 = -ε by ring]
  ring

/-- **[G.37.R6d] The phase-space `y`-integrand factorizes.** On `(0, 1)`, for `Q² ≥ 0` and
`0 < z ≤ 1`: [G.37.R6a] is `π^{1−ε} ŝ^{−ε}/Γ(1 − ε)` times [G.37.R1]. -/
theorem realPSYIntegrand_eq {Q2 z : ℝ} (hQ : 0 ≤ Q2) (hz₀ : 0 < z) (hz₁ : z ≤ 1) (ε : ℂ)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    realPSYIntegrand Q2 z ε y =
      (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) *
        realYIntegrand z ε y := by
  have hs : 0 ≤ shat Q2 z := div_nonneg (mul_nonneg hQ (by linarith)) hz₀.le
  have hyy : 0 ≤ y * (1 - y) := mul_nonneg hy.1.le (by linarith [hy.2])
  simp only [realPSYIntegrand, realYIntegrand, sphereIntegral_transverseDim]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hs hyy]
  ring

/-- **[G.37.R6e]** The same for the `p_μp_ν` projection: [G.37.R6b] is
`π^{1−ε} ŝ^{−ε} Q²/Γ(1 − ε)` times [G.37.R3]. -/
theorem realPSYIntegrandPP_eq {Q2 z : ℝ} (hQ : 0 ≤ Q2) (hz₀ : 0 < z) (hz₁ : z ≤ 1) (ε : ℂ)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    realPSYIntegrandPP Q2 z ε y =
      (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) * (Q2 : ℂ) *
        realYIntegrandPP z ε y := by
  have hs : 0 ≤ shat Q2 z := div_nonneg (mul_nonneg hQ (by linarith)) hz₀.le
  have hyy : 0 ≤ y * (1 - y) := mul_nonneg hy.1.le (by linarith [hy.2])
  simp only [realPSYIntegrandPP, realYIntegrandPP, sphereIntegral_transverseDim]
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hs hyy]
  ring

/-- **[G.37.R6f]** The phase-space normalization: `(π/4) (4π)²/(2π)^{4−2ε} μ^{2ε} π^{1−ε}/Γ(1 − ε)
= S_ε μ^{2ε}/4` (from [H.7]). -/
theorem realPS_norm (μ : ℝ) (ε : ℂ) :
    (Real.pi : ℂ) / 4 * FR.couplingSqFactor μ ε * FR.loopFactor ε *
        ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) =
      msbarFactor ε * (μ : ℂ) ^ (2 * ε) / 4 := by
  have h := PartonicV.oneLoop_norm μ ε
  have e : (Real.pi : ℂ) / 4 * FR.couplingSqFactor μ ε * FR.loopFactor ε *
      ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε)) =
      (2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε *
        (Real.pi : ℂ) ^ (1 - ε)) / (8 * Gamma (1 - ε)) := by
    field_simp
    ring
  rw [e, h, msbarFactor]
  field_simp
  ring

/-- **[G.37.R9] `−g_{μν}W^{μν}` of real emission in closed form.** For `Q² > 0`, `0 < z < 1`,
`0 < ‖ε‖ < 1`:
`W_g = 2 C_F S_ε μ^{2ε} ŝ^{−ε}/(1 − z) · [N(1, z) B(1 − ε, −ε)
  + (2z − 1)(ε² − 1) B(1 − ε, 1 − ε) − (ε − 1)² B(2 − ε, 1 − ε)]`. -/
theorem realWg_closed (μ : ℝ) {Q2 z : ℝ} (hQ : 0 < Q2) (hz₀ : 0 < z) (hz₁ : z < 1) {ε : ℂ}
    (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    realWg μ Q2 z ε =
      2 * FR.CF * msbarFactor ε * (μ : ℂ) ^ (2 * ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) /
          (1 - (z : ℂ)) *
        (realNum ε z 1 * (Gamma (1 - ε) * Gamma (-ε) / Gamma (1 - 2 * ε)) +
          (2 * z - 1) * (ε ^ 2 - 1) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)) +
          (-(ε - 1) ^ 2) * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε))) := by
  have hG : Gamma (1 - ε) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith [SE.re_lt_one_of_norm_lt_one h1])
  have hπ : (Real.pi : ℂ) ^ (1 - ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have hs : (0 : ℝ) < shat Q2 z := div_pos (mul_pos hQ (by linarith)) hz₀
  have hsc : ((shat Q2 z : ℝ) : ℂ) ^ (-ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hs.ne'))
  set c : ℂ := (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε)
  have hc : c ≠ 0 := mul_ne_zero (div_ne_zero hπ hG) hsc
  have hDR : DR.endpointDR (realPSYIntegrand Q2 z) 1 ε =
      c * DR.endpointDR (realYIntegrand z) 1 ε := by
    rw [DR.endpointDR, DR.endpointDR,
      DR.endpointRegAny_congr (g := realPSYIntegrand Q2 z ε)
        (h := fun y => c * realYIntegrand z ε y)
        (fun y hy => realPSYIntegrand_eq hQ.le hz₀ hz₁.le ε hy),
      DR.endpointRegAny_const_mul hc]
  have hN := realPS_norm μ ε
  rw [realWg, hDR, endpointDR_realYIntegrand hz₁.ne h0 h1]
  have e : (Real.pi : ℂ) / 4 * FR.CF * FR.couplingSqFactor μ ε * FR.loopFactor ε * c =
      ((Real.pi : ℂ) / 4 * FR.couplingSqFactor μ ε * FR.loopFactor ε *
        ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε))) * FR.CF * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) := by
    simp only [c]; ring
  rw [← mul_assoc, e, hN]
  have hz' : (1 - (z : ℂ)) ≠ 0 := by
    intro h; apply hz₁.ne; exact_mod_cast (sub_eq_zero.mp h).symm
  field_simp
  ring

/-- **[G.37.R10] `p_μp_νW^{μν}` of real emission in closed form.** For `Q² > 0`, `0 < z < 1`,
`‖ε‖ < 1`: `W_pp = −C_F S_ε μ^{2ε} ŝ^{−ε} Q² (ε − 1)/z · B(2 − ε, 1 − ε)`. No pole. -/
theorem realWpp_closed (μ : ℝ) {Q2 z : ℝ} (hQ : 0 < Q2) (hz₀ : 0 < z) (hz₁ : z < 1) {ε : ℂ}
    (h1 : ‖ε‖ < 1) :
    realWpp μ Q2 z ε =
      -(FR.CF * msbarFactor ε * (μ : ℂ) ^ (2 * ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) * (Q2 : ℂ) *
        (ε - 1) / (z : ℂ) * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε))) := by
  have hG : Gamma (1 - ε) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith [SE.re_lt_one_of_norm_lt_one h1])
  have hπ : (Real.pi : ℂ) ^ (1 - ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have hs : (0 : ℝ) < shat Q2 z := div_pos (mul_pos hQ (by linarith)) hz₀
  have hsc : ((shat Q2 z : ℝ) : ℂ) ^ (-ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hs.ne'))
  have hQc : (Q2 : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  set c : ℂ := (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) * (Q2 : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero hπ hG) hsc) hQc
  have hDR : DR.endpointDR (realPSYIntegrandPP Q2 z) 1 ε =
      c * DR.endpointDR (realYIntegrandPP z) 1 ε := by
    rw [DR.endpointDR, DR.endpointDR,
      DR.endpointRegAny_congr (g := realPSYIntegrandPP Q2 z ε)
        (h := fun y => c * realYIntegrandPP z ε y)
        (fun y hy => realPSYIntegrandPP_eq hQ.le hz₀ hz₁.le ε hy),
      DR.endpointRegAny_const_mul hc]
  have hN := realPS_norm μ ε
  rw [realWpp, hDR, endpointDR_realYIntegrandPP z h1]
  have e : (Real.pi : ℂ) / 4 * FR.CF * FR.couplingSqFactor μ ε * FR.loopFactor ε * c =
      ((Real.pi : ℂ) / 4 * FR.couplingSqFactor μ ε * FR.loopFactor ε *
        ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε))) * FR.CF * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) *
          (Q2 : ℂ) := by
    simp only [c]; ring
  rw [← mul_assoc, e, hN]
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz₀.ne'
  field_simp

/-! ### The `z`-dependence: a coefficient function -/

/-- **[G.37.R11] Real-emission integrand of the coefficient function** `C₂ = F₂/z` at fixed `z`
(coefficient of `a_s e_q²`; Born `δ(1 − z)`): [G.37.R8] divided by `z`. This is the textbook
normalization `F₂ = x Σ e_q² C₂ ⊗ f`. B26 (lead, 2026-12-04, option (b)): the `F2` slot is the
physical `F₂` and the main theorems carry the factor `x` through [G.3a] `StructFn.weight`, so the
coefficient function is this `C₂ = F₂/z`. -/
noncomputable def realC2 (μ Q2 : ℝ) (ε : ℂ) (z : ℝ) : ℂ :=
  realF2 μ Q2 z ε / (z : ℂ)

/-- **[G.37.R12a] Prefactor** `C_F S_ε μ^{2ε} (Q²)^{−ε}/(d − 2)` of [G.37.R11]. -/
noncomputable def realPref (μ Q2 : ℝ) (ε : ℂ) : ℂ :=
  FR.CF * msbarFactor ε * (μ : ℂ) ^ (2 * ε) * (Q2 : ℂ) ^ (-ε) / FR.transverseDim ε

/-- **[G.37.R12b]** The Beta functions of the `y` integral ([G.37.R2], [G.37.R4]):
`B(1 − ε, −ε)`, `B(1 − ε, 1 − ε)`, `B(2 − ε, 1 − ε)`. -/
noncomputable def realB1 (ε : ℂ) : ℂ := Gamma (1 - ε) * Gamma (-ε) / Gamma (1 - 2 * ε)

/-- **[G.37.R12b]** -/
noncomputable def realB2 (ε : ℂ) : ℂ := Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)

/-- **[G.37.R12b]** -/
noncomputable def realB3 (ε : ℂ) : ℂ := Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε)

/-- **[G.37.R12c] Coefficients** of `z⁰, z¹, z²` in the polynomial `P(z)` with
`C₂ = realPref · z^ε (1 − z)^{−1−ε} P(z)`:
`P = 4[N(1, z) B₁ + (2z − 1)(ε² − 1) B₂ − (ε − 1)² B₃] − 8(3 − 2ε)(ε − 1) z(1 − z) B₃`. -/
noncomputable def realCoef (ε : ℂ) : Fin 3 → ℂ
  | 0 => 4 * (ε - 1) ^ 2 * realB1 ε - 4 * (ε ^ 2 - 1) * realB2 ε - 4 * (ε - 1) ^ 2 * realB3 ε
  | 1 => -8 * ε * (ε - 1) * realB1 ε + 8 * (ε ^ 2 - 1) * realB2 ε -
      8 * (3 - 2 * ε) * (ε - 1) * realB3 ε
  | 2 => 4 * (ε - 1) ^ 2 * realB1 ε + 8 * (3 - 2 * ε) * (ε - 1) * realB3 ε

/-- **[G.37.R12d] `ŝ^{−ε}` in terms of `z`:** `ŝ^{−ε} = (Q²)^{−ε} (1 − z)^{−ε} / z^{−ε}`. -/
theorem shat_cpow {Q2 z : ℝ} (hQ : 0 ≤ Q2) (hz₀ : 0 < z) (hz₁ : z ≤ 1) (ε : ℂ) :
    ((shat Q2 z : ℝ) : ℂ) ^ (-ε) =
      (Q2 : ℂ) ^ (-ε) * ((1 - z : ℝ) : ℂ) ^ (-ε) / (z : ℂ) ^ (-ε) := by
  rw [shat, ofReal_div, div_cpow_ofReal_nonneg (mul_nonneg hQ (by linarith)) hz₀.le, ofReal_mul,
    mul_cpow_ofReal_nonneg hQ (by linarith)]

/-- **[G.37.R12] The real-emission coefficient integrand as three Beta integrands in `z`.** For
`Q² > 0`, `0 < z < 1`, `0 < ‖ε‖ < 1`:
`C₂(z) = realPref · Σ_k c_k z^{k+ε}(1 − z)^{−1−ε}` with `c_k = realCoef ε k`. -/
theorem realC2_eq {μ Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    realC2 μ Q2 ε z =
      realPref μ Q2 ε * (realCoef ε 0 * DR.betaGen 1 1 0 (-1) ε z +
        (realCoef ε 1 * DR.betaGen 2 1 0 (-1) ε z + realCoef ε 2 * DR.betaGen 3 1 0 (-1) ε z)) := by
  obtain ⟨hz₀, hz₁⟩ := hz
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz₀.ne'
  have h1z : (0 : ℝ) < 1 - z := by linarith
  have h1zc : (1 - (z : ℂ)) ≠ 0 := by
    rw [show (1 - (z : ℂ)) = ((1 - z : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast h1z.ne'
  have hQc : (Q2 : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hd : FR.transverseDim ε ≠ 0 := by
    intro h; simp only [FR.transverseDim] at h
    have : ε = 1 := by linear_combination -h / 2
    rw [this] at hre; simp at hre
  have hze : (z : ℂ) ^ (-ε) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hzc)
  simp only [realC2, realF2, realWg_closed μ hQ hz₀ hz₁ h0 h1, realWpp_closed μ hQ hz₀ hz₁ h1,
    shat_cpow hQ.le hz₀ hz₁.le, realPref, realCoef, realB1, realB2, realB3, DR.betaGen, DR.affExp]
  rw [show ((1 - z : ℝ) : ℂ) = 1 - (z : ℂ) by push_cast; ring,
    show (1 : ℂ) + 1 * ε - 1 = ε by ring, show (2 : ℂ) + 1 * ε - 1 = ε + 1 by ring,
    show (3 : ℂ) + 1 * ε - 1 = ε + 2 by ring, show (0 : ℂ) + -1 * ε - 1 = -ε + -1 by ring,
    cpow_add _ _ hzc, cpow_add _ _ hzc, cpow_add _ _ h1zc, cpow_neg_one, cpow_one,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast,
    show (ε : ℂ) = -(-ε) by ring, cpow_neg (z : ℂ) (-ε)]
  simp only [realNum, FR.transverseDim, neg_neg]
  field_simp
  ring

/-- **[G.37.R13a] The `δ(1 − z)` coefficient of real emission:** the `ε`-continued endpoint
integral `∫₀¹ dz C₂(z)` (E2(b)). For `Re ε < 0` it is the Lebesgue integral ([G.37.R15a]). -/
noncomputable def realC2Delta (μ Q2 : ℝ) (ε : ℂ) : ℂ :=
  DR.endpointDR (realC2 μ Q2) 1 ε

/-- **[G.37.R13b] Endpoint data** for the real-emission integrand: those of its three Beta terms
([G.37.R12], [H.E2c]). -/
noncomputable def realC2Data {μ Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    DR.EndpointData (realC2 μ Q2 ε) 1 :=
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hd : ∀ p : ℂ, 0 < p.re → ε ∈ DR.betaGenDomain p 1 0 (-1) := fun p hp => by
    constructor <;> simp [DR.affExp] <;> linarith
  ((((DR.betaGenData 1 1 0 (-1) (hd 1 (by simp))).smul (realCoef ε 0)).add
      (((DR.betaGenData 2 1 0 (-1) (hd 2 (by simp))).smul (realCoef ε 1)).add
        ((DR.betaGenData 3 1 0 (-1) (hd 3 (by simp))).smul
          (realCoef ε 2)))).smul (realPref μ Q2 ε)).congr
    (fun z hz => (realC2_eq hQ h0 h1 hz).symm)

/-- **[G.37.R13] The `δ(1 − z)` coefficient in closed form.** For `Q² > 0`, `0 < ‖ε‖ < 1`:
`∫₀¹ C₂ = realPref · Σ_k c_k B(k + 1 + ε, −ε)` (`ε`-continued; the soft pole sits in
`B(·, −ε) = Γ(−ε)…`). -/
theorem realC2Delta_eq (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    realC2Delta μ Q2 ε =
      realPref μ Q2 ε * (realCoef ε 0 * (Gamma (1 + ε) * Gamma (-ε) / Gamma 1) +
        (realCoef ε 1 * (Gamma (2 + ε) * Gamma (-ε) / Gamma 2) +
          realCoef ε 2 * (Gamma (3 + ε) * Gamma (-ε) / Gamma 3))) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hdom : ∀ k : ℂ, 0 ≤ k.re → ε ∈ DR.betaGenDomain (k + 1) 1 0 (-1) :=
    fun k hk => by constructor <;> simp [DR.affExp] <;> linarith
  have hW : ∀ k : ℂ, 0 ≤ k.re →
      ∃ ε', 0 < (DR.affExp (k + 1) 1 ε').re ∧ 0 < (DR.affExp 0 (-1) ε').re := fun k hk =>
    ⟨-1 / 2, by simp [DR.affExp]; linarith, by norm_num [DR.affExp]⟩
  have hp : ∀ k : ℂ, 0 ≤ k.re → DR.affExp (k + 1) 1 ε ≠ 0 := fun k hk =>
    hne _ (by simp [DR.affExp]; linarith)
  have hq : DR.affExp 0 (-1) ε ≠ 0 := by simp [DR.affExp, h0]
  have e1 := DR.endpointDR_betaGen (hW 0 (by simp)) (hdom 0 (by simp))
    (hp 0 (by simp)) hq
  have e2 := DR.endpointDR_betaGen (hW 1 (by simp)) (hdom 1 (by simp))
    (hp 1 (by simp)) hq
  have e3 := DR.endpointDR_betaGen (hW 2 (by simp)) (hdom 2 (by simp))
    (hp 2 (by simp)) hq
  norm_num at e1 e2 e3
  have hd0 := hdom 0 (by simp)
  have hd1 := hdom 1 (by simp)
  have hd2 := hdom 2 (by simp)
  norm_num at hd0 hd1 hd2
  rw [realC2Delta, DR.endpointDR, DR.endpointRegAny_congr (fun z hz => realC2_eq hQ h0 h1 hz),
    DR.endpointRegAny_smul (((DR.betaGenData 1 1 0 (-1) hd0).smul (realCoef ε 0)).add
      (((DR.betaGenData 2 1 0 (-1) hd1).smul (realCoef ε 1)).add
        ((DR.betaGenData 3 1 0 (-1) hd2).smul (realCoef ε 2)))),
    DR.endpointRegAny_add ((DR.betaGenData 1 1 0 (-1) hd0).smul (realCoef ε 0))
      (((DR.betaGenData 2 1 0 (-1) hd1).smul (realCoef ε 1)).add
        ((DR.betaGenData 3 1 0 (-1) hd2).smul (realCoef ε 2))),
    DR.endpointRegAny_add ((DR.betaGenData 2 1 0 (-1) hd1).smul (realCoef ε 1))
      ((DR.betaGenData 3 1 0 (-1) hd2).smul (realCoef ε 2)),
    DR.endpointRegAny_smul (DR.betaGenData 1 1 0 (-1) hd0),
    DR.endpointRegAny_smul (DR.betaGenData 2 1 0 (-1) hd1),
    DR.endpointRegAny_smul (DR.betaGenData 3 1 0 (-1) hd2),
    ← DR.endpointDR, ← DR.endpointDR, ← DR.endpointDR, e1, e2, e3]
  simp only [DR.affExp]
  ring_nf

/-- **[G.37.R14] Real-emission coefficient function at fixed `ε`** (Q-D5, Q15):
`⟨∫₀¹ C₂, C₂, 0⟩`, i.e. `C₂` under the plus prescription plus its `ε`-continued integral times
`δ(1 − z)` ([H.C2]). For `Re ε < 0` it pairs with a test function `φ` to `∫₀¹ C₂ φ`
([G.37.R15]); for `0 ≤ Re ε < 1` the plus prescription still converges (`(1 − z) C₂` is integrable)
and the `δ` coefficient is the continuation [G.37.R13]. -/
noncomputable def realC2Coeff (μ Q2 : ℝ) (ε : ℂ) : CoeffFn :=
  ⟨realC2Delta μ Q2 ε, realC2 μ Q2 ε, 0⟩

/-- **[G.37.R15a] Integrability for `Re ε < 0`.** For `Q² > 0`, `0 < ‖ε‖ < 1`, `Re ε < 0`, the
real-emission integrand is integrable on `(0, 1)` (three convergent Beta integrands). -/
theorem realC2_intervalIntegrable (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) :
    IntervalIntegrable (realC2 μ Q2 ε) volume 0 1 := by
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hb : ∀ p : ℂ, 1 ≤ p.re → IntervalIntegrable (DR.betaGen p 1 0 (-1) ε) volume 0 1 :=
    fun p hp => betaIntegral_convergent (u := DR.affExp p 1 ε) (v := DR.affExp 0 (-1) ε)
      (by simp [DR.affExp]; linarith) (by simp [DR.affExp]; linarith)
  have hsum : IntervalIntegrable (fun z => realPref μ Q2 ε *
      (realCoef ε 0 * DR.betaGen 1 1 0 (-1) ε z +
        (realCoef ε 1 * DR.betaGen 2 1 0 (-1) ε z + realCoef ε 2 * DR.betaGen 3 1 0 (-1) ε z)))
      volume 0 1 :=
    (((hb 1 (by simp)).const_mul _).add
      (((hb 2 (by norm_num)).const_mul _).add ((hb 3 (by norm_num)).const_mul _))).const_mul _
  refine hsum.congr_uIoo fun z hz => ?_
  rw [uIoo_of_le zero_le_one] at hz
  exact (realC2_eq hQ h0 h1 hz).symm

/-- **[G.37.R15b] The `δ` coefficient is the Lebesgue integral for `Re ε < 0`.** -/
theorem realC2Delta_eq_integral (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) (hneg : ε.re < 0) :
    realC2Delta μ Q2 ε = ∫ z in (0 : ℝ)..1, realC2 μ Q2 ε z := by
  rw [realC2Delta, DR.endpointDR, DR.endpointRegAny_eq (realC2Data hQ h0 h1),
    DR.endpointReg_eq_integral _ ⟨by norm_num, by norm_num⟩
      (realC2_intervalIntegrable μ hQ h0 h1 hneg)]

/-- **[G.37.R15] The real-emission coefficient function as a distribution.** For `Q² > 0`,
`0 < ‖ε‖ < 1`, `Re ε < 0` and `φ` continuous on `[0, 1]`: pairing [G.37.R14] with `φ` ([H.C1])
gives `∫₀¹ C₂(z) φ(z) dz`. So [G.37.R14] is the real-emission partonic `F₂/z` as a distribution in
`z`, written in the `CoeffFn` form of Q15. -/
theorem pair_realC2Coeff (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1)
    (hneg : ε.re < 0) {φ : ℝ → ℂ} (hφ : ContinuousOn φ (uIcc 0 1)) :
    FR.pair (realC2Coeff μ Q2 ε) φ = ∫ z in (0 : ℝ)..1, realC2 μ Q2 ε z * φ z := by
  have h := FR.pair_ofIntegrable (realC2_intervalIntegrable μ hQ h0 h1 hneg) hφ
  rw [← realC2Delta_eq_integral μ hQ h0 h1 hneg] at h
  exact h

/-! ### Gluon target: `γ*g → qq̄` at fixed `z` -/

/-- **[G.37.G5a] The `y`-integrand of `γ*g → qq̄` with the phase-space sphere**, `−g` projection
(quark `l` with `l⁺ = yK⁺`; [G.37.G1]). -/
noncomputable def gluonPSYIntegrand (Q2 z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  DR.sphereIntegral (FR.transverseDim ε) (shat Q2 z * (y * (1 - y))) (fun _ => 1) *
    (8 * (ε - 1) * (2 * (y : ℂ) ^ 2 - 2 * y + 2 * (z : ℂ) ^ 2 - 2 * z + 1 - ε) /
      ((y : ℂ) * ((y : ℂ) - 1)))

/-- **[G.37.G5b] The same, `p_μp_ν` projection:** `sphere(ŝ y(1 − y)) · 8(1 − z)Q²/z`
(`L_pp` of [G.37.G3] with its `Q²` restored). -/
noncomputable def gluonPSYIntegrandPP (Q2 z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  DR.sphereIntegral (FR.transverseDim ε) (shat Q2 z * (y * (1 - y))) (fun _ => 1) *
    (8 * (1 - (z : ℂ)) * (Q2 : ℂ) / (z : ℂ))

/-- **[G.37.G6a] `−g_{μν}W^{μν}` of `γ*g → qq̄`** at fixed `z`, coefficient of `a_s e_q²` (one
flavour, quark and antiquark both struck): as [G.37.R7a] with the gluon average
`1/(d − 2)` over polarizations (CDR, oracle `scripts/oracle/real_gq.py`) and `1/8` over colours,
i.e. colour factor `T_R = 1/2`, in place of `C_F/2`:
`(π/2) T_R/(d − 2) · μ^{2ε} (4π)²/(2π)^{4−2ε} ∫₀¹ dy` [G.37.G5a]. -/
noncomputable def gluonWg (μ Q2 z : ℝ) (ε : ℂ) : ℂ :=
  (Real.pi : ℂ) / 2 / FR.transverseDim ε * ((colorTF : ℚ) : ℂ) * FR.couplingSqFactor μ ε *
    FR.loopFactor ε * DR.endpointDR (gluonPSYIntegrand Q2 z) 1 ε

/-- **[G.37.G6b] `p_μp_νW^{μν}` of `γ*g → qq̄`** at fixed `z`, coefficient of `a_s e_q²`. -/
noncomputable def gluonWpp (μ Q2 z : ℝ) (ε : ℂ) : ℂ :=
  (Real.pi : ℂ) / 2 / FR.transverseDim ε * ((colorTF : ℚ) : ℂ) * FR.couplingSqFactor μ ε *
    FR.loopFactor ε * DR.endpointDR (gluonPSYIntegrandPP Q2 z) 1 ε

/-- **[G.37.G7] Partonic `F₂/z` of a gluon target** at fixed `z`, coefficient of `a_s e_q²`
(Q9 projectors as in [G.37.R8]). -/
noncomputable def gluonC2 (μ Q2 : ℝ) (ε : ℂ) (z : ℝ) : ℂ :=
  (2 * (z : ℂ) * gluonWg μ Q2 z ε +
      (FR.transverseDim ε + 1) * (8 * (z : ℂ) ^ 3 / (Q2 : ℂ) * gluonWpp μ Q2 z ε)) /
    FR.transverseDim ε / (z : ℂ)

/-- **[G.37.G8a] Prefactor** `T_R S_ε μ^{2ε}(Q²)^{−ε}/(d − 2)` of [G.37.G7]. -/
noncomputable def gluonPref (μ Q2 : ℝ) (ε : ℂ) : ℂ :=
  ((colorTF : ℚ) : ℂ) * msbarFactor ε * (μ : ℂ) ^ (2 * ε) * (Q2 : ℂ) ^ (-ε) /
    FR.transverseDim ε

/-- **[G.37.G8b] Coefficients** of `z⁰, z¹, z²` in `P_g(z)` with
`C₂,g = gluonPref · z^ε (1 − z)^{−ε} P_g(z)`:
`P_g = 4[(1 − ε − 2z(1 − z)) B(−ε, −ε) − 2B₂] + 16(3 − 2ε) z(1 − z) B₂/(1 − ε)`. -/
noncomputable def gluonCoef (ε : ℂ) : Fin 3 → ℂ
  | 0 => 4 * (1 - ε) * (Gamma (-ε) * Gamma (-ε) / Gamma (-2 * ε)) - 8 * realB2 ε
  | 1 => -8 * (Gamma (-ε) * Gamma (-ε) / Gamma (-2 * ε)) +
      16 * (3 - 2 * ε) * realB2 ε / (1 - ε)
  | 2 => 8 * (Gamma (-ε) * Gamma (-ε) / Gamma (-2 * ε)) -
      16 * (3 - 2 * ε) * realB2 ε / (1 - ε)

/-- **[G.37.G6c] `−g_{μν}W^{μν}` of `γ*g → qq̄` in closed form.** For `Q² > 0`, `0 < z < 1`,
`0 < ‖ε‖ < 1`:
`W_g = 2 T_R S_ε μ^{2ε} ŝ^{−ε} [(1 − ε − 2z(1 − z)) B(−ε, −ε) − 2 B(1 − ε, 1 − ε)]`. -/
theorem gluonWg_closed (μ : ℝ) {Q2 z : ℝ} (hQ : 0 < Q2) (hz₀ : 0 < z) (hz₁ : z < 1) {ε : ℂ}
    (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    gluonWg μ Q2 z ε =
      2 * ((colorTF : ℚ) : ℂ) * msbarFactor ε * (μ : ℂ) ^ (2 * ε) *
        ((shat Q2 z : ℝ) : ℂ) ^ (-ε) *
        ((1 - ε - 2 * z * (1 - z)) * (Gamma (-ε) * Gamma (-ε) / Gamma (-ε + -ε)) -
          2 * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (1 - ε + (1 - ε)))) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hG : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (Real.pi : ℂ) ^ (1 - ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have hs : (0 : ℝ) < shat Q2 z := div_pos (mul_pos hQ (by linarith)) hz₀
  have hsc : ((shat Q2 z : ℝ) : ℂ) ^ (-ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hs.ne'))
  have h1e : (1 - ε) ≠ 0 := by
    intro h; have : ε = 1 := by linear_combination -h
    rw [this] at hre; simp at hre
  set c : ℂ := (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε)
  have hc : c ≠ 0 := mul_ne_zero (div_ne_zero hπ hG) hsc
  have hDR : DR.endpointDR (gluonPSYIntegrand Q2 z) 1 ε =
      c * DR.endpointDR (gluonYIntegrand z) 1 ε := by
    rw [DR.endpointDR, DR.endpointDR,
      DR.endpointRegAny_congr (g := gluonPSYIntegrand Q2 z ε)
        (h := fun y => c * gluonYIntegrand z ε y) (fun y hy => by
          have hyy : 0 ≤ y * (1 - y) := mul_nonneg hy.1.le (by linarith [hy.2])
          simp only [gluonPSYIntegrand, gluonYIntegrand, sphereIntegral_transverseDim, c]
          rw [ofReal_mul, mul_cpow_ofReal_nonneg hs.le hyy]
          ring),
      DR.endpointRegAny_const_mul hc]
  have hN := realPS_norm μ ε
  rw [gluonWg, hDR, endpointDR_gluonYIntegrand z h0 h1]
  have e : (Real.pi : ℂ) / 2 / FR.transverseDim ε * ((colorTF : ℚ) : ℂ) *
      FR.couplingSqFactor μ ε * FR.loopFactor ε * c =
      2 * ((Real.pi : ℂ) / 4 * FR.couplingSqFactor μ ε * FR.loopFactor ε *
        ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε))) / FR.transverseDim ε *
          ((colorTF : ℚ) : ℂ) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) := by
    simp only [c]; ring
  rw [← mul_assoc, e, hN]
  simp only [FR.transverseDim]
  have h22 : (2 - 2 * ε) ≠ 0 := by intro h; exact h1e (by linear_combination h / 2)
  field_simp
  ring

/-- **[G.37.G6d] `p_μp_νW^{μν}` of `γ*g → qq̄` in closed form.** For `Q² > 0`, `0 < z < 1`,
`‖ε‖ < 1`: `W_pp = 2 T_R S_ε μ^{2ε} ŝ^{−ε} Q² (1 − z)/(z(1 − ε)) · B(1 − ε, 1 − ε)`. -/
theorem gluonWpp_closed (μ : ℝ) {Q2 z : ℝ} (hQ : 0 < Q2) (hz₀ : 0 < z) (hz₁ : z < 1) {ε : ℂ}
    (h1 : ‖ε‖ < 1) :
    gluonWpp μ Q2 z ε =
      2 * ((colorTF : ℚ) : ℂ) * msbarFactor ε * (μ : ℂ) ^ (2 * ε) *
        ((shat Q2 z : ℝ) : ℂ) ^ (-ε) * (Q2 : ℂ) * (1 - (z : ℂ)) / ((z : ℂ) * (1 - ε)) *
        (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (1 - ε + (1 - ε))) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hG : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (Real.pi : ℂ) ^ (1 - ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have hs : (0 : ℝ) < shat Q2 z := div_pos (mul_pos hQ (by linarith)) hz₀
  have hsc : ((shat Q2 z : ℝ) : ℂ) ^ (-ε) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hs.ne'))
  have hQc : (Q2 : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz₀.ne'
  have h1e : (1 - ε) ≠ 0 := by
    intro h; have : ε = 1 := by linear_combination -h
    rw [this] at hre; simp at hre
  set c : ℂ := (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) * (Q2 : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (div_ne_zero hπ hG) hsc) hQc
  have hDR : DR.endpointDR (gluonPSYIntegrandPP Q2 z) 1 ε =
      c * DR.endpointDR (gluonYIntegrandPP z) 1 ε := by
    rw [DR.endpointDR, DR.endpointDR,
      DR.endpointRegAny_congr (g := gluonPSYIntegrandPP Q2 z ε)
        (h := fun y => c * gluonYIntegrandPP z ε y) (fun y hy => by
          have hyy : 0 ≤ y * (1 - y) := mul_nonneg hy.1.le (by linarith [hy.2])
          simp only [gluonPSYIntegrandPP, gluonYIntegrandPP, sphereIntegral_transverseDim, c]
          rw [ofReal_mul, mul_cpow_ofReal_nonneg hs.le hyy]
          ring),
      DR.endpointRegAny_const_mul hc]
  have hN := realPS_norm μ ε
  rw [gluonWpp, hDR, endpointDR_gluonYIntegrandPP z h1]
  have e : (Real.pi : ℂ) / 2 / FR.transverseDim ε * ((colorTF : ℚ) : ℂ) *
      FR.couplingSqFactor μ ε * FR.loopFactor ε * c =
      2 * ((Real.pi : ℂ) / 4 * FR.couplingSqFactor μ ε * FR.loopFactor ε *
        ((Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε))) / FR.transverseDim ε *
          ((colorTF : ℚ) : ℂ) * ((shat Q2 z : ℝ) : ℂ) ^ (-ε) * (Q2 : ℂ) := by
    simp only [c]; ring
  rw [← mul_assoc, e, hN]
  simp only [FR.transverseDim]
  have h22 : (2 - 2 * ε) ≠ 0 := by intro h; exact h1e (by linear_combination h / 2)
  field_simp
  ring

/-- **[G.37.G8] The gluon coefficient integrand as three Beta integrands in `z`.** For `Q² > 0`,
`0 < z < 1`, `0 < ‖ε‖ < 1`: `C₂,g(z) = gluonPref · Σ_k c_k z^{k+ε}(1 − z)^{−ε}`. No `(1 − z)^{−1}`:
the gluon coefficient has no `δ(1 − z)` or plus part at one loop; its collinear pole sits in
`B(−ε, −ε)`. -/
theorem gluonC2_eq {μ Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    gluonC2 μ Q2 ε z =
      gluonPref μ Q2 ε * (gluonCoef ε 0 * DR.betaGen 1 1 1 (-1) ε z +
        (gluonCoef ε 1 * DR.betaGen 2 1 1 (-1) ε z +
          gluonCoef ε 2 * DR.betaGen 3 1 1 (-1) ε z)) := by
  obtain ⟨hz₀, hz₁⟩ := hz
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz₀.ne'
  have h1z : (0 : ℝ) < 1 - z := by linarith
  have h1zc : (1 - (z : ℂ)) ≠ 0 := by
    rw [show (1 - (z : ℂ)) = ((1 - z : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast h1z.ne'
  have hQc : (Q2 : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h1e : (1 - ε) ≠ 0 := by
    intro h; have : ε = 1 := by linear_combination -h
    rw [this] at hre; simp at hre
  have h22 : (2 - 2 * ε) ≠ 0 := by intro h; exact h1e (by linear_combination h / 2)
  simp only [gluonC2, gluonWg_closed μ hQ hz₀ hz₁ h0 h1, gluonWpp_closed μ hQ hz₀ hz₁ h1,
    shat_cpow hQ.le hz₀ hz₁.le, gluonPref, gluonCoef, realB2, DR.betaGen, DR.affExp]
  rw [show ((1 - z : ℝ) : ℂ) = 1 - (z : ℂ) by push_cast; ring,
    show (1 : ℂ) + 1 * ε - 1 = ε by ring, show (2 : ℂ) + 1 * ε - 1 = ε + 1 by ring,
    show (3 : ℂ) + 1 * ε - 1 = ε + 2 by ring, show (1 : ℂ) + -1 * ε - 1 = -ε by ring,
    show -ε + -ε = -2 * ε by ring, show (1 : ℂ) - ε + (1 - ε) = 2 - 2 * ε by ring,
    cpow_add _ _ hzc, cpow_add _ _ hzc, cpow_one,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast,
    show (ε : ℂ) = -(-ε) by ring, cpow_neg (z : ℂ) (-ε)]
  simp only [FR.transverseDim, neg_neg]
  field_simp
  ring

/-- **[G.37.G9] Gluon coefficient function at fixed `ε`** (Q-D5, Q15): a regular part only,
`⟨0, 0, C₂,g⟩`. -/
noncomputable def gluonC2Coeff (μ Q2 : ℝ) (ε : ℂ) : CoeffFn :=
  ⟨0, 0, gluonC2 μ Q2 ε⟩

/-- **[G.37.G10a] Integrability.** For `Q² > 0`, `0 < ‖ε‖ < 1`, the gluon coefficient integrand
is integrable on `(0, 1)` (three convergent Beta integrands, `Re(1 − ε) > 0`). -/
theorem gluonC2_intervalIntegrable (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) :
    IntervalIntegrable (gluonC2 μ Q2 ε) volume 0 1 := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hb : ∀ p : ℂ, 1 ≤ p.re → IntervalIntegrable (DR.betaGen p 1 1 (-1) ε) volume 0 1 :=
    fun p hp => betaIntegral_convergent (u := DR.affExp p 1 ε) (v := DR.affExp 1 (-1) ε)
      (by simp [DR.affExp]; linarith) (by simp [DR.affExp]; linarith)
  have hsum : IntervalIntegrable (fun z => gluonPref μ Q2 ε *
      (gluonCoef ε 0 * DR.betaGen 1 1 1 (-1) ε z +
        (gluonCoef ε 1 * DR.betaGen 2 1 1 (-1) ε z + gluonCoef ε 2 * DR.betaGen 3 1 1 (-1) ε z)))
      volume 0 1 :=
    (((hb 1 (by simp)).const_mul _).add
      (((hb 2 (by norm_num)).const_mul _).add ((hb 3 (by norm_num)).const_mul _))).const_mul _
  refine hsum.congr_uIoo fun z hz => ?_
  rw [uIoo_of_le zero_le_one] at hz
  exact (gluonC2_eq hQ h0 h1 hz).symm

/-- **[G.37.G10] The gluon coefficient function is regular** (`CoeffFn.Regular`, Q15) for
`0 < ‖ε‖ < 1`, and pairs with `φ` to `∫₀¹ C₂,g φ` ([H.C1]). -/
theorem gluonC2Coeff_regular (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) : (gluonC2Coeff μ Q2 ε).Regular where
  plus_int _ _ := integrableOn_zero
  plus_weighted := by simp [gluonC2Coeff]
  reg_int δ hδ := (gluonC2_intervalIntegrable μ hQ h0 h1).1.mono_set
    fun z hz => ⟨lt_of_lt_of_le hδ.1 hz.1, hz.2⟩

/-- **[G.37.G10b]** Pairing of [G.37.G9] with a test function: `∫₀¹ C₂,g φ`. -/
theorem pair_gluonC2Coeff (μ Q2 : ℝ) (ε : ℂ) (φ : ℝ → ℂ) :
    FR.pair (gluonC2Coeff μ Q2 ε) φ = ∫ z in (0 : ℝ)..1, gluonC2 μ Q2 ε z * φ z := by
  simp [FR.pair, gluonC2Coeff]

/-- **[G.37.R16a]** `(1 − z) · z^{p−1}(1 − z)^{−1−ε} = z^{p−1}(1 − z)^{−ε}` on `(0, 1)`. -/
theorem one_sub_mul_betaGen (p₀ ε : ℂ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    ((1 - z : ℝ) : ℂ) * DR.betaGen p₀ 1 0 (-1) ε z = DR.betaGen p₀ 1 1 (-1) ε z := by
  have h1zc : (1 - (z : ℂ)) ≠ 0 := by
    rw [show (1 - (z : ℂ)) = ((1 - z : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (show (0 : ℝ) < 1 - z by linarith [hz.2]).ne'
  simp only [DR.betaGen, DR.affExp]
  rw [show ((1 - z : ℝ) : ℂ) = 1 - (z : ℂ) by push_cast; ring,
    show (1 : ℂ) + -1 * ε - 1 = (0 + -1 * ε - 1) + 1 by ring, cpow_add _ _ h1zc, cpow_one]
  ring

/-- **[G.37.R16] The real-emission coefficient function is regular** (`CoeffFn.Regular`, Q15)
for `Q² > 0`, `0 < ‖ε‖ < 1`: its plus part `C₂ ∝ z^ε(1 − z)^{−1−ε}P(z)` is integrable on
`(0, 1 − δ]`, and `(1 − z) C₂` is integrable on `(0, 1]`. -/
theorem realC2Coeff_regular (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) : (realC2Coeff μ Q2 ε).Regular := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  refine ⟨fun δ hδ => ?_, ?_, fun _ _ => integrableOn_zero⟩
  · -- the plus part away from `z = 1`
    have hb : ∀ p : ℂ, 1 ≤ p.re →
        IntervalIntegrable (DR.betaGen p 1 0 (-1) ε) volume 0 (1 - δ) := fun p hp =>
      DR.betaGen_intervalIntegrable_left (by simp [DR.affExp]; linarith)
        (by linarith [hδ.2]) (by linarith [hδ.1])
    have hsum : IntervalIntegrable (fun z => realPref μ Q2 ε *
        (realCoef ε 0 * DR.betaGen 1 1 0 (-1) ε z +
          (realCoef ε 1 * DR.betaGen 2 1 0 (-1) ε z +
            realCoef ε 2 * DR.betaGen 3 1 0 (-1) ε z))) volume 0 (1 - δ) :=
      (((hb 1 (by simp)).const_mul _).add
        (((hb 2 (by norm_num)).const_mul _).add ((hb 3 (by norm_num)).const_mul _))).const_mul _
    refine (hsum.congr_uIoo fun z hz => ?_).1
    rw [uIoo_of_le (by linarith [hδ.2])] at hz
    exact (realC2_eq hQ h0 h1 ⟨hz.1, by linarith [hz.2, hδ.1]⟩).symm
  · -- the weighted plus part on `(0, 1]`
    have hb : ∀ p : ℂ, 1 ≤ p.re → IntervalIntegrable (DR.betaGen p 1 1 (-1) ε) volume 0 1 :=
      fun p hp => betaIntegral_convergent (u := DR.affExp p 1 ε) (v := DR.affExp 1 (-1) ε)
        (by simp [DR.affExp]; linarith) (by simp [DR.affExp]; linarith)
    have hsum : IntervalIntegrable (fun z => realPref μ Q2 ε *
        (realCoef ε 0 * DR.betaGen 1 1 1 (-1) ε z +
          (realCoef ε 1 * DR.betaGen 2 1 1 (-1) ε z +
            realCoef ε 2 * DR.betaGen 3 1 1 (-1) ε z))) volume 0 1 :=
      (((hb 1 (by simp)).const_mul _).add
        (((hb 2 (by norm_num)).const_mul _).add ((hb 3 (by norm_num)).const_mul _))).const_mul _
    refine (hsum.congr_uIoo fun z hz => ?_).1
    rw [uIoo_of_le zero_le_one] at hz
    simp only [realC2Coeff]
    rw [realC2_eq hQ h0 h1 hz, ← one_sub_mul_betaGen 1 ε hz, ← one_sub_mul_betaGen 2 ε hz,
      ← one_sub_mul_betaGen 3 ε hz]
    ring

/-- **[G.37.R17] Quark-number sum rule at one loop: real `δ` coefficient = −2 F_V.** For `Q² > 0`
and `0 < ‖ε‖ < 1/2`, the `δ(1 − z)` coefficient of real emission ([G.37.R13], the `ε`-continued
`∫₀¹ C₂ dz`) cancels exactly the virtual `2F_V` of the one-loop vertex ([G.37.V7]):
`realC2Delta + 2 F_V = 0`, for every `ε` in the range, not only as `ε → 0`. So the first moment
`∫₀¹ dz` of the bare one-loop partonic `F₂/z` of a quark (real `+` Born × `2F_V`) vanishes in
`d` dimensions (conservation of the vector current), and the bare one-loop coefficient
`⟨realC2Delta + 2F_V, C₂, 0⟩` is the pure plus distribution `⟨0, C₂, 0⟩`. This checks the relative
normalization of the real (`realPref`, phase space with `S_ε`) and virtual (`(4π)^ε Γ(1−ε)²`)
pieces in Lean, independently of the oracles; it is consistent with the textbook `N = 1` moment
`C⁽¹⁾_{2,q}(1) = 0`. -/
theorem realC2Delta_add_two_vertexFormFactor (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1 / 2) :
    realC2Delta μ Q2 ε + 2 * PartonicV.vertexFormFactor radialDimReg μ Q2 ε = 0 := by
  have h1' : ‖ε‖ < 1 := by linarith
  have hre : ε.re < 1 / 2 := (re_le_norm ε).trans_lt h1
  have hre' : -(1 / 2) < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have e1 : (1 : ℂ) - ε ≠ 0 := hne _ (by simp; linarith)
  have e2 : (1 : ℂ) - 2 * ε ≠ 0 := hne _ (by simp; linarith)
  have e3 : (2 : ℂ) - 2 * ε ≠ 0 := hne _ (by simp; linarith)
  have e4 : (1 : ℂ) + ε ≠ 0 := hne _ (by simp; linarith)
  have e5 : (2 : ℂ) + ε ≠ 0 := hne _ (by simp; linarith)
  have hGm : Gamma (-ε) ≠ 0 :=
    SE.Gamma_ne_zero_of_norm_lt_one (neg_ne_zero.mpr h0) (by rw [norm_neg]; exact h1')
  have hG2 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGp : Gamma (1 + ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (4 * Real.pi : ℂ) ^ ε ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast (by positivity : (4 * Real.pi) ≠ 0)))
  have g1 : Gamma (1 - ε) = -ε * Gamma (-ε) := by
    rw [show (1 : ℂ) - ε = -ε + 1 by ring, Gamma_add_one _ (neg_ne_zero.mpr h0)]
  have g2 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by
    rw [show (2 : ℂ) - ε = (1 - ε) + 1 by ring, Gamma_add_one _ e1]
  have g3 : Gamma (2 - 2 * ε) = (1 - 2 * ε) * Gamma (1 - 2 * ε) := by
    rw [show (2 : ℂ) - 2 * ε = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ e2]
  have g4 : Gamma (3 - 2 * ε) = (2 - 2 * ε) * Gamma (2 - 2 * ε) := by
    rw [show (3 : ℂ) - 2 * ε = (2 - 2 * ε) + 1 by ring, Gamma_add_one _ e3]
  have g5 : Gamma (2 + ε) = (1 + ε) * Gamma (1 + ε) := by
    rw [show (2 : ℂ) + ε = (1 + ε) + 1 by ring, Gamma_add_one _ e4]
  have g6 : Gamma (3 + ε) = (2 + ε) * Gamma (2 + ε) := by
    rw [show (3 : ℂ) + ε = (2 + ε) + 1 by ring, Gamma_add_one _ e5]
  have G2 : Gamma 2 = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one 1 one_ne_zero, Gamma_one, mul_one]
  have G3 : Gamma 3 = 2 := by
    rw [show (3 : ℂ) = 2 + 1 by norm_num, Gamma_add_one 2 two_ne_zero, G2, mul_one]
  rw [realC2Delta_eq μ hQ h0 h1', PartonicV.vertexFormFactor_radialDimReg μ hQ h0 h1]
  simp only [realPref, realCoef, realB1, realB2, realB3, msbarFactor, FR.transverseDim]
  rw [g6, g5, g4, g3, g2, G2, G3, Gamma_one, g1]
  have e2' : (1 : ℂ) - ε * 2 ≠ 0 := by rwa [mul_comm]
  have hG2' : Gamma (1 - ε * 2) ≠ 0 := by rwa [mul_comm]
  rw [show (1 : ℂ) - 2 * ε = 1 - ε * 2 by ring]
  field_simp
  ring

end PartonicR

end DISFact
