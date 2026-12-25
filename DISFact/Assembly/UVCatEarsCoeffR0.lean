import DISFact.DimReg.UVSubtraction

/-!
# [R.15a.3.E.h2l13] `r = 0` light-front UV coefficient of the one-loop quark self-energy (`ξ = 1`)

Decision-independent support for E.h2 (B67, "E.h2 h2l12/h2l13: `r = 0` coefficient").
The input [GE.E30a] `uvBarInput` evaluates the UV subgraph at `r = 0`: the loop's 4-dimensional
transverse momentum is set to `0` and `l_T` lives only in the regulated part (`l_reg² = −t`), so the
line denominators carry no cross term `κ · l_T` with the subgraph's external transverse momentum
`κ`. For the self-energy (numerator `γ^a X̸ γ_a = −(d−2) X̸`, `X = p − l`, full off-shell numerator,
`l⁻` by the lone gluon pole at `0 < l⁺ < p⁺`, `2πi` and couplings stripped as in
`scripts/phaseT_selfenergy.py`) the `l_T`-dependent part of the integrand at fixed `l⁺` is
`−(d−2) J(t) · X̸_on`, with
`J(t) = 1/(2p⁺t + b)`, `b = 4l⁺x⁺(κ²/(2x⁺) − p⁻)`, `x⁺ = p⁺ − l⁺`, and
`X̸_on = x⁺ γ⁻ + (κ² + t)/(2x⁺) γ⁺ − κ̸_T` (the odd `l̸_reg` term drops by CDR).

This file proves the scalar large-`t` coefficients ([G.35s.d5], [G.35s.d6]) of the three Dirac
components and their `l⁺`-integrals, and assembles the result over an abstract ℂ-module (the Dirac
letters `γ⁻, γ⁺, κ̸_T` are vectors `gm, gp, kT`, so the outer chain can be any linear map):
`∫₀^{p⁺} A₀ dl⁺ = −(d−2)/4 · (p⁺γ⁻ + p⁻γ⁺ − κ̸_T) − (d−2)/4 · ((κ²/p⁺)γ⁺ − κ̸_T)`.
The first term is the covariant `−½ p̸` (at `d = 4`) of `scripts/phaseT_selfenergy.py`; the second is
the `r = 0` defect, which vanishes at `κ = 0` but not at `κ ≠ 0` (checked numerically in
`scripts/b67_r0_check.py`).
-/

namespace DISFact

namespace CatEarsR0Coeff

open Filter Topology

/-- **[R.15a.3.E.h2l13a]** `b/t → 0` as `t → ∞`. -/
theorem tendsto_const_div_atTop_zero (b : ℝ) : Tendsto (fun t : ℝ => b / t) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

/-- **[R.15a.3.E.h2l13b] Degree-0 term of a linear ratio:** `(αt + β)/(at + b) → α/a`. -/
theorem tendsto_ratLin (α β a b : ℝ) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => (α * t + β) / (a * t + b)) atTop (𝓝 (α / a)) := by
  have h : Tendsto (fun t : ℝ => (α + β / t) / (a + b / t)) atTop (𝓝 ((α + 0) / (a + 0))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_zero β)).div
      (tendsto_const_nhds.add (tendsto_const_div_atTop_zero b)) (by simpa using ha)
  simp only [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : t ≠ 0 := ht.ne'
  rw [← mul_div_mul_right _ _ ht']
  congr 1 <;> field_simp

/-- **[R.15a.3.E.h2l13c] `t⁻¹` term of a linear ratio:**
`t · ((αt + β)/(at + b) − α/a) → (βa − αb)/a²`. -/
theorem tendsto_mul_ratLin_sub (α β a b : ℝ) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => t * ((α * t + β) / (a * t + b) - α / a)) atTop
      (𝓝 ((β * a - α * b) / a ^ 2)) := by
  have hden : Tendsto (fun t : ℝ => a + b / t) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_zero b)
  have h : Tendsto (fun t : ℝ => (β * a - α * b) / (a * (a + b / t))) atTop
      (𝓝 ((β * a - α * b) / (a * a))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hden) (mul_ne_zero ha ha)
  rw [show a * a = a ^ 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hden.eventually_ne ha] with t ht hne
  have ht' : t ≠ 0 := ht.ne'
  have hlin : a * t + b ≠ 0 := by
    have : a * t + b = t * (a + b / t) := by field_simp
    rw [this]; exact mul_ne_zero ht' hne
  have e1 : a + b / t = (a * t + b) / t := by field_simp
  rw [e1]
  field_simp
  ring

/-- **[R.15a.3.E.h2l13d]** `uvLead` [G.35s.d5] of a real linear ratio. -/
theorem uvLead_ratLin (α β a b : ℝ) (ha : a ≠ 0) :
    uvLead (fun t : ℝ => (((α * t + β) / (a * t + b) : ℝ) : ℂ)) = ((α / a : ℝ) : ℂ) :=
  ((Complex.continuous_ofReal.tendsto _).comp (tendsto_ratLin α β a b ha)).limUnder_eq

/-- **[R.15a.3.E.h2l13e]** `uvLogCoeff` [G.35s.d6] of a real linear ratio. -/
theorem uvLogCoeff_ratLin (α β a b : ℝ) (ha : a ≠ 0) :
    uvLogCoeff (fun t : ℝ => (((α * t + β) / (a * t + b) : ℝ) : ℂ)) =
      (((β * a - α * b) / a ^ 2 : ℝ) : ℂ) := by
  unfold uvLogCoeff
  rw [uvLead_ratLin α β a b ha]
  refine Tendsto.limUnder_eq ?_
  refine ((Complex.continuous_ofReal.tendsto _).comp (tendsto_mul_ratLin_sub α β a b ha)).congr
    fun t => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- **[R.15a.3.E.h2l13f]** The constant `b = 4l⁺x⁺(κ²/(2x⁺) − p⁻)` of the `r = 0` self-energy
denominator `2p⁺t + b` (`κ2 = κ²`, `x⁺ = p⁺ − l⁺`). -/
noncomputable def seDenConst (pp pm κ2 lp : ℝ) : ℝ := 4 * lp * (pp - lp) * (κ2 / (2 * (pp - lp)) - pm)

/-- **[R.15a.3.E.h2l13g] `γ⁻` component** of `J(t) X̸_on` at `r = 0`: `x⁺/(2p⁺t + b)`. -/
noncomputable def seMinusComp (pp pm κ2 lp : ℝ) (t : ℝ) : ℂ :=
  (((0 * t + (pp - lp)) / (2 * pp * t + seDenConst pp pm κ2 lp) : ℝ) : ℂ)

/-- **[R.15a.3.E.h2l13h] `γ⁺` component** of `J(t) X̸_on` at `r = 0`:
`((κ² + t)/(2x⁺))/(2p⁺t + b)`. -/
noncomputable def sePlusComp (pp pm κ2 lp : ℝ) (t : ℝ) : ℂ :=
  (((1 / (2 * (pp - lp)) * t + κ2 / (2 * (pp - lp))) / (2 * pp * t + seDenConst pp pm κ2 lp) : ℝ) : ℂ)

/-- **[R.15a.3.E.h2l13i] `κ̸_T` component** (up to the sign of `X̸_on`) of `J(t) X̸_on` at `r = 0`:
`1/(2p⁺t + b)`. -/
noncomputable def seTransComp (pp pm κ2 lp : ℝ) (t : ℝ) : ℂ :=
  (((0 * t + 1) / (2 * pp * t + seDenConst pp pm κ2 lp) : ℝ) : ℂ)

/-- **[R.15a.3.E.h2l13j]** `t⁻¹` coefficient of the `γ⁻` component: `x⁺/(2p⁺)`. -/
theorem uvLogCoeff_seMinusComp (pp pm κ2 lp : ℝ) (hp : pp ≠ 0) :
    uvLogCoeff (seMinusComp pp pm κ2 lp) = (((pp - lp) / (2 * pp) : ℝ) : ℂ) := by
  unfold seMinusComp
  rw [uvLogCoeff_ratLin _ _ _ _ (mul_ne_zero two_ne_zero hp)]
  congr 1
  field_simp
  ring

/-- **[R.15a.3.E.h2l13k]** `t⁻¹` coefficient of the `γ⁺` component: `(κ² + 2l⁺p⁻)/(4p⁺²)`
(needs `x⁺ ≠ 0`). -/
theorem uvLogCoeff_sePlusComp (pp pm κ2 lp : ℝ) (hp : pp ≠ 0) (hx : pp - lp ≠ 0) :
    uvLogCoeff (sePlusComp pp pm κ2 lp) = (((κ2 + 2 * lp * pm) / (4 * pp ^ 2) : ℝ) : ℂ) := by
  unfold sePlusComp
  rw [uvLogCoeff_ratLin _ _ _ _ (mul_ne_zero two_ne_zero hp)]
  congr 1
  unfold seDenConst
  field_simp
  ring

/-- **[R.15a.3.E.h2l13l]** `t⁻¹` coefficient of the `κ̸_T` component: `1/(2p⁺)`. -/
theorem uvLogCoeff_seTransComp (pp pm κ2 lp : ℝ) (hp : pp ≠ 0) :
    uvLogCoeff (seTransComp pp pm κ2 lp) = ((1 / (2 * pp) : ℝ) : ℂ) := by
  unfold seTransComp
  rw [uvLogCoeff_ratLin _ _ _ _ (mul_ne_zero two_ne_zero hp)]
  congr 1
  field_simp
  ring

/-- **[R.15a.3.E.h2l13m]** `∫₀^{p⁺} x⁺/(2p⁺) dl⁺ = p⁺/4`. -/
theorem integral_minusCoeff (pp : ℝ) (hp : pp ≠ 0) :
    ∫ lp in (0 : ℝ)..pp, (pp - lp) / (2 * pp) = pp / 4 := by
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  field_simp
  ring

/-- **[R.15a.3.E.h2l13n]** `∫₀^{p⁺} (κ² + 2l⁺p⁻)/(4p⁺²) dl⁺ = κ²/(4p⁺) + p⁻/4`. -/
theorem integral_plusCoeff (pp pm κ2 : ℝ) (hp : pp ≠ 0) :
    ∫ lp in (0 : ℝ)..pp, (κ2 + 2 * lp * pm) / (4 * pp ^ 2) = κ2 / (4 * pp) + pm / 4 := by
  have hi : IntervalIntegrable (fun lp : ℝ => 2 * lp * pm) MeasureTheory.volume 0 pp :=
    (continuous_const.mul continuous_id |>.mul continuous_const).intervalIntegrable _ _
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
  field_simp
  rw [intervalIntegral.integral_const_mul, integral_id]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- **[R.15a.3.E.h2l13o]** `∫₀^{p⁺} 1/(2p⁺) dl⁺ = 1/2`. -/
theorem integral_transCoeff (pp : ℝ) (hp : pp ≠ 0) :
    ∫ _lp in (0 : ℝ)..pp, 1 / (2 * pp) = 1 / 2 := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

section Assemble

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **[R.15a.3.E.h2l13p] `r = 0` self-energy UV coefficient at fixed `l⁺`** (`ξ = 1`), over an
abstract ℂ-module of Dirac letters (`gm = γ⁻`, `gp = γ⁺`, `kT = κ̸_T`):
`A₀(l⁺) = −(d−2) (x⁺/(2p⁺) γ⁻ + (κ² + 2l⁺p⁻)/(4p⁺²) γ⁺ − 1/(2p⁺) κ̸_T)`, the `uvLogCoeff` of
`−(d−2) J X̸_on` component by component ([h2l13j]–[h2l13l]). -/
noncomputable def seCoeffR0 (d : ℂ) (pp pm κ2 lp : ℝ) (gm gp kT : M) : M :=
  (-(d - 2)) • (uvLogCoeff (seMinusComp pp pm κ2 lp) • gm + uvLogCoeff (sePlusComp pp pm κ2 lp) • gp -
    uvLogCoeff (seTransComp pp pm κ2 lp) • kT)

/-- **[R.15a.3.E.h2l13q]** Closed form of [h2l13p] (any `l⁺ ≠ p⁺`, `p⁺ ≠ 0`). -/
theorem seCoeffR0_eq (d : ℂ) (pp pm κ2 lp : ℝ) (gm gp kT : M) (hp : pp ≠ 0) (hx : pp - lp ≠ 0) :
    seCoeffR0 d pp pm κ2 lp gm gp kT =
      (-(d - 2)) • ((((pp - lp) / (2 * pp) : ℝ) : ℂ) • gm +
        (((κ2 + 2 * lp * pm) / (4 * pp ^ 2) : ℝ) : ℂ) • gp - ((1 / (2 * pp) : ℝ) : ℂ) • kT) := by
  rw [seCoeffR0, uvLogCoeff_seMinusComp pp pm κ2 lp hp, uvLogCoeff_sePlusComp pp pm κ2 lp hp hx,
    uvLogCoeff_seTransComp pp pm κ2 lp hp]

/-- **[R.15a.3.E.h2l13] `l⁺`-integrated `r = 0` self-energy UV coefficient** (`ξ = 1`): integrating
the scalar coefficients of [h2l13q] over `0 < l⁺ < p⁺` ([h2l13m]–[h2l13o]) gives
`−(d−2)/4 · p̸ + δ`, `p̸ = p⁺γ⁻ + p⁻γ⁺ − κ̸_T`, with the `r = 0` defect
`δ = −(d−2)/4 · ((κ²/p⁺)γ⁺ − κ̸_T)`. At `d = 4` the first term is the covariant `−½p̸`
(`scripts/phaseT_selfenergy.py`); `δ ≠ 0` for `κ ≠ 0` (B67). -/
theorem seCoeffR0_integrated (d : ℂ) (pp pm κ2 : ℝ) (gm gp kT : M) (hp : pp ≠ 0) :
    (-(d - 2)) • (((∫ lp in (0 : ℝ)..pp, (pp - lp) / (2 * pp) : ℝ) : ℂ) • gm +
        ((∫ lp in (0 : ℝ)..pp, (κ2 + 2 * lp * pm) / (4 * pp ^ 2) : ℝ) : ℂ) • gp -
        ((∫ _lp in (0 : ℝ)..pp, 1 / (2 * pp) : ℝ) : ℂ) • kT) =
      (-(d - 2) / 4) • (((pp : ℝ) : ℂ) • gm + ((pm : ℝ) : ℂ) • gp - kT) +
      (-(d - 2) / 4) • (((κ2 / pp : ℝ) : ℂ) • gp - kT) := by
  rw [integral_minusCoeff pp hp, integral_plusCoeff pp pm κ2 hp, integral_transCoeff pp hp]
  have e1 : (((κ2 / (4 * pp) + pm / 4 : ℝ)) : ℂ) = (1 / 4 : ℂ) * ((κ2 / pp : ℝ) : ℂ) + (1 / 4 : ℂ) * pm :=
    by push_cast; ring
  have e2 : (((pp / 4 : ℝ)) : ℂ) = (1 / 4 : ℂ) * pp :=
    by push_cast; ring
  have e3 : (((1 / 2 : ℝ)) : ℂ) = (1 / 4 : ℂ) * 2 :=
    by push_cast; ring
  rw [e1, e2, e3]
  simp only [smul_add, smul_sub, mul_smul, add_smul, two_smul, div_eq_mul_one_div (-(d - 2)) 4]
  module

end Assemble

end CatEarsR0Coeff

end DISFact
