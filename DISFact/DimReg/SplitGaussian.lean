/-
Copyright (c) 2026 DISFact contributors. All rights reserved.
-/
import DISFact.DimReg.SplitHardLoop
import DISFact.DimReg.SplitUVTerms

/-!
# Chapter 2 — Dimensional regularization: Gaussian generators are good (P0.G1)

Helpers for [P0.G1] `splitGood_gaussian` (#43, `OpenTasks.lean`). At fixed `v` the translated,
rescaled Gaussian is `e^{−c²‖v+q‖²} · e^{−(cρ)²}`. The radial profile `e^{−(cρ)²}` is radially
admissible (IR: Taylor polynomials; UV: no terms), and its radial continuation in dimension `x`
is `c^{−x} Γ(x/2)/2` for `Re x > 0`. So the transverse continuation is `A(s) e^{−c²‖v+q‖²}`
with `A` meromorphic, the ball piece is entire, the full integral converges everywhere, and
[P0.H0] `splitDR_of_ball_full` applies (also at `r = 0`).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

/-- **[P0.G1.h1] Gaussian radial profile** `ρ ↦ e^{−(cρ)²}`. -/
noncomputable def gaussRadial (c : ℝ) (ρ : ℝ) : ℂ := (Real.exp (-(c * ρ) ^ 2) : ℂ)

/-- **[P0.G1.h2] IR expansion terms of the Gaussian profile:**
`∑_{k<K} (−c²)^k/k! · ρ^{2k}` (its Taylor polynomial). -/
noncomputable def gaussIRTerms (c : ℝ) (K : ℕ) : List (ℂ × ℂ) :=
  (List.range K).map fun k => ((-(c : ℂ) ^ 2) ^ k / k.factorial, ((2 * k : ℕ) : ℂ))

/-- **[P0.G1.h3]** The Gaussian profile minus its IR power sum is the exponential remainder. -/
theorem gaussRadial_sub_powerSum (c : ℝ) (K : ℕ) (ρ : ℝ) :
    gaussRadial c ρ - powerSum (gaussIRTerms c K) ρ =
      exp (-((c : ℂ) * ρ) ^ 2) -
        ∑ m ∈ Finset.range K, (-((c : ℂ) * ρ) ^ 2) ^ m / m.factorial := by
  rw [gaussRadial, gaussIRTerms, powerSum_range]
  congr 1
  · push_cast; ring_nf
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [cpow_natCast]
    push_cast
    rw [mul_pow, ← neg_mul, mul_pow, pow_mul]
    ring

/-- **[P0.G1.h4] IR bound:** the Gaussian profile minus its `K`-term Taylor polynomial is
`O(ρ^{2K})` as `ρ → 0⁺`. -/
theorem gaussRadial_ir_bound (c : ℝ) {K : ℕ} (hK : 0 < K) :
    (fun ρ => gaussRadial c ρ - powerSum (gaussIRTerms c K) ρ) =O[𝓝[>] 0]
      fun ρ => ρ ^ ((2 * K : ℕ) : ℝ) := by
  have ht : Tendsto (fun ρ : ℝ => (c * ρ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => (c * ρ) ^ 2) (𝓝 0) (𝓝 ((c * 0) ^ 2)) :=
      (by fun_prop : Continuous fun ρ : ℝ => (c * ρ) ^ 2).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ρ in 𝓝[>] 0, (c * ρ) ^ 2 ≤ 1 := ht.eventually (ge_mem_nhds one_pos)
  refine IsBigO.of_bound ((c ^ 2) ^ K * ((K.succ : ℝ) * (K.factorial * K : ℝ)⁻¹)) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with ρ hρ (hρ0 : 0 < ρ)
  rw [gaussRadial_sub_powerSum]
  have hz : ‖-((c : ℂ) * ρ) ^ 2‖ = (c * ρ) ^ 2 := by
    rw [norm_neg, norm_pow, ← ofReal_mul, norm_real, Real.norm_eq_abs, sq_abs]
  have hb := Complex.exp_bound (x := -((c : ℂ) * ρ) ^ 2) (by rw [hz]; exact hρ) hK
  rw [hz] at hb
  refine hb.trans (le_of_eq ?_)
  rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  ring

/-- **[P0.G1.h5] UV bound:** the Gaussian profile is `O(ρ^{−N})` as `ρ → ∞`, for every `N`. -/
theorem gaussRadial_uv_bound {c : ℝ} (hc : 0 < c) (N : ℝ) :
    (fun ρ => gaussRadial c ρ - powerSum [] ρ) =O[atTop] fun ρ => ρ ^ (-N) := by
  have h1 := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := c ^ 2) (by positivity) N
  have h2 : (fun x : ℝ => Real.exp (-(1 / 2) * x)) =O[atTop] fun _ => (1 : ℝ) := by
    refine Tendsto.isBigO_one ℝ (c := (0 : ℝ)) ?_
    have : Tendsto (fun x : ℝ => (1 / 2) * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp this).congr fun x => ?_
    simp only [Function.comp_apply, neg_mul]
  have h4 := (isBigO_refl (fun ρ : ℝ => ρ ^ (-N)) atTop).mul (h1.isBigO.trans h2)
  simp only [mul_one] at h4
  refine isBigO_norm_left.mp (h4.congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [powerSum_nil, sub_zero, gaussRadial, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← mul_assoc, ← Real.rpow_add hρ, neg_add_cancel,
    Real.rpow_zero, one_mul]
  ring_nf

/-- **[P0.G1.h6] The Gaussian profile is radially admissible.** -/
noncomputable def gaussAdmissible {c : ℝ} (hc : 0 < c) : RadialAdmissible (gaussRadial c) where
  cont := (by unfold gaussRadial; fun_prop : Continuous (gaussRadial c)).continuousOn
  ir N := ⟨gaussIRTerms c (N + 1), ((2 * (N + 1) : ℕ) : ℝ), gaussRadial_ir_bound c N.succ_pos⟩
  ir_order N := by push_cast; linarith
  uv N := ⟨[], N, gaussRadial_uv_bound hc N⟩
  uv_order _ := le_rfl

end DISFact.DR
