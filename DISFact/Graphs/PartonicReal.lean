import DISFact.Graphs.PartonicVertex

/-!
# Chapter 3 — Phase-C library: real emission `γ*q → qg`, the `y` integral (G.37, check)

Phase C, quark target `p = (p⁺, 0, 0_T)`, `q⁺ = −z p⁺`, `K = p + q`, `ŝ = K² = Q²(1 − z)/z`.
The gluon `l` has `l⁺ = y K⁺`; the two cut deltas put `|l_T|² = ŝ y(1 − y)` (E2(a) sphere), and
the phase space is `(2π)^{2−d} π^{1−ε}/(2Γ(1−ε)) ∫₀¹ dy (ŝ y(1 − y))^{−ε}`.

The `−g_{μν}`-projected squared matrix element (`d`-dimensional traces, `−g` gluon polarization
sum; `t = (p − l)² = −Q²(1 − y)/z`), as computed by the oracle `scripts/oracle/real_qg.py`, is
`L_g = 8 N(y, z)/((1 − y)(1 − z))` with
`N = (ε − 1)(ε y² − 2ε yz + ε z² − y² − 2yz + 2y − z² + 2z − 2)`. This file proves that its
`ε`-continued `y` integral against `(y(1 − y))^{−ε}` is a sum of three Beta functions
([G.37.R2]): the collinear pole sits in `B(1 − ε, −ε)`.
-/

namespace DISFact

open Complex Filter Topology MeasureTheory Set

namespace PartonicR

/-- **[G.37.R0]** The numerator `N(y, z)` of the `−g`-projected `γ*q → qg` matrix element. -/
noncomputable def realNum (ε z y : ℂ) : ℂ :=
  (ε - 1) * (ε * y ^ 2 - 2 * ε * y * z + ε * z ^ 2 - y ^ 2 - 2 * y * z + 2 * y - z ^ 2 + 2 * z - 2)

/-- **[G.37.R1] The `y`-integrand of real emission** at fixed `z`, `−g` projection:
`8 N(y, z)/((1 − y)(1 − z)) · (y(1 − y))^{−ε}`. -/
noncomputable def realYIntegrand (z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  8 * realNum ε z y / ((1 - (y : ℂ)) * (1 - (z : ℂ))) * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε)

/-- **[G.37.R2] The `y` integral of real emission: Beta functions.** For `z ≠ 1` and
`0 < ‖ε‖ < 1`:
`∫₀¹ dy realYIntegrand = 8/(1 − z) [N(1, z) B(1 − ε, −ε) + (2z − 1)(ε² − 1) B(1 − ε, 1 − ε)
  − (ε − 1)² B(2 − ε, 1 − ε)]` (`ε`-continued). -/
theorem endpointDR_realYIntegrand {z : ℝ} (hz : z ≠ 1) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    DR.endpointDR (realYIntegrand z) 1 ε =
      8 / (1 - (z : ℂ)) *
        (realNum ε z 1 * (Gamma (1 - ε) * Gamma (-ε) / Gamma (1 - 2 * ε)) +
          (2 * z - 1) * (ε ^ 2 - 1) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)) +
          (-(ε - 1) ^ 2) * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε))) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hz' : (1 - (z : ℂ)) ≠ 0 := by
    intro h; apply hz; exact_mod_cast (sub_eq_zero.mp h).symm
  set c : ℂ := 8 / (1 - (z : ℂ))
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hdom1 : ε ∈ DR.betaGenDomain 1 (-1) 0 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom2 : ε ∈ DR.betaGenDomain 1 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom3 : ε ∈ DR.betaGenDomain 2 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hq0 : DR.affExp 0 (-1) ε ≠ 0 := by simp [DR.affExp, h0]
  have hp1 : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hp2 : DR.affExp 2 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW1 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 0 (-1) ε').re :=
    ⟨-1 / 2, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW2 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW3 : ∃ ε', 0 < (DR.affExp 2 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  set b1 := DR.betaGen 1 (-1) 0 (-1) ε
  set b2 := DR.betaGen 1 (-1) 1 (-1) ε
  set b3 := DR.betaGen 2 (-1) 1 (-1) ε
  set k1 : ℂ := c * realNum ε z 1
  set k2 : ℂ := c * ((2 * z - 1) * (ε ^ 2 - 1))
  set k3 : ℂ := c * (-(ε - 1) ^ 2)
  have hEq : EqOn (realYIntegrand z ε) (fun y => k1 * b1 y + (k2 * b2 y + k3 * b3 y))
      (Ioo 0 1) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have h1yne : (1 - (y : ℂ)) ≠ 0 := by
      rw [show (1 - (y : ℂ)) = ((1 - y : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast h1y.ne'
    simp only [realYIntegrand, b1, b2, b3, k1, k2, k3, c, DR.betaGen, DR.affExp]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hy0.le h1y.le,
      show ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) by push_cast; ring]
    rw [show (1 : ℂ) + -1 * ε - 1 = -ε by ring, show (0 : ℂ) + -1 * ε - 1 = -ε + -1 by ring,
      show (2 : ℂ) + -1 * ε - 1 = -ε + 1 by ring, cpow_add _ _ h1yne, cpow_add _ _ hyne,
      cpow_neg_one, cpow_one]
    simp only [realNum]
    field_simp
    ring
  have D1 := (DR.betaGenData 1 (-1) 0 (-1) hdom1).smul k1
  have D2 := (DR.betaGenData 1 (-1) 1 (-1) hdom2).smul k2
  have D3 := (DR.betaGenData 2 (-1) 1 (-1) hdom3).smul k3
  rw [DR.endpointDR, DR.endpointRegAny_congr hEq, DR.endpointRegAny_add D1 (D2.add D3),
    DR.endpointRegAny_add D2 D3,
    DR.endpointRegAny_smul_betaGen hW1 hdom1 hp1 hq0 k1 (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW2 hdom2 hp1 hp1 k2 (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW3 hdom3 hp2 hp1 k3 (fun _ _ => rfl)]
  simp only [DR.affExp, k1, k2, k3, c]
  ring_nf
/-- **[G.37.R3] The `y`-integrand of real emission, `p_μp_ν` projection** (oracle
`scripts/oracle/real_qg.py`): `L_pp = −4y(ε − 1)/z`, times `(y(1 − y))^{−ε}`. It gives `F_L`. -/
noncomputable def realYIntegrandPP (z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  -4 * (y : ℂ) * (ε - 1) / (z : ℂ) * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε)

/-- **[G.37.R4] Its `y` integral:** `−4(ε − 1)/z · B(2 − ε, 1 − ε)` for `‖ε‖ < 1`. No pole: `F_L`
is finite at one loop. -/
theorem endpointDR_realYIntegrandPP (z : ℝ) {ε : ℂ} (h1 : ‖ε‖ < 1) :
    DR.endpointDR (realYIntegrandPP z) 1 ε =
      -4 * (ε - 1) / (z : ℂ) * (Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε)) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hdom : ε ∈ DR.betaGenDomain 2 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hp1 : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hp2 : DR.affExp 2 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW : ∃ ε', 0 < (DR.affExp 2 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  rw [DR.endpointDR, DR.endpointRegAny_smul_betaGen hW hdom hp2 hp1 (-4 * (ε - 1) / (z : ℂ))
    (fun y hy => ?_)]
  · simp only [DR.affExp]; ring_nf
  · have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    simp only [realYIntegrandPP, DR.betaGen, DR.affExp]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hy0.le h1y.le,
      show ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) by push_cast; ring,
      show (2 : ℂ) + -1 * ε - 1 = -ε + 1 by ring, show (1 : ℂ) + -1 * ε - 1 = -ε by ring,
      cpow_add _ _ hyne, cpow_one]
    ring

/-- **[G.37.G1] The `y`-integrand of `γ*g → qq̄`, `−g` projection** (oracle
`scripts/oracle/real_gq.py`, quark `l` with `l⁺ = yK⁺`, CDR gluon polarization sum `−g`):
`L_g = 8(ε − 1)(2y² − 2y + 2z² − 2z + 1 − ε)/(y(y − 1))`, times `(y(1 − y))^{−ε}`. -/
noncomputable def gluonYIntegrand (z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  8 * (ε - 1) * (2 * (y : ℂ) ^ 2 - 2 * y + 2 * (z : ℂ) ^ 2 - 2 * z + 1 - ε) /
    ((y : ℂ) * ((y : ℂ) - 1)) * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε)

/-- **[G.37.G2] Its `y` integral:** for `0 < ‖ε‖ < 1`,
`−8(ε − 1) [(1 − ε − 2z(1 − z)) B(−ε, −ε) − 2 B(1 − ε, 1 − ε)]` (`ε`-continued). Both collinear
poles (quark and antiquark parallel to the gluon) sit in `B(−ε, −ε)`. -/
theorem endpointDR_gluonYIntegrand (z : ℝ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    DR.endpointDR (gluonYIntegrand z) 1 ε =
      -8 * (ε - 1) * ((1 - ε - 2 * z * (1 - z)) * (Gamma (-ε) * Gamma (-ε) / Gamma (-ε + -ε)) -
        2 * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (1 - ε + (1 - ε)))) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hdom1 : ε ∈ DR.betaGenDomain 0 (-1) 0 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom2 : ε ∈ DR.betaGenDomain 1 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hp0 : DR.affExp 0 (-1) ε ≠ 0 := by simp [DR.affExp, h0]
  have hp1 : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW1 : ∃ ε', 0 < (DR.affExp 0 (-1) ε').re ∧ 0 < (DR.affExp 0 (-1) ε').re :=
    ⟨-1 / 2, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW2 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  set b1 := DR.betaGen 0 (-1) 0 (-1) ε
  set b2 := DR.betaGen 1 (-1) 1 (-1) ε
  set k1 : ℂ := -8 * (ε - 1) * (1 - ε - 2 * z * (1 - z))
  set k2 : ℂ := -8 * (ε - 1) * (-2)
  have hEq : EqOn (gluonYIntegrand z ε) (fun y => k1 * b1 y + k2 * b2 y) (Ioo 0 1) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hyne : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
    have h1yne : (1 - (y : ℂ)) ≠ 0 := by
      rw [show (1 - (y : ℂ)) = ((1 - y : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast h1y.ne'
    have hy1ne : ((y : ℂ) - 1) ≠ 0 := by
      intro h; apply h1yne; linear_combination -h
    simp only [gluonYIntegrand, b1, b2, k1, k2, DR.betaGen, DR.affExp]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hy0.le h1y.le,
      show ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) by push_cast; ring]
    rw [show (0 : ℂ) + -1 * ε - 1 = -ε + -1 by ring, show (1 : ℂ) + -1 * ε - 1 = -ε by ring,
      cpow_add _ _ h1yne, cpow_add _ _ hyne, cpow_neg_one, cpow_neg_one]
    field_simp
    ring
  have D1 := (DR.betaGenData 0 (-1) 0 (-1) hdom1).smul k1
  have D2 := (DR.betaGenData 1 (-1) 1 (-1) hdom2).smul k2
  rw [DR.endpointDR, DR.endpointRegAny_congr hEq, DR.endpointRegAny_add D1 D2,
    DR.endpointRegAny_smul_betaGen hW1 hdom1 hp0 hp0 k1 (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW2 hdom2 hp1 hp1 k2 (fun _ _ => rfl)]
  simp only [DR.affExp, k1, k2]
  ring_nf

/-- **[G.37.G3] The `y`-integrand of `γ*g → qq̄`, `p_μp_ν` projection** (oracle
`scripts/oracle/real_gq.py`): `L_pp = 8(1 − z)/z`, independent of `y`, times `(y(1 − y))^{−ε}`. -/
noncomputable def gluonYIntegrandPP (z : ℝ) (ε : ℂ) (y : ℝ) : ℂ :=
  8 * (1 - (z : ℂ)) / (z : ℂ) * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε)

/-- **[G.37.G4] Its `y` integral:** `8(1 − z)/z · B(1 − ε, 1 − ε)` for `‖ε‖ < 1` (finite). -/
theorem endpointDR_gluonYIntegrandPP (z : ℝ) {ε : ℂ} (h1 : ‖ε‖ < 1) :
    DR.endpointDR (gluonYIntegrandPP z) 1 ε =
      8 * (1 - (z : ℂ)) / (z : ℂ) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (1 - ε + (1 - ε))) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hdom : ε ∈ DR.betaGenDomain 1 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hp1 : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  rw [DR.endpointDR, DR.endpointRegAny_smul_betaGen hW hdom hp1 hp1 (8 * (1 - (z : ℂ)) / (z : ℂ))
    (fun y hy => ?_)]
  · simp only [DR.affExp]; ring_nf
  · have hy0 : 0 < y := hy.1
    have h1y : 0 < 1 - y := by linarith [hy.2]
    simp only [gluonYIntegrandPP, DR.betaGen, DR.affExp]
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hy0.le h1y.le,
      show ((1 - y : ℝ) : ℂ) = 1 - (y : ℂ) by push_cast; ring,
      show (1 : ℂ) + -1 * ε - 1 = -ε by ring]

end PartonicR

end DISFact
