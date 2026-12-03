import DISFact.Graphs.SelfEnergy
import DISFact.DimReg.EndpointBetaGen

/-!
# Chapter 3 — Phase-C library: the one-loop quark vertex in light-front form (G.37, check)

Phase C (`NOTES/design-dimreg-dis-class.md` §0): on-shell massless collinear quark
`k = (k⁺, 0, 0_T)`, struck quark `K = k + q = (0, q⁻, 0_T)` (the cut forces `z = 1`),
`2k⁺q⁻ = Q²`, Feynman gauge, `d = 4 − 2ε`, `d`-dimensional Dirac algebra (Q2, Q-M3).

Between on-shell massless spinors the one-loop vertex correction is `Λ^ρ = F_V γ^ρ`, with
`F_V = tr(K̸ Λ^ρ k̸ γ_ρ)/tr(K̸ γ^ρ k̸ γ_ρ)` and
`Λ^ρ = −i g₀² C_F ∫ dᵈl/(2π)ᵈ γ^μ(K̸ − l̸)γ^ρ(k̸ − l̸)γ_μ /
  ((l² + i0)((k − l)² + i0)((K − l)² + i0))`
(Q4 rules; the tree vertex `+i e Q γ^ρ` factored out). Light-front evaluation, order
`l⁻ → l_T → l⁺` (decision (a), 2026-12-02):
* `l⁻`: for `0 < l⁺ < k⁺` the `(k − l)²` pole is the only one in the upper half plane; closing
  there (the numerator is linear in `l⁻`, so the integrand decays like `|l⁻|^{−2}`) gives, per unit
  of the projected trace, `2πi k⁺ × [A/(l_T² + Δ) + B/(l_T²(l_T² + Δ))]` with `x = l⁺/k⁺`,
  `Δ = x(1 − x)Q²`, `A = −(1 − x + ε)`, `B = −Q²(1 − x)²` ([G.37.V2]);
* `l_T`: `D` in dimension `2 − 2ε` ([H.3]);
* `l⁺ = x k⁺`: the `ε`-continued endpoint integral over `(0, 1)`.

The algebra (trace, residue, partial fractions) is checked by the oracle
`scripts/oracle/vertex_lf.py` (exact `d`-dimensional traces), which also checks the result
against the textbook form factor `−C_F(2/ε² + 3/ε + 8 + O(ε))`. This file proves, for
`D = radialDimReg`, that the `x`-integral is a sum of Beta functions ([G.37.V4]) and gives the
exact closed form ([G.37.V5]). It is the target of the agreement lemma for `evalD` of G's general
expression on the vertex topology (option 1B, project lead 2026-12-03).
-/

namespace DISFact

open Complex Filter Topology MeasureTheory Set

namespace PartonicV

/-- **[G.37.V1a]** The massless × massive transverse integrand `(l²)^{−1}(l² + Δ)^{−1}` at
`r = 0`. -/
noncomputable def masslessMassive (Δ : ℝ) : DRIntegrand 0 :=
  fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-(1 : ℂ)) * (((ρ ^ 2 : ℝ) : ℂ) + (Δ : ℂ)) ^ (-(1 : ℂ))

/-- **[G.37.V1] Massless × massive transverse integral, pointwise.** For `Δ > 0` and every `s`
with `Γ(s/2 − 1) ≠ 0` and `Γ(2 − s/2) ≠ 0`:
`radialDimReg[(l²)^{−1}(l² + Δ)^{−1}](s) = π^{s/2} Γ(s/2 − 1)Γ(2 − s/2)/Γ(s/2) · Δ^{s/2 − 2}`. -/
theorem masslessMassive_apply {Δ : ℝ} (hΔ : 0 < Δ) {s : ℂ} (h1 : Gamma (s / 2 - 1) ≠ 0)
    (h2 : Gamma (2 - s / 2) ≠ 0) :
    radialDimReg.integral s 0 (masslessMassive Δ) =
      (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 - 1) * Gamma (2 - s / 2) / Gamma (s / 2) *
        (Δ : ℂ) ^ (s / 2 - 2) := by
  have hmD : (Δ : ℂ) ∈ DR.complexMassDomain ∧ (Δ : ℂ) ≠ 0 :=
    ⟨Or.inr ⟨by simp, by simp [hΔ.le]⟩, by exact_mod_cast hΔ.ne'⟩
  set G : DRIntegrand 0 := fun _ ρ => ((ρ ^ 2 : ℝ) : ℂ) ^ (-(1 : ℂ)) *
    ∏ i : Fin 1, ((ρ : ℂ) ^ 2 + (fun _ : Fin 1 => (Δ : ℂ)) i) ^ (-(fun _ : Fin 1 => (1 : ℂ)) i)
  have hcongr : EqOn (masslessMassive Δ 0) (G 0) (Ioi 0) := by
    intro ρ _
    simp [masslessMassive, G]
  rw [SE.radialDimReg_zero_congr_eq (g := G) hcongr]
  refine DR.eq_of_codiscrete_of_analyticAt (F := fun s => radialDimReg.integral s 0 G)
    (G := fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 - 1) * Gamma (2 - s / 2) /
      Gamma (s / 2) * (Δ : ℂ) ^ (s / 2 - 2)) (DR.meromorphicNFOn_radialDimReg 0 _) ?_ ?_
  · have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
    have hG1 : AnalyticAt ℂ (fun s : ℂ => Gamma (s / 2 - 1)) s :=
      DR.analyticAt_Gamma_comp (g := fun s : ℂ => s / 2 - 1) (by fun_prop) h1
    have hG2 : AnalyticAt ℂ (fun s : ℂ => Gamma (2 - s / 2)) s :=
      DR.analyticAt_Gamma_comp (g := fun s : ℂ => 2 - s / 2) (by fun_prop) h2
    have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s :=
      (differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)).analyticAt s
    have hD : AnalyticAt ℂ (fun s : ℂ => (Δ : ℂ) ^ (s / 2 - 2)) s :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hΔ)
    have e : (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 - 1) * Gamma (2 - s / 2) /
        Gamma (s / 2) * (Δ : ℂ) ^ (s / 2 - 2)) = fun s => (Real.pi : ℂ) ^ (s / 2) *
          Gamma (s / 2 - 1) * Gamma (2 - s / 2) * (Gamma (s / 2))⁻¹ * (Δ : ℂ) ^ (s / 2 - 2) := by
      funext s; rw [div_eq_mul_inv]
    rw [e]
    exact (((hpi.mul hG1).mul hG2).mul hinv).mul hD
  · filter_upwards [DR.radialDimReg_masslessC (n := 0) 1 (μ := fun _ : Fin 1 => (Δ : ℂ))
      (b := fun _ => 1) (fun _ => hmD) (fun _ => by simp)]
      with s hs
    rw [hs]
    have hF : DR.feynMassIntegralC (s - 2 * 1) (fun _ : Fin 1 => (Δ : ℂ)) (fun _ => 1) =
        (Δ : ℂ) ^ (s / 2 - 2) := by
      simp only [DR.feynMassIntegralC, DR.simplexMeasure, DR.feynWeight, DR.feynMassC]
      simp only [integral_dirac]
      simp
      ring_nf
    rw [hF]
    simp only [Gamma_one]
    ring_nf

/-- **[G.37.V2] Light-front `x`-integrand of the one-loop vertex** (after the `l⁻` residue,
transverse integral by `D`): with `Δ = x(1 − x)Q²`,
`−(1 − x + ε) D[(l² + Δ)^{−1}] − Q²(1 − x)² D[(l²)^{−1}(l² + Δ)^{−1}]`
(oracle `scripts/oracle/vertex_lf.py`). -/
noncomputable def vertexXIntegrand (D : DimReg) (Q2 : ℝ) (ε : ℂ) (x : ℝ) : ℂ :=
  -(1 - x + ε) * D.integral (FR.transverseDim ε) 0
      (DR.propagatorIntegrandC 0 0 ((x * (1 - x) * Q2 : ℝ) : ℂ) 1) -
    (Q2 : ℂ) * (1 - x) ^ 2 * D.integral (FR.transverseDim ε) 0 (masslessMassive (x * (1 - x) * Q2))

/-- **[G.37.V3] The vertex `x`-integrand with `radialDimReg`.** For `Q² > 0`, `0 < ‖ε‖ < 1`,
`x ∈ (0, 1)`: `π^{1−ε} Γ(ε) (Q²)^{−ε} x^{−1−ε}(1 − x)^{−ε} ((1 − x)² − εx)`, written as the sum of
the three Beta terms `x^{−ε−1}(1−x)^{−ε}`, `−(2 + ε) x^{−ε}(1−x)^{−ε}`, `x^{1−ε}(1−x)^{−ε}`. -/
theorem vertexXIntegrand_radialDimReg {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    vertexXIntegrand radialDimReg Q2 ε x =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (Q2 : ℂ) ^ (-ε) *
        ((x : ℂ) ^ (-ε - 1) * (1 - (x : ℂ)) ^ ((1 - ε) - 1) +
          (-(2 + ε)) * ((x : ℂ) ^ ((1 - ε) - 1) * (1 - (x : ℂ)) ^ ((1 - ε) - 1)) +
          (x : ℂ) ^ ((2 - ε) - 1) * (1 - (x : ℂ)) ^ ((1 - ε) - 1)) := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hΔ : 0 < x * (1 - x) * Q2 := by positivity
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hs : FR.transverseDim ε / 2 = 1 - ε := by simp [FR.transverseDim]; ring
  have hGe := SE.Gamma_ne_zero_of_norm_lt_one h0 h1
  have hGme : Gamma (-ε) ≠ 0 :=
    SE.Gamma_ne_zero_of_norm_lt_one (neg_ne_zero.mpr h0) (by rwa [norm_neg])
  have hG1 : Gamma (FR.transverseDim ε / 2) ≠ 0 := by
    rw [hs]; exact Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG2 : Gamma (1 - FR.transverseDim ε / 2) ≠ 0 := by
    rw [hs, show (1 : ℂ) - (1 - ε) = ε by ring]; exact hGe
  have hG3 : Gamma (FR.transverseDim ε / 2 - 1) ≠ 0 := by
    rw [hs, show (1 : ℂ) - ε - 1 = -ε by ring]; exact hGme
  have hG4 : Gamma (2 - FR.transverseDim ε / 2) ≠ 0 := by
    rw [hs, show (2 : ℂ) - (1 - ε) = 1 + ε by ring]
    have : ‖ε‖ < 1 := h1
    exact Gamma_ne_zero_of_re_pos (by
      have := neg_le_of_abs_le (abs_re_le_norm ε); simp; linarith)
  -- `Γ(−ε)Γ(1+ε)/Γ(1−ε) = −Γ(ε)`
  have hrel : Gamma (-ε) * Gamma (1 + ε) / Gamma (1 - ε) = -Gamma ε := by
    have e1 : Gamma (1 + ε) = ε * Gamma ε := by rw [add_comm, Gamma_add_one ε h0]
    have e2 : Gamma (1 - ε) = -ε * Gamma (-ε) := by
      rw [show (1 : ℂ) - ε = -ε + 1 by ring, Gamma_add_one (-ε) (neg_ne_zero.mpr h0)]
    rw [e1, e2]; field_simp
  rw [vertexXIntegrand, SE.tadpole_apply hΔ hG1 hG2, masslessMassive_apply hΔ hG3 hG4, hs,
    show (1 : ℂ) - (1 - ε) = ε by ring, show (1 : ℂ) - ε - 1 = -ε by ring,
    show (2 : ℂ) - (1 - ε) = 1 + ε by ring, show (1 : ℂ) - ε - 2 = -1 + -ε by ring]
  have hX : ((x * (1 - x) * Q2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  rw [cpow_add _ _ hX, cpow_neg_one]
  have hsplit : ((x * (1 - x) * Q2 : ℝ) : ℂ) ^ (-ε) =
      (x : ℂ) ^ (-ε) * (1 - (x : ℂ)) ^ (-ε) * (Q2 : ℂ) ^ (-ε) := by
    rw [ofReal_mul (x * (1 - x)) Q2, mul_cpow_ofReal_nonneg (by positivity) hQ.le,
      ofReal_mul x (1 - x), mul_cpow_ofReal_nonneg hx0.le h1x.le]
    push_cast; ring
  have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have h1xne : (1 - (x : ℂ)) ≠ 0 := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]; exact_mod_cast h1x.ne'
  rw [hsplit, show -ε - 1 = -ε + -1 by ring, cpow_add _ _ hxne, cpow_neg_one,
    show (2 : ℂ) - ε - 1 = -ε + 1 by ring, cpow_add _ _ hxne, cpow_one,
    mul_assoc ((Real.pi : ℂ) ^ (1 - ε)) (Gamma (-ε)), mul_div_assoc, hrel]
  have hQne : (Q2 : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  push_cast
  field_simp
  ring

/-- **[G.37.V4] The vertex `x`-integral with `radialDimReg`: Beta functions.** For `Q² > 0`,
`0 < ‖ε‖ < 1`, the `ε`-continued endpoint integral of [G.37.V2] over `x ∈ (0, 1)` is
`π^{1−ε}Γ(ε)(Q²)^{−ε} [B(−ε, 1−ε) − (2 + ε) B(1−ε, 1−ε) + B(2−ε, 1−ε)]`. -/
theorem endpointDR_vertexXIntegrand {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) :
    DR.endpointDR (vertexXIntegrand radialDimReg Q2) 1 ε =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (Q2 : ℂ) ^ (-ε) *
        (Gamma (-ε) * Gamma (1 - ε) / Gamma (1 - 2 * ε) -
          (2 + ε) * (Gamma (1 - ε) * Gamma (1 - ε) / Gamma (2 - 2 * ε)) +
          Gamma (2 - ε) * Gamma (1 - ε) / Gamma (3 - 2 * ε)) := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  set c : ℂ := (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (Q2 : ℂ) ^ (-ε)
  set b1 := DR.betaGen 0 (-1) 1 (-1) ε
  set b2 := DR.betaGen 1 (-1) 1 (-1) ε
  set b3 := DR.betaGen 2 (-1) 1 (-1) ε
  have hdom1 : ε ∈ DR.betaGenDomain 0 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom2 : ε ∈ DR.betaGenDomain 1 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom3 : ε ∈ DR.betaGenDomain 2 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hp1 : DR.affExp 0 (-1) ε ≠ 0 := by simp [DR.affExp, h0]
  have hq : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hp3 : DR.affExp 2 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW1 : ∃ ε', 0 < (DR.affExp 0 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨-1 / 2, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW2 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW3 : ∃ ε', 0 < (DR.affExp 2 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hEq : EqOn (vertexXIntegrand radialDimReg Q2 ε)
      (fun x => c * b1 x + ((c * -(2 + ε)) * b2 x + c * b3 x)) (Ioo 0 1) := by
    intro x hx
    rw [vertexXIntegrand_radialDimReg hQ h0 h1 hx]
    simp only [b1, b2, b3, DR.betaGen, DR.affExp, c]
    ring_nf
  have D1 := (DR.betaGenData 0 (-1) 1 (-1) hdom1).smul c
  have D2 := (DR.betaGenData 1 (-1) 1 (-1) hdom2).smul (c * -(2 + ε))
  have D3 := (DR.betaGenData 2 (-1) 1 (-1) hdom3).smul c
  rw [DR.endpointDR, DR.endpointRegAny_congr hEq, DR.endpointRegAny_add D1 (D2.add D3),
    DR.endpointRegAny_add D2 D3,
    DR.endpointRegAny_smul_betaGen hW1 hdom1 hp1 hq c (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW2 hdom2 hq hq _ (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW3 hdom3 hp3 hq c (fun _ _ => rfl)]
  simp only [DR.affExp, c]
  ring_nf

/-- **[G.37.V5] The vertex `x`-integral in closed form.** For `Q² > 0`, `0 < ‖ε‖ < 1/2`:
`∫₀¹ dx (vertex x-integrand)
  = −π^{1−ε} Γ(ε) (Q²)^{−ε} Γ(1−ε)²/Γ(1−2ε) · (2 − ε + 2ε²)/(2ε(1 − 2ε))`. -/
theorem endpointDR_vertexXIntegrand_closed {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1 / 2) :
    DR.endpointDR (vertexXIntegrand radialDimReg Q2) 1 ε =
      -((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (Q2 : ℂ) ^ (-ε) *
        (Gamma (1 - ε) ^ 2 / Gamma (1 - 2 * ε)) *
        ((2 - ε + 2 * ε ^ 2) / (2 * ε * (1 - 2 * ε)))) := by
  have hre : ε.re < 1 / 2 := (re_le_norm ε).trans_lt h1
  have hre' : -(1 / 2) < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  rw [endpointDR_vertexXIntegrand hQ h0 (by linarith)]
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have h12 : (1 - 2 * ε) ≠ 0 := hne _ (by simp; linarith)
  have h1e : (1 - ε) ≠ 0 := hne _ (by simp; linarith)
  have h22 : (2 - 2 * ε) ≠ 0 := hne _ (by simp; linarith)
  have hG12 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG1 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have e1 : Gamma (-ε) = Gamma (1 - ε) / (-ε) := by
    rw [show (1 : ℂ) - ε = -ε + 1 by ring, Gamma_add_one (-ε) (neg_ne_zero.mpr h0)]
    field_simp
  have e2 : Gamma (2 - 2 * ε) = (1 - 2 * ε) * Gamma (1 - 2 * ε) := by
    rw [show (2 : ℂ) - 2 * ε = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ h12]
  have e3 : Gamma (3 - 2 * ε) = (2 - 2 * ε) * ((1 - 2 * ε) * Gamma (1 - 2 * ε)) := by
    rw [show (3 : ℂ) - 2 * ε = (2 - 2 * ε) + 1 by ring, Gamma_add_one _ h22, e2]
  have e4 : Gamma (2 - ε) = (1 - ε) * Gamma (1 - ε) := by
    rw [show (2 : ℂ) - ε = (1 - ε) + 1 by ring, Gamma_add_one _ h1e]
  rw [e1, e2, e3, e4]
  generalize Gamma (1 - 2 * ε) = G at hG12 ⊢
  generalize Gamma (1 - ε) = g at hG1 ⊢
  have h12' : (1 - ε * 2) ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

/-- **[H.7] One-loop normalization identity:**
`2π · (4π)²/(2π)^{4−2ε} · μ^{2ε}/S_ε · π^{1−ε} = 2 Γ(1 − ε) μ^{2ε}` (the `(4π)^ε` of `S_ε`, the
`(2π)^{−d}` of the measure and the `π^{1−ε}` of the transverse integral combine). Requires
`S_ε ≠ 0`, i.e. `Γ(1 − ε) ≠ 0`. -/
theorem oneLoop_norm (μ : ℝ) {ε : ℂ} (hG : Gamma (1 - ε) ≠ 0) :
    2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * (Real.pi : ℂ) ^ (1 - ε) =
      2 * Gamma (1 - ε) * (μ : ℂ) ^ (2 * ε) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hA : (2 : ℂ) ^ ε ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h2)
  have hB : (Real.pi : ℂ) ^ ε ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hπ)
  have e2π : (2 * Real.pi : ℂ) ^ ε = (2 : ℂ) ^ ε * (Real.pi : ℂ) ^ ε := by
    have := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num) Real.pi_pos.le ε
    push_cast at this; exact this
  have e4π : (4 * Real.pi : ℂ) ^ ε = (2 : ℂ) ^ ε * (2 : ℂ) ^ ε * (Real.pi : ℂ) ^ ε := by
    have h1 := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 * 2 by norm_num) Real.pi_pos.le ε
    have h2' := mul_cpow_ofReal_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ 2 by norm_num) ε
    push_cast at h1 h2'
    rw [show (4 : ℂ) = 2 * 2 by norm_num, h1, h2']
  have hd : (2 * Real.pi : ℂ) ^ (4 - 2 * ε) =
      (2 * Real.pi : ℂ) ^ 4 / ((2 : ℂ) ^ ε * (Real.pi : ℂ) ^ ε) ^ 2 := by
    rw [cpow_sub _ _ (mul_ne_zero h2 hπ), cpow_ofNat, cpow_ofNat_mul, e2π]
  have hp : (Real.pi : ℂ) ^ (1 - ε) = (Real.pi : ℂ) / (Real.pi : ℂ) ^ ε := by
    rw [cpow_sub _ _ hπ, cpow_one]
  simp only [FR.loopFactor, FR.couplingSqFactor, msbarFactor]
  rw [hd, hp, e4π]
  field_simp
  ring

/-- **[G.37.V6] One-loop vertex form factor** `F_V` in phase C, coefficient of `a_s = (g_s/4π)²`:
`F_V = 2π · (4π)²/(2π)^{4−2ε} · μ^{2ε}/S_ε · C_F · ∫₀¹ dx (x-integrand [G.37.V2])`. The `2π`
is `(−i) × 2πi` from `Λ^ρ = −i g₀² C_F …` and the `l⁻` residue; `k⁺` cancels against
`dl⁺ = k⁺ dx`. The one-loop vertex graph left of the cut contributes `F_V` times the Born graph
(and its mirror image `F_V^*`, here real, right of the cut). -/
noncomputable def vertexFormFactor (D : DimReg) (μ Q2 : ℝ) (ε : ℂ) : ℂ :=
  2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF *
    DR.endpointDR (vertexXIntegrand D Q2) 1 ε

/-- **[G.37.V7] The phase-C one-loop vertex form factor in closed form** (`D = radialDimReg`,
`Q² > 0`, `0 < ‖ε‖ < 1/2`):
`F_V = −C_F μ^{2ε}(Q²)^{−ε} Γ(1−ε)³Γ(1+ε)/Γ(1−2ε) · (2 − ε + 2ε²)/(ε²(1 − 2ε))`,
i.e. `−C_F (μ²/Q²)^ε Γ(1−ε) Γ(1+ε)Γ(1−ε)²/Γ(1−2ε) (2/ε² + 3/ε + 8 + O(ε))`: the textbook massless
quark form factor (MS-bar coupling normalization of Q3, `(4π)^ε/S_ε = Γ(1 − ε)`). -/
theorem vertexFormFactor_radialDimReg (μ : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1 / 2) :
    vertexFormFactor radialDimReg μ Q2 ε =
      -(FR.CF * (μ : ℂ) ^ (2 * ε) * (Q2 : ℂ) ^ (-ε) *
        (Gamma (1 - ε) ^ 3 * Gamma (1 + ε) / Gamma (1 - 2 * ε)) *
        ((2 - ε + 2 * ε ^ 2) / (ε ^ 2 * (1 - 2 * ε)))) := by
  have hre : ε.re < 1 / 2 := (re_le_norm ε).trans_lt h1
  have hG1 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hn := oneLoop_norm μ hG1
  rw [vertexFormFactor, endpointDR_vertexXIntegrand_closed hQ h0 h1]
  have e : 2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF *
      -((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (Q2 : ℂ) ^ (-ε) *
        (Gamma (1 - ε) ^ 2 / Gamma (1 - 2 * ε)) *
        ((2 - ε + 2 * ε ^ 2) / (2 * ε * (1 - 2 * ε)))) =
      -((2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε *
        (Real.pi : ℂ) ^ (1 - ε)) * FR.CF * Gamma ε * (Q2 : ℂ) ^ (-ε) *
        (Gamma (1 - ε) ^ 2 / Gamma (1 - 2 * ε)) *
        ((2 - ε + 2 * ε ^ 2) / (2 * ε * (1 - 2 * ε)))) := by ring
  rw [e, hn, show (1 : ℂ) + ε = ε + 1 by ring, Gamma_add_one ε h0]
  field_simp

end PartonicV

end DISFact
