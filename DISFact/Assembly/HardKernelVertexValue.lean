import DISFact.Assembly.HardKernelVertexMinus
import DISFact.Assembly.HardKernelCt

/-!
# The virtual vertex of a quark target: transverse and `l⁺` integrals (P4.h13, towards [G.37.V6.check])

* `radialDimReg_vertex`: the transverse integral of `A/(ρ² + Δ) + B/(ρ² (ρ² + Δ))` splits as in [G.37.V2].
* `endpoint_vertex_reflect`: the `x` integral of [G.37.V2] is the same at `1 − x` (the loop routing decides which one occurs).
* `breakpoints_two`: the breakpoint list of [G.37.E31] for a loop with two distinct breakpoints.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval

/-- **[P4.h13.u11]** Breakpoints: a list of reals with the two values `lo < hi`. -/
theorem breakpoints_two {l : List ℝ} {lo hi : ℝ} (hlt : lo < hi) (hm : ∀ v, v ∈ l ↔ v = lo ∨ v = hi) :
    l.dedup.insertionSort (· ≤ ·) = [lo, hi] := by
  have hp : (l.dedup.insertionSort (· ≤ ·)).Perm [lo, hi] := by
    refine (List.perm_insertionSort _ _).trans ?_
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (by simp [hlt.ne])).2 fun v => ?_
    rw [List.mem_dedup, hm]; simp
  have hs : (l.dedup.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  exact List.Perm.eq_of_pairwise' hs (by simp [hlt.le]) hp

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.u12]** The transverse integral of [G.37.V2] is linear in its two terms, for `0 < ‖ε‖ < 1`. -/
theorem radialDimReg_vertex {Δ : ℝ} (hΔ : 0 < Δ) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (A B : ℂ) :
    radialDimReg.integral (FR.transverseDim ε) 0
        (fun _ ρ => A / (((ρ ^ 2 : ℝ) : ℂ) + Δ) + B / (((ρ ^ 2 : ℝ) : ℂ) * (((ρ ^ 2 : ℝ) : ℂ) + Δ))) =
      A * radialDimReg.integral (FR.transverseDim ε) 0 (DR.propagatorIntegrandC 0 0 (Δ : ℂ) 1) +
        B * radialDimReg.integral (FR.transverseDim ε) 0 (PartonicV.masslessMassive Δ) := by
  have hmD : (Δ : ℂ) ∈ DR.complexMassDomain ∧ (Δ : ℂ) ≠ 0 :=
    ⟨Or.inr ⟨by simp, by simp [hΔ.le]⟩, by exact_mod_cast hΔ.ne'⟩
  have a1 : Nonempty (DR.RadialAdmissible (DR.propagatorIntegrandC 0 0 (Δ : ℂ) 1 0)) := by
    obtain ⟨P⟩ := DR.nonempty_radialAdmissible_radialProductC (n := 0) 0 (μ := fun _ : Fin 1 => (Δ : ℂ))
      (fun _ => DR.mem_lowerSlit_of_mem_complexMassDomain hmD.1 hmD.2) (fun _ => 1)
    exact ⟨P.congr fun ρ _ => by simp [DR.propagatorIntegrandC, DR.radialProductC]⟩
  have a2 : Nonempty (DR.RadialAdmissible (PartonicV.masslessMassive Δ 0)) := by
    obtain ⟨P⟩ := DR.nonempty_radialAdmissible_radialProductC (n := 0) (-2) (μ := fun _ : Fin 1 => (Δ : ℂ))
      (fun _ => DR.mem_lowerSlit_of_mem_complexMassDomain hmD.1 hmD.2) (fun _ => 1)
    refine ⟨P.congr fun ρ hρ => ?_⟩
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hρ)
    simp only [DR.radialProductC, PartonicV.masslessMassive, Finset.univ_unique, Finset.prod_singleton]
    push_cast
    refine congrArg₂ (· * ·) ?_ (by simp)
    rw [cpow_neg_one, show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
    simp [zpow_neg]
  have a2' : Nonempty (DR.RadialAdmissible fun ρ => B * PartonicV.masslessMassive Δ 0 ρ) := by
    obtain ⟨P⟩ := a2
    obtain ⟨Z⟩ := DR.nonempty_radialAdmissible_zero
    exact ⟨(Z.addSmul P B).congr fun ρ _ => by simp⟩
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hs : FR.transverseDim ε / 2 = 1 - ε := by simp [FR.transverseDim]; ring
  have hG1 : Gamma (FR.transverseDim ε / 2) ≠ 0 := by
    rw [hs]; exact Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hG2 : Gamma (1 - FR.transverseDim ε / 2) ≠ 0 := by
    rw [hs, show (1 : ℂ) - (1 - ε) = ε by ring]; exact SE.Gamma_ne_zero_of_norm_lt_one h0 h1
  have hG3 : Gamma (FR.transverseDim ε / 2 - 1) ≠ 0 := by
    rw [hs, show (1 : ℂ) - ε - 1 = -ε by ring]
    exact SE.Gamma_ne_zero_of_norm_lt_one (neg_ne_zero.mpr h0) (by rwa [norm_neg])
  have hG4 : Gamma (2 - FR.transverseDim ε / 2) ≠ 0 := by
    rw [hs, show (2 : ℂ) - (1 - ε) = 1 + ε by ring]
    exact Gamma_ne_zero_of_re_pos (by have := neg_le_of_abs_le (abs_re_le_norm ε); simp; linarith)
  -- `Γ(g s) ≠ 0` near a point where it holds
  have near : ∀ (g : ℂ → ℂ) (s : ℂ), ContinuousAt g s → Gamma (g s) ≠ 0 → ∀ᶠ z in 𝓝 s, Gamma (g z) ≠ 0 := by
    intro g s hg h
    have hc : ContinuousAt (fun z => (Gamma (g z))⁻¹) s :=
      (differentiable_one_div_Gamma.continuous.continuousAt).comp hg
    filter_upwards [hc.eventually_ne (inv_ne_zero h)] with z hz
    exact fun e => hz (by rw [e, inv_zero])
  set s := FR.transverseDim ε with hsdef
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have an1 : AnalyticAt ℂ (fun s => radialDimReg.integral s 0 (DR.propagatorIntegrandC 0 0 (Δ : ℂ) 1)) s := by
    have hv : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * (Δ : ℂ) ^ (s / 2 - 1)) s :=
      (hpi.mul (DR.analyticAt_Gamma_comp (g := fun s : ℂ => 1 - s / 2) (by fun_prop) hG2)).mul
        (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hΔ))
    refine hv.congr ?_
    filter_upwards [near (fun s => s / 2) s (by fun_prop) hG1, near (fun s => 1 - s / 2) s (by fun_prop) hG2]
      with z z1 z2
    exact (SE.tadpole_apply hΔ z1 z2).symm
  have an2 : AnalyticAt ℂ (fun s => radialDimReg.integral s 0 (PartonicV.masslessMassive Δ)) s := by
    have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s :=
      (differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)).analyticAt s
    have hv : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2) * Gamma (s / 2 - 1) * Gamma (2 - s / 2) *
        (Gamma (s / 2))⁻¹ * (Δ : ℂ) ^ (s / 2 - 2)) s :=
      (((hpi.mul (DR.analyticAt_Gamma_comp (g := fun s : ℂ => s / 2 - 1) (by fun_prop) hG3)).mul
        (DR.analyticAt_Gamma_comp (g := fun s : ℂ => 2 - s / 2) (by fun_prop) hG4)).mul hinv).mul
          (analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr hΔ))
    refine hv.congr ?_
    filter_upwards [near (fun s => s / 2 - 1) s (by fun_prop) hG3, near (fun s => 2 - s / 2) s (by fun_prop) hG4]
      with z z1 z2
    rw [PartonicV.masslessMassive_apply hΔ z1 z2]
    ring
  refine DR.eq_of_codiscrete_of_analyticAt (DR.meromorphicNFOn_radialDimReg 0 _)
    (G := fun s => A * radialDimReg.integral s 0 (DR.propagatorIntegrandC 0 0 (Δ : ℂ) 1) +
      B * radialDimReg.integral s 0 (PartonicV.masslessMassive Δ))
    ((analyticAt_const.mul an1).add (analyticAt_const.mul an2)) ?_
  filter_upwards [DR.radialDimReg_zero (fun _ ρ => A / (((ρ ^ 2 : ℝ) : ℂ) + Δ) +
      B / (((ρ ^ 2 : ℝ) : ℂ) * (((ρ ^ 2 : ℝ) : ℂ) + Δ))),
    DR.radialDimReg_zero (DR.propagatorIntegrandC 0 0 (Δ : ℂ) 1),
    DR.radialDimReg_zero (PartonicV.masslessMassive Δ)] with z z0 z1 z2
  refine Eq.trans z0 (Eq.trans ?_ (congrArg₂ (fun u v => A * u + B * v) z1 z2).symm)
  have hc : DR.radialDRAny (fun ρ : ℝ => A / (((ρ ^ 2 : ℝ) : ℂ) + Δ) +
      B / (((ρ ^ 2 : ℝ) : ℂ) * (((ρ ^ 2 : ℝ) : ℂ) + Δ))) =
      DR.radialDRAny fun ρ => A * DR.propagatorIntegrandC 0 0 (Δ : ℂ) 1 0 ρ +
        B * PartonicV.masslessMassive Δ 0 ρ := by
    refine DR.radialDRAny_congr fun ρ _ => ?_
    simp only [DR.propagatorIntegrandC, PartonicV.masslessMassive, cpow_neg_one, add_zero, norm_zero]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  dsimp only
  rw [hc, DR.radialDRAny_add_smul a1 a2', DR.radialDRAny_const_mul a2]
  ring

set_option maxHeartbeats 800000 in
/-- **[P4.h13.u13]** The `x` integral of [G.37.V2] at `1 − x`. -/
theorem endpoint_vertex_reflect {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (N : ℂ) {g : ℝ → ℂ}
    (hg : EqOn g (fun x => N * PartonicV.vertexXIntegrand radialDimReg Q2 ε (1 - x)) (Ioo 0 1)) :
    DR.endpointRegAny g 1 = N * DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg Q2) 1 ε := by
  have hre := SE.re_lt_one_of_norm_lt_one h1
  have hre' : -1 < ε.re := by have := neg_le_of_abs_le (abs_re_le_norm ε); linarith
  set c : ℂ := (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (Q2 : ℂ) ^ (-ε) with hc
  set b1 := DR.betaGen 1 (-1) 0 (-1) ε
  set b2 := DR.betaGen 1 (-1) 1 (-1) ε
  set b3 := DR.betaGen 1 (-1) 2 (-1) ε
  have hdom1 : ε ∈ DR.betaGenDomain 1 (-1) 0 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom2 : ε ∈ DR.betaGenDomain 1 (-1) 1 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hdom3 : ε ∈ DR.betaGenDomain 1 (-1) 2 (-1) := by
    constructor <;> simp [DR.affExp] <;> linarith
  have hne : ∀ a : ℂ, a.re ≠ 0 → a ≠ 0 := fun a h ha => h (by rw [ha]; rfl)
  have hp1 : DR.affExp 0 (-1) ε ≠ 0 := by simp [DR.affExp, h0]
  have hq : DR.affExp 1 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hp3 : DR.affExp 2 (-1) ε ≠ 0 := hne _ (by simp [DR.affExp]; linarith)
  have hW1 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 0 (-1) ε').re :=
    ⟨-1 / 2, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW2 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 1 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hW3 : ∃ ε', 0 < (DR.affExp 1 (-1) ε').re ∧ 0 < (DR.affExp 2 (-1) ε').re :=
    ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
  have hEq : EqOn g (fun x => (N * c) * b1 x + ((N * c * -(2 + ε)) * b2 x + (N * c) * b3 x)) (Ioo 0 1) := by
    intro x hx
    rw [hg hx]
    dsimp only
    rw [PartonicV.vertexXIntegrand_radialDimReg hQ h0 h1 (x := 1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
    have e : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by push_cast; ring
    have e' : 1 - ((1 - x : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
    rw [e', e]
    simp only [b1, b2, b3, DR.betaGen, DR.affExp, hc]
    ring_nf
  have D1 := (DR.betaGenData 1 (-1) 0 (-1) hdom1).smul (N * c)
  have D2 := (DR.betaGenData 1 (-1) 1 (-1) hdom2).smul (N * c * -(2 + ε))
  have D3 := (DR.betaGenData 1 (-1) 2 (-1) hdom3).smul (N * c)
  rw [PartonicV.endpointDR_vertexXIntegrand hQ h0 h1, DR.endpointRegAny_congr hEq,
    DR.endpointRegAny_add D1 (D2.add D3), DR.endpointRegAny_add D2 D3,
    DR.endpointRegAny_smul_betaGen hW1 hdom1 hq hp1 _ (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW2 hdom2 hq hq _ (fun _ _ => rfl),
    DR.endpointRegAny_smul_betaGen hW3 hdom3 hq hp3 _ (fun _ _ => rfl)]
  simp only [DR.affExp, hc]
  ring_nf

/-- **[P4.h13.u14]** The same without reflection. -/
theorem endpoint_vertex_const {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (N : ℂ) {g : ℝ → ℂ}
    (hg : EqOn g (fun x => N * PartonicV.vertexXIntegrand radialDimReg Q2 ε x) (Ioo 0 1)) :
    DR.endpointRegAny g 1 = N * DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg Q2) 1 ε := by
  rw [DR.endpointRegAny_congr hg]
  by_cases hN : N = 0
  · subst hN
    simp only [zero_mul]
    have h := DR.endpointRegAny_smul_betaGen (p₀ := 1) (p₁ := 0) (q₀ := 1) (q₁ := 0) (ε := 0)
      ⟨0, by norm_num [DR.affExp], by norm_num [DR.affExp]⟩
      (by constructor <;> norm_num [DR.affExp]) (by norm_num [DR.affExp]) (by norm_num [DR.affExp]) 0
      (g := fun _ => (0 : ℂ)) (fun x _ => by simp)
    rw [h, zero_mul]
  · exact DR.endpointRegAny_const_mul hN _ 1

/-- **[P4.h13.u15] The transverse integral of the limit [P4.h13.u10]:** `−8πi Q² (1−ε)` times the integrand of [G.37.V2]. -/
theorem radialDimReg_vertexMinus {Q x : ℝ} (hQ : 0 < Q) (hx0 : 0 < x) (hx1 : x < 1) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) (N : ℂ) {F : DRIntegrand 0}
    (hF : EqOn (F 0) (fun ρ => N * limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
      ∫ lm : ℝ, vertexMinus Q x (ρ ^ 2) ε η lm) (Ioi 0)) :
    radialDimReg.integral (FR.transverseDim ε) 0 F =
      N * (-8 * Real.pi * I * Q ^ 2 * (1 - ε)) * PartonicV.vertexXIntegrand radialDimReg (Q ^ 2) ε x := by
  have hΔ : 0 < x * (1 - x) * Q ^ 2 := mul_pos (mul_pos hx0 (sub_pos.2 hx1)) (pow_pos hQ 2)
  set K : ℂ := N * (-8 * Real.pi * I * Q ^ 2 * (1 - ε)) with hK
  let G : DRIntegrand 0 := fun _ ρ =>
    K * (-(1 - x + ε)) / (((ρ ^ 2 : ℝ) : ℂ) + ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ)) +
      K * (-(Q ^ 2 * (1 - x) ^ 2)) / (((ρ ^ 2 : ℝ) : ℂ) *
        (((ρ ^ 2 : ℝ) : ℂ) + ((x * (1 - x) * Q ^ 2 : ℝ) : ℂ)))
  have hE : EqOn (F 0) (G 0) (Ioi 0) := by
    intro ρ hρ
    rw [hF hρ]
    dsimp only [G]
    rw [(tendsto_vertex_minus hQ hx0 hx1 (pow_pos hρ 2) ε).limUnder_eq, hK]
    push_cast
    ring
  rw [SE.radialDimReg_zero_congr_eq (g := G) hE]
  refine (radialDimReg_vertex hΔ h0 h1 (K * (-(1 - x + ε))) (K * (-(Q ^ 2 * (1 - x) ^ 2)))).trans ?_
  rw [PartonicV.vertexXIntegrand]
  push_cast
  ring

end DISFact.HardKernelReal
