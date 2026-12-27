import DISFact.Assembly.HardKernelVertexRegionValue

/-!
# [P4.h13.reg.e13] The outer integral and the continued limit of the region term of the vertex graph

The outer integral acts on the target density [H3.d4] only. The continued limit [P0.d41] of the region term is
therefore the Born integral of the density times the form factor `F_V` [G.37.V6].
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {th : QCDTheory} {f : Fin th.nf} {R : MomentumRouting (vertexLeft f)}
  {o u : Fin (vertexLeft f).g.loops}

/-- **[P4.h13.reg.e13.a] One hard direction:** the hard loop [GE.E27g] of the vertex graph is the virtual loop. -/
theorem VertexRoute.hardDirs_eq (h : VertexRoute R o u) : hardDirs R = [Pi.single u 1] := by
  obtain ⟨a0, a1, -, -⟩ := vertexLeft_target_coeffs f R
  have hsum : ∀ (e : Fin 12) (c : Fin (vertexLeft f).g.loops → ℤ), (∑ i, R.loopCoeff e i * c i) =
      R.loopCoeff e o * c o + R.loopCoeff e u * c u := fun e c => by
    rw [← Finset.sum_pair (f := fun i => R.loopCoeff e i * c i) h.centre.ne]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simpa using h.centre.all i
  have hT : ∀ c, annihTarget R c = true ↔ c o = 0 := by
    intro c
    unfold annihTarget
    rw [List.all_eq_true]
    constructor
    · intro H
      have h0 := H (0 : Fin 12) (List.mem_finRange _)
      rw [show ((vertexLeft f).g.kind ((vertexLeft f).g.vtx (0 : Fin 12)) != .target) = false
        from rfl, Bool.false_or, beq_iff_eq, hsum, a0, a0, h.coeffs.2.1] at h0
      rcases h.coeffs.1 with a | a <;> rw [a] at h0 <;> omega
    · intro hc e _
      change Fin 12 at e
      by_cases he : e = 0 ∨ e = 1
      · refine Bool.or_eq_true_iff.2 (.inr ?_)
        rw [beq_iff_eq, hsum, hc, mul_zero, zero_add]
        rcases he with rfl | rfl
        · rw [a0, h.coeffs.2.1, zero_mul]
        · rw [a1, h.coeffs.2.1]; simp
      · refine Bool.or_eq_true_iff.2 (.inl ?_)
        fin_cases e <;> first | exact absurd (.inl rfl) he | exact absurd (.inr rfl) he | rfl
  exact hardDirs_two (by simp [FGraph.loops]) h.centre.ne _ fun c => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]; exact hT c

/-- **[P4.h13.reg.e13.b]** The outer integral at `η > 0`. -/
theorem VertexRoute.integral_hardValueOne (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeft f))) {Q pp qm Pp : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hQ0 : 0 < Q) (hp : 0 < pp) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    ∫ b, hardValueOne radialDimReg (vertexTerm f K R l) u (Pi.single u 1) b η ε
        ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus (vertexTerm f K R l) i.1) =
      vertexRegionConst (factorKin K) f pp qm ε *
        (∫ p : LF.Momentum, K.T.treeQuarkDensity f ⟨pp, p.1, p.2⟩) *
        ∫ X in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 2
          (fun v ρ => ∫ m : ℝ, vertexM true Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m) := by
  refine (integral_one_loop (vertexTerm f K R l) hpdf h.centre.ne h.centre.all _
    (fun p => vertexRegionConst (factorKin K) f pp qm ε *
      K.T.treeQuarkDensity f ⟨pp, ((R.loopCoeff 7 o : ℝ) • p).1, ((R.loopCoeff 7 o : ℝ) • p).2⟩ *
      ∫ X in Ioo (0 : ℝ) 1, radialDimReg.integral (FR.transverseDim ε) 2
        (fun v ρ => ∫ m : ℝ, vertexM true Q X (‖v‖ ^ 2 + ρ ^ 2) ε η m))
    fun b => h.hardValueOne_eq K hpdf hG l hq hP hQ hQ0 hp b hη hε hε1).trans ?_
  rw [integral_mul_const, integral_const_mul,
    integral_sign_smul h.coeffs.1 fun p => K.T.treeQuarkDensity f ⟨pp, p.1, p.2⟩]

/-- **[P4.h13.reg.e13.d1]** The limit of the kernel integral: `−8πi Q² (1−ε) F_V` over the constants of
[G.37.V6]. -/
noncomputable def vertexKernelLimit (μ Q : ℝ) (ε : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF)⁻¹ *
    (-8 * Real.pi * I * Q ^ 2 * (1 - ε) * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)

/-- **[P4.h13.reg.e13.h1]** The constants of [G.37.V6] do not vanish. -/
theorem vertexNorm_ne_zero {μ : ℝ} (hμ : 0 < μ) (ε : ℂ) :
    2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hC : (FR.CF : ℂ) ≠ 0 := by norm_num [FR.CF, colorCF]
  unfold FR.loopFactor FR.couplingSqFactor
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) (div_ne_zero ?_ ?_)) ?_) hC
  · exact pow_ne_zero _ (mul_ne_zero (by norm_num) hpi)
  · exact fun h0 => mul_ne_zero two_ne_zero hpi ((cpow_eq_zero_iff _ _).1 h0).1
  · exact fun h0 => hm ((cpow_eq_zero_iff _ _).1 h0).1

/-- **[P4.h13.reg.e13.c] The limit `η → 0⁺`** of the region term's outer integral, for `Re ε < 0`. -/
theorem VertexRoute.tendsto_integral_hardValueOne (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeft f))) {Q pp qm Pp μ : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hQ0 : 0 < Q) (hp : 0 < pp) (hμ : 0 < μ) {ε : ℂ} (hε : ε.re < 0)
    (hε1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => ∫ b, hardValueOne radialDimReg (vertexTerm f K R l) u (Pi.single u 1) b η ε
        ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus (vertexTerm f K R l) i.1)) (𝓝[>] 0)
      (𝓝 (vertexRegionConst (factorKin K) f pp qm ε *
        (∫ p : LF.Momentum, K.T.treeQuarkDensity f ⟨pp, p.1, p.2⟩) * vertexKernelLimit μ Q ε)) := by
  have h0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hA := vertexNorm_ne_zero hμ ε
  have hT := (tendsto_vertexFormFactor_parallel one_le_two true μ hQ0 hε hε1).const_mul
    (2 * (Real.pi : ℂ) * FR.loopFactor ε * FR.couplingSqFactor μ ε * FR.CF)⁻¹
  refine (hT.const_mul (vertexRegionConst (factorKin K) f pp qm ε *
    (∫ p : LF.Momentum, K.T.treeQuarkDensity f ⟨pp, p.1, p.2⟩))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [h.integral_hardValueOne K hpdf hG l hq hP hQ hQ0 hp hη h0 hε1, inv_mul_cancel_left₀ hA]

/-- **[P4.h13.reg.e13.h2]** The kernel limit is meromorphic at `ε = 0`. -/
theorem meromorphicAt_vertexKernelLimit {μ Q : ℝ} (hμ : 0 < μ) (hQ : 0 < Q) :
    MeromorphicAt (vertexKernelLimit μ Q) 0 := by
  have hc : ∀ {a : ℝ} (_ : 0 < a) {g : ℂ → ℂ}, AnalyticAt ℂ g 0 →
      AnalyticAt ℂ (fun z => (a : ℂ) ^ g z) 0 := fun ha _ hg =>
    analyticAt_const.cpow hg (ofReal_mem_slitPlane.mpr ha)
  have hG : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → g 0 = 1 → AnalyticAt ℂ (fun z => Gamma (g z)) 0 := fun hg h1 =>
    DR.analyticAt_Gamma_comp hg (by rw [h1, Gamma_one]; exact one_ne_zero)
  have hF : MeromorphicAt (fun ε => PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) 0 := by
    have hcl : MeromorphicAt (fun ε : ℂ => -(FR.CF * ((4 * Real.pi : ℝ) : ℂ) ^ ε * (μ : ℂ) ^ (2 * ε) *
        ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * (Gamma (1 - ε) ^ 2 * Gamma (1 + ε) / Gamma (1 - 2 * ε)) *
        ((2 - ε + 2 * ε ^ 2) / (ε ^ 2 * (1 - 2 * ε))))) 0 := by
      have a1 := (hc (a := 4 * Real.pi) (by positivity) (g := fun ε => ε) (by fun_prop)).meromorphicAt
      have a2 := (hc hμ (g := fun ε => 2 * ε) (by fun_prop)).meromorphicAt
      have a3 := (hc (a := Q ^ 2) (by positivity) (g := fun ε => -ε) (by fun_prop)).meromorphicAt
      have g1 := (hG (g := fun ε => 1 - ε) (by fun_prop) (by simp)).meromorphicAt
      have g2 := (hG (g := fun ε => 1 + ε) (by fun_prop) (by simp)).meromorphicAt
      have g3 := (hG (g := fun ε => 1 - 2 * ε) (by fun_prop) (by simp)).meromorphicAt
      have r1 : MeromorphicAt (fun ε : ℂ => 2 - ε + 2 * ε ^ 2) 0 :=
        AnalyticAt.meromorphicAt (by fun_prop)
      have r2 : MeromorphicAt (fun ε : ℂ => ε ^ 2 * (1 - 2 * ε)) 0 :=
        AnalyticAt.meromorphicAt (by fun_prop)
      exact (((((((MeromorphicAt.const _ _).mul a1).mul a2).mul a3).mul
        (((g1.pow 2).mul g2).div g3)).mul (r1.div r2))).neg
    refine hcl.congr ?_
    have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (1 / 2) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_half_pos)
    filter_upwards [hb, self_mem_nhdsWithin] with z hz h0
    rw [PartonicV.vertexFormFactor_radialDimReg μ (by positivity) h0 (mem_ball_zero_iff.1 hz)]
    push_cast
    rfl
  have hL : MeromorphicAt (fun ε => FR.loopFactor ε) 0 := by
    have := (hc (a := 2 * Real.pi) (by positivity) (g := fun ε => 4 - 2 * ε) (by fun_prop)).meromorphicAt
    refine ((MeromorphicAt.const ((4 * Real.pi : ℂ) ^ 2) 0).div this).congr (Eventually.of_forall fun z => ?_)
    simp [FR.loopFactor]
  have hM : MeromorphicAt (fun ε => FR.couplingSqFactor μ ε) 0 :=
    (hc hμ (g := fun ε => 2 * ε) (by fun_prop)).meromorphicAt
  have h1 : MeromorphicAt (fun ε : ℂ => -8 * (Real.pi : ℂ) * I * (Q : ℂ) ^ 2 * (1 - ε)) 0 :=
    AnalyticAt.meromorphicAt (by fun_prop)
  exact ((((MeromorphicAt.const _ _).mul hL).mul hM).mul (MeromorphicAt.const _ _)).inv.mul (h1.mul hF)

/-- **[P4.h13.reg.e13.h4]** The metric part of the photon split is meromorphic at `ε = 0`. -/
theorem meromorphicAt_photonSplit (P q : LC) (Q : ℝ) (i : StructFn) :
    MeromorphicAt (fun ε : ℂ => (photonSplit (4 - 2 * ε) P q Q i).1) 0 := by
  have hd : MeromorphicAt (fun ε : ℂ => 4 - 2 * ε - 2) 0 := AnalyticAt.meromorphicAt (by fun_prop)
  have key : ∀ a b : ℂ, MeromorphicAt (fun ε : ℂ => a / ((4 - 2 * ε - 2) * b)) 0 := fun a b =>
    (MeromorphicAt.const a 0).div (hd.mul (MeromorphicAt.const b 0))
  cases i
  · refine (key 1 1).congr (Eventually.of_forall fun ε => ?_)
    simp only [photonSplit, mul_one]
  · refine (key (LC.dot P q : ℂ) ((LC.dot P P : ℂ) + (LC.dot P q : ℂ) ^ 2 / (Q : ℂ) ^ 2)).congr
      (Eventually.of_forall fun ε => ?_)
    simp only [photonSplit]

/-- **[P4.h13.reg.e13.h5]** The dependence of the region constant on `ε`. -/
theorem vertexRegionConst_eq (K : Kin th.nf) (f : Fin th.nf) (pp qm : ℝ) : ∃ c : ℂ, ∀ ε,
    vertexRegionConst K f pp qm ε =
      c * ((2 * Real.pi : ℂ) ^ (2 * ε) * (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1) := by
  refine ⟨((2 * Real.pi : ℂ) ^ 8)⁻¹ * ((Real.pi : ℂ) / qm) *
    (1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * FR.CF * (2 * Real.pi * I * (K.charge f : ℂ) ^ 2)) *
      (pp : ℂ)⁻¹, fun ε => ?_⟩
  unfold vertexRegionConst vertexPre
  generalize 1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) = F
  generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = a
  rw [div_eq_mul_inv _ (pp : ℂ)]
  ring

/-- **[P4.h13.reg.e13.h3]** The constant of the region value is meromorphic at `ε = 0`. -/
theorem meromorphicAt_vertexRegionConst (K : Kin th.nf) (f : Fin th.nf) (pp qm : ℝ) :
    MeromorphicAt (vertexRegionConst K f pp qm) 0 := by
  obtain ⟨c, hc⟩ := vertexRegionConst_eq K f pp qm
  have h2 : MeromorphicAt (fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε)) 0 := by
    have : AnalyticAt ℂ (fun ε : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (2 * ε)) 0 :=
      analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr (by positivity))
    simpa using this.meromorphicAt
  exact ((MeromorphicAt.const c 0).mul (h2.mul (meromorphicAt_photonSplit K.projectorP K.q K.Q K.i))).congr
    (Eventually.of_forall fun ε => (hc ε).symm)

/-- **[P4.h13.reg.e13] The continued limit [P0.d41] of the region term** `T_{T} Γ` of the vertex left of the cut:
constant [P4.h13.reg.e12.d1] times the integral of the target density at `k̂⁺` times the kernel limit. -/
theorem VertexRoute.limCont_hardValueOne (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeft f))) {Q pp qm Pp μ : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hQ0 : 0 < Q) (hp : 0 < pp) (hμ : 0 < μ) :
    DR.limCont (fun (η : ℝ) (ε : ℂ) =>
        ∫ b, hardValueOne radialDimReg (vertexTerm f K R l) u (Pi.single u 1) b η ε
          ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus (vertexTerm f K R l) i.1)) =ᶠ[𝓝[≠] 0]
      fun ε => vertexRegionConst (factorKin K) f pp qm ε *
        (∫ p : LF.Momentum, K.T.treeQuarkDensity f ⟨pp, p.1, p.2⟩) * vertexKernelLimit μ Q ε := by
  refine DR.limCont_eventuallyEq (((meromorphicAt_vertexRegionConst _ f pp qm).mul
    (MeromorphicAt.const _ _)).mul (meromorphicAt_vertexKernelLimit hμ hQ0)) ?_
  have hb : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [hb, self_mem_nhdsWithin] with z hz hre
  exact h.tendsto_integral_hardValueOne K hpdf hG l hq hP hQ hQ0 hp hμ hre (mem_ball_zero_iff.1 hz)

/-- **[P4.h13.reg.e13.d] The bare value [GE.E30] of the region term** near `ε = 0`: counterterm coefficient and
coupling factor times the continued limit. -/
theorem VertexRoute.termEvalDBare_eq (h : VertexRoute R o u) (K : Kin th.nf) (hpdf : K.pdf = none)
    (hG : K.gaugeParam = 1) (l : List (UVSub (vertexLeft f))) {Q pp qm Pp μ : ℝ}
    (hq : (factorKin K).q = ⟨-pp, qm, 0⟩) (hP : (factorKin K).projectorP = ⟨Pp, 0, 0⟩)
    (hQ : 2 * pp * qm = Q ^ 2) (hQ0 : 0 < Q) (hp : 0 < pp) (hμ : 0 < μ) :
    termEvalDBare radialDimReg (vertexTerm f K R l) =ᶠ[𝓝[≠] 0] fun ε =>
      ctCoeff (vertexTerm f K R l) ε * FR.couplingFactor K.μ ε
          ((vertexLeft f).g.gPower - 2 * ctOrderSum (Γ := vertexLeft f)) *
        (vertexRegionConst (factorKin K) f pp qm ε *
          (∫ p : LF.Momentum, K.T.treeQuarkDensity f ⟨pp, p.1, p.2⟩) * vertexKernelLimit μ Q ε) := by
  have hct : (vertexTerm f K R l).pdfCt.isSome = false := rfl
  have he : ∀ k, eikCoord R k = false := eikCoord_false R fun k => by
    change Fin 12 at k
    fin_cases k <;> exact fun hk => by cases hk
  have hs : hardShape (vertexTerm f K R l).route = .one u (Pi.single u 1) := by
    refine hardShape_of_hardDirs R _ u h.hardDirs_eq (fun k _ => he k) ?_
    refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
    · simp [he]
    · by_contra hne
      simp [Pi.single_eq_of_ne hne] at hi
  filter_upwards [h.limCont_hardValueOne K hpdf hG l hq hP hQ hQ0 hp hμ] with ε hε
  unfold termEvalDBare
  rw [hct, vertexLeftQ_onShellInsertion_any false f, hs]
  simp only [Bool.or_self, Bool.false_eq_true, ite_false]
  exact congrArg _ hε

/-- **[P4.h13.reg.e13.e] The normalization:** region constant times kernel limit is the Born constant
`e² (1−ε) A₁ / (2π)⁴`, `A₁` the metric part of the photon split (`1/(2(1−ε))` for `F₁`), times the form
factor `F_V` [G.37.V6], up to `μ^{−2ε}` and the labelling factor. -/
theorem vertexRegionConst_mul_kernelLimit (K : Kin th.nf) (f : Fin th.nf) {pp qm Q μ : ℝ}
    (hQ : 2 * pp * qm = Q ^ 2) (hQ0 : 0 < Q) (hμ : 0 < μ) (ε : ℂ) :
    vertexRegionConst K f pp qm ε * vertexKernelLimit μ Q ε * FR.couplingSqFactor μ ε =
      1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (K.charge f : ℂ) ^ 2 *
        ((1 - ε) * (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1) *
          PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hpi
  have hM : FR.couplingSqFactor μ ε ≠ 0 := fun h0 => vertexNorm_ne_zero hμ ε (by rw [h0]; ring)
  have hC : FR.CF ≠ 0 := by rw [FR.CF_eq]; norm_num
  have hQC : (2 : ℂ) * pp * qm = (Q : ℂ) ^ 2 := by exact_mod_cast hQ
  have hQ1 : (Q : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hQ0.ne')
  have hpp : (pp : ℂ) ≠ 0 := fun h0 => hQ1 (by rw [← hQC, h0]; ring)
  have hqm : (qm : ℂ) ≠ 0 := fun h0 => hQ1 (by rw [← hQC, h0]; ring)
  have hw : (2 * Real.pi : ℂ) ^ (4 - 2 * ε) = (2 * Real.pi : ℂ) ^ 4 * ((2 * Real.pi : ℂ) ^ (2 * ε))⁻¹ := by
    rw [cpow_sub _ _ h2pi, div_eq_mul_inv]
    norm_cast
  have hw0 : (2 * Real.pi : ℂ) ^ (2 * ε) ≠ 0 := fun h0 => h2pi ((cpow_eq_zero_iff _ _).1 h0).1
  unfold vertexRegionConst vertexPre vertexKernelLimit FR.loopFactor
  rw [hw, ← hQC]
  generalize 1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) = F
  generalize (photonSplit (4 - 2 * ε) _ _ _ _).1 = a
  generalize PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε = V
  generalize FR.couplingSqFactor μ ε = M at hM ⊢
  generalize (2 * Real.pi : ℂ) ^ (2 * ε) = W at hw0 ⊢
  field_simp
  ring_nf
  try simp only [I_sq]
  try ring

/-- **[P4.h13.reg.e13.f] The region term of a DIS vertex graph** in Feynman gauge: for the routing [GE.7] of every
labelling, pulled back to the representative, the bare value [GE.E30] near `ε = 0` is the target density
integrated at `x P⁺` times the constant and `F_V` of [P4.h13.reg.e13.e]. -/
theorem termEvalDBare_vertexRegion (hG : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hQ0 : 0 < Q) (hμ : 0 < μ) (f : Fin th.nf)
    {σV : Equiv.Perm (Fin (vertexLeft f).g.nV)} {σH : Equiv.Perm (Fin (vertexLeft f).g.nH)}
    {R' : MomentumRouting ((vertexLeft f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexLeft f).relabel σV σH)
      ((vertexLeft f).relabel σV σH).regionUnion = some R') (l : List (UVSub (vertexLeft f))) :
    termEvalDBare radialDimReg (vertexTerm f (disKin th ct T i x Q μ) R'.unrelabel l) =ᶠ[𝓝[≠] 0] fun ε =>
      ctCoeff (vertexTerm f (disKin th ct T i x Q μ) R'.unrelabel l) ε * FR.couplingFactor μ ε
          ((vertexLeft f).g.gPower - 2 * ctOrderSum (Γ := vertexLeft f)) *
        (vertexRegionConst (factorKin (disKin th ct T i x Q μ)) f (x * T.Pplus) (Q ^ 2 / (2 * x * T.Pplus)) ε *
          (∫ p : LF.Momentum, T.treeQuarkDensity f ⟨x * T.Pplus, p.1, p.2⟩) * vertexKernelLimit μ Q ε) := by
  obtain ⟨o, u, h⟩ := exists_vertexRoute f hR
  have hp : 0 < x * T.Pplus := mul_pos hx T.Pplus_pos
  obtain ⟨h1, h2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  exact h.termEvalDBare_eq (disKin th ct T i x Q μ) rfl hG l h1 h2
    (by have := T.Pplus_pos.ne'; field_simp) hQ0 hp hμ

end DISFact.HardKernelReal
