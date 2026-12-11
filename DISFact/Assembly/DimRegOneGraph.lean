import DISFact.Regions.Hypotheses

/-!
# [R.15c.1] helpers: dim-reg continuity of one forward graph as a plain `ε → 0` limit

[R.15a.d4] `DimRegContinuityAt` asks for outer variables, transverse radial integrands with
admissibility data, a dominating function and two integral representations. For one forward graph
all of this follows from the single statement that the `d`-extended remainders [R.15a.d2], summed
over the cuts, tend to the 4-d remainder integral [RG.15] as `ε → 0` (`NOTES/blockers/B61.md`,
"Reduction"): take one outer point (`Ω = Unit`, `ν = δ_()`) and the rescaled reference integrand
`c(ε) · (r² + 1)^{−2}` ([P0.d19] `propagatorAdmissible 0 2`), whose transverse value
`Ω_s · DR_s[(r² + 1)^{−2}]` is continuous and nonzero at `s = 2` (it is `π` there).
The converse is [R.15a.1] `tendsto_sum_remainderValueDExt_of_dimReg`.
-/

namespace DISFact

open Filter MeasureTheory Set Topology

variable {th : QCDTheory}

namespace DR

/-- **[R.15c.1.h1]** A power sum with all coefficients multiplied by `c` is `c` times the sum. -/
theorem powerSum_map_constMul (c : ℂ) (L : List (ℂ × ℂ)) (r : ℝ) :
    powerSum (L.map fun t => (c * t.1, t.2)) r = c * powerSum L r := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, powerSum_cons, ih]; ring

/-- **[R.15c.1.h2]** The closed-form IR integral of a power sum is linear in the coefficients. -/
theorem powerSumIntegral_map_constMul (c : ℂ) (L : List (ℂ × ℂ)) (ρ₀ : ℝ) (s : ℂ) :
    powerSumIntegral (L.map fun t => (c * t.1, t.2)) ρ₀ s = c * powerSumIntegral L ρ₀ s := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, powerSumIntegral_cons, ih]; ring

/-- **[R.15c.1.h3]** Admissibility data of `c · f` from those of `f`: the same exponents, the
coefficients multiplied by `c`. -/
noncomputable def RadialAdmissible.constMul {f : ℝ → ℂ} (A : RadialAdmissible f) (c : ℂ) :
    RadialAdmissible (fun r => c * f r) where
  cont := continuousOn_const.mul A.cont
  ir N := ⟨(A.ir N).terms.map (fun t => (c * t.1, t.2)), (A.ir N).order,
    ((A.ir N).bound.const_mul_left c).congr_left fun r => by
      rw [powerSum_map_constMul]; ring⟩
  ir_order N := A.ir_order N
  uv N := ⟨(A.uv N).terms.map (fun t => (c * t.1, t.2)), (A.uv N).order,
    ((A.uv N).bound.const_mul_left c).congr_left fun r => by
      rw [powerSum_map_constMul]; ring⟩
  uv_order N := A.uv_order N

/-- **[R.15c.1.h4]** The continuation [P0] is linear under `f ↦ c · f`. -/
theorem radialDR_constMul {f : ℝ → ℂ} (A : RadialAdmissible f) (c : ℂ) (ρ₀ : ℝ) (s : ℂ) :
    radialDR (A.constMul c) ρ₀ s = c * radialDR A ρ₀ s := by
  have e : ∀ (p : ℝ → ℂ) (r : ℝ),
      (r : ℂ) ^ (s - 1) * (c * f r - c * p r) = c * ((r : ℂ) ^ (s - 1) * (f r - p r)) :=
    fun p r => by ring
  simp only [radialDR, irPart, uvPart, RadialAdmissible.constMul, powerSum_map_constMul,
    powerSumIntegral_map_constMul]
  rw [intervalIntegral.integral_congr (g := fun r : ℝ => c * ((r : ℂ) ^ (s - 1) *
      (f r - powerSum (A.ir (cutoffOrder s)).terms r))) (fun r _ => e _ r),
    intervalIntegral.integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioi (g := fun r : ℝ => c * ((r : ℂ) ^ (s - 1) *
      (f r - powerSum (A.uv (cutoffOrder s)).terms r))) (fun r _ => e _ r),
    integral_const_mul]
  ring

/-- **[R.15c.1.h5]** Rescaling does not change the candidate poles. -/
theorem poles_constMul {f : ℝ → ℂ} (A : RadialAdmissible f) (c : ℂ) :
    (A.constMul c).poles = A.poles := by
  ext s
  simp only [RadialAdmissible.poles, RadialAdmissible.exponents, RadialAdmissible.constMul,
    mem_ofPred_eq, ← List.map_append, List.mem_map]
  constructor
  · rintro ⟨α, ⟨N, _, ⟨t, ht, rfl⟩, rfl⟩, hs⟩
    exact ⟨t.2, ⟨N, t, ht, rfl⟩, hs⟩
  · rintro ⟨α, ⟨N, t, ht, rfl⟩, hs⟩
    exact ⟨t.2, ⟨N, _, ⟨t, ht, rfl⟩, rfl⟩, hs⟩

end DR

/-- **[R.15c.1.h6]** Reference admissibility data: `(r² + 1)^{−2}` ([P0.d19]). -/
noncomputable abbrev refAdm : DR.RadialAdmissible (DR.propagatorRadial 0 2 1) :=
  DR.propagatorAdmissible 0 2 one_pos

/-- **[R.15c.1.h7]** Reference transverse value `Ω_s · DR_s[(r² + 1)^{−2}]`. -/
noncomputable def refValue (s : ℂ) : ℂ := DR.sphereArea s * DR.radialDR refAdm 1 s

/-- **[R.15c.1.h8]** `s = 2` is away from the candidate poles of the reference data. -/
theorem two_not_mem_closure_poles_refAdm : (2 : ℂ) ∉ closure refAdm.poles := by
  have hcl : closure refAdm.poles ⊆ DR.propagatorPoles 0 2 :=
    closure_minimal (DR.poles_propagatorAdmissible_subset 0 2 one_pos)
      (DR.isClosed_propagatorPoles 0 2)
  intro h
  have h' := hcl h
  simp only [DR.propagatorPoles, mem_ofPred_eq] at h'
  norm_num [Complex.Gamma_one] at h'

/-- **[R.15c.1.h9]** The reference radial integrand is integrable at `s = 2`. -/
theorem integrableOn_refAdm :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ ((2 : ℂ) - 1) * DR.propagatorRadial 0 2 1 r) (Ioi 0) :=
  DR.integrableOn_propagator (a := 0) (b := 2) (s := 2) one_pos (by norm_num) (by norm_num)

/-- **[R.15c.1.h10]** The reference transverse value is nonzero at `s = 2`. -/
theorem refValue_two_ne_zero : refValue 2 ≠ 0 := by
  have hs₁ : ∀ n : ℕ, ((2 : ℂ) + 0) / 2 ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    norm_num at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs₂ : ∀ n : ℕ, (2 : ℂ) - ((2 : ℂ) + 0) / 2 ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    norm_num at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  unfold refValue
  rw [DR.radialDR_propagator 0 2 one_pos one_pos hs₁ hs₂]
  simp only [DR.sphereArea, DR.propagatorClosedForm]
  norm_num [Complex.Gamma_one, Complex.Gamma_ofNat_eq_factorial, Real.pi_ne_zero]

/-- **[R.15c.1.h11]** The reference transverse value is continuous at `s = 2`. -/
theorem continuousAt_refValue : ContinuousAt refValue 2 :=
  ((DR.analyticAt_sphereArea 2).mul
    (DR.analyticAt_radialDR refAdm one_pos two_not_mem_closure_poles_refAdm)).continuousAt

/-- **[R.15c.1.h12] One-graph reduction of [R.15a.d4]** (`NOTES/blockers/B61.md`): if, for all
large `Q`, the `d`-extended remainders [R.15a.d2] of the cuts of `G` tend to the 4-d remainder
integral [RG.15] of `G` as `ε → 0`, then `G` has dim-reg continuity [R.15a.d4]. One outer point,
transverse integrand `c(ε) · (r² + 1)^{−2}` with `c(ε)` the summed remainder divided by the
reference value [R.15c.1.h7]. Converse of [R.15a.1]. -/
theorem dimRegContinuityAt_of_tendsto {D : DimReg} {ren : MSbarScheme th D}
    {T : TargetSubgraph th.nf} {k : ℕ} {i : StructFn} {x : Ioo (0 : ℝ) 1} {μr : ℝ}
    {G : FGraph th.nf}
    (h : ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G, remainderValueDExt D th ren.ct T ⟨G, s⟩ i x Q μr ε)
        (𝓝[≠] 0)
        (𝓝 (∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ
          ∂fwdMeasure G))) :
    DimRegContinuityAt ren T k i x μr G := by
  filter_upwards [h] with Q hQ
  set V := fun ε => ∑ s ∈ cutsOf th.nf k G, remainderValueDExt D th ren.ct T ⟨G, s⟩ i x Q μr ε
    with hV
  set L := ∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ren.ct T Γ i x Q μr) ℓ ∂fwdMeasure G
    with hL
  -- the reference value along `s = 2 − 2ε`
  have hlin : Tendsto (fun ε : ℂ => 2 - 2 * ε) (𝓝 0) (𝓝 2) := by
    have : Continuous fun ε : ℂ => 2 - 2 * ε := by fun_prop
    simpa using this.tendsto 0
  have href : Tendsto (fun ε : ℂ => refValue (2 - 2 * ε)) (𝓝 0) (𝓝 (refValue 2)) :=
    continuousAt_refValue.tendsto.comp hlin
  have hrDR : Tendsto (fun ε : ℂ => DR.radialDR refAdm 1 (2 - 2 * ε)) (𝓝 0)
      (𝓝 (DR.radialDR refAdm 1 2)) :=
    (DR.analyticAt_radialDR refAdm one_pos
      two_not_mem_closure_poles_refAdm).continuousAt.tendsto.comp hlin
  have hne : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), refValue (2 - 2 * ε) ≠ 0 :=
    nhdsWithin_le_nhds (href.eventually_ne refValue_two_ne_zero)
  let c : ℂ → ℂ := fun ε => if ε = 0 then L / refValue 2 else V ε / refValue (2 - 2 * ε)
  have hc0 : c 0 = L / refValue 2 := if_pos rfl
  have hc : Tendsto c (𝓝[≠] 0) (𝓝 (c 0)) := by
    rw [hc0]
    refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun ε (hε : ε ≠ 0) => ?_)
      (hQ.div (href.mono_left nhdsWithin_le_nhds) refValue_two_ne_zero)
    simp [c, hε]
  -- the transverse value is the summed remainder
  have htv : ∀ ε, transverseValueD (refAdm.constMul (c ε)) ε = c ε * refValue (2 - 2 * ε) := by
    intro ε
    simp only [transverseValueD, DR.radialDR_constMul, refValue]
    ring
  have hTV : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), transverseValueD (refAdm.constMul (c ε)) ε = V ε := by
    filter_upwards [hne, self_mem_nhdsWithin] with ε hε hε0
    rw [htv]
    show (if ε = 0 then L / refValue 2 else V ε / refValue (2 - 2 * ε)) * _ = _
    rw [if_neg (show ε ≠ 0 from hε0)]
    exact div_mul_cancel₀ _ hε
  have hint : IntegrableOn
      (fun r : ℝ => (r : ℂ) ^ ((2 : ℂ) - 1) * (c 0 * DR.propagatorRadial 0 2 1 r)) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul integrableOn_refAdm (c 0)) (fun r _ => by ring) measurableSet_Ioi
  have hbdV : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖V ε‖ ≤ ‖L‖ + 1 :=
    (hQ.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))).mono fun _ h => h.le
  refine ⟨Unit, inferInstance, Measure.dirac (), fun ε _ r => c ε * DR.propagatorRadial 0 2 1 r,
    fun ε _ => refAdm.constMul (c ε), fun _ => ‖L‖ + 1, integrable_const _,
    ae_of_all _ fun _ => ⟨?_, ?_, hint⟩, ?_, ?_, ?_⟩
  · simp only [DR.radialDR_constMul]
    exact hc.mul (hrDR.mono_left nhdsWithin_le_nhds)
  · rw [DR.poles_constMul]
    exact two_not_mem_closure_poles_refAdm
  · filter_upwards [hTV, hbdV] with ε h1 h2
    exact ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => h1 ▸ h2⟩
  · filter_upwards [hTV] with ε h1
    rw [integral_dirac, h1]
  · rw [integral_dirac, ← DR.radialDR_eq_radialIntegral (refAdm.constMul (c 0)) one_pos hint,
      DR.radialDR_constMul, hc0]
    have h2 := refValue_two_ne_zero
    unfold refValue at h2 ⊢
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h2
    field_simp

/-- **[R.15c.1.h13] Cut by cut:** if every cut of `G` has an integrable 4-d remainder [RG.15] whose
integral is the `ε → 0` limit of its `d`-extended remainder [R.15a.d2], the summed statement of
[R.15c.1.h12] holds. (Integrability of each cut separately is stronger than H5 `integrable`.) -/
theorem tendsto_sum_cuts_of_forall {D : DimReg} {ct : CounterTerms th.nf}
    {T : TargetSubgraph th.nf} {k : ℕ} {i : StructFn} {x Q μr : ℝ} {G : FGraph th.nf}
    (hcut : ∀ s ∈ cutsOf th.nf k G,
      Integrable (fun ℓ : FwdLoop G => regionRemainder th ct T ⟨G, s⟩ i x Q μr ℓ)
          (fwdMeasure G) ∧
        Tendsto (fun ε => remainderValueDExt D th ct T ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0)
          (𝓝 (∫ ℓ : FwdLoop G, regionRemainder th ct T ⟨G, s⟩ i x Q μr ℓ ∂fwdMeasure G))) :
    Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G, remainderValueDExt D th ct T ⟨G, s⟩ i x Q μr ε)
      (𝓝[≠] 0)
      (𝓝 (∫ ℓ, sumCuts k G (fun Γ => regionRemainder th ct T Γ i x Q μr) ℓ ∂fwdMeasure G)) := by
  unfold sumCuts
  rw [integral_finsetSum _ fun s hs => (hcut s hs).1]
  exact tendsto_finsetSum _ fun s hs => (hcut s hs).2

end DISFact
