import DISFact.Assembly.RemainderPieces
import DISFact.Regions.Hypotheses
import DISFact.DimReg.SplitUVTerms
import DISFact.Graphs.MultiChainD

/-!
# UV subtraction values of the one-loop remainder

The top-region identity gives the decomposition in B21. For terms carrying a pair projection,
the current dimensionally regulated DIS evaluator has zero UV input.
-/

namespace DISFact

open Filter Topology Complex

variable {nf : ℕ} {th : QCDTheory}

/-- **[R.15a.3.h1]** At a top region, the UV-subtraction value is the value of
`(1 − T_H) Γ` minus the sum of the values of `(1 − T_H) C_R Γ` for `R < H`. -/
theorem remainderUVValueD_eq_of_isTop (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf) (i : StructFn) (x Q μr : ℝ)
    {H : Region Γ} (hH : IsTop H) :
    open Classical in
    let U := Finsupp.linearCombination ℂ (termUVValueD (th := th) (Γ := Γ) D)
    let AH := approx T Γ H x Q
    let E := GE.disExpr th ct T Γ i x Q μr
    remainderUVValueD D th ct T Γ i x Q μr =
      (U E - U (AH E)) -
        ∑ R ∈ Finset.univ.filter (· < H),
          (U (regionTermExpr th ct T Γ i x Q μr R) -
            U (AH (regionTermExpr th ct T Γ i x Q μr R))) := by
  classical
  dsimp only
  rw [remainderUVValueD, regionRemainderExpr, Subtraction.remainder_eq_of_isTop _ _ hH,
    Subtraction.beforeRegion]
  simp only [regionTermExpr, LinearMap.toAddMonoidHom_coe, map_sub, map_sum, Finset.sum_sub_distrib]
  abel

/-- **[R.15a.3.h2]** The DIS branch of the current dim-reg evaluator [GE.E26] has empty
open-chain scope on terms carrying a pair projection. -/
theorem preIntegrandD_eq_zero_of_pairProj {Γ : CutGraph nf} (t : GE.Term Γ)
    (hpdf : t.kin.pdf = none) (hpair : t.pairProj ≠ [])
    (K : GE.HardSplit Γ) (η : ℝ) (d : ℂ) : GE.preIntegrandD t K η d = 0 := by
  have he : t.pairProj.isEmpty = false := List.isEmpty_eq_false_iff.mpr hpair
  have hc : GE.openChain t = none := by
    unfold GE.openChain
    split
    · rfl
    · split <;> simp [he]
  rw [GE.preIntegrandD_eq_preIntegrandMCD t hpdf hc]
  exact GE.preIntegrandMCD_of_pairProj_ne_nil t hpair K η d

/-- **[R.15a.3.h3]** The angle-averaged UV input of a pair-projected DIS term is identically zero,
including at the on-shell kinematics. -/
theorem uvBarInput_eq_zero_of_pairProj {Γ : CutGraph nf} (t : GE.Term Γ)
    (hpdf : t.kin.pdf = none) (hpair : t.pairProj ≠ [])
    (j : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) : GE.uvBarInput t j ℓ = 0 := by
  funext ε r
  simp only [GE.uvBarInput, preIntegrandD_eq_zero_of_pairProj t hpdf hpair, mul_zero,
    MeasureTheory.integral_zero, Pi.zero_apply]
  exact tendsto_const_nhds.limUnder_eq

/-- **[R.15a.3.h4]** For the pair-projected DIS terms the differentiability needed by [G.35s.5a]
holds at the on-shell kinematics because the UV log-coefficient family is constant. -/
theorem differentiableAt_uvLogCoeff_of_pairProj {Γ : CutGraph nf} (t : GE.Term Γ)
    (hpdf : t.kin.pdf = none) (hpair : t.pairProj ≠ [])
    (j : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) :
    DifferentiableAt ℂ (fun ε => uvLogCoeff (GE.uvBarInput t j ℓ ε)) 0 := by
  rw [uvBarInput_eq_zero_of_pairProj t hpdf hpair]
  exact differentiableAt_const (𝕜 := ℂ) (x := (0 : ℂ)) (uvLogCoeff (0 : ℝ → ℂ))

/-- **[R.15a.3.h5]** A further approximation preserves the presence of a pair projection. -/
theorem approxTerm_pairProj_ne_nil {Γ : CutGraph nf} (A : Finset (Fin Γ.g.nV))
    (t : GE.Term Γ) (hpair : t.pairProj ≠ []) {u : GE.Term Γ}
    (hu : u ∈ (approxTerm A t).support) : u.pairProj ≠ [] := by
  let S : Set (GE.Term Γ) := {v | v.pairProj ≠ []}
  have hs : approxTerm A t ∈ Finsupp.supported ℂ ℂ S := by
    unfold approxTerm
    split
    · exact Finsupp.single_mem_supported ℂ _ (by simp [S, addPair])
    · exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
        Finsupp.single_mem_supported ℂ _ (by simp [S, addPair])
    · exact Finsupp.single_mem_supported ℂ _ (by simpa [S, kGluonsExcept, momProj, onShellHard])
  exact (Finsupp.mem_supported ℂ _).mp hs hu

/-- **[R.15a.3.h6]** In the ordinary DIS subtraction branch, each term of a second approximation
has the same dim-reg UV-subtraction value as its pair-projected input. Both angle-averaged inputs
are zero in the current evaluator. -/
theorem termUVValueD_eq_of_mem_approxTerm_of_pairProj {Γ : CutGraph th.nf}
    (A : Finset (Fin Γ.g.nV)) {t u : GE.Term Γ}
    (hpair : t.pairProj ≠ []) (hu : u ∈ (approxTerm A t).support)
    (hpdf : t.kin.pdf = none) (hpdfCt : t.pdfCt = none)
    (hct : GE.hasCt (Γ := Γ) = false) :
    termUVValueD (th := th) radialDimReg u = termUVValueD radialDimReg t := by
  have hzero (s : ℂ) : radialDimReg.integral s 0 (fun _ _ => 0) = 0 := by
    rw [DR.radialDimReg_zero_apply]
    · rw [DR.radialDRAny_const, mul_zero]
    · simpa only [DR.radialDRAny_const, mul_zero] using analyticAt_const (v := (0 : ℂ)) (x := s)
  have hv (v : GE.Term Γ) (hp : v.kin.pdf = none) (hpc : v.pdfCt = none)
      (hq : v.pairProj ≠ []) : termUVValueD (th := th) radialDimReg v = 0 := by
    have hlead : uvLead (0 : ℝ → ℂ) = 0 := tendsto_const_nhds.limUnder_eq
    have hlog : uvLogCoeff (0 : ℝ → ℂ) = 0 := by
      simp only [uvLogCoeff, hlead, Pi.zero_apply, sub_zero, mul_zero]
      exact tendsto_const_nhds.limUnder_eq
    have hsub (j : Fin Γ.g.loops) (ε : ℂ) : uvSubValueD (th := th) radialDimReg v j ε = 0 := by
      simp [uvSubValueD, uvBarInput_eq_zero_of_pairProj v hp hq, uvSubtraction, hlead, hlog,
        uvCompensator, hzero]
    funext ε
    have hsum : (v.uvSub.map fun u => uvSubValueD radialDimReg v u.loop ε).sum = 0 :=
      List.sum_eq_zero fun z hz => by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
        exact hsub u.loop ε
    simp [termUVValueD, hp, hpc, hct, hsum]
  obtain ⟨_, _, hk, _, hp⟩ := approxTerm_support_fields A t u hu
  rw [hv u ((congrArg GE.Kin.pdf hk).trans hpdf) (hp.trans hpdfCt)
      (approxTerm_pairProj_ne_nil A t hpair hu),
    hv t hpdf hpdfCt hpair]

/-- **[R.15a.3.h7]** At fixed outer variables, the continued transverse subtraction in [R.15a.d1a]
is a linear combination of two tadpoles. The exceptional dimensions are independent of the
input family, so this formula applies when the input itself varies with `ε`. -/
theorem radialDimReg_uvSubtraction_apply (F : ℂ → ℝ → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (ε : ℂ) {s : ℂ} (h₁ : s ∉ DR.propagatorPoles 0 1) (h₂ : s ∉ DR.propagatorPoles 0 2) :
    radialDimReg.integral s 0 (fun _ ρ => uvSubtraction F μ ε (ρ ^ 2)) =
      uvLogCoeff (F ε) * DR.tadpoleC s 1 ((μ : ℂ) ^ 2) -
        (Real.pi : ℂ) * uvCompensator F * ((μ ^ 2 / Real.pi : ℝ) : ℂ) *
          DR.tadpoleC s 2 ((μ : ℂ) ^ 2) := by
  let m : ℂ := (μ : ℂ) ^ 2
  let f (b : ℂ) := DR.propagatorIntegrandC 0 0 m b
  let A := uvLogCoeff (F ε)
  let C := -((Real.pi : ℂ) * uvCompensator F) * ((μ ^ 2 / Real.pi : ℝ) : ℂ)
  let c := uvLead (F ε)
  have hm : m ∈ slitPlane := DR.sq_mem_slitPlane hμ
  have hf (b : ℂ) : Nonempty (DR.RadialAdmissible (f b 0)) :=
    DR.nonempty_radialAdmissible_propagatorIntegrandC 0 hm b 0
  have hsum : Nonempty (DR.RadialAdmissible (fun ρ => C * f 2 0 ρ + c)) := by
    obtain ⟨B⟩ := hf 2
    obtain ⟨B₀⟩ := DR.nonempty_radialAdmissible_const c
    exact ⟨(B₀.addSmul B C).congr fun ρ _ => add_comm _ _⟩
  have hform : (fun ρ => uvSubtraction F μ ε (ρ ^ 2)) =
      fun ρ => A * f 1 0 ρ + (C * f 2 0 ρ + c) := by
    have hb := congrFun (congrFun (DR.uvBump_eq_smul (r := 0) hμ) 0)
    funext ρ
    have hb' := hb ρ
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Pi.smul_apply,
      smul_eq_mul] at hb'
    simp only [uvSubtraction, hb', C, c, A]
    have h : f 1 0 ρ = (((ρ ^ 2 : ℝ) : ℂ) + m)⁻¹ := by
      simp [f, DR.propagatorIntegrandC, cpow_neg_one]
    rw [h, div_eq_mul_inv]
    ring
  have hrad (b : ℂ) :
      DR.radialDRAny (f b 0) = DR.radialDR (DR.propagatorAdmissibleC 0 b hm) 1 := by
    rw [← DR.radialDRAny_congr (DR.propagatorIntegrandC_zero_eqOn m b)]
    exact funext (DR.radialDRAny_eq (DR.propagatorAdmissibleC 0 b hm))
  have heq : (fun z => DR.sphereArea z *
      DR.radialDRAny (fun ρ => uvSubtraction F μ ε (ρ ^ 2)) z) =ᶠ[𝓝 s]
        fun z => A * DR.tadpoleC z 1 m + C * DR.tadpoleC z 2 m := by
    filter_upwards [(DR.isClosed_propagatorPoles 0 1).isOpen_compl.mem_nhds h₁,
      (DR.isClosed_propagatorPoles 0 2).isOpen_compl.mem_nhds h₂] with z hz₁ hz₂
    rw [hform, DR.radialDRAny_add_smul (hf 1) hsum, DR.radialDRAny_add_smul (hf 2)
      (DR.nonempty_radialAdmissible_const c), DR.radialDRAny_const, add_zero, hrad 1, hrad 2,
      DR.radialDR_propagatorC 0 1 hm one_pos hz₁, DR.radialDR_propagatorC 0 2 hm one_pos hz₂,
      mul_add, mul_left_comm (DR.sphereArea z) A, mul_left_comm (DR.sphereArea z) C,
      DR.sphereArea_mul_propagatorClosedFormC hz₁, DR.sphereArea_mul_propagatorClosedFormC hz₂]
  have ha (b : ℂ) (hb : s ∉ DR.propagatorPoles 0 b) :
      AnalyticAt ℂ (fun z => DR.tadpoleC z b m) s := by
    refine ((DR.analyticAt_sphereArea s).mul
      (DR.analyticAt_propagatorClosedFormC 0 b hm hb)).congr ?_
    filter_upwards [(DR.isClosed_propagatorPoles 0 b).isOpen_compl.mem_nhds hb] with z hz
    exact DR.sphereArea_mul_propagatorClosedFormC (μ := m) hz
  have han : AnalyticAt ℂ (fun z => A * DR.tadpoleC z 1 m + C * DR.tadpoleC z 2 m) s :=
    (analyticAt_const.mul (ha 1 h₁)).add (analyticAt_const.mul (ha 2 h₂))
  rw [DR.radialDimReg_zero_apply _ (han.congr heq.symm), heq.eq_of_nhds]
  dsimp [A, C, m]
  ring

/-- **[R.15a.3.h8]** With the measures in [R.15a.d1a], the transverse subtraction tends to its
MS-bar value: with the compensator normalized by the angular factor `π` (B38 fallback, project lead
2026-12-07) no finite term is left. (Old statement, for the compensator without `π`: the
finite limit `(π − 1) C`.) The factor `W` carries the analytic scale and loop-measure factors
and tends to `1`. -/
theorem tendsto_uvSubtraction_sub_msbar (F : ℂ → ℝ → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (hF : DifferentiableAt ℂ (fun ε => uvLogCoeff (F ε)) 0) :
    let W := fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) *
      ((μ : ℂ) ^ 2) ^ (-ε) / (4 * Real.pi : ℂ) ^ ε
    Tendsto (fun ε : ℂ =>
      (2 * Real.pi : ℂ) ^ (2 * ε) *
        radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ => uvSubtraction F μ ε (ρ ^ 2)) -
        W ε * ((Real.pi : ℂ) * (msbarFactor ε * uvLogCoeff (F 0) / ε)))
      (𝓝[≠] 0) (𝓝 0) := by
  intro W
  let B := fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε * Gamma (1 + ε)
  let A := fun ε => uvLogCoeff (F ε)
  let C := uvCompensator F
  let m : ℂ := (μ : ℂ) ^ 2
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hμ.ne')
  have hp₂ : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hp
  have hp₄ : (4 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hp
  have hW : Tendsto W (𝓝[≠] 0) (𝓝 1) := by
    have h₁ : ContinuousAt (fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε)) 0 :=
      (continuousAt_const_cpow hp₂).comp (by fun_prop)
    have h₂ : ContinuousAt (fun ε : ℂ => (Real.pi : ℂ) ^ (-ε)) 0 :=
      (continuousAt_const_cpow hp).comp (by fun_prop)
    have h₃ : ContinuousAt (fun ε : ℂ => m ^ (-ε)) 0 :=
      (continuousAt_const_cpow hm).comp (by fun_prop)
    have h₄ := continuousAt_const_cpow (b := (0 : ℂ)) hp₄
    have hw : ContinuousAt W 0 := ((h₁.mul h₂).mul h₃).div h₄ (by simp)
    simpa [W] using hw.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hB : Tendsto B (𝓝[≠] 0) (𝓝 1) := by
    have hg : ContinuousAt (fun ε : ℂ => Gamma (1 + ε)) 0 :=
      (DR.analyticAt_Gamma_comp (g := fun ε : ℂ => 1 + ε) (by fun_prop)
        (by norm_num)).continuousAt
    have hb : ContinuousAt B 0 := (continuousAt_const_cpow hp₄).mul hg
    simpa [B] using hb.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hG := tendsto_compensated_sub_msbar hF.hasDerivAt hB
  change Tendsto (fun ε => (4 * Real.pi : ℂ) ^ ε * Gamma ε * A ε - C * B ε -
    msbarFactor ε * A 0 / ε) (𝓝[≠] 0) (𝓝 0) at hG
  have hlim := hW.mul (hG.const_mul (Real.pi : ℂ))
  simp only [mul_zero] at hlim
  refine hlim.congr' ?_
  have hd : Tendsto FR.transverseDim (𝓝[≠] 0) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hd₀ : ContinuousAt FR.transverseDim 0 := by unfold FR.transverseDim; fun_prop
      simpa [FR.transverseDim] using hd₀.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with ε (hε : ε ≠ 0)
      intro he
      exact hε (by change 2 - 2 * ε = 2 at he; linear_combination -he / 2)
  have hpoles (b : ℂ) :
      ∀ᶠ ε in 𝓝[≠] 0, FR.transverseDim ε ∉ DR.propagatorPoles 0 b :=
    hd.eventually ((mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (DR.compl_propagatorPoles_zero_mem_codiscrete b)) 2)
  filter_upwards [hpoles 1, hpoles 2, self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)]
    with ε h₁ h₂ (hε : ε ≠ 0)
  rw [radialDimReg_uvSubtraction_apply F hμ ε h₁ h₂]
  have hhalf : FR.transverseDim ε / 2 = 1 - ε := by unfold FR.transverseDim; ring
  have hΓ2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
  have ht₁ : DR.tadpoleC (FR.transverseDim ε) 1 m =
      ((Real.pi : ℂ) * (Real.pi : ℂ) ^ (-ε)) * Gamma ε * m ^ (-ε) := by
    rw [DR.tadpoleC, hhalf, sub_eq_add_neg 1 ε, cpow_add _ _ hp, cpow_one,
      show 1 - (1 + -ε) = ε by ring, show 1 + -ε - 1 = -ε by ring, Gamma_one, div_one]
  have ht₂ : DR.tadpoleC (FR.transverseDim ε) 2 m =
      ((Real.pi : ℂ) * (Real.pi : ℂ) ^ (-ε)) * Gamma (1 + ε) * (m ^ (-ε) * m⁻¹) := by
    rw [DR.tadpoleC, hhalf, sub_eq_add_neg 1 ε, cpow_add _ _ hp, cpow_one,
      show 2 - (1 + -ε) = 1 + ε by ring, show 1 + -ε - 2 = -ε + -1 by ring,
      hΓ2, div_one, cpow_add _ _ hm, cpow_neg_one]
  rw [ht₁, ht₂]
  dsimp [W, B, A, C, m]
  have hMc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  push_cast
  field_simp [cpow_ne_zero_iff.mpr (Or.inl hp₄), hMc, hp, hε]

/-- **[R.15a.3.h9]** Closed form of the continued transverse subtraction at one dimension: with the
compensator normalized by `π` (B38 fallback), the value is
`W(ε) π (4π)^ε Γ(1 + ε) (A_ε − ε C)/ε`. When `ε ↦ A_ε` is affine, `A_ε − ε C = A₀`, so the
compensator cancels the `O(ε)` part of `A_ε` before any outer integration (B40's `l⁺` endpoint). -/
theorem uvSubtraction_transverse_eq (F : ℂ → ℝ → ℂ) {μ : ℝ} (hμ : 0 < μ) {ε : ℂ} (hε : ε ≠ 0)
    (h₁ : FR.transverseDim ε ∉ DR.propagatorPoles 0 1)
    (h₂ : FR.transverseDim ε ∉ DR.propagatorPoles 0 2) :
    (2 * Real.pi : ℂ) ^ (2 * ε) *
        radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ => uvSubtraction F μ ε (ρ ^ 2)) =
      (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) * ((μ : ℂ) ^ 2) ^ (-ε) *
        (Real.pi : ℂ) * Gamma (1 + ε) *
        ((uvLogCoeff (F ε) - ε * uvCompensator F) / ε) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set m : ℂ := (μ : ℂ) ^ 2 with hm_def
  have hm : m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hμ.ne')
  rw [radialDimReg_uvSubtraction_apply F hμ ε h₁ h₂]
  have hhalf : FR.transverseDim ε / 2 = 1 - ε := by unfold FR.transverseDim; ring
  have hΓ2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Gamma_add_one _ one_ne_zero, Gamma_one, mul_one]
  have ht₁ : DR.tadpoleC (FR.transverseDim ε) 1 m =
      ((Real.pi : ℂ) * (Real.pi : ℂ) ^ (-ε)) * Gamma ε * m ^ (-ε) := by
    rw [DR.tadpoleC, hhalf, sub_eq_add_neg 1 ε, cpow_add _ _ hp, cpow_one,
      show 1 - (1 + -ε) = ε by ring, show 1 + -ε - 1 = -ε by ring, Gamma_one, div_one]
  have ht₂ : DR.tadpoleC (FR.transverseDim ε) 2 m =
      ((Real.pi : ℂ) * (Real.pi : ℂ) ^ (-ε)) * Gamma (1 + ε) * (m ^ (-ε) * m⁻¹) := by
    rw [DR.tadpoleC, hhalf, sub_eq_add_neg 1 ε, cpow_add _ _ hp, cpow_one,
      show 2 - (1 + -ε) = 1 + ε by ring, show 1 + -ε - 2 = -ε + -1 by ring,
      hΓ2, div_one, cpow_add _ _ hm, cpow_neg_one]
  rw [ht₁, ht₂]
  have hΓ : Gamma ε = Gamma (1 + ε) / ε := by
    rw [add_comm, Gamma_add_one _ hε]; field_simp
  rw [hΓ]
  have hMc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  simp only [hm_def]
  push_cast
  field_simp [hMc, hp, hε]

/-- **[R.15a.3.h10]** The dim-reg value [R.15a.d1a] of one UV subtraction, near `ε = 0`
(punctured), is the analytic prefactor of [R.15a.3.h9] times the outer integral of
`A_ε − ε C` (the transverse value pulled out of the outer integrals; no integrability needed). -/
theorem uvSubValueD_radialDimReg_eventually {Γ : CutGraph th.nf} (t : GE.Term Γ)
    (u : Fin Γ.g.loops) (hμ : 0 < t.kin.μ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), uvSubValueD radialDimReg t u ε =
      (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) * ((t.kin.μ : ℂ) ^ 2) ^ (-ε) *
        (Real.pi : ℂ) * Gamma (1 + ε) / ε *
        ∫ b : {k // k ≠ u} → LF.Momentum, ∫ lp : ℝ,
          (uvLogCoeff (GE.uvBarInput t u (GE.withHard u b lp 0) ε) -
            ε * uvCompensator (GE.uvBarInput t u (GE.withHard u b lp 0)))
          ∂MeasureTheory.volume ∂GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1 := by
  have hd : Tendsto FR.transverseDim (𝓝[≠] 0) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hd₀ : ContinuousAt FR.transverseDim 0 := by unfold FR.transverseDim; fun_prop
      simpa [FR.transverseDim] using hd₀.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with ε (hε : ε ≠ 0)
      intro he
      exact hε (by change 2 - 2 * ε = 2 at he; linear_combination -he / 2)
  have hpoles (b : ℂ) :
      ∀ᶠ ε in 𝓝[≠] 0, FR.transverseDim ε ∉ DR.propagatorPoles 0 b :=
    hd.eventually ((mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (DR.compl_propagatorPoles_zero_mem_codiscrete b)) 2)
  filter_upwards [hpoles 1, hpoles 2, self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)]
    with ε h₁ h₂ (hε : ε ≠ 0)
  have hpt (F : ℂ → ℝ → ℂ) := uvSubtraction_transverse_eq F hμ hε h₁ h₂
  have hpt' (F : ℂ → ℝ → ℂ) :
      radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ => uvSubtraction F t.kin.μ ε (ρ ^ 2)) =
        (Real.pi : ℂ) ^ (-ε) * ((t.kin.μ : ℂ) ^ 2) ^ (-ε) * (Real.pi : ℂ) * Gamma (1 + ε) / ε *
          (uvLogCoeff (F ε) - ε * uvCompensator F) := by
    have h2 : (2 * Real.pi : ℂ) ^ (2 * ε) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)))
    apply mul_left_cancel₀ h2
    rw [hpt F]
    ring
  simp only [uvSubValueD, hpt', MeasureTheory.integral_const_mul]
  ring

open MeasureTheory in
/-- **[R.15a.3.h11]** Dominated convergence for a pole times an integral with compensator: if
`V ε = P(ε)/ε · ∫∫ (a_ε − ε ∂_ε a|₀)` with `P` continuous at `0`, `a₀` integrable and the
difference quotients `(a_ε − a₀)/ε − ∂_ε a|₀` dominated by an integrable `g`, then
`V ε − P(ε)/ε · ∫ a₀ → 0`. Abstract form of the `ε → 0` limit in the outer integrals of
[R.15a.d1a] (B21 (c2.i)). -/
theorem tendsto_sub_pole_of_dominated {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] [SFinite μ]
    (a : ℂ → α → β → ℂ) (P V : ℂ → ℂ) (hP : ContinuousAt P 0) (g : α × β → ℝ)
    (hV : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), V ε = P ε / ε *
      ∫ x, ∫ y, (a ε x y - ε * deriv (fun e => a e x y) 0) ∂ν ∂μ)
    (hint : Integrable (fun z : α × β => a 0 z.1 z.2) (μ.prod ν))
    (hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      AEStronglyMeasurable (fun z : α × β => a ε z.1 z.2) (μ.prod ν))
    (hCmeas : AEStronglyMeasurable (fun z : α × β => deriv (fun e => a e z.1 z.2) 0)
      (μ.prod ν))
    (hdiff : ∀ᵐ z ∂μ.prod ν, DifferentiableAt ℂ (fun e => a e z.1 z.2) 0)
    (hg : Integrable g (μ.prod ν))
    (hbd : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ z ∂μ.prod ν,
      ‖(a ε z.1 z.2 - a 0 z.1 z.2) / ε - deriv (fun e => a e z.1 z.2) 0‖ ≤ g z) :
    Tendsto (fun ε => V ε - P ε / ε * ∫ z, a 0 z.1 z.2 ∂μ.prod ν) (𝓝[≠] 0) (𝓝 0) := by
  set m := μ.prod ν
  let Dq : ℂ → α × β → ℂ := fun ε z =>
    (a ε z.1 z.2 - a 0 z.1 z.2) / ε - deriv (fun e => a e z.1 z.2) 0
  have hDmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), AEStronglyMeasurable (Dq ε) m := by
    filter_upwards [hmeas] with ε h
    refine (((h.sub hint.aestronglyMeasurable).mul_const ε⁻¹).sub hCmeas).congr ?_
    filter_upwards with z
    simp [Dq, div_eq_mul_inv]
  have hDint : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), Integrable (Dq ε) m := by
    filter_upwards [hDmeas, hbd] with ε h1 h2
    exact Integrable.mono' hg h1 h2
  have hlim : Tendsto (fun ε => ∫ z, Dq ε z ∂m) (𝓝[≠] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℂ)) g hDmeas hbd
      hg ?_
    · simpa using this
    filter_upwards [hdiff] with z hz
    have h := hz.hasDerivAt.tendsto_slope_zero
    have h' : Tendsto (fun e : ℂ => (a e z.1 z.2 - a 0 z.1 z.2) / e) (𝓝[≠] 0)
        (𝓝 (deriv (fun e => a e z.1 z.2) 0)) := by
      refine h.congr fun e => ?_
      simp [div_eq_inv_mul]
    simpa [Dq] using h'.sub_const (deriv (fun e => a e z.1 z.2) 0)
  have heq : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      V ε - P ε / ε * ∫ z, a 0 z.1 z.2 ∂m = P ε * ∫ z, Dq ε z ∂m := by
    filter_upwards [hV, hDint, self_mem_nhdsWithin] with ε hVε hDε (hε : ε ≠ 0)
    have hpt : (fun z : α × β => a ε z.1 z.2 - ε * deriv (fun e => a e z.1 z.2) 0) =
        fun z => a 0 z.1 z.2 + ε * Dq ε z := by
      funext z; simp only [Dq]; field_simp; ring
    have hi : Integrable
        (fun z : α × β => a ε z.1 z.2 - ε * deriv (fun e => a e z.1 z.2) 0) m := by
      rw [hpt]; exact hint.add (hDε.const_mul ε)
    rw [hVε, ← integral_prod _ hi, hpt, integral_add hint (hDε.const_mul ε), integral_const_mul]
    field_simp
    ring
  have hPt : Tendsto P (𝓝[≠] 0) (𝓝 (P 0)) := hP.tendsto.mono_left nhdsWithin_le_nhds
  have := hPt.mul hlim
  rw [mul_zero] at this
  exact this.congr' (heq.mono fun ε h => h.symm)

/-- **[R.15a.3.h12]** The loop measure with pinned plus components [GE.E31a] is s-finite. -/
instance pinMeasure_sFinite {ι : Type*} [Fintype ι] (pin : ι → Option ℝ) :
    MeasureTheory.SFinite (GE.pinMeasure pin) := by
  have : ∀ i, MeasureTheory.SigmaFinite (match pin i with
      | some x => (MeasureTheory.Measure.dirac x).prod MeasureTheory.volume
      | none => (MeasureTheory.volume : MeasureTheory.Measure LF.Momentum)) := fun i => by
    cases pin i <;> infer_instance
  unfold GE.pinMeasure
  infer_instance

/-- **[R.15a.3.h13]** The dim-reg value [R.15a.d1a] of one UV subtraction is the pole
`P(ε)/ε · ∫ A₀` of [R.15a.3.h10] up to `o(1)` as `ε → 0`, where `A_ε` is the UV coefficient of
[G.35s.d6] on the outer variables `(b, l⁺)` (product of the pinned measure [GE.E31a] and Lebesgue
on `l⁺`), given dominated convergence of the difference quotients `(A_ε − A₀)/ε − C`
([R.15a.3.h11]). When `A_ε` is affine in `ε` (B40 "Done") the quotient is `0` and `g = 0`. -/
theorem uvSubValueD_sub_pole_tendsto {Γ : CutGraph th.nf} (t : GE.Term Γ) (u : Fin Γ.g.loops)
    (hμ : 0 < t.kin.μ) (g : ({k // k ≠ u} → LF.Momentum) × ℝ → ℝ)
    (hint : MeasureTheory.Integrable
      (fun z => uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0))
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hmeas : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), MeasureTheory.AEStronglyMeasurable
      (fun z => uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε))
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hCmeas : MeasureTheory.AEStronglyMeasurable
      (fun z => uvCompensator (GE.uvBarInput t u (GE.withHard u z.1 z.2 0)))
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hdiff : ∀ᵐ z ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume,
      DifferentiableAt ℂ (fun e => uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) e)) 0)
    (hg : MeasureTheory.Integrable g
      ((GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume))
    (hbd : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ᵐ z ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod
      MeasureTheory.volume,
      ‖(uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) ε) -
          uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)) / ε -
        uvCompensator (GE.uvBarInput t u (GE.withHard u z.1 z.2 0))‖ ≤ g z) :
    Tendsto (fun ε => uvSubValueD radialDimReg t u ε -
        (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) * ((t.kin.μ : ℂ) ^ 2) ^ (-ε) *
          (Real.pi : ℂ) * Gamma (1 + ε) / ε *
          ∫ z, uvLogCoeff (GE.uvBarInput t u (GE.withHard u z.1 z.2 0) 0)
            ∂(GE.pinMeasure fun k : {k // k ≠ u} => GE.pinPlus t k.1).prod MeasureTheory.volume)
      (𝓝[≠] 0) (𝓝 0) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : ((t.kin.μ : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hμ.ne')
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hp
  have hP : ContinuousAt (fun ε : ℂ => (2 * Real.pi : ℂ) ^ (2 * ε) * (Real.pi : ℂ) ^ (-ε) *
      ((t.kin.μ : ℂ) ^ 2) ^ (-ε) * (Real.pi : ℂ) * Gamma (1 + ε)) 0 := by
    have hΓ : ContinuousAt (fun ε : ℂ => Gamma (1 + ε)) 0 := by
      have := (Complex.differentiableAt_Gamma (1 + 0) (fun m => by
        intro h; have := congrArg Complex.re h; simp at this
        linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])).continuousAt
      exact this.comp (f := fun ε : ℂ => 1 + ε) (by fun_prop)
    refine ContinuousAt.mul (ContinuousAt.mul ?_ continuousAt_const) hΓ
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · exact (Continuous.const_cpow (f := fun ε : ℂ => 2 * ε) (by fun_prop) (Or.inl h2)).continuousAt
    · exact (Continuous.const_cpow (f := fun ε : ℂ => -ε) (by fun_prop) (Or.inl hp)).continuousAt
    · exact (Continuous.const_cpow (f := fun ε : ℂ => -ε) (by fun_prop) (Or.inl hm)).continuousAt
  exact tendsto_sub_pole_of_dominated _ _
    (fun ε b lp => uvLogCoeff (GE.uvBarInput t u (GE.withHard u b lp 0) ε)) _ _ hP g
    (uvSubValueD_radialDimReg_eventually t u hμ) hint hmeas hCmeas hdiff hg hbd

/-- **[R.15a.3.p1] The quark-field counterterm insertion on a line** (B53 route (i)): in any Dirac
algebra, `k̸ (c k̸) k̸ = c k² k̸`, so the `ctQuark` vertex [N.CT1] between two propagators `k̸/k²`
reduces the chain to `c k̸/k²` (in `d` dimensions). -/
theorem slash_smul_slash_mul_slash {d : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V] {A : Type*}
    [Ring A] [Algebra ℂ A] (D : DiracTraceRules d V A) (c : ℂ) (k : V) :
    D.γ k * (c • D.γ k) * D.γ k = (c * D.g k k) • D.γ k := by
  rw [mul_smul_comm, smul_mul_assoc, D.slash_mul_self, ← Algebra.smul_def, smul_smul]

/-- **[R.15a.3.p2a]** A term with a pair projection is outside the chain scope [GE.E24]:
`openChain` is `none` (B54). -/
theorem openChain_of_pairProj_ne_nil {Γ : CutGraph nf} (t : GE.Term Γ) (h : t.pairProj ≠ []) :
    GE.openChain t = none := by
  have he : t.pairProj.isEmpty = false := by
    cases hp : t.pairProj with
    | nil => exact absurd hp h
    | cons _ _ => rfl
  unfold GE.openChain
  split
  · rfl
  · split
    · rfl
    · simp [he]

/-- **[R.15a.3.p2b]** A DIS term (no PDF kinematics) with a pair projection has `d`-dimensional
pre-integrand `0` (B54: the approximated terms of the counterterm graphs). -/
theorem preIntegrandD_of_pairProj_ne_nil {Γ : CutGraph nf} (t : GE.Term Γ)
    (hpdf : t.kin.pdf = none) (h : t.pairProj ≠ []) (H : GE.HardSplit Γ) (η : ℝ) (d : ℂ) :
    GE.preIntegrandD t H η d = 0 := by
  rw [GE.preIntegrandD_eq_preIntegrandMCD t hpdf (openChain_of_pairProj_ne_nil t h)]
  exact GE.preIntegrandMCD_of_pairProj_ne_nil t h H η d

/-- **[R.15a.3.p2c]** A term with tree hard shape whose pre-integrand vanishes has
dim-reg value [GE.15d] `0` (B54). -/
theorem termEvalDBare_of_preIntegrandD_eq_zero {Γ : CutGraph nf} (D : DimReg) (t : GE.Term Γ)
    (htree : GE.hardShape t.route = .tree)
    (h0 : ∀ H η d, GE.preIntegrandD t H η d = 0) (ε : ℂ) :
    GE.termEvalDBare D t ε = 0 := by
  unfold GE.termEvalDBare
  split_ifs
  · rfl
  · rw [htree]
    simp only [GE.termEvalDAt, h0, mul_zero, MeasureTheory.integral_zero]
    rw [tendsto_const_nhds.limUnder_eq, mul_zero]

/-- **[R.15a.3.p2g] The `iη` factor of a counterterm insertion drops out under the integral**
(B54, step 4): for an integrable `f` and a real `g` that is nonzero almost everywhere,
`∫ f · g/(g + iη) → ∫ f` as `η → 0⁺` (dominated convergence, `|g/(g + iη)| ≤ 1`). With `g = k²` this
is the limit that pairs the `ctQuark` graph with its `ctCurrent` partner. -/
theorem tendsto_integral_mul_div_add_I {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f : α → ℂ} {g : α → ℝ} (hf : MeasureTheory.Integrable f μ) (hg : Measurable g)
    (h0 : ∀ᵐ a ∂μ, g a ≠ 0) :
    Tendsto (fun η : ℝ => ∫ a, f a * ((g a : ℂ) / ((g a : ℂ) + η * I)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ a, f a ∂μ)) := by
  have hle : ∀ (η : ℝ) (a : α), ‖(g a : ℂ) / ((g a : ℂ) + η * I)‖ ≤ 1 := by
    intro η a
    rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    have := Complex.abs_re_le_norm ((g a : ℂ) + η * I)
    simpa using this
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun a => ‖f a‖) ?_ ?_
    hf.norm ?_
  · refine Eventually.of_forall fun η => hf.aestronglyMeasurable.mul ?_
    exact (by fun_prop : Measurable fun a => (g a : ℂ) / ((g a : ℂ) + η * I)).aestronglyMeasurable
  · refine Eventually.of_forall fun η => Eventually.of_forall fun a => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hle η a)
  · filter_upwards [h0] with a ha
    have hga : (g a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hden : Tendsto (fun η : ℝ => (g a : ℂ) + (η : ℂ) * I) (𝓝 0) (𝓝 (g a : ℂ)) := by
      have := ((Complex.continuous_ofReal.tendsto (0 : ℝ)).mul_const I).const_add (g a : ℂ)
      rwa [Complex.ofReal_zero, zero_mul, add_zero] at this
    have hlim := ((tendsto_const_nhds (x := (g a : ℂ))).div hden hga).const_mul (f a)
    rw [div_self hga, mul_one] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds

end DISFact
