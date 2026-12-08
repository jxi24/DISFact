import DISFact.Graphs.PartonicAgreementKernels

/-! # Agreement of labelled partonic graph values with the phase-C library -/

namespace DISFact.PartonicEval

open Set Complex MeasureTheory _root_.DISFact.GE

/-- **[G.37.R14.check]** The labelled two-particle quark DIS
contributions give physical `F₂`. Multiplication by `z` acts on the test
function in the pairing with [G.37.R14]. -/
theorem realEmission_agreement (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      FR.pair (partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε) φ) =
      (th.charge f : ℂ) ^ 2 *
        FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) (fun z => (z : ℂ) * φ z) := by
  classical
  let s := twoBodyDISGraphs th.nf
  let C := fun Γ => partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε
  let q2 : ℂ := (th.charge f : ℂ) ^ 2
  change (∑ Γ ∈ s, FR.pair (C Γ) φ) = q2 *
    FR.pair (PartonicR.realC2Coeff μ (Q ^ 2) ε) (fun z => (z : ℂ) * φ z)
  have hε₀ : ε ≠ 0 := by rintro rfl; simp at hε
  have hQ₂ : 0 < Q ^ 2 := pow_pos hQ 2
  have hw : ContinuousOn (fun z : ℝ => (z : ℂ) * φ z) (uIcc 0 1) :=
    continuous_ofReal.continuousOn.mul hφ
  rw [PartonicR.pair_realC2Coeff μ hQ₂ hε₀ hNorm hε hw]
  suffices h :
      (∀ Γ ∈ s, IntervalIntegrable (C Γ).plus volume 0 1 ∧
        (C Γ).delta = (∫ z in (0 : ℝ)..1, (C Γ).plus z) ∧ (C Γ).reg = 0) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, (∑ Γ ∈ s, (C Γ).plus z) =
        q2 * ((z : ℂ) * PartonicR.realC2 μ (Q ^ 2) ε z)) by
    obtain ⟨hgraph, hsum⟩ := h
    calc
      _ = ∑ Γ ∈ s, ∫ z in (0 : ℝ)..1, (C Γ).plus z * φ z := by
        apply Finset.sum_congr rfl
        intro Γ hΓ
        obtain ⟨hi, hd, hr⟩ := hgraph Γ hΓ
        have hc : C Γ = ⟨(∫ z in (0 : ℝ)..1, (C Γ).plus z), (C Γ).plus, 0⟩ := by
          cases hC : C Γ
          simp_all only
        simpa only [← hc] using FR.pair_ofIntegrable hi hφ
      _ = ∫ z in (0 : ℝ)..1, ∑ Γ ∈ s, (C Γ).plus z * φ z :=
        (intervalIntegral.integral_finsetSum fun Γ hΓ =>
          (hgraph Γ hΓ).1.mul_continuousOn hφ).symm
      _ = q2 * ∫ z in (0 : ℝ)..1, PartonicR.realC2 μ (Q ^ 2) ε z * ((z : ℂ) * φ z) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le (by norm_num)]
        intro z hz
        dsimp only
        rw [← Finset.sum_mul, hsum z hz]
        ring
  obtain ⟨hinj, hsupport⟩ := realEmission_labellings th ct f Q μ ε
  have hrelabel := fun i σ => realEmission_relabel_value th ct f i σ Q μ ε hQ hGauge hε hNorm
  constructor
  · intro Γ hΓ
    by_cases hn : C Γ = 0
    · rw [hn]
      exact ⟨IntervalIntegrable.zero, by change 0 = ∫ _ in (0 : ℝ)..1, (0 : ℂ); simp, rfl⟩
    · obtain ⟨i, σ, rfl⟩ := hsupport Γ hΓ hn
      rw [show C (realEmissionLabelling f i σ) =
        C (realEmissionRep f i.1 i.2) from hrelabel i σ]
      exact realEmission_rep_integrable th ct f i Q μ ε hQ hμ hGauge hε hNorm
  · intro z hz
    calc
      _ = (Nat.factorial 5 * Nat.factorial 12 : ℂ) *
          ∑ i : Bool × Bool, (C (realEmissionRep f i.1 i.2)).plus z := by
        apply sum_twoBody_labellings s (fun Γ => (C Γ).plus z)
          (realEmissionLabelling f) _ hinj
        · intro i σ
          exact CutGraph.relabel_mem_disGraphs_twoCuts (realEmissionRep_mem f i.1 i.2) σ.1 σ.2
        · intro Γ hΓ hn
          apply hsupport Γ hΓ
          change C Γ ≠ 0
          exact fun he => hn (by rw [he]; rfl)
        · intro i σ
          exact congrArg (fun c : CoeffFn => c.plus z) (hrelabel i σ)
      _ = _ := realEmission_rep_kernel th ct f Q μ ε hQ hμ hGauge hε hNorm hz

/-- **[G.37.G9.check]** A two-particle gluon-target graph contributes
only to the regular part. -/
private theorem disOneLoop_gluon_twoCuts_parts (th : QCDTheory) (ct : CounterTerms th.nf)
    (Γ : CutGraph th.nf) (Q μ : ℝ) (ε : ℂ) (h₁ h₂ : Fin Γ.g.nH)
    (hc : cutReps (Γ := Γ) = [h₁, h₂]) :
    let C := disOneLoop th radialDimReg ct .gluon Γ .F2 Q μ ε
    C.delta = 0 ∧ C.plus = 0 := by
  classical
  simp only [disOneLoop, hc]
  split_ifs
  · split
    · exact ⟨rfl, rfl⟩
    · split_ifs
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

/-- **[G.37.G9.check]** The labelled fusion graphs sum to the gluon
coefficient, weighted by the squared charge of each produced flavour. -/
theorem gluonFusion_agreement (th : QCDTheory) (ct : CounterTerms th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) (φ : ℝ → ℂ) (hφ : ContinuousOn φ (uIcc 0 1)) :
    (∑ Γ ∈ (disGraphs th.nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2),
      FR.pair (partonicDISValue th radialDimReg ct .gluon Γ .F2 Q μ ε) φ) =
      (∑ f : Fin th.nf, (th.charge f : ℂ) ^ 2) *
        FR.pair (PartonicR.gluonC2Coeff μ (Q ^ 2) ε) (fun z => (z : ℂ) * φ z) := by
  classical
  let s := twoBodyDISGraphs th.nf
  let C := fun Γ => partonicDISValue th radialDimReg ct .gluon Γ .F2 Q μ ε
  let chargeSq : ℂ := ∑ f : Fin th.nf, (th.charge f : ℂ) ^ 2
  change (∑ Γ ∈ s, FR.pair (C Γ) φ) = chargeSq *
    FR.pair (PartonicR.gluonC2Coeff μ (Q ^ 2) ε) (fun z => (z : ℂ) * φ z)
  have hparts (Γ) (hΓ : Γ ∈ s) : (C Γ).delta = 0 ∧ (C Γ).plus = 0 := by
    obtain ⟨hmem, hlen⟩ := Finset.mem_filter.mp hΓ
    have hg : Γ.g.gPower = 2 := by
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
      exact hmem.2
    obtain ⟨h₁, h₂, hc⟩ := List.length_eq_two.mp hlen
    simpa [C, partonicDISValue, hg] using disOneLoop_gluon_twoCuts_parts th ct Γ Q μ ε h₁ h₂ hc
  rw [PartonicR.pair_gluonC2Coeff]
  suffices h :
      (∀ Γ ∈ s, IntervalIntegrable (C Γ).reg volume 0 1) ∧
      (∀ z ∈ Ioo (0 : ℝ) 1, (∑ Γ ∈ s, (C Γ).reg z) =
        chargeSq * ((z : ℂ) * PartonicR.gluonC2 μ (Q ^ 2) ε z)) by
    obtain ⟨hgraph, hsum⟩ := h
    calc
      _ = ∑ Γ ∈ s, ∫ z in (0 : ℝ)..1, (C Γ).reg z * φ z := by
        apply Finset.sum_congr rfl
        intro Γ hΓ
        obtain ⟨hd, hp⟩ := hparts Γ hΓ
        simp [FR.pair, hd, hp]
      _ = ∫ z in (0 : ℝ)..1, ∑ Γ ∈ s, (C Γ).reg z * φ z :=
        (intervalIntegral.integral_finsetSum fun Γ hΓ =>
          (hgraph Γ hΓ).mul_continuousOn hφ).symm
      _ = _ := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_le zero_le_one]
        intro z hz
        dsimp only
        rw [← Finset.sum_mul, hsum z hz]
        ring
  obtain ⟨hinj, hsupport⟩ := gluonFusion_labellings th ct Q μ ε
  have hrelabel := fun i σ => gluonFusion_relabel_value th ct i σ Q μ ε hQ hGauge hε hNorm
  constructor
  · intro Γ hΓ
    by_cases hn : C Γ = 0
    · rw [hn]
      exact IntervalIntegrable.zero
    · obtain ⟨i, σ, rfl⟩ := hsupport Γ hΓ hn
      rw [show C (gluonFusionLabelling i σ) =
        C (gluonFusionRep i.1 i.2.1 i.2.2) from hrelabel i σ]
      exact gluonFusion_rep_integrable th ct i Q μ ε hQ hμ hGauge hε hNorm
  · intro z hz
    calc
      _ = (Nat.factorial 5 * Nat.factorial 12 : ℂ) *
          ∑ i : Fin th.nf × (Bool × Bool), (C (gluonFusionRep i.1 i.2.1 i.2.2)).reg z := by
        apply sum_twoBody_labellings s (fun Γ => (C Γ).reg z) gluonFusionLabelling _ hinj
        · intro i σ
          exact CutGraph.relabel_mem_disGraphs_twoCuts (gluonFusionRep_mem i.1 i.2.1 i.2.2) σ.1 σ.2
        · intro Γ hΓ hn
          apply hsupport Γ hΓ
          change C Γ ≠ 0
          exact fun he => hn (by rw [he]; rfl)
        · intro i σ
          exact congrArg (fun c : CoeffFn => c.reg z) (hrelabel i σ)
      _ = _ := by
        rw [← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun f _ =>
          gluonFusion_rep_kernel th ct f Q μ ε hQ hμ hGauge hε hNorm hz

/-- **[G.37.V6.check]** A single cut in the order-two quark evaluator contributes
only to the endpoint coefficient. -/
private theorem disOneLoop_singleCut_parts (th : QCDTheory) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (Γ : CutGraph th.nf) (Q μ : ℝ) (ε : ℂ)
    (h : Fin Γ.g.nH) (hcut : cutReps (Γ := Γ) = [h]) :
    let C := disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε
    C.plus = 0 ∧ C.reg = 0 := by
  classical
  simp only [disOneLoop, hcut]
  split_ifs
  · split
    · exact ⟨rfl, rfl⟩
    · split_ifs
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩

/-- **[G.37.V6.check]** Each vertex interference gives a one-sided form
factor times the Born endpoint, with the labelling weight of the corrected
graph. The right-side boundary prescription conjugates the form factor
analytically in `ε`. -/
theorem vertex_agreement (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (left : Bool) (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ)
    (hGauge : th.gaugeParam = 1) (hε : ε ≠ 0) (hNorm : ‖ε‖ < 1 / 2) :
    let base := vertexCorrLeft f
    let Γ : CutGraph th.nf :=
      if left then base else
        ⟨{ base.g with field := fun h => (base.g.field h).dual },
          fun v => v == 0 || !base.side v⟩
    let F := fun e => PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) e
    partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      partonicTreeDelta Γ
        ((th.charge f : ℂ) ^ 2 * (if left then F ε else star (F (star ε)))) := by
  dsimp only
  let base := vertexCorrLeft f
  let Γ : CutGraph th.nf :=
    if left then base else
      ⟨{ base.g with field := fun h => (base.g.field h).dual }, fun v => v == 0 || !base.side v⟩
  let C := partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε
  let F := fun e => PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) e
  let expected := partonicTreeDelta Γ
    ((th.charge f : ℂ) ^ 2 * (if left then F ε else star (F (star ε))))
  change C = expected
  have hp : Γ.g.gPower = 2 := by
    cases left <;> simp [Γ, base, FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have hc : ∃ h, cutReps (Γ := Γ) = [h] := by
    cases left <;> dsimp [Γ, base]
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  have hC : C = disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε := by
    simp [C, partonicDISValue, hp]
  obtain ⟨h, hh⟩ := hc
  obtain ⟨hplus, hreg⟩ := disOneLoop_singleCut_parts th ct f Γ Q μ ε h hh
  suffices hd : C.delta = expected.delta by
    rw [← hC] at hplus hreg
    change (⟨C.delta, C.plus, C.reg⟩ : CoeffFn) = ⟨expected.delta, 0, 0⟩
    rw [hd, hplus, hreg]
  obtain ⟨R, hL, hR, L, j, c, hroute, hins, hpoint, hshape⟩ :=
    vertexInterference_route th ct f left Q μ hQ
  have hgraph : Γ.IsDIS ∧ partonicTreeLegs Γ (.quark f) := vertexInterference_admissible f left
  have hend : disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      disEndpoint radialDimReg (disTerm th ct R .F2 Q μ 1 hQ one_pos) L ε := by
    unfold disOneLoop
    rw [dite_eq_left hQ, ite_eq_left hgraph, hroute]
    dsimp only
    rw [hins]
    simp only [Bool.false_eq_true, ite_false, hh, hpoint]
  rw [hC, hend]
  exact vertexInterference_kernel th ct f left Q μ ε hQ hμ hGauge hε hNorm
    R L hL hR j c hroute hshape hpoint

end DISFact.PartonicEval
