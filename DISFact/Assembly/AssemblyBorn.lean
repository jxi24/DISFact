import DISFact.Assembly.Coefficient
import DISFact.Graphs.TreePdfCollins

/-!
# Born matching in P4

The hard cut fixes an incoming momentum fraction. The tree coefficient acts by evaluating
the target PDF at the argument of the convolution.
-/

namespace DISFact

open Filter Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.h1]** At positive finite `Q`, the fraction from the exact Q9 photon is strictly smaller than
Bjorken `x` for a massive target. This is the pre-B68 projected Born cut fraction. -/
theorem bornCutFraction_lt_bjorken (T : TargetSubgraph th.nf) {x Q : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) :
    -(GE.photonMom T.Pplus T.m x Q).plus / T.Pplus < x := by
  have hm := T.m_pos
  have hcor : 0 < 4 * x ^ 2 * T.m ^ 2 / Q ^ 2 := by positivity
  have hs := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)
    (show 1 < 1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2 by linarith)
  rw [Real.sqrt_one] at hs
  simp only [GE.photonMom, neg_neg, mul_div_cancel_right₀ _ T.Pplus_pos.ne']
  unfold GE.xNachtmann
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hx (sub_pos.mpr hs)]

/-- **[P4.h2]** The regulated partonic DIS sum at order zero is a scale-independent pure delta
with the sum of the labelled graph weights in [G.37.E7]. -/
theorem partonicDISSum_tree_eq_delta (ren : MSbarScheme th D) (i : StructFn)
    (a : Parton th.nf) (Q μ : ℝ) (ε : ℂ) :
    partonicDISSum ren 0 a i Q μ ε =
      ⟨∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta, 0, 0⟩ := by
  classical
  have htree (Γ : CutGraph th.nf) (hΓ : Γ ∈ disGraphs th.nf 0) :
      PartonicEval.disTree th a Γ i = partonicDISValue th D ren.ct a Γ i Q μ ε := by
    simp only [disGraphs, Set.Finite.mem_toFinset] at hΓ
    exact PartonicEval.disTree_eq th D ren.ct a Γ i Q μ ε hΓ.2
  have hp (Γ : CutGraph th.nf) : (PartonicEval.disTree th a Γ i).plus = 0 ∧
      (PartonicEval.disTree th a Γ i).reg = 0 := by
    unfold PartonicEval.disTree
    split <;> cases a <;> exact ⟨rfl, rfl⟩
  unfold partonicDISSum coeffGraphSum
  simp only [show ¬((0 : ℕ) = 2) by decide, ↓reduceIte]
  congr 1
  · exact Finset.sum_congr rfl fun Γ hΓ => congrArg CoeffFn.delta (htree Γ hΓ).symm
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [← htree Γ hΓ, (hp Γ).1]; rfl
  · funext z
    exact Finset.sum_eq_zero fun Γ hΓ => by rw [← htree Γ hΓ, (hp Γ).2]; rfl

/-- **[P4.h3]** The order-zero coefficient chosen by [A.1] is the pure Born delta for each
parton, with the labelled weights from [P4.h2]. -/
theorem coeff_tree_eq_delta (ren : MSbarScheme th D) (i : StructFn) (a : Parton th.nf)
    (rr rf : ℝ) : coeff ren 0 i a rr rf =
      ⟨∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta, 0, 0⟩ := by
  let c := ∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta
  have hpair (prev : ℕ → Parton th.nf → CoeffFn) :
      coeffEpsPairing ren 0 i a rr rf prev = fun _ φ x => c * φ x := by
    funext ε φ x
    simp [coeffEpsPairing, partonicDISSum_tree_eq_delta, conv, c]
  unfold coeff
  rw [coeffRec, hpair]
  apply chooseCoeff_eq_delta
  · refine ⟨⟨CoeffFn.regular_zero.plus_int, CoeffFn.regular_zero.plus_weighted,
      CoeffFn.regular_zero.reg_int⟩, fun φ _ x _ => ?_⟩
    simp [conv, c]
  · intro c' hc'
    have ht := hc'.2 (fun _ => 1) contDiff_const (1 / 2) (by constructor <;> norm_num)
    simp [conv] at ht
    exact ht.symm

/-- **[P4.h4]** The renormalized quark and antiquark tree PDFs are the two Collins target
slices at the specified momentum fraction, by [R.14] and [GE.E33ad/ae]. -/
theorem pdf_tree_eq_collins (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (μf μr ξ : ℝ) :
    pdf ren T 0 (.quark f) μf μr ξ = collinsTreePdf T (T.treeQuarkDensity f) ξ ∧
    pdf ren T 0 (.antiquark f) μf μr ξ = collinsTreePdf T (T.treeAntiquarkDensity f) ξ := by
  let k := GE.disKin th ren.ct T .F2 ξ μr μr
  have hbare (a : Parton th.nf) (ε : ℂ) :
      ren.pdfBare T 0 a μr ε ξ = GE.treePdfD D k a ε ξ :=
    (GE.treePdfD_eq_sum_pdfGraphValue D k a ε ξ).symm
  constructor
  · rw [pdf_zero ren hren]
    apply Filter.Tendsto.limUnder_eq
    simpa only [hbare, GE.treePdfD_quark_eq_collins, k, GE.disKin] using
      (tendsto_const_nhds (x := collinsTreePdf T (T.treeQuarkDensity f) ξ)
        (f := 𝓝[≠] (0 : ℂ)))
  · rw [pdf_zero ren hren]
    apply Filter.Tendsto.limUnder_eq
    simpa only [hbare, GE.treePdfD_antiquark_eq_collins, k, GE.disKin] using
      (tendsto_const_nhds (x := collinsTreePdf T (T.treeAntiquarkDensity f) ξ)
        (f := 𝓝[≠] (0 : ℂ)))

/-- **[P4.h5]** The Born part of the regulated factorized sum converges by the fixed-fraction
PDF limit [R.13]. -/
theorem tendsto_sum_conv_coeff_tree (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {K : ℕ} (hfin : ren.FiniteFor T K)
    {k : ℕ} (hk : k ≤ K) (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (rr rf : ℝ)
    {μf μr : ℝ} (hμf : 0 < μf) (hμr : 0 < μr) :
    Tendsto (fun ε => ∑ a, conv (coeff ren 0 i a rr rf) (ren.pdfRenEps T k a μf μr ε) x)
      (𝓝[≠] 0) (𝓝 (∑ a, conv (coeff ren 0 i a rr rf) (pdf ren T k a μf μr) x)) := by
  refine tendsto_finsetSum _ fun a _ => ?_
  simpa [coeff_tree_eq_delta, conv] using
    (tendsto_pdfRenEps ren hren T hT hfin hk a x.2.1 x.2.2.le hμf hμr).const_mul
      (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta)

/-- **[P4.h6]** Under H2 the regulated order-two PDF splits into the order-two bare PDF and
the one-loop MS-bar insertion on the bare tree PDF, with the factorization-scale power. -/
theorem pdfRenEps_two_eq_bare_add_ct (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (a : Parton th.nf) (μf μr : ℝ) (ε : ℂ) (ξ : ℝ) :
    ren.pdfRenEps T 2 a μf μr ε ξ = ren.pdfBare T 2 a μr ε ξ +
      ∑ b, ((μf / μr : ℝ) : ℂ) ^ (-2 * ε : ℂ) *
        conv (ren.Z 1 a b ε) (ren.pdfBare T 0 b μr ε) ξ := by
  classical
  rw [ren.pdfRenEps_two]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp [hren.Z_zero, conv_deltaOne]
  · intro b _ hb
    simp [hren.Z_zero, Ne.symm hb, conv_zero]
  · simp

variable {nf : ℕ}

/-- **[P4.h7.h1]** A leading-power DIS term routes the virtual photon with
`q⁺ = −xP⁺` and `q⁻ = Q²/(2xP⁺)`. -/
theorem bornHardPhoton {Γ : CutGraph nf} (t : GE.Term Γ) (ht : t.leadingPower = true) :
    t.factorTerm.kin.q =
      ⟨-(t.kin.x * t.kin.T.Pplus), t.kin.Q ^ 2 / (2 * t.kin.x * t.kin.T.Pplus), 0⟩ := by
  have hx : GE.xNachtmann 0 t.kin.x t.kin.Q = t.kin.x := by norm_num [GE.xNachtmann]
  simp [GE.Term.factorTerm, GE.Kin.q, ht, GE.photonMom, hx]

/-- **[P4.h7.h2]** In the Born cut, the projected propagator at zero incoming plus momentum
carries just the photon. The on-shell hard map fixes the incoming plus momentum at `xP⁺`
and preserves its exact solved minus and transverse components. -/
theorem bornHardMap_eq_bjorken {Γ : CutGraph nf} (t : GE.Term Γ)
    (ℓ : LoopMomenta Γ) (m : GE.FreeLoop t → ℝ) (j : Fin Γ.g.loops)
    (i : Fin (GE.cutReps (Γ := Γ)).length)
    (ht : t.leadingPower = true) (hj : t.hardPlus = some j) (hi : GE.hardCut t j = some i)
    (hα : GE.plusCoeff t j ((GE.cutReps (Γ := Γ)).get i) ≠ 0)
    (hzero : ∀ L : GE.FullLoop Γ, (L j).plus = 0 →
      t.factorTerm.propMom ((GE.cutReps (Γ := Γ)).get i) L = t.factorTerm.kin.q) :
    ((GE.hardMap t 0 0 ℓ m).1 j).plus * GE.plusCoeff t j ((GE.cutReps (Γ := Γ)).get i) =
      t.kin.x * t.kin.T.Pplus ∧
    ((GE.hardMap t 0 0 ℓ m).1 j).minus = (GE.assembleD t 0 0 ℓ m j).minus ∧
    ((GE.hardMap t 0 0 ℓ m).1 j).perp = (GE.assembleD t 0 0 ℓ m j).perp := by
  have hp := hzero (Function.update (GE.assembleD t 0 0 ℓ m) j
    ⟨0, (GE.assembleD t 0 0 ℓ m j).minus, (GE.assembleD t 0 0 ℓ m j).perp⟩) (by simp)
  simp only [GE.hardMap, hj, hi, Function.update_self, hp, bornHardPhoton t ht]
  simp
  exact div_mul_cancel₀ _ hα

/-- **[P4.h7.h3]** The massless Born metric-projector coefficient is
`1 / (d - 2)` for F₁ and `2x / (d - 2)` for F₂. -/
theorem bornHardPhotonSplit_metric (Pplus x Q : ℝ) (i : StructFn) (d : ℂ)
    (hP : Pplus ≠ 0) (hx : x ≠ 0) (hQ : Q ≠ 0) :
    (GE.photonSplit d ⟨Pplus, 0, 0⟩ ⟨-(x * Pplus), Q ^ 2 / (2 * x * Pplus), 0⟩ Q i).1 =
      (if i = .F1 then 1 else 2 * (x : ℂ)) / (d - 2) := by
  cases i
  · simp [GE.photonSplit]
  · have hPc : (Pplus : ℂ) ≠ 0 := by exact_mod_cast hP
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
    simp [GE.photonSplit, LC.dot]
    by_cases hd : d - 2 = 0
    · simp [hd]
    field_simp

/-- **[P4.h7.h4]** For the massless Born cut, the momentum-projector numerator
is proportional to the slash of the lightlike projector vector. -/
theorem bornHardPhotonSplit_momenta (Pplus qm : ℝ) :
    DiracModel4.γ (GE.cvec ⟨Pplus, 0, 0⟩) * DiracModel4.γ (GE.cvec ⟨0, qm, 0⟩) *
      DiracModel4.γ (GE.cvec ⟨Pplus, 0, 0⟩) =
      (2 * (Pplus : ℂ) * qm) • DiracModel4.γ (GE.cvec ⟨Pplus, 0, 0⟩) := by
  let P : Fin 4 → ℂ := GE.cvec ⟨Pplus, 0, 0⟩
  let v : Fin 4 → ℂ := GE.cvec ⟨0, qm, 0⟩
  change DiracModel4.γ P * DiracModel4.γ v * DiracModel4.γ P =
    (2 * (Pplus : ℂ) * qm) • DiracModel4.γ P
  have hP : DiracModel4.g P P = 0 := by simp [P, GE.g_cvec, LC.dot]
  have hv : DiracModel4.g P v = (Pplus : ℂ) * qm := by simp [P, v, GE.g_cvec, LC.dot]
  rw [mul_assoc, DiracModel4.slash_swap P v, hv, mul_sub,
    ← mul_assoc (DiracModel4.γ P) (DiracModel4.γ P) (DiracModel4.γ v),
    DiracModel4.slash_mul_self, hP]
  simp [mul_smul_comm, mul_assoc]

/-- **[P4.h7.h5]** The massless Born photon trace, including the spin projection,
hard-cut Jacobian and hadronic tensor factor, contributes `1/2` for F₁ and
`x` for F₂ before multiplying by charge squared or graph weights. -/
theorem bornHardPhotonTrace (Pplus x Q : ℝ) (i : StructFn) (d : ℂ)
    (hP : Pplus ≠ 0) (hx : x ≠ 0) (hQ : Q ≠ 0) (hd : d ≠ 2) :
    let qm := Q ^ 2 / (2 * x * Pplus)
    let P := GE.cvec ⟨Pplus, 0, 0⟩
    let v := GE.cvec ⟨0, qm, 0⟩
    let n := GE.cvec ⟨1, 0, 0⟩
    let ab := GE.photonSplit d ⟨Pplus, 0, 0⟩ ⟨-(x * Pplus), qm, 0⟩ Q i
    GE.D4.tr (((-ab.1) • ((2 - d) • GE.D4.γ v) +
      ab.2 • (GE.D4.γ P * GE.D4.γ v * GE.D4.γ P)) * GE.D4.γ n) /
      (8 * (qm : ℂ)) = if i = .F1 then 1 / 2 else (x : ℂ) := by
  dsimp only
  set qm : ℝ := Q ^ 2 / (2 * x * Pplus) with hqm_def
  have hqm : (qm : ℂ) ≠ 0 := by
    rw [hqm_def]
    exact_mod_cast div_ne_zero (pow_ne_zero 2 hQ) (mul_ne_zero (mul_ne_zero two_ne_zero hx) hP)
  rw [bornHardPhotonSplit_metric Pplus x Q i d hP hx hQ,
    bornHardPhotonSplit_momenta Pplus qm, add_mul]
  simp only [smul_mul_assoc, map_add, map_smul, smul_eq_mul, GE.D4.tr_two, GE.g_cvec, LC.dot,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, inner_zero_left, sub_zero,
    Complex.ofReal_zero]
  cases i <;> simp <;> field_simp <;> ring

end DISFact
