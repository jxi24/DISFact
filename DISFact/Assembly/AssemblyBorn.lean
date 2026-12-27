import DISFact.Assembly.Coefficient
import DISFact.Assembly.PartnerIdentity
import DISFact.Assembly.PartnerIdentityAntiLift
import DISFact.Assembly.PartnerIdentityLift
import DISFact.Graphs.PairChainDExamples
import DISFact.Graphs.PairChainNest
import DISFact.Graphs.PairFlow
import DISFact.Graphs.BridgeCutSign
import DISFact.Graphs.TreePdfCollins
import Mathlib.Data.List.FinRange
import Mathlib.MeasureTheory.Function.JacobianOneDim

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
    (ren.pdfBare_of_ne_two T (by decide) a μr ε ξ).trans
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
  have hmom : GE.D4.γ (GE.cvec ⟨Pplus, 0, 0⟩) * GE.D4.γ (GE.cvec ⟨0, qm, 0⟩) *
      GE.D4.γ (GE.cvec ⟨Pplus, 0, 0⟩) =
      (2 * (Pplus : ℂ) * qm) • GE.D4.γ (GE.cvec ⟨Pplus, 0, 0⟩) :=
    bornHardPhotonSplit_momenta Pplus qm
  have hv : GE.D4.g (GE.cvec ⟨0, qm, 0⟩) (GE.cvec ⟨1, 0, 0⟩) = (qm : ℂ) := by
    change DiracModel4.g _ _ = _
    simp [GE.g_cvec, LC.dot]
  have hp : GE.D4.g (GE.cvec ⟨Pplus, 0, 0⟩) (GE.cvec ⟨1, 0, 0⟩) = 0 := by
    change DiracModel4.g _ _ = _
    simp [GE.g_cvec, LC.dot]
  rw [bornHardPhotonSplit_metric Pplus x Q i d hP hx hQ, hmom, add_mul]
  simp only [smul_mul_assoc, map_add, map_smul, smul_eq_mul, GE.D4.tr_two, hv, hp, mul_zero,
    add_zero]
  cases i <;> simp <;> field_simp [hqm, sub_ne_zero.mpr hd] <;> ring

open _root_.DISFact.GE in
/-- **[P4.h7.h6]** The canonical antiquark handbag selects the pair of target legs `0`, `1`
and traverses the physical cut in the reverse fermion-flow direction. -/
theorem antiHandbag_approxTerm_chain (f : Fin nf) (k : GE.Kin nf) (hk : k.pdf = none)
    (R : GE.MomentumRouting (GE.antiHandbagB f)) :
    let t := GE.Term.base k R
    let u := addPair (.quark 0 1) (kGluonsExcept {0} ∅ (onShellHard (momProj {0} t)))
    approxTerm {0} t = Finsupp.single u 1 ∧ GE.pairChain u = some [1, 5, 3] := by
  dsimp only
  have ⟨hL, hR⟩ : quarkAttach (antiHandbagB f) {0} true = {0} ∧
      quarkAttach (antiHandbagB f) {0} false = {1} := by
    constructor <;> ext h <;> fin_cases h <;>
      simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ,
        true_and, Finset.mem_singleton] <;>
      simp [CutGraph.isQuarkLike, FieldKind.dual]
  constructor
  · simp only [approxTerm, hL, hR, Finset.toList_singleton]
  · let u := addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))
    have hc : openChain (Term.base k R) = some [1, 5, 3] := by
      simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
        findField, List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]
    have hu : openChain {u with pairProj := []} = some [1, 5, 3] :=
      (openChain_congr _ (Term.base k R) rfl rfl).trans hc
    change pairChain u = _
    have hp : u.pairProj = [.quark 0 1] := rfl
    simp only [pairChain, hp, hu]
    rfl

/-- **[P4.h7.h7]** The two canonical Born handbags each have `3! · 6!` labellings. -/
theorem card_bornHandbagLabellings (f : Fin nf) :
    (CtGraphs.labellings (handbag f)).card = Nat.factorial 3 * Nat.factorial 6 ∧
    (CtGraphs.labellings (GE.antiHandbagB f)).card = Nat.factorial 3 * Nat.factorial 6 := by
  constructor <;> apply CtGraphs.card_labellings_of_rigid
  all_goals intro a b; fin_cases a <;> fin_cases b <;> simp [FieldKind.dual]

/-- **[P4.h7.h8]** Relabelling preserves the external-leg test for a Born coefficient. -/
theorem partonicTreeLegs_relabel {Γ : CutGraph nf} (a : Parton nf)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    partonicTreeLegs (Γ.relabel σV σH) a ↔ partonicTreeLegs Γ a := by
  let p (h : Fin Γ.g.nH) := Γ.g.kind (Γ.g.vtx h) == .target
  let g (h : Fin Γ.g.nH) := (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))
  have hp := ((Equiv.Perm.map_finRange_perm σH.symm).filter p).map g
  have he := Multiset.coe_eq_coe.mpr hp
  simp only [List.filter_map, List.map_map, Function.comp_def] at he
  unfold partonicTreeLegs
  simpa [CutGraph.relabel, p, g] using congrArg
    (fun m : Multiset (FieldKind nf × Bool) => m = {(a.toField, true), (a.toField.dual, false)}) he

/-- **[P4.h7.h9]** For the canonical quark and antiquark handbags, summing the labelled
partonic endpoints cancels the factorials in each endpoint weight. -/
theorem sum_bornHandbagLabellings_delta (th : QCDTheory) (f : Fin th.nf) (i : StructFn) :
    let c := (th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)
    (∑ Γ ∈ CtGraphs.labellings (handbag f),
      (PartonicEval.disTree th (.quark f) Γ i).delta) = c ∧
    (∑ Γ ∈ CtGraphs.labellings (GE.antiHandbagB f),
      (PartonicEval.disTree th (.antiquark f) Γ i).delta) = c := by
  classical
  dsimp only
  have hsum (Γ : CutGraph th.nf) (hΓ : Γ.IsDIS) (a : Parton th.nf)
      (ha : a = .quark f ∨ a = .antiquark f) (hlegs : partonicTreeLegs Γ a)
      (hcard : (CtGraphs.labellings Γ).card = Γ.g.nV.factorial * Γ.g.nH.factorial) :
      (∑ Γ' ∈ CtGraphs.labellings Γ, (PartonicEval.disTree th a Γ' i).delta) =
        (th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1) := by
    have hcon : ∀ Γ' ∈ CtGraphs.labellings Γ, (PartonicEval.disTree th a Γ' i).delta =
        ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) /
          ((Γ.g.nV.factorial : ℂ) * (Γ.g.nH.factorial : ℂ)) := by
      intro Γ' hΓ'
      simp only [CtGraphs.labellings, Finset.mem_image] at hΓ'
      rcases hΓ' with ⟨⟨σV, σH⟩, -, rfl⟩
      have hh := (partonicTreeLegs_relabel a σV σH).mpr hlegs
      rw [PartonicEval.disTree.eq_def, if_pos ⟨hΓ.relabel σV σH, hh⟩]
      rcases ha with rfl | rfl <;> cases i <;> norm_num [partonicTreeDelta, CutGraph.relabel]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul]
    have hv : (Γ.g.nV.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hh : (Γ.g.nH.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  exact ⟨hsum _ (handbag_isDIS f) _ (Or.inl rfl) rfl (card_bornHandbagLabellings f).1,
    hsum _ ((Set.Finite.mem_toFinset _).mp (BornCheck.antiHandbag_mem_disGraphs f)).1 _
      (Or.inr rfl) rfl (card_bornHandbagLabellings f).2⟩

open _root_.DISFact.GE in
/-- **[P4.h7.h10]** The two canonical projected Born pre-integrands use the target-line
contraction at leading power. Both have target vertex `0`, with opposite chain orientations. -/
theorem bornHandbag_preIntegrandD (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) (S : MomentumRouting (antiHandbagB f))
    (H : HardSplit (handbag f)) (A : HardSplit (antiHandbagB f)) (η : ℝ) (d : ℂ) :
    let t := addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k R))))
    let u := addPair (.quark 0 1) (kGluonsExcept {0} ∅
      (onShellHard (momProj {0} (Term.base k S))))
    preIntegrandD t H η d = preIntegrandPPT t H η d [0, 2, 4] 0 ∧
    preIntegrandD u A η d = preIntegrandPPT u A η d [1, 5, 3] 0 := by
  intro t u
  have ht : pairChain t = some [0, 2, 4] := by
    apply pairChain_handbag_approxTerm f k hk R
    rw [handbag_approxTerm, Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  have hu : pairChain u = some [1, 5, 3] := (antiHandbag_approxTerm_chain f k hk S).2
  constructor
  · rw [preIntegrandD_of_pairProj t hk (List.cons_ne_nil _ _)]
    exact preIntegrandPPD_of_pairOnTargets t _ 0 ht rfl rfl H η d
  · rw [preIntegrandD_of_pairProj u hk (List.cons_ne_nil _ _)]
    exact preIntegrandPPD_of_pairOnTargets u _ 0 hu rfl rfl A η d

set_option maxHeartbeats 500000 in
open _root_.DISFact.GE in
/-- **[P4.h7.h11]** Both canonical Born hard matrices use the left, positive-energy
cut slash. The two photon vertices contribute the same charge squared in either orientation. -/
theorem bornHandbag_pairHardMatD (f : Fin nf) (t : Term (handbag f)) (u : Term (antiHandbagB f))
    (ht : t.ins = fun _ => 1) (hu : u.ins = fun _ => 1)
    (htr : ∀ e, t.res e = none) (hur : ∀ e, u.res e = none)
    (H : HardSplit (handbag f)) (A : HardSplit (antiHandbagB f))
    (hH : H.dir = 0) (hA : A.dir = 0) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (μT : Fin 6 → Fin 4) :
    pairHardMatD t H η d pm [0, 2, 4] μT = (t.kin.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec t.kin.projectorP) (cvec (t.propMom 2 H.loops)) pm ∧
    pairHardMatD u A η d pm [1, 5, 3] μT = (u.kin.charge f : ℂ) ^ 2 •
      CtGraphs.photonChainMat d (cvec u.kin.projectorP) (cvec (u.propMom 2 A.loops)) pm := by
  have hl : ∀ h, ltCoeff t H.dir h = 0 := fun _ => by simp [ltCoeff, hH]
  have hla : ∀ h, ltCoeff u A.dir h = 0 := fun _ => by simp [ltCoeff, hA]
  have hg : innerGluonReps (Γ := handbag f) = [] ∧ tgtGluonReps (Γ := handbag f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ]
  have hga : innerGluonReps (Γ := antiHandbagB f) = [] ∧
      tgtGluonReps (Γ := antiHandbagB f) = [] := by
    simp (config := {decide := true}) [innerGluonReps, tgtGluonReps, gluonReps,
      List.finRange_succ, FieldKind.dual]
  constructor <;> cases pm <;>
    simp (config := {decide := true}) [pairHardMatD, pairHardLineD, hg, hga, chainElemsD,
      quarkLineD, vertexLineD, ctVertexLineD, ht, hu, htr, hur, matLine, fone, fmul, fsmul, momLine, hl, hla,
      Canon.isCut, FieldKind.dual, findField, Model.SM.lineRule, hList, List.finRange_succ,
      Chain.sideConj] <;>
    first
    | rw [CtGraphs.flatMatD_metric_lT, CtGraphs.photonChainMat, smul_smul]
    | rw [CtGraphs.flatMatD_momenta_lT, CtGraphs.photonChainMat]
  all_goals
    congr 1
    ring_nf
    norm_num [Complex.I_sq] <;> ring

open MeasureTheory Set in
/-- **[P4.h7.h12]** At fixed nonzero transverse momentum, the exact Born cut maps the
two plus branches onto the full target minus integration domain up to one null point. -/
theorem integral_bornCutMinus (w c : ℝ) (hw : w ≠ 0) (g : ℝ → ℂ) :
    (∫ p : ℝ, |w * (-(p ^ 2)⁻¹)| • g (w * p⁻¹ + c)) = ∫ m : ℝ, g m := by
  let f (p : ℝ) := w * p⁻¹ + c
  have himage : f '' ({0}ᶜ : Set ℝ) = ({c}ᶜ : Set ℝ) := by
    ext m
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩ he
      exact mul_ne_zero hw (inv_ne_zero hp) (add_left_injective c (by simpa [f] using he))
    · intro hm
      have hmc : m - c ≠ 0 := sub_ne_zero.mpr hm
      refine ⟨w / (m - c), div_ne_zero hw hmc, ?_⟩
      dsimp [f]
      rw [inv_div]
      field_simp
      <;> ring
  have hjac := integral_image_eq_integral_abs_deriv_smul
    (f := f) (f' := fun p => w * (-(p ^ 2)⁻¹))
    (measurableSet_singleton (0 : ℝ)).compl
    (fun p hp => (((hasDerivAt_inv (by simpa using hp)).const_mul w).add_const c).hasDerivWithinAt)
    (fun p _ r _ he => inv_injective (mul_left_cancel₀ hw (add_right_cancel he))) g
  have hae (m : ℝ) : ({m}ᶜ : Set ℝ) =ᵐ[(volume : Measure ℝ)] univ := by
    rw [ae_eq_univ, compl_compl, measure_singleton]
  rwa [himage, setIntegral_congr_set (hae c), setIntegral_congr_set (hae 0),
    setIntegral_univ, setIntegral_univ, eq_comm] at hjac

open _root_.DISFact.GE in
/-- **[P4.h7.h13]** The leading hard cut and the projected hard matrix give the
Born endpoint weight times `StructFn.weight`, before the graph factorial. -/
theorem bornHardMatrix_cut_weight (Pplus x Q : ℝ) (i : StructFn) (d e : ℂ)
    (hP : Pplus ≠ 0) (hx : x ≠ 0) (hQ : Q ≠ 0) (hd : d ≠ 2) :
    let qm := Q ^ 2 / (2 * x * Pplus)
    let P := cvec ⟨Pplus, 0, 0⟩
    let v := cvec ⟨0, qm, 0⟩
    let n := cvec ⟨1, 0, 0⟩
    let ab := photonSplit d ⟨Pplus, 0, 0⟩ ⟨-(x * Pplus), qm, 0⟩ Q i
    let M := (-ab.1) • CtGraphs.photonChainMat d P v .metric +
      ab.2 • CtGraphs.photonChainMat d P v .momenta
    ((Real.pi : ℂ) / qm) * (1 / (4 * Real.pi : ℂ)) *
      Matrix.trace ((e ^ 2 • M) * ((1 / 2 : ℂ) • D4.γ n)) =
        (i.weight x : ℂ) * (e ^ 2 * (if i = .F1 then 1 / 2 else 1)) := by
  have ht := bornHardPhotonTrace Pplus x Q i d hP hx hQ hd
  dsimp only at ht ⊢
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hqm : ((Q ^ 2 / (2 * x * Pplus) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (pow_ne_zero 2 hQ) (mul_ne_zero (mul_ne_zero two_ne_zero hx) hP)
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    CtGraphs.photonChainMat]
  have htrace (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix.trace M = D4.tr M := rfl
  simp only [htrace, show D4.γ = DiracModel4.γ from rfl] at ht ⊢
  convert congrArg (fun z : ℂ => e ^ 2 * z) ht using 1
  · field_simp [hπ, hqm]
    ring
  · cases i <;> simp [StructFn.weight] <;> ring

open MeasureTheory in
/-- **[P4.h7.h14]** For an integrable Born integrand, the exact cut Jacobian transforms
the plus and transverse integral into the target minus and transverse slices. -/
theorem integral_bornCut_slices (c : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ)
    (hg : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| • g (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) p.2)) :
    (∫ p : ℝ × EuclideanSpace ℝ (Fin 2),
      |‖p.2‖ ^ 2 / 2 * (-(p.1 ^ 2)⁻¹)| • g (‖p.2‖ ^ 2 / 2 * p.1⁻¹ + c) p.2) =
      ∫ v : EuclideanSpace ℝ (Fin 2), ∫ m : ℝ, g m v := by
  rw [Measure.volume_eq_prod] at hg ⊢
  rw [integral_prod_symm _ hg]
  apply integral_congr_ae
  have hv : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hv] with v hv
  exact integral_bornCutMinus _ c (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
    two_ne_zero) (g · v)

set_option maxHeartbeats 600000 in
open _root_.DISFact.GE in
/-- **[P4.h7.h15]** The spin sum in each canonical projected pre-integrand contracts the
hard matrix with `γ⁻/2` and the target with `γ⁺/2` in the Collins index order for that parton. -/
theorem bornHandbag_preIntegrandPPT (f : Fin nf) (t : Term (handbag f)) (u : Term (antiHandbagB f))
    (ht : t.ins = fun _ => 1) (hu : u.ins = fun _ => 1)
    (htr : ∀ e, t.res e = none) (hur : ∀ e, u.res e = none)
    (htp : t.pairProj = [.quark 0 1]) (hup : u.pairProj = [.quark 0 1])
    (H : HardSplit (handbag f)) (A : HardSplit (antiHandbagB f))
    (hH : H.dir = 0) (hA : A.dir = 0) (η : ℝ) (d : ℂ) :
    let gp := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)
    let bornMatrix (k : Kin nf) (p : LC) :=
      let ab := photonSplit d k.projectorP k.q k.Q k.i
      (-ab.1) • ((k.charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec k.projectorP) (cvec p) .metric) +
        ab.2 • ((k.charge f : ℂ) ^ 2 •
          CtGraphs.photonChainMat d (cvec k.projectorP) (cvec p) .momenta)
    let bornTrace (k : Kin nf) (p : LC) :=
      Matrix.trace (bornMatrix k p * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))
    let label : ℂ := 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))
    preIntegrandPPT t H η d [0, 2, 4] 0 = label *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (handbag f) => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * targetFactor t σ H.loops 0 *
          (bornTrace t.factorTerm.kin (t.factorTerm.propMom 2 H.loops) *
            gp (spin4 (FieldKind.antiquark f) (σ 1).1) (spin4 (FieldKind.quark f) (σ 0).1)) ∧
    preIntegrandPPT u A η d [1, 5, 3] 0 = label *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiHandbagB f) => tgtSpinOnly σ),
        colorFactorD u.factorTerm σ * targetFactor u σ A.loops 0 *
          (bornTrace u.factorTerm.kin (u.factorTerm.propMom 2 A.loops) *
            gp (spin4 (FieldKind.antiquark f) (σ 0).1) (spin4 (FieldKind.quark f) (σ 1).1)) := by
  intro gp bornMatrix bornTrace label
  have hm pm μT := bornHandbag_pairHardMatD f t.factorTerm u.factorTerm ht hu htr hur H A hH hA η d pm μT
  have hcl : closedFermionLoops (Γ := handbag f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut]
  have hcla : closedFermionLoops (Γ := antiHandbagB f) = 0 := by
    refine closedFermionLoops_of_uncut (a := true) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList,
      List.finRange_succ, Canon.isCut, FieldKind.dual]
  constructor
  · simp only [preIntegrandPPT, htp, hcl, pow_zero, mul_one, List.head?_cons,
      List.getLast?_cons_cons, List.getLast?_singleton]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
    let μT (h : Fin 6) := spin4 ((handbag f).g.field h) (σ h).1
    rw [(hm .metric μT).1, (hm .momenta μT).1]
    refine congrArg (fun z => colorFactorD t.factorTerm σ * targetFactor t σ H.loops 0 * z) ?_
    rw [show pairFlow (.quark 0 1 : PairProj (handbag f)) = .quark 0 1 from rfl]
    have h4 : quarkLineMat t H.loops η 4 = 1 := by
      change t.ins 1 * 1 * t.ins 4 = 1
      simp only [ht, mul_one]
    have h0 : quarkLineMat t H.loops η 0 = 1 := by
      change t.ins 3 * 1 * t.ins 0 = 1
      simp only [ht, mul_one]
    have hs := sum_pairSpinFactor_update t H.loops η μT
      (bornMatrix t.factorTerm.kin (t.factorTerm.propMom 2 H.loops)) 0 1
      (by change (4 : Fin 6) ≠ 3; decide) (by change (1 : Fin 6) ≠ 4; decide)
      (by change (1 : Fin 6) ≠ 3; decide) (by change (0 : Fin 6) ≠ 4; decide)
      (by change (0 : Fin 6) ≠ 3; decide)
    change quarkLineMat t H.loops η ((handbag f).g.pair 1) = 1 at h4
    rw [h4, h0, one_mul, mul_one] at hs
    exact hs
  · simp only [preIntegrandPPT, hup, hcla, pow_zero, mul_one, List.head?_cons,
      List.getLast?_cons_cons, List.getLast?_singleton]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => ?_)
    let μT (h : Fin 6) := spin4 ((antiHandbagB f).g.field h) (σ h).1
    rw [(hm .metric μT).2, (hm .momenta μT).2]
    refine congrArg (fun z => colorFactorD u.factorTerm σ * targetFactor u σ A.loops 0 * z) ?_
    have h3 : quarkLineMat u A.loops η ((antiHandbagB f).g.pair 0) = 1 := by
      change u.ins 0 * 1 * u.ins 3 = 1
      simp only [hu, mul_one]
    have h1 : quarkLineMat u A.loops η 1 = 1 := by
      change u.ins 4 * 1 * u.ins 1 = 1
      simp only [hu, mul_one]
    have hs := sum_pairSpinFactor_pairFlow_of_antiquark u A.loops η μT
      (bornMatrix u.factorTerm.kin (u.factorTerm.propMom 2 A.loops)) 0 1 f rfl
      (by change (3 : Fin 6) ≠ 4; decide) (by change (0 : Fin 6) ≠ 3; decide)
      (by change (0 : Fin 6) ≠ 4; decide) (by change (1 : Fin 6) ≠ 3; decide)
      (by change (1 : Fin 6) ≠ 4; decide)
    rw [h3, h1, one_mul, mul_one] at hs
    exact hs

open _root_.DISFact.GE in
/-- **[P4.h7.h16]** The canonical Born amplitudes read the target momenta and labels in
left–right order, with the right momentum directed into the target in both cases. -/
theorem bornHandbag_targetFactor (f : Fin nf) (t : Term (handbag f)) (u : Term (antiHandbagB f))
    (ht : t.blobMap = none) (hu : u.blobMap = none)
    (L : FullLoop (handbag f)) (K : FullLoop (antiHandbagB f))
    (σ : Assign (handbag f)) (τ : Assign (antiHandbagB f)) :
    targetFactor t σ L 0 = t.kin.T.amp [(.quark f, true), (.antiquark f, false)]
      ![t.vertexMom 0 L, lcNeg (t.vertexMom 1 L)]
      (Fin.cons (σ 0).1 (Fin.cons (σ 1).1 finZeroElim))
      (Fin.cons (toColorIdx _ (σ 0).2) (Fin.cons (toColorIdx _ (σ 1).2) finZeroElim)) ∧
    targetFactor u τ K 0 = u.kin.T.amp [(.antiquark f, true), (.quark f, false)]
      ![u.vertexMom 0 K, lcNeg (u.vertexMom 1 K)]
      (Fin.cons (τ 0).1 (Fin.cons (τ 1).1 finZeroElim))
      (Fin.cons (toColorIdx _ (τ 0).2) (Fin.cons (toColorIdx _ (τ 1).2) finZeroElim)) := by
  have ht' : targetFactorEdges t 0 = [0, 1] := by
    simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ] <;> rfl
  have hu' : targetFactorEdges u 0 = [0, 1] := by
    simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ] <;> rfl
  constructor
  · rw [targetFactor_eq_on_of_edges ht' (by simp)]
    simp only [targetFactorOn, ht, reduceCtorEq, ↓reduceIte]
    congr 1
    all_goals funext j; fin_cases j <;> rfl
  · rw [targetFactor_eq_on_of_edges hu' (by simp)]
    simp only [targetFactorOn, hu, reduceCtorEq, ↓reduceIte]
    congr 1
    all_goals funext j; fin_cases j <;> rfl

open _root_.DISFact.GE _root_.DISFact.CtGraphs in
/-- **[P4.h7.h17]** The colour factors of the two canonical Born handbags are the `δ`s of their
lines and current vertices: a single common colour on the six half-edges. -/
theorem bornHandbag_colorFactorD (f : Fin nf) (t : Term (handbag f)) (σ : Assign (handbag f)) :
    colorFactorD t σ = (if colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧
        colAt σ 2 = colAt σ 5 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 then 1 else 0) := by
  · simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
      isPdfOp, findField, hList, List.finRange_succ, slotHE, Model.SM.slotKinds,
      Model.SM.lineRule, slotField, Matrix.one_apply]
    have c0 : col3 (FieldKind.quark f) (σ 0).2 = colAt σ 0 := rfl
    have c1 : col3 (FieldKind.antiquark f) (σ 1).2 = colAt σ 1 := rfl
    have c2 : col3 (FieldKind.quark f) (σ 2).2 = colAt σ 2 := rfl
    have c3 : col3 (FieldKind.antiquark f) (σ 3).2 = colAt σ 3 := rfl
    have c4 : col3 (FieldKind.quark f) (σ 4).2 = colAt σ 4 := rfl
    have c5 : col3 (FieldKind.antiquark f) (σ 5).2 = colAt σ 5 := rfl
    simp only [c0, c1, c2, c3, c4, c5]
    split_ifs <;> grind

open _root_.DISFact.GE _root_.DISFact.CtGraphs in
/-- **[P4.h7.h17a]** The colour factor of the canonical antiquark Born handbag: a single common
colour on the six half-edges, as in [P4.h7.h17]. -/
theorem bornAntiHandbag_colorFactorD (f : Fin nf) (u : Term (antiHandbagB f))
    (τ : Assign (antiHandbagB f)) :
    colorFactorD u τ = (if colAt τ 0 = colAt τ 3 ∧ colAt τ 1 = colAt τ 4 ∧
        colAt τ 2 = colAt τ 5 ∧ colAt τ 2 = colAt τ 3 ∧ colAt τ 4 = colAt τ 5 then 1 else 0) := by
  · simp (config := {decide := true}) [colorFactorD, Fin.prod_univ_succ, Finset.prod_filter,
      isPdfOp, findField, hList, List.finRange_succ, slotHE, Model.SM.slotKinds,
      Model.SM.lineRule, slotField, Matrix.one_apply, FieldKind.dual]
    have c0 : col3 (FieldKind.antiquark f) (τ 0).2 = colAt τ 0 := rfl
    have c1 : col3 (FieldKind.quark f) (τ 1).2 = colAt τ 1 := rfl
    have c2 : col3 (FieldKind.antiquark f) (τ 2).2 = colAt τ 2 := rfl
    have c3 : col3 (FieldKind.quark f) (τ 3).2 = colAt τ 3 := rfl
    have c4 : col3 (FieldKind.antiquark f) (τ 4).2 = colAt τ 4 := rfl
    have c5 : col3 (FieldKind.quark f) (τ 5).2 = colAt τ 5 := rfl
    simp only [c0, c1, c2, c3, c4, c5]
    split_ifs <;> grind

set_option linter.constructorNameAsVariable false in
open _root_.DISFact.GE _root_.DISFact.CtGraphs in
/-- **[P4.h7.h18]** Index sums of the two canonical Born handbags ([GE.E26], precedent
[R.15a.3.p2j.h43]): for a matrix `N` independent of the assignment, the sum over the assignments
with spin labels only at the target reduces to the colour and Dirac labels of the target legs. -/
theorem sum_bornHandbag (f : Fin nf) (t : Term (handbag f)) (u : Term (antiHandbagB f))
    (t' : Term (handbag f)) (u' : Term (antiHandbagB f))
    (ht : t.blobMap = none) (hu : u.blobMap = none)
    (L : FullLoop (handbag f)) (K : FullLoop (antiHandbagB f)) (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (handbag f) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 *
        N (spin4 (FieldKind.antiquark f) (σ 1).1) (spin4 (FieldKind.quark f) (σ 0).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        handbagAmp t.kin f (t.vertexMom 0 L) (lcNeg (t.vertexMom 1 L)) x * N x.2.2 x.2.1 ∧
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiHandbagB f) => tgtSpinOnly σ),
      colorFactorD u' σ * targetFactor u σ K 0 *
        N (spin4 (FieldKind.antiquark f) (σ 0).1) (spin4 (FieldKind.quark f) (σ 1).1) =
      ∑ x : Fin 3 × Fin 4 × Fin 4,
        antiHandbagAmp u.kin f (u.vertexMom 0 K) (lcNeg (u.vertexMom 1 K)) x * N x.2.1 x.2.2 := by
  constructor
  · let φ : Fin 3 × Fin 4 × Fin 4 → Assign (handbag f) := fun x h =>
      treeIdx ((handbag f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
    symm
    have hval : ∀ x, handbagAmp t.kin f (t.vertexMom 0 L) (lcNeg (t.vertexMom 1 L)) x *
        N x.2.2 x.2.1 = colorFactorD t' (φ x) * targetFactor t (φ x) L 0 *
          N (spin4 (FieldKind.antiquark f) (φ x 1).1) (spin4 (FieldKind.quark f) (φ x 0).1) := by
      intro x
      have h1 : colorFactorD t' (φ x) = 1 :=
        (bornHandbag_colorFactorD f t' (φ x)).trans
          (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩)
      rw [h1, one_mul, (bornHandbag_targetFactor f t u ht hu L K (φ x)
        (fun h => treeIdx ((antiHandbagB f).g.field h) 0 0)).1]
      rfl
    refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
    · intro x _ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h hh
      fin_cases h <;> first | rfl | exact absurd rfl hh
    · intro x _ _ y _ _ hxy
      have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
      have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
      simp only [Prod.mk.injEq] at h0 h1
      exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
    · intro σ hσ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hcf : colorFactorD t' σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
      rw [(bornHandbag_colorFactorD f t' σ)] at hcf
      obtain ⟨e03, e14, e25, e23, e45⟩ : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧
          colAt σ 2 = colAt σ 5 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 := by
        by_contra h; exact hcf (ite_eq_right h)
      have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
      have s3 : @Eq (Fin 4) (σ 3).1 0 := hσ 3 (by simp)
      have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
      have s5 : @Eq (Fin 4) (σ 5).1 0 := hσ 5 (by simp)
      have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
        funext h
        fin_cases h
        · rfl
        · exact Prod.ext rfl (e03.trans (e23.symm.trans (e25.trans (e45.symm.trans e14.symm))))
        · exact Prod.ext s2.symm (e03.trans e23.symm)
        · exact Prod.ext s3.symm e03
        · exact Prod.ext s4.symm (e03.trans (e23.symm.trans (e25.trans e45.symm)))
        · exact Prod.ext s5.symm (e03.trans (e23.symm.trans e25))
      refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
      rw [hval, hφ]
      exact hne
    · intro x _ _
      exact hval x
  · let φ : Fin 3 × Fin 4 × Fin 4 → Assign (antiHandbagB f) := fun x h =>
      treeIdx ((antiHandbagB f).g.field h) (![x.2.1, x.2.2, 0, 0, 0, 0] h) x.1
    symm
    have hval : ∀ x, antiHandbagAmp u.kin f (u.vertexMom 0 K) (lcNeg (u.vertexMom 1 K)) x *
        N x.2.1 x.2.2 = colorFactorD u' (φ x) * targetFactor u (φ x) K 0 *
          N (spin4 (FieldKind.antiquark f) (φ x 0).1) (spin4 (FieldKind.quark f) (φ x 1).1) := by
      intro x
      have h1 : colorFactorD u' (φ x) = 1 :=
        (bornAntiHandbag_colorFactorD f u' (φ x)).trans
          (ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl⟩)
      rw [h1, one_mul, (bornHandbag_targetFactor f t u ht hu L K
        (fun h => treeIdx ((handbag f).g.field h) 0 0) (φ x)).2]
      rfl
    refine Finset.sum_bij_ne_zero (fun x _ _ => φ x) ?_ ?_ ?_ ?_
    · intro x _ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h hh
      fin_cases h <;> first | rfl | exact absurd rfl hh
    · intro x _ _ y _ _ hxy
      have h0 : (x.2.1, x.1) = (y.2.1, y.1) := congrFun hxy 0
      have h1 : (x.2.2, x.1) = (y.2.2, y.1) := congrFun hxy 1
      simp only [Prod.mk.injEq] at h0 h1
      exact Prod.ext h0.2 (Prod.ext h0.1 h1.1)
    · intro σ hσ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hcf : colorFactorD u' σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
      rw [(bornAntiHandbag_colorFactorD f u' σ)] at hcf
      obtain ⟨e03, e14, e25, e23, e45⟩ : colAt σ 0 = colAt σ 3 ∧ colAt σ 1 = colAt σ 4 ∧
          colAt σ 2 = colAt σ 5 ∧ colAt σ 2 = colAt σ 3 ∧ colAt σ 4 = colAt σ 5 := by
        by_contra h; exact hcf (ite_eq_right h)
      have s2 : @Eq (Fin 4) (σ 2).1 0 := hσ 2 (by simp)
      have s3 : @Eq (Fin 4) (σ 3).1 0 := hσ 3 (by simp)
      have s4 : @Eq (Fin 4) (σ 4).1 0 := hσ 4 (by simp)
      have s5 : @Eq (Fin 4) (σ 5).1 0 := hσ 5 (by simp)
      have hφ : φ ((σ 0).2, (σ 0).1, (σ 1).1) = σ := by
        funext h
        fin_cases h
        · rfl
        · exact Prod.ext rfl (e03.trans (e23.symm.trans (e25.trans (e45.symm.trans e14.symm))))
        · exact Prod.ext s2.symm (e03.trans e23.symm)
        · exact Prod.ext s3.symm e03
        · exact Prod.ext s4.symm (e03.trans (e23.symm.trans (e25.trans e45.symm)))
        · exact Prod.ext s5.symm (e03.trans (e23.symm.trans e25))
      refine ⟨_, Finset.mem_univ _, ?_, hφ⟩
      rw [hval, hφ]
      exact hne
    · intro x _ _
      exact hval x

open _root_.DISFact.GE in
/-- **[P4.h7.h19]** With the Collins projector `γ⁺/2`, the index sums of the canonical Born handbags
are the tree-level quark and antiquark densities [H3.d4], [GE.E33t] at the left target-leg momentum,
when the right leg carries the same momentum. -/
theorem sum_bornHandbag_collins (f : Fin nf) (t : Term (handbag f)) (u : Term (antiHandbagB f))
    (t' : Term (handbag f)) (u' : Term (antiHandbagB f))
    (ht : t.blobMap = none) (hu : u.blobMap = none)
    (L : FullLoop (handbag f)) (K : FullLoop (antiHandbagB f))
    (ht1 : lcNeg (t.vertexMom 1 L) = t.vertexMom 0 L) (hu1 : lcNeg (u.vertexMom 1 K) = u.vertexMom 0 K) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (handbag f) => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L 0 *
        ((1 / 2 : ℂ) • gammaPlus) (spin4 (FieldKind.antiquark f) (σ 1).1)
          (spin4 (FieldKind.quark f) (σ 0).1) =
      t.kin.T.treeQuarkDensity f (t.vertexMom 0 L) ∧
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (antiHandbagB f) => tgtSpinOnly σ),
      colorFactorD u' σ * targetFactor u σ K 0 *
        ((1 / 2 : ℂ) • gammaPlus) (spin4 (FieldKind.antiquark f) (σ 0).1)
          (spin4 (FieldKind.quark f) (σ 1).1) =
      u.kin.T.treeAntiquarkDensity f (u.vertexMom 0 K) := by
  obtain ⟨hq, ha⟩ := sum_bornHandbag f t u t' u' ht hu L K ((1 / 2 : ℂ) • gammaPlus)
  refine ⟨hq.trans ?_, ha.trans ?_⟩
  · rw [ht1, TargetSubgraph.treeQuarkDensity, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm _ _
  · rw [hu1, TargetSubgraph.treeAntiquarkDensity, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mul_comm _ _

open _root_.DISFact.GE in
/-- **[P4.h7.h20]** The canonical projected Born pre-integrands are the labelling factor times the
Born photon trace times the Collins tree density ([P4.h7.h15], [P4.h7.h19]), when the right
target leg carries the momentum of the left one. -/
theorem bornHandbag_preIntegrandPPT_density (f : Fin nf) (t : Term (handbag f))
    (u : Term (antiHandbagB f)) (ht : t.ins = fun _ => 1) (hu : u.ins = fun _ => 1)
    (htr : ∀ e, t.res e = none) (hur : ∀ e, u.res e = none)
    (htp : t.pairProj = [.quark 0 1]) (hup : u.pairProj = [.quark 0 1])
    (htb : t.blobMap = none) (hub : u.blobMap = none)
    (H : HardSplit (handbag f)) (A : HardSplit (antiHandbagB f))
    (hH : H.dir = 0) (hA : A.dir = 0) (η : ℝ) (d : ℂ)
    (ht1 : lcNeg (t.vertexMom 1 H.loops) = t.vertexMom 0 H.loops)
    (hu1 : lcNeg (u.vertexMom 1 A.loops) = u.vertexMom 0 A.loops) :
    let bornMatrix (k : Kin nf) (p : LC) :=
      let ab := photonSplit d k.projectorP k.q k.Q k.i
      (-ab.1) • ((k.charge f : ℂ) ^ 2 •
        CtGraphs.photonChainMat d (cvec k.projectorP) (cvec p) .metric) +
        ab.2 • ((k.charge f : ℂ) ^ 2 •
          CtGraphs.photonChainMat d (cvec k.projectorP) (cvec p) .momenta)
    let bornTrace (k : Kin nf) (p : LC) :=
      Matrix.trace (bornMatrix k p * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))
    let label : ℂ := 1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) * (1 / (4 * Real.pi : ℂ))
    preIntegrandPPT t H η d [0, 2, 4] 0 = label *
      (bornTrace t.factorTerm.kin (t.factorTerm.propMom 2 H.loops) *
        t.kin.T.treeQuarkDensity f (t.vertexMom 0 H.loops)) ∧
    preIntegrandPPT u A η d [1, 5, 3] 0 = label *
      (bornTrace u.factorTerm.kin (u.factorTerm.propMom 2 A.loops) *
        u.kin.T.treeAntiquarkDensity f (u.vertexMom 0 A.loops)) := by
  have h := bornHandbag_preIntegrandPPT f t u ht hu htr hur htp hup H A hH hA η d
  obtain ⟨s1, s2⟩ := sum_bornHandbag_collins f t u t.factorTerm u.factorTerm htb hub H.loops A.loops
    ht1 hu1
  have hg : D4.γ (cvec ⟨0, 1, 0⟩) = gammaPlus := gamma_cvec_n_eq_gammaPlus
  dsimp only at h ⊢
  rw [hg] at h
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · rw [← s1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  · rw [← s2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring

/-- **[P4.h8.h1]** On the factorized side at order one, the Born coefficients evaluate the
bare PDFs at Bjorken `x`. The order-zero `Z` is the identity, so the PDF at this order
has no MS-bar insertion. -/
theorem conv_coeff_tree_pdfRenEps_one (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (i : StructFn) (x μf μr rr rf : ℝ) (ε : ℂ) :
    (∑ a, conv (coeff ren 0 i a rr rf) (ren.pdfRenEps T 1 a μf μr ε) x) =
      ∑ a, (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
        ren.pdfBare T 1 a μr ε x := by
  classical
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [coeff_tree_eq_delta, conv]
  rw [ren.pdfRenEps_of_lt_two T (by decide), Finset.sum_eq_single a]
  · simp [hren.Z_zero, conv_deltaOne]
  · intro b _ hab
    simp [hren.Z_zero, Ne.symm hab, conv_zero]
  · simp

end DISFact
