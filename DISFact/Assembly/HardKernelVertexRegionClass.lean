import DISFact.Assembly.HardKernelVertexRegionFormsRight
import DISFact.Assembly.HardKernelOneCut
import DISFact.Assembly.AssemblyBornRelabel
import DISFact.Assembly.BornCheckAssembly

/-!
# [P4.h13.reg.e14] The value of `T_{T} Γ` on the vertex graphs, every labelling, both sides, both flows

`evalD` of `approxTerm {T}` applied to the DIS expression of a labelling is the Born weight times `F_V` [G.37.V6]
times the Collins tree PDF, divided by `5! 12!`. The dim-reg value does not read the UV entries [GE.19a]. The
nested term `T_{T} T_{T,3} Γ` of the subtracted region term is not part of this file.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.CtGraphs

/-! ### Constants -/

/-- **[P4.h13.reg.e14.e.d1]** The Born weight [P4.h7.h76] of one flavour. -/
noncomputable def bornWeight (th : QCDTheory) (f : Fin th.nf) (i : StructFn) (x : ℝ) : ℂ :=
  (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))

variable {th : QCDTheory}

/-- **[P4.h13.reg.e14.e.h1]** The constants of a vertex form on the side `s`: Born weight times `F_V`, over
`(2π)⁴` and the labelling factor. The factor `μ^{2ε}` of the couplings is part of `F_V`. -/
theorem vertexForm_const (s : Bool) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    {x Q μ : ℝ} (hx : 0 < x) (hQ : 0 < Q) (hμ : 0 < μ) (f : Fin th.nf) {ε : ℂ} (hε1 : ‖ε‖ < 1) :
    vertexFormConst (vertexSidePre s (disKin th ct T i x Q μ) f (x * T.Pplus)) (Q ^ 2 / (2 * x * T.Pplus)) ε *
        (sgI s / I * vertexKernelLimit μ Q ε) * FR.couplingSqFactor μ ε =
      1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ * bornWeight th f i x *
        PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε := by
  have hP := T.Pplus_pos
  obtain ⟨h1, h2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have hs : sgI s / I * (sgI s / I) = 1 := by
    rw [div_mul_div_comm, ← pow_two, sgI_sq, I_mul_I, div_self (by norm_num)]
  have hN := vertexRegionConst_mul_kernelLimit (factorKin (disKin th ct T i x Q μ)) f
    (pp := x * T.Pplus) (qm := Q ^ 2 / (2 * x * T.Pplus)) (by field_simp) hQ hμ ε
  have hA : (photonSplit (4 - 2 * ε) (factorKin (disKin th ct T i x Q μ)).projectorP
      (factorKin (disKin th ct T i x Q μ)).q (factorKin (disKin th ct T i x Q μ)).Q
      (factorKin (disKin th ct T i x Q μ)).i).1 = (if i = .F1 then 1 else 2 * (x : ℂ)) / (4 - 2 * ε - 2) := by
    rw [h1, h2]
    exact bornHardPhotonSplit_metric T.Pplus x Q i _ hP.ne' hx.ne' hQ.ne'
  have hε : (1 - ε : ℂ) ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hε1; exact lt_irrefl _ hε1
  have hW : (1 - ε) * ((if i = .F1 then 1 else 2 * (x : ℂ)) / (4 - 2 * ε - 2)) =
      (i.weight x : ℂ) * (if i = .F1 then 1 / 2 else 1) := by
    rw [show (4 - 2 * ε - 2 : ℂ) = 2 * (1 - ε) by ring]
    cases i <;> simp [StructFn.weight] <;> field_simp
  have e : vertexFormConst (vertexSidePre s (disKin th ct T i x Q μ) f (x * T.Pplus))
      (Q ^ 2 / (2 * x * T.Pplus)) ε * (sgI s / I * vertexKernelLimit μ Q ε) * FR.couplingSqFactor μ ε =
      sgI s / I * (sgI s / I) * (vertexRegionConst (factorKin (disKin th ct T i x Q μ)) f (x * T.Pplus)
        (Q ^ 2 / (2 * x * T.Pplus)) ε * vertexKernelLimit μ Q ε * FR.couplingSqFactor μ ε) := by
    unfold vertexFormConst vertexSidePre vertexRegionConst
    ring
  rw [e, hs, one_mul, hN, hA, hW]
  unfold bornWeight
  rw [show (factorKin (disKin th ct T i x Q μ)).charge f = th.charge f from rfl]
  ring

/-- **[P4.h13.reg.e14.e.h2]** A sum of slices with the decay of [H3] is integrable in `(k⁻, k_T)`. -/
theorem integrable_slice_of_sum {A M : ℝ} (hA : 0 < A) (hM : M ≠ 0)
    (a : Fin 3 × Fin 4 × Fin 4 → LF.Momentum → ℂ) (w : Fin 3 × Fin 4 × Fin 4 → ℂ) (ha : ∀ x, Continuous (a x))
    (hb : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ‖a x (m, v)‖ ≤ C * ((1 + (|2 * A * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / M ^ 2) ^ (-(2 : ℝ))) ^ 2) :
    Integrable fun p : LF.Momentum => ∑ x, w x * a x p := by
  have hM2 : 0 < M ^ 2 := by positivity
  have hD : Integrable fun m : ℝ => (1 + (2 * A / M ^ 2 * m) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_mul_left' (by positivity)
  have hE : Integrable fun v : EuclideanSpace ℝ (Fin 2) => (1 + ‖M⁻¹ • v‖ ^ 2) ^ (-(4 : ℝ) / 2) :=
    (integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)).comp_smul (inv_ne_zero hM)
  refine integrable_finsetSum _ fun x _ => Integrable.const_mul ?_ _
  obtain ⟨C, hC, h⟩ := hb x
  refine ((hD.mul_prod hE).const_mul C).mono' (ha x).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  exact (h p.1 p.2).trans (mul_le_mul_of_nonneg_left (decay_two_le_prod hA hM p.1 p.2) hC)

/-- **[P4.h13.reg.e14.e.h3]** The tree densities are integrable in `(k⁻, k_T)` at `0 < k⁺ < P⁺`, from [H3]. -/
theorem integrable_flowDensity (K : Kin th.nf) (hT : K.T.CollinearScaling) (a : Bool) (f : Fin th.nf) {A : ℝ}
    (hA : 0 < A) (hAP : A < K.T.Pplus) :
    Integrable fun p : LF.Momentum => flowDensity a K.T f ⟨A, p.1, p.2⟩ := by
  cases a
  · change Integrable fun p : LF.Momentum => K.T.treeAntiquarkDensity f ⟨A, p.1, p.2⟩
    simp only [treeAntiquarkDensity_eq_sum_antiHandbagAmp]
    exact integrable_slice_of_sum hA K.T.m_pos.ne' (fun x z => antiHandbagAmp K f ⟨A, z.1, z.2⟩ ⟨A, z.1, z.2⟩ x)
      _ (fun x => continuous_antiHandbagAmp_proj K hT f hA hAP x) (fun x => exists_antiHandbagAmp_proj_bound K hT f hA hAP x)
  · change Integrable fun p : LF.Momentum => K.T.treeQuarkDensity f ⟨A, p.1, p.2⟩
    simp only [treeQuarkDensity_eq_sum_handbagAmp]
    exact integrable_slice_of_sum hA K.T.m_pos.ne' (fun x z => handbagAmp K f ⟨A, z.1, z.2⟩ ⟨A, z.1, z.2⟩ x)
      _ (fun x => continuous_handbagAmp_proj K hT f hA hAP x) (fun x => exists_handbagAmp_proj_bound K hT f hA hAP x)

/-- **[P4.h13.reg.e14.e.h4]** The Collins tree PDFs as integrals over `(k⁻, k_T)`. -/
theorem collinsTreePdf_eq_integral (K : Kin th.nf) (hT : K.T.CollinearScaling) (a : Bool) (f : Fin th.nf) {x : ℝ}
    (hx : 0 < x) (hx1 : x < 1) :
    ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p : LF.Momentum, flowDensity a K.T f ⟨x * K.T.Pplus, p.1, p.2⟩ =
      collinsTreePdf K.T (flowDensity a K.T f) x := by
  have hP := K.T.Pplus_pos
  unfold collinsTreePdf
  refine congrArg _ ?_
  exact integral_prod_symm _ (integrable_flowDensity K hT a f (mul_pos hx hP)
    (by simpa using mul_lt_mul_of_pos_right hx1 hP))

/-! ### One labelling -/

/-- **[P4.h13.reg.e14.f.h1]** `evalD` of `T_A` applied to the DIS expression of a labelling is the bare value
[GE.E30] of one term, whose pull-back is the region term of the representative. The UV entries [GE.19a] are
carried along; `termEvalDBare` does not read them. -/
theorem evalD_approx_relabel (D : DimReg) {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (A : Finset (Fin Γ.g.nV)) {a b : Fin Γ.g.nH}
    (hl : quarkAttach Γ A true = {a}) (hr : quarkAttach Γ A false = {b}) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) {R' : MomentumRouting (Γ.relabel σV σH)}
    (hR : routing (Γ.relabel σV σH) = some R') :
    ∃ (t : Term (Γ.relabel σV σH)) (l : List (UVSub Γ)), t.pdfCt = none ∧ t.kin = disKin th ct T i x Q μ ∧
      t.unrelabel = pairRegionTerm (.quark a b) A
        { Term.base (disKin th ct T i x Q μ) R'.unrelabel with uvSub := l } ∧
      evalD D (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding))
        (disExpr th ct T (Γ.relabel σV σH) i x Q μ)) = termEvalDBare D t := by
  have hl' : quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) true = {σH a} := by
    rw [quarkAttach_relabel, hl, Finset.map_singleton]; rfl
  have hr' : quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) false = {σH b} := by
    rw [quarkAttach_relabel, hr, Finset.map_singleton]; rfl
  let b₀ : Term (Γ.relabel σV σH) := { Term.base (disKin th ct T i x Q μ) R' with uvSub := uvSubsOf R' }
  have he := approxTerm_eq_quark (G := Γ.relabel σV σH) (A.map σV.toEmbedding) b₀ hl' hr'
  refine ⟨_, b₀.unrelabel.uvSub, ?_, ?_, unrelabel_of_mem_approxTerm hl hr (t := b₀) (t' := addPair (.quark (σH a) (σH b))
    (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
      (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) b₀)))) ?_, ?_⟩
  · rfl
  · rfl
  · rw [he]; exact Finsupp.mem_support_iff.2 (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  · rw [disExpr_eq_single_of_routing ct T i x Q μ hR, Finsupp.linearCombination_single, one_smul, he, evalD_single,
      one_smul, termEvalD_of_pdfCt_none _ _ rfl]

/-- **[P4.h13.reg.e14.f.h2]** From the vertex form of the pull-back to the value on the labelling, for a graph
with one gluon line, no counterterm vertex and `gPower = 2`. -/
theorem termEvalDBare_of_form {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (hg : Γ.g.gPower - 2 * ctOrderSum (Γ := Γ) = 2) (hct : ∀ v, (Γ.g.kind v).ctOrder = none)
    {vT : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs)
    {A : Finset (Fin Γ.g.nV)} (hvA : vT ∈ A) (hrA : r ∉ hardAttach Γ A) {y z : Fin Γ.g.nH}
    (hyz : (pairOnTargets hs [.quark y z] || (pairCuts hs [.quark y z]).isSome) = true)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (f : Fin th.nf) (a s : Bool)
    {t : Term (Γ.relabel σV σH)} (h1 : t.pdfCt = none) (h2 : t.kin = disKin th ct T i x Q μ)
    {R : MomentumRouting Γ} {l : List (UVSub Γ)}
    (h3 : t.unrelabel = pairRegionTerm (.quark y z) A { Term.base (disKin th ct T i x Q μ) R with uvSub := l })
    {o u : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {α β : ℤ}
    (F : VertexForm (pairRegionTerm (.quark y z) A { Term.base (disKin th ct T i x Q μ) R with uvSub := l }) s o u hq
      α β Q (x * T.Pplus) (Q ^ 2 / (2 * x * T.Pplus)) (vertexSidePre s (disKin th ct T i x Q μ) f (x * T.Pplus))
      (flowDensity a T f)) :
    termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun ε =>
      1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * (bornWeight th f i x *
        PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε * collinsTreePdf T (flowDensity a T f) x) := by
  have hP := T.Pplus_pos
  let S : Fin Γ.g.nH → Fin Γ.g.nH → Prop := fun a b =>
    (pairOnTargets hs [.quark a b] || (pairCuts hs [.quark a b]).isSome) = true
  have hc : PairClass S vT r t.unrelabel := by
    rw [h3]; exact (PairClass.base S vT r _ R l).approx hvA hrA hyz
      (fun _ h => (List.not_mem_nil h).elim)
  rw [← h3] at F
  have G := F.of_unrelabel h1 fun L lsq η d =>
    hc.preIntegrandD hG (fun _ _ h => h) (by rw [h2]; rfl) ⟨Pi.single u 1, L, lsq, true⟩ rfl η d
  have hC : MeromorphicAt (vertexSidePre s (disKin th ct T i x Q μ) f (x * T.Pplus)) 0 := by
    have hA := meromorphicAt_photonSplit (factorKin (disKin th ct T i x Q μ)).projectorP
      (factorKin (disKin th ct T i x Q μ)).q (factorKin (disKin th ct T i x Q μ)).Q (factorKin (disKin th ct T i x Q μ)).i
    exact (MeromorphicAt.const _ 0).mul (((MeromorphicAt.const _ 0).mul hA).div (MeromorphicAt.const _ 0))
  have hb : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
  filter_upwards [G.termEvalDBare_eq hC hQ (mul_pos hx hP) (by positivity) hμ, hb] with ε hε hε1
  rw [hε]
  have c1 : ctCoeff t ε = 1 := by
    rw [ctCoeff_relabel Γ σV σH t t.unrelabel rfl]
    unfold ctCoeff
    exact Finset.prod_eq_one fun v _ => by rw [hct v]
  have c2 : FR.couplingFactor t.kin.μ ε ((Γ.relabel σV σH).g.gPower - 2 * ctOrderSum (Γ := Γ.relabel σV σH)) =
      FR.couplingSqFactor μ ε := by
    rw [couplingFactor_relabel, hg, h2]
    exact (FR.couplingFactor_two_mul μ ε 1).trans (pow_one _)
  have c3 : collinsTreePdf T (flowDensity a T f) x = _ :=
    (collinsTreePdf_eq_integral (disKin th ct T i x Q μ) hT a f hx hx1).symm
  rw [c1, c2, one_mul, c3]
  have := vertexForm_const s ct T i hx hQ hμ f (mem_ball_zero_iff.1 hε1)
  change _ = _ * (_ * (_ * ∫ p : LF.Momentum, flowDensity a T f ⟨x * T.Pplus, p.1, p.2⟩))
  linear_combination (∫ p : LF.Momentum, flowDensity a T f ⟨x * T.Pplus, p.1, p.2⟩) * this

/-- **[P4.h13.reg.e14.f] The region term `T_{T} Γ` of the vertex graph left of the cut**, every labelling, both flows. -/
theorem evalD_vertexLeft_relabel (hG : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (a : Bool) (f : Fin th.nf) (σV : Equiv.Perm (Fin (vertexLeftQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexLeftQ a f).g.nH)) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (vertexLeftQ a f).relabel σV σH) (({0} : Finset (Fin (vertexLeftQ a f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((vertexLeftQ a f).relabel σV σH) i x Q μ)) =ᶠ[𝓝[≠] 0] fun ε =>
      1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * (bornWeight th f i x *
        PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε * collinsTreePdf T (flowDensity (!a) T f) x) := by
  have hI := vertexLeftQ_isDIS a f
  have hP := T.Pplus_pos
  obtain ⟨R', hR'⟩ := exists_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) σV σH
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexLeftQ_seenQ a f σV σH) hR'
  obtain ⟨o, u, h⟩ : ∃ o u, LeftRoute a f R'.unrelabel o u := by
    cases a
    · obtain ⟨⟨o, u, hC⟩, q2, q4, q5, q7⟩ := vertexLeft_routing_facts f hcan
      exact ⟨o, u, hC, q2, q4, q5, q7⟩
    · obtain ⟨⟨o, u, hC⟩, q2, q4, q5, q7⟩ := antiVertexLeft_routing_facts f hcan
      exact ⟨o, u, hC, q2, q4, q5, q7⟩
  obtain ⟨t1, t2, -, -⟩ := vertexLeftQ_quarkAttach a f
  obtain ⟨t, l, h1, h2, h3, h4⟩ := evalD_approx_relabel radialDimReg (σV := σV) (σH := σH) {0} t1 t2 ct T i x Q μ hR'
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have F := leftForm a f h (disKin th ct T i x Q μ) rfl hG l (Q := Q) (pp := x * T.Pplus)
    (qm := Q ^ 2 / (2 * x * T.Pplus)) k1 k2 (by field_simp) (mul_pos hx hP).ne'
  rw [h4]
  refine termEvalDBare_of_form ?_ ?_ (vertexLeftQ_oneGluonChain a f) (A := {0}) (Finset.mem_singleton_self _) ?_ ?_
    ct T hT i hx hx1 hQ hμ f (!a) true h1 h2 h3 F
  · cases a <;> rfl
  · intro v; change Fin 5 at v; cases a <;> fin_cases v <;> rfl
  · simp [hardAttach]
  · cases a <;> rfl

/-- **[P4.h13.reg.e14.g] The region term `T_{T} Γ` of the vertex graph right of the cut**, every labelling, both flows. -/
theorem evalD_vertexRight_relabel (hG : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) (i : StructFn) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (a : Bool) (f : Fin th.nf) (σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV))
    (σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (vertexRightQ a f).relabel σV σH) (({0} : Finset (Fin (vertexRightQ a f).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((vertexRightQ a f).relabel σV σH) i x Q μ)) =ᶠ[𝓝[≠] 0] fun ε =>
      1 / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * (bornWeight th f i x *
        PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε * collinsTreePdf T (flowDensity (!a) T f) x) := by
  have hI := vertexRightQ_isDIS a f
  have hP := T.Pplus_pos
  obtain ⟨R', hR'⟩ := exists_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).2
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) σV σH
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource a f).2
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexRightQ_seenQ a f σV σH) hR'
  obtain ⟨r1, r2⟩ := vertexRight_routing_facts a f hcan
  obtain ⟨⟨o, u, hC, hC'⟩, q2, q4, q5, q7⟩ := rightMirror_facts a f _ r1 r2
  obtain ⟨t1, t2, -, -⟩ := vertexRightQ_quarkAttach a f
  obtain ⟨t, l, h1, h2, h3, h4⟩ := evalD_approx_relabel radialDimReg (σV := σV) (σH := σH) {0} t1 t2 ct T i x Q μ hR'
  obtain ⟨α, β, F⟩ := rightForm a f hC ⟨hC', q2, q4, q5, q7⟩ hG ct T i (Q := Q) hx μ l
  rw [h4]
  refine termEvalDBare_of_form ?_ ?_ (vertexRightQ_oneGluonChain a f) (A := {0}) (Finset.mem_singleton_self _) ?_ ?_
    ct T hT i hx hx1 hQ hμ f (!a) false h1 h2 h3 F
  · cases a <;> rfl
  · intro v; change Fin 5 at v; cases a <;> fin_cases v <;> rfl
  · simp [hardAttach]
  · cases a <;> rfl

end DISFact.HardKernelReal
