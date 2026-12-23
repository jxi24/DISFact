import DISFact.Assembly.OrderOneWardDis

/-! # Ward matching of the order-one representatives

[P4.h8.m15]: the target projection of the cut-adjacent representative is the Born coefficient times
the one-emission Wilson value. -/

namespace DISFact

namespace OrderOne

open _root_.DISFact.GE CtGraphs MeasureTheory Filter Topology

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h54]** The projected cut-adjacent representative as the limit of the common pole
integral. -/
theorem evalD_adjacent_eq_pole {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (left anti : Bool)
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
        (disExpr th ct T (orderOneAdjacentGraph f left anti) i x Q μ)) ε =
      FR.couplingFactor μ ε 1 * (((2 * Real.pi : ℂ) ^ 8)⁻¹ *
        ((i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1))) *
          wardConst anti * limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
            ∫ q : WardVar × ℝ, wardKernel left η q.2 *
              wardSlice T f left anti (x * T.Pplus) q.1 q.2) := by
  let Γ := orderOneAdjacentGraph f left anti
  let A : Finset (Fin Γ.g.nV) := ({0} : Finset (Fin 4))
  have hP := T.Pplus_pos
  have hx : 0 < (x : ℝ) := x.2.1
  have hD : Γ.IsDIS := orderOneAdjacentGraph_isDIS f left anti
  have hg : Γ.g.gPower ≤ 2 := (orderOneAdjacentGraph_gPower f left anti).le.trans (by norm_num)
  have hA : Γ.IsRegion A := isRegion_adjacent f left anti
  have hV : 0 < Γ.g.nV := by simp [Γ]
  have hq : ∑ v, qSource Γ v = 0 := by
    cases left <;> simp [Γ, qSource, Fin.sum_univ_succ, VertexKind.photonFlavor]
  have hW := Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase
  have hfix : ∀ h, Γ.g.pair h ≠ h := by
    intro h; fin_cases h <;> simp (config := {decide := true}) [Γ]
  obtain ⟨R0, hR0⟩ := exists_routing_of_canonical Γ hW (canonicalRouting_isSome Γ hD.wf hV hq)
  let k := disKin th ct T i x Q μ
  have hk : k.pdf = none := rfl
  obtain ⟨hfq, hfP⟩ := factorKin_disKin_q_projectorP ct T i x Q μ
  have hqm : 0 < (factorKin k).q.minus := by
    rw [hfq]
    positivity
  have hsp0 : TargetSpans R0 := targetSpans_adjacent f left anti R0
  obtain ⟨hAl, hAr⟩ := quarkAttach_adjacent f left anti
  have h10 : (quarkAttach Γ A true).toList = [(0 : Fin 10)] := by
    erw [hAl, Finset.toList_singleton]
  have h20 : (quarkAttach Γ A false).toList = [(1 : Fin 10)] := by
    erw [hAr, Finset.toList_singleton]
  have hplus : -(factorKin k).q.plus = x * T.Pplus :=
    (congrArg (fun q : LC => -q.plus) hfq).trans (neg_neg _)
  have hA0 : 0 < -(factorKin k).q.plus := by rw [hplus]; positivity
  have hAP : -(factorKin k).q.plus < k.T.Pplus := by
    rw [hplus]; change (x : ℝ) * T.Pplus < T.Pplus; nlinarith [x.2.2]
  obtain ⟨a, α, ha, hα, hreg⟩ := exists_poleRegular_wardSlice T hT f left anti
    (A := x * T.Pplus) (by positivity) (by nlinarith [x.2.2])
  refine (evalD_approx_disExpr_of_tree D ct T i x Q μ hR0 (hardShape_eq_tree_of_spans hsp0)
    (uvSubsOf_eq_nil_of_spans hfix hsp0) A (0 : Fin 10) (1 : Fin 10) h10 h20
    (onShellInsertion_adjacent f left anti _ _) ε).trans ?_
  have hct : ctCoeff (Term.base (disKin th ct T i x Q μ) R0) ε = 1 := by
    have h : ∀ v : Fin 4, ((orderOneAdjacentGraph f left anti).g.kind v).ctOrder = none := by
      intro v; fin_cases v <;> rfl
    exact Finset.prod_eq_one fun v _ => by rw [show (Γ.g.kind v).ctOrder = none from h v]
  have hord : ctOrderSum (Γ := orderOneAdjacentGraph f left anti) = 0 := by
    refine (Fin.sum_univ_four _).trans ?_
    simp [VertexKind.ctOrder]
  have hgp : (orderOneAdjacentGraph f left anti).g.gPower -
      2 * ctOrderSum (Γ := orderOneAdjacentGraph f left anti) = 1 := by
    rw [hord, orderOneAdjacentGraph_gPower]
  rw [hct, one_mul]
  refine congrArg₂ (· * ·) (congrArg (FR.couplingFactor μ ε) hgp) ?_
  have hq10 : ∀ h : Fin 10, (![0, 0, 0, 1, 1, 2, 2, 3, 3, 3] : Fin 10 → Fin 4) h = 0 →
      adjQ h = 0 := by decide
  have hint : ∀ η : ℝ, 0 < η → _ := fun η hη =>
    (integral_termEvalDAt_adjTerm₀_routing f left anti k hk hqm R0 (adjRouting f left anti)
      (fun h hh => routing_qAvoids_regionUnion hD hg R0 hR0 h
        ((CutGraph.mem_regionUnion _).mpr ⟨⟨A, hA⟩, Finset.mem_singleton.2 hh⟩))
      (fun h hh => hq10 h hh) η ε).trans
      (integral_adjacent_eq f left anti k hk hT (by simp [k, disKin, Kin.q, photonMom]) hqm
        (by rw [hfq]) hA0 hAP hη ε)
  have hborn : (Real.pi : ℂ) / (factorKin k).q.minus * (1 / (4 * Real.pi : ℂ) *
      Matrix.trace (wardBorn (factorKin k) f (4 - 2 * ε) *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)))) =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) := by
    have hb := bornHardMatrix_cut_weight T.Pplus x Q i (4 - 2 * ε) (th.charge f) hP.ne' hx.ne' hQ hε
    dsimp only at hb
    rw [← hb, ← mul_assoc]
    unfold wardBorn
    dsimp only
    rw [hfq, hfP]
    change (Real.pi : ℂ) / _ * _ * Matrix.trace (((-(photonSplit _ _ _ Q i).1) •
      ((th.charge f : ℂ) ^ 2 • _) + (photonSplit _ _ _ Q i).2 • ((th.charge f : ℂ) ^ 2 • _)) * _) = _
    rw [smul_add, smul_comm ((th.charge f : ℂ) ^ 2) (-_), smul_comm ((th.charge f : ℂ) ^ 2) _]
  refine limUnder_wardKernel ha hα hreg left _ (r := 2 * (factorKin k).q.minus) (by positivity)
    fun η hη => ?_
  rw [pinMeasure_of_none _ (pinPlus_dis _ hk)]
  refine (hint η hη).trans ?_
  rw [hborn, hplus]
  rfl

set_option maxHeartbeats 1000000 in
/-- **[P4.h8.w.h55]** The one-emission Wilson value as the limit of the common pole integral. -/
theorem pdfGraphValue_wilson_eq_pole {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (left anti : Bool)
    (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
        (orderOneWilsonGraph f left anti) x μ ε =
      FR.couplingFactor μ ε 1 * (((2 * Real.pi : ℂ) ^ 8)⁻¹ * wardConst anti *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ q : WardVar × ℝ, wardKernel left η q.2 *
            wardSlice T f left anti (x * T.Pplus) q.1 q.2) := by
  let Γ := orderOneWilsonGraph f left anti
  let a : Parton th.nf := if anti then Parton.antiquark f else Parton.quark f
  have hTP := T.Pplus_pos
  have hP : Γ.IsPDF a := by
    have h := orderOneWilsonGraph_isPDF f left anti
    cases anti <;> exact h
  obtain ⟨hw, hl⟩ := wilsonCutEnd_cut f left anti
  obtain ⟨R0, hR0, hc0, hq0⟩ := routing_pdf_cutWilson hP (wilsonCutEnd left) hw hl
  have hOn (k : Kin th.nf) : onShellInsertion (Term.base k R0) = false := by
    rw [Bool.eq_false_iff]
    intro H
    simp only [onShellInsertion, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true] at H
    obtain ⟨h, H⟩ := H
    revert H
    cases left <;> cases anti <;> fin_cases h <;> simp [Γ, Canon.isCut, FieldKind.dual]
  let k : Kin th.nf := ⟨th.charge, th.gaugeParam, ct, T, .F2, x, μ, μ, some (a, (x : ℝ)), false⟩
  have hk : k.pdf = some (a, (x : ℝ)) := rfl
  obtain ⟨b, α, hb, hα, hreg⟩ := exists_poleRegular_wardSlice T hT f left anti
    (A := x * T.Pplus) (mul_pos x.2.1 hTP) (by nlinarith [x.2.2])
  refine (pdfGraphValue_of_spans D ct T a hP hR0 (targetSpans_wilson f left anti R0) hOn x μ
    ε).trans ?_
  have hct : ctCoeff (Term.base k R0) ε = 1 := by
    have h : ∀ v : Fin 4, ((orderOneWilsonGraph f left anti).g.kind v).ctOrder = none := by
      intro v; fin_cases v <;> rfl
    exact Finset.prod_eq_one fun v _ => by rw [show (Γ.g.kind v).ctOrder = none from h v]
  have hord : ctOrderSum (Γ := orderOneWilsonGraph f left anti) = 0 := by
    refine (Fin.sum_univ_four _).trans ?_
    simp [VertexKind.ctOrder]
  have hgp : (orderOneWilsonGraph f left anti).g.gPower -
      2 * ctOrderSum (Γ := orderOneWilsonGraph f left anti) = 1 := by
    rw [hord, orderOneWilsonGraph_gPower]
  refine congrArg₂ (· * ·) ((congrArg₂ (· * ·) hct
    (congrArg (FR.couplingFactor μ ε) hgp)).trans (one_mul _)) ?_
  refine limUnder_wardKernel hb hα hreg left _ (r := 1) one_pos fun η hη => ?_
  rw [div_one]
  exact (integral_termEvalDAt_wilson_routing f left anti k hk R0 (wilsonRouting f left anti) hc0
    ⟨wilK f left anti 0, by cases left <;> rfl⟩ hq0 (fun _ => rfl) η ε).trans
    (integral_wilson_eq f left anti k hk hT x.2.1 x.2.2 hη ε)

/-- **[P4.h8.m15] Ward matching of the representatives at a fixed emission side.** The target
projection of the cut-adjacent representative is `i.weight x` times the Born coefficient times the
one-emission Wilson value. Factor by factor (NOTES/blockers/P4.md, paper check): on shell
`p̂ = (0, q⁻, 0_T)`, the K entry [GE.E24m] is `(n·A) n̸̄`, and `p̸̂ n̸̄ p̸̂ = 2q⁻ p̸̂` ([P4.h8.h13])
turns the adjacent propagator into the Wilson propagator at `η/(2q⁻)` ([P4.h8.h14]), with the colour
of [P4.h8.h9], [P4.h8.h10] and the cut weight `π/q⁻` of the Born term ([P4.h8.h11]). The integrals
agree at each `η > 0`; the limit does not depend on the positive scale of `η`. The Born factor leaves
the limit because the limit exists ([P4.h8.w.h27], from [H3] by [P4.h8.w.h20]). -/
theorem evalD_adjacent_eq_wilson {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (left anti : Bool)
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) {ε : ℂ}
    (hε : (4 - 2 * ε : ℂ) ≠ 2) :
    evalD D (Finsupp.linearCombination ℂ (approxTerm ({0} : Finset (Fin 4)))
        (disExpr th ct T (orderOneAdjacentGraph f left anti) i x Q μ)) ε =
      (i.weight x : ℂ) * (((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
          (orderOneWilsonGraph f left anti) x μ ε) := by
  rw [evalD_adjacent_eq_pole D ct T hT f left anti i x μ hQ hε,
    pdfGraphValue_wilson_eq_pole D ct T hT f left anti x μ ε]
  ring

end OrderOne

end DISFact
