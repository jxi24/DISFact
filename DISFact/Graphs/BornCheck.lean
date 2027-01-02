import DISFact.Graphs.FusionCollinear
import DISFact.Graphs.FusionWilson
import DISFact.Renorm.Hypotheses
import DISFact.DimReg.WilsonAxioms
import DISFact.Graphs.GraphExprExamples
import DISFact.Graphs.PartonicValues

/-!
# Chapter 3 — Born normalization check (Q-G5, Q-G8)

The check requested by the project lead for Q-G5: at `g_s⁰` the sum of the DIS cut graphs is, at
leading power, `F₂⁽⁰⁾ = x Σ_f e_f² (f_q + f_q̄)`, with the bare tree-level PDFs of [H2.d3]. Both
sides are values of the evaluator [GE.15] (`evalD`), so the check fixes the overall normalization
of the graph values against the operator definition of the PDF (Q7, Q9, Q-G29) and, for an
antiquark target, the sign `s = +1` of the antiquark operator rule (Q-G8, decided by the project
lead, 2026-12-04).

The factor-by-factor ledger is `NOTES/report-agent-H-born.md` (quark target, and the antiquark
target in the 2026-12-04 update).
-/

namespace DISFact

open Filter Topology

namespace BornCheck

/-- **[G.38]** Each labelling of the matching partonic PDF tree contributes its share of
`δ(1 − z)` (Q-D2, Q-D5). Here the representative has three vertices and six half-edges. -/
theorem partonicPDFValue_pdfTree (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (μ : ℝ) (ε : ℂ) :
    partonicPDFValue th D ct a a (GE.pdfTree a) μ ε =
      ⟨1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)), 0, 0⟩ := by
  have hΓ : (GE.pdfTree a).IsPDF a := by
    by_cases ha : a = .gluon
    · subst a
      exact GE.pdfTree_gluon_isPDF
    · exact GE.pdfTree_isPDF a ha
  have h0 : (GE.pdfTree a).g.gPower = 0 := by
    simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]
  have hlegs : partonicTreeLegs (GE.pdfTree a) a := by rfl
  simp [partonicPDFValue, h0, hΓ, hlegs, partonicTreeDelta]

/-- **[G.37]** The labelled quark handbag gives the projected Born endpoint term (Q9, Q-G5). -/
theorem partonicDISValue_handbag (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ) :
    partonicDISValue th D ct (.quark f) (handbag f) i Q μ ε =
      ⟨(((th.charge f : ℝ) : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) /
        ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)), 0, 0⟩ := by
  have hlegs : partonicTreeLegs (handbag f) (.quark f) := by rfl
  unfold partonicDISValue
  rw [if_pos (handbag_gPower f), if_pos (And.intro (handbag_isDIS f) hlegs)] <;> rfl

open _root_.DISFact.GE

/-- **[H.B1]** The handbag with the opposite fermion flow and the same cut. -/
private abbrev antiHandbag {nf : ℕ} (f : Fin nf) : CutGraph nf :=
  ⟨{ (handbag f).g with field := fun h => ((handbag f).g.field h).dual }, (handbag f).side⟩

/-- **[H.B1]** Reversing the fermion flow gives the order-zero antiquark-left handbag. -/
theorem antiHandbag_mem_disGraphs {nf : ℕ} (f : Fin nf) : antiHandbag f ∈ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := handbag_isDIS f
  refine ⟨{ h with
    wf := ?_
    cut_ok := ?_
    no_target_leg := fun X hX => h.no_target_leg X ⟨hX.1, hX.2, hX.3, hX.4⟩ }, handbag_gPower f⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
          exact Multiset.cons_swap _ _ _
      ct_pos := h.wf.ct_pos
      connected := h.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[H.B1]** The quark handbag follows the cut representative; the antiquark handbag
follows its partner. Both target factors use the left leg first and neither chain closes. -/
theorem handbag_chain_orientations {nf : ℕ} (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (handbag f)) (S : MomentumRouting (antiHandbag f)) :
    openChain (Term.base k R) = some [0, 2, 4] ∧
    openChain (Term.base k S) = some [1, 5, 3] ∧
    cutReps (Γ := handbag f) = [2] ∧ cutReps (Γ := antiHandbag f) = [2] ∧
    (antiHandbag f).g.pair 2 = 5 ∧
    targetFactorEdges (Term.base k R) 0 = [0, 1] ∧
    targetFactorEdges (Term.base k S) 0 = [0, 1] ∧
    closedFermionLoops (Γ := handbag f) = 0 ∧ closedFermionLoops (Γ := antiHandbag f) = 0 := by
  rw [closedFermionLoops_eq_uncut (Γ := handbag f) (a := false) rfl,
    closedFermionLoops_eq_uncut (Γ := antiHandbag f) (a := true) rfl]
  have hr : targetFactorEdges (Term.base k R) 0 = [0, 1] :=
    targetFactorEdges_opposite (List.Perm.of_eq rfl) rfl rfl
  have hs : targetFactorEdges (Term.base k S) 0 = [0, 1] :=
    targetFactorEdges_opposite (List.Perm.of_eq rfl) rfl rfl
  rw [hr, hs]
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
    List.finRange_succ, List.find?, List.filter, hk, cutReps, Canon.isCut,
    uncutFermionLoops, FieldKind.dual]
  exact ⟨rfl, rfl⟩

/-- **[H.B1]** The two half-edge momenta of the antiquark cut are opposite by [GE.6].
Its numerator uses the left representative by the B49 decision. -/
theorem antiHandbag_cut_momentum {nf : ℕ} (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (antiHandbag f)) (L : FullLoop (antiHandbag f)) :
    (Term.base k R).propMom 5 L = lcNeg ((Term.base k R).propMom 2 L) := by
  have hl : R.loopCoeff 5 = -R.loopCoeff 2 := R.pair_loop 2
  have hq : R.qCoeff 5 = -R.qCoeff 2 := R.pair_q 2
  simp [Term.propMom, Term.base, MomSub.id_apply, lineMomentum, hl, hq,
    zlin, lcAdd, lcNeg, lcZsmul, Finset.sum_neg_distrib]
  exact ⟨add_comm _ _, add_comm _ _, add_comm _ _⟩

/-- **[H.B1]** The cut line in either Born chain uses the physical slash at half-edge
`2`, including its regulated component. The antiquark chain traverses it from `5`. -/
theorem handbag_quarkLineD {nf : ℕ} (f : Fin nf) (k : Kin nf)
    (R : MomentumRouting (handbag f)) (S : MomentumRouting (antiHandbag f))
    (H : HardSplit (handbag f)) (A : HardSplit (antiHandbag f)) (η : ℝ) :
    quarkLineD (Term.base k R) H η 2 = momLine (Term.base k R) H 2
      ((Term.base k R).propMom 2 H.loops) ∧
    quarkLineD (Term.base k S) A η 5 = momLine (Term.base k S) A 2
      ((Term.base k S).propMom 2 A.loops) := by
  constructor
  · let slash := momLine (Term.base k R) H 2 ((Term.base k R).propMom 2 H.loops)
    change fmul (matLine 1) (fmul slash (matLine 1)) = slash
    simp [slash, matLine, fone, fmul, momLine]
  · let slash := momLine (Term.base k S) A 2 ((Term.base k S).propMom 2 A.loops)
    change fmul (matLine 1) (fmul slash (matLine 1)) = slash
    simp [slash, matLine, fone, fmul, momLine]

/-- **[G.37.G1]** Gluon-target fusion, with the two vertex orders independently chosen on
each side. The outgoing quark half-edges are `2, 4, 6, 8` in flow order. -/
private abbrev fusionGraph (leftFirst rightFirst : Bool) : CutGraph 1 where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 2, 2, 3, 3, 4, 4, 1,
        if leftFirst then 1 else 2, if rightFirst then 4 else 3]
      kind := ![.target, if leftFirst then .qqg 0 else .current 0,
        if leftFirst then .current 0 else .qqg 0,
        if rightFirst then .current 0 else .qqg 0,
        if rightFirst then .qqg 0 else .current 0]
      pair := ![10, 11, 3, 2, 5, 4, 7, 6, 9, 8, 0, 1]
      pair_invol := by decide
      field := ![.gluon, .gluon, .quark 0, .antiquark 0, .quark 0, .antiquark 0,
        .quark 0, .antiquark 0, .quark 0, .antiquark 0, .gluon, .gluon] }
  side := ![true, true, true, false, false]

/-- **[G.37.G1]** Each fusion product in the integrand oracle has the same two physical
cut representatives. Its closed trace enters with sign `+1`; closing the same cycle
with all vertices on one side would give a virtual loop and sign `−1`. -/
theorem fusion_cycle_sign (leftFirst rightFirst : Bool) :
    let Γ := fusionGraph leftFirst rightFirst
    Γ.g.gPower = 2 ∧
    PartonicEval.fusionCycle Γ = some [4, 6, 8, 2] ∧
    cutReps (Γ := Γ) = [4, 9] ∧
    closedFermionLoops (Γ := Γ) = 0 ∧
    closedFermionLoops (Γ := { Γ with side := fun _ => true }) = 1 := by
  cases leftFirst <;> cases rightFirst <;> decide

/-- **[GE.E24f1]** All four vertex orders have the same target and the
same directed cycle in the staged DIS branch. -/
theorem fusionChain_orders (leftFirst rightFirst : Bool) (k : Kin 1) (hk : k.pdf = none)
    (R : MomentumRouting (fusionGraph leftFirst rightFirst)) :
    fusionChain (Term.base k R) = some (0, [4, 6, 8, 2]) := by
  have ht : fusionTarget (fusionGraph leftFirst rightFirst) = some 0 := by
    cases leftFirst <;> cases rightFirst <;> decide
  have hc := (fusion_cycle_sign leftFirst rightFirst).2.1
  simp [fusionChain, Term.base, hk, ht, hc, guard]

/-- **[GE.E24u′]** The two ladder orientations start on opposite
sides of the cut. Neither crossed box admits the ladder split. -/
theorem fusionLadder_orders :
    fusionLadderOrder (fusionGraph true true) [4, 6, 8, 2] 2 7 = some [2, 4, 6, 8] ∧
    fusionLadderOrder (fusionGraph false false) [4, 6, 8, 2] 3 6 = some [6, 8, 2, 4] ∧
    fusionLadderOrder (fusionGraph true false) [4, 6, 8, 2] 2 6 = none ∧
    fusionLadderOrder (fusionGraph false true) [4, 6, 8, 2] 3 7 = none := by
  decide

/-- **[GE.E24u′]** Projecting the gluon pair outside a quark pair
preserves the ladder order used in the two traces. -/
theorem fusionNested_order (k : Kin 1) (hk : k.pdf = none)
    (R : MomentumRouting (fusionGraph true true)) :
    let t := Term.base k R
    fusionCollinearChain { t with pairProj := [.quark 2 7] } =
      some (0, [2, 4, 6, 8], none) ∧
    fusionCollinearChain { t with pairProj := [.gluon 0 1, .quark 2 7] } =
      some (0, [2, 4, 6, 8], some (0, 1)) := by
  have hc := fusionChain_orders true true k hk R
  have h : ∀ t : Term (fusionGraph true true), targetFactorEdges t 0 = [0, 1] := by
    intro t
    exact targetFactorEdges_opposite (List.Perm.of_eq (by decide)) rfl rfl
  simp [fusionCollinearChain, fusionProjectedChain, h, hc, guard, fusionLadder_orders.1,
    show { Term.base k R with pairProj := [] } = Term.base k R from rfl]

/-- **[GE.E26h]** All four DIS orientations accept the physical D2
target ends. Reversing those two ends is outside the staged branch. -/
theorem fusionProjected_orders (leftFirst rightFirst : Bool) (k : Kin 1) (hk : k.pdf = none)
    (R : MomentumRouting (fusionGraph leftFirst rightFirst)) :
    let t := Term.base k R
    fusionProjectedChain { t with pairProj := [.gluon 0 1] } =
      some (0, [4, 6, 8, 2], 0, 1) ∧
    fusionProjectedChain { t with pairProj := [.gluon 1 0] } = none := by
  have h : ∀ t : Term (fusionGraph leftFirst rightFirst), targetFactorEdges t 0 = [0, 1] := by
    intro t
    apply targetFactorEdges_opposite
    · apply List.Perm.of_eq
      cases leftFirst <;> cases rightFirst <;> decide
    · cases leftFirst <;> rfl
    · cases rightFirst <;> rfl
  have hc := fusionChain_orders leftFirst rightFirst k hk R
  simp [fusionProjectedChain, h, guard, hc, show
    { Term.base k R with pairProj := [] } = Term.base k R from rfl]

/-- **[G.37.G1]** The fusion word uses the positive-energy slash for each cut line,
including the line whose outgoing quark half-edge is on the right of the cut.
The exact contraction of this word with the gluon target tensor is checked by
`scripts/oracle/born_hadronic.py`. -/
theorem fusion_cut_slashes (leftFirst rightFirst : Bool) (k : Kin 1)
    (R : MomentumRouting (fusionGraph leftFirst rightFirst))
    (H : HardSplit (fusionGraph leftFirst rightFirst)) (η : ℝ) :
    let t := Term.base k R
    quarkLineD t H η 4 = momLine t H 4 (t.propMom 4 H.loops) ∧
    quarkLineD t H η 8 = momLine t H 9 (t.propMom 9 H.loops) := by
  dsimp only
  constructor
  · cases leftFirst <;> cases rightFirst
    all_goals
      let slash := momLine (Term.base k R) H 4 ((Term.base k R).propMom 4 H.loops)
      change fmul (matLine 1) (fmul slash (matLine 1)) = slash
      simp [slash, matLine, fone, fmul, momLine]
  · cases leftFirst <;> cases rightFirst
    all_goals
      let slash := momLine (Term.base k R) H 9 ((Term.base k R).propMom 9 H.loops)
      change fmul (matLine 1) (fmul slash (matLine 1)) = slash
      simp [slash, matLine, fone, fmul, momLine]

/-- **[G.38.E6]** Quark PDF with gluon target legs, cut spectator `4–5`, and cut
Wilson line `8–9`. The operator junction sews the two ends of the fermion path. -/
private abbrev gluonPDFGraph : CutGraph 1 where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 2, 1, 3, 2, 4, 3, 1, 4, 2, 3]
      kind := ![.target, .pdfOp (.quark 0), .qqg 0, .qqg 0, .pdfOp (.quark 0)]
      pair := ![10, 11, 3, 2, 5, 4, 7, 6, 9, 8, 0, 1]
      pair_invol := by decide
      field := ![.gluon, .gluon, .quark 0, .antiquark 0, .quark 0, .antiquark 0,
        .quark 0, .antiquark 0, .eikonal, .eikonal, .gluon, .gluon] }
  side := ![true, true, true, false, false]

/-- **[GE.E32f1]** Choose independently on each side whether the target
gluon meets the fermion or the Wilson line. The crossing fermion is 4–5
and the crossing Wilson line is 8–9 for every choice. -/
private abbrev pdfPairGraph (l r : Bool) : CutGraph 1 where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 2, 1, if r then 4 else 3, if l then 1 else 2, 4, 3,
        if l then 2 else 1, if r then 3 else 4, 2, 3]
      kind := ![.target, .pdfOp (.quark 0), if l then .eikonalG else .qqg 0,
        if r then .eikonalG else .qqg 0, .pdfOp (.quark 0)]
      pair := ![10, 11, 3, 2, 5, 4, 7, 6, 9, 8, 0, 1]
      pair_invol := by decide
      field := ![.gluon, .gluon, if l then .eikonal else .quark 0,
        if l then .eikonal else .antiquark 0, .quark 0, .antiquark 0,
        if r then .eikonal else .quark 0, if r then .eikonal else .antiquark 0,
        .eikonal, .eikonal, .gluon, .gluon] }
  side := ![true, true, true, false, false]

/-- **[GE.E32f1]** The four operator paths are classified without overlap.
The spectator stays on the path even with two Wilson attachments. -/
theorem pdfPairGraph_paths (l r : Bool) :
    let Γ := pdfPairGraph l r
    let path : List (Fin Γ.g.nH) :=
      (if r then [] else [6]) ++ [4] ++ (if l then [] else [2])
    fusionTarget Γ = some 0 ∧
    pdfFusionPath Γ (.quark 0) = (if l || r then none else some path) ∧
    pdfWilsonPath Γ (.quark 0) = (if l || r then some path else none) := by
  cases l <;> cases r <;> decide

/-- **[GE.E32f1]** The staged PDF branch selects the operator path
with the physical spectator in its middle and rejects the other species. -/
theorem pdfFusionPath_ladder :
    fusionTarget gluonPDFGraph = some 0 ∧
    pdfFusionPath gluonPDFGraph (.quark 0) = some [6, 4, 2] ∧
    pdfFusionPath gluonPDFGraph (.antiquark 0) = none := by
  decide

/-- **[G.38.E6]** The gluon-target PDF trace starts at the right operator and goes
through the physical spectator cut to the left operator. The shared loop factor is `1`. -/
theorem gluon_pdf_trace_sign :
    gluonPDFGraph.g.gPower = 2 ∧
    walkQuark (Γ := gluonPDFGraph) 12 6 = [4, 2] ∧
    cutReps (Γ := gluonPDFGraph) = [5] ∧
    closedFermionLoops (Γ := gluonPDFGraph) = 0 := by
  decide

/-- **[G.38.E6]** The PDF trace in the integrand oracle uses the physical spectator slash. -/
theorem gluon_pdf_cut_slash (k : Kin 1) (R : MomentumRouting gluonPDFGraph)
    (H : HardSplit gluonPDFGraph) (η : ℝ) :
    let t := Term.base k R
    quarkLineD t H η 4 = momLine t H 5 (t.propMom 5 H.loops) := by
  let slash := momLine (Term.base k R) H 5 ((Term.base k R).propMom 5 H.loops)
  change fmul (matLine 1) (fmul slash (matLine 1)) = slash
  simp [slash, matLine, fone, fmul, momLine]

/-- **[H.B1]** The [GE.E24g] metric contraction of the Born numerator,
before multiplying by the photon projector and the cut measure. -/
theorem flatMatD_born_metric {nf : ℕ} {Γ : CutGraph nf} (H : HardSplit Γ)
    (j : ℕ) (d c : ℂ) (v : Fin 4 → ℂ) :
    flatMatD H d [(c, [.idx j, .vec v, .idx j])] = (c * (2 - d)) • DiracModel4.γ v := by
  have he : Chain.elimN d 3 (c, [Chain.Atom.idx j, .vec v, .idx j]) =
      [(c * 2, [.vec v]), (c * -d, [.vec v])] := by
    simp [Chain.elimN, Chain.pickLabel, List.filterMap, Chain.innermost, Chain.Atom.label?, Chain.elimTerm,
      Chain.splitPair, Chain.splitAux, Chain.Atom.hasLabel, Chain.cpair, Chain.cpairRev]
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps, Chain.cdrTerm,
      Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.labelFree, Chain.DiracWord.prod,
      Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, he, ← sub_smul, mul_sub, ← sub_eq_add_neg]

/-- **[H.B1]** At leading power the projected DIS matrix is the tree operator matrix
times the signed Born coefficient before the cut Jacobian. Take `v` to be the vector
of `γ⁺` and `s` to be the cut orientation. A contraction with any target preserves
this relation, using the same row and column in both matrices. -/
theorem born_metric_eq_pdf_junction {nf : ℕ} {Γ : CutGraph nf} (H : HardSplit Γ)
    (j : ℕ) (d s e x qm : ℂ) (hd : d ≠ 2) (v : Fin 4 → ℂ) :
    (-(2 * x / (d - 2)) / (4 * Real.pi : ℂ)) •
        flatMatD H d [(s * e ^ 2 * qm, [.idx j, .vec v, .idx j])] =
      (s * x * e ^ 2 * qm / Real.pi) • flatMatD H d [(1 / 2, [.vec v])] := by
  rw [flatMatD_born_metric, flatMatD_vec, smul_smul, smul_smul]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp [sub_ne_zero.mpr hd]
  ring

/-- **[H.B1]** Multiplication by the leading cut Jacobian gives the same coefficient
`x e_f²` for the quark and antiquark tree operators with the physical cut slash. -/
theorem born_metric_eq_pdf_after_cut {nf : ℕ} {Γ : CutGraph nf} (H : HardSplit Γ)
    (j : ℕ) (d e x qm : ℂ) (hd : d ≠ 2) (hqm : qm ≠ 0) (v : Fin 4 → ℂ) :
    ((Real.pi : ℂ) / qm) • ((-(2 * x / (d - 2)) / (4 * Real.pi : ℂ)) •
        flatMatD H d [(e ^ 2 * qm, [.idx j, .vec v, .idx j])]) =
      (x * e ^ 2) • flatMatD H d [(1 / 2, [.vec v])] := by
  have he := born_metric_eq_pdf_junction H j d 1 e x qm hd v
  simp only [one_mul] at he
  rw [he, smul_smul]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp <;> ring

end BornCheck

end DISFact
