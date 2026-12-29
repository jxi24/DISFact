import DISFact.Assembly.WilsonOneClasses
import DISFact.Assembly.OrderTwoAntiRealSum
import DISFact.Assembly.OrderTwoFiniteEpsSum

/-!
# [P4.h12.a.x] One target gluon: the antiquark interference, and all classes

The term `T_{T,x} Γ` on the reversed interference graphs has the pre-integrand of the quark graphs with the conjugate target `C T C`, as the
nested term [P4.h13.anti.q]. With the PDF graphs of the antiquark [P4.h12.a.w] this gives the class sums for the antiquark flow, and all
hypotheses `RegionXClass` [P4.h15.c.d3] of the order-two assembly.
-/

namespace DISFact.WilsonOne

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionReal _root_.DISFact.DR _root_.DISFact.FiniteEps CutGraph

section Pre

variable {nf : ℕ} {f : Fin nf} {T : TargetSubgraph nf}

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.x.l] The pre-integrand of `T_{T,x} Γ`** on the reversed graph is the one of the graph with the conjugate target:
the interference, gluon from the left target leg. -/
theorem preIntegrandD_topLeft_rev {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) {K : Kin nf} (hT : K.T = cjTarget T)
    (hpdf : K.pdf = none) (l : List (UVSub (outerLeftG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerLeftG f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (revTerm T (realTx K R l 6 1)) (revSplit H) η d = preIntegrandD (realTx K R l 6 1) H η d := by
  have hs : ∀ e : Fin 12, (realTx K R l 6 1).lsub ((outerLeftG f).g.pair e) = (realTx K R l 6 1).lsub e := fun e =>
    lsub_pair_region (Γ := outerLeftG f) _ _ _ (fun _ => rfl) e
  have hc' : ¬ ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 0 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 1 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 6 ∨
    (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 7 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 8) := by decide
  have off : ∀ e : Fin 12, e = 9 ∨ e = 2 → OffX ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] e := by unfold OffX; decide
  set t := (realTx K R l 6 1).factorTerm with ht
  set u := (revTerm T (realTx K R l 6 1)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hkP := (factor_rev (t := realTx K R l 6 1) hT).2.2.2.2
  have hPt : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hPu : u.kin.projectorP = ⟨P, 0, 0⟩ := hkP.1.trans hP
  have hz : ∀ e : Fin 12, e = 9 ∨ e = 2 → ltCoeff t H.dir e = 0 := by
    intro e he
    have hm := fun L => (h.tx_off (by decide) rfl (c := 1) (by decide) hc' (factorKin K) l 6 1 (off e he) L).trans (h.mom_off (by decide) rfl (c := 1) (by decide) hc' (factorKin K) l 6 1 (off e he) L)
    unfold ltCoeff
    dsimp only
    change (((realTx (factorKin K) R l 6 1).propMom e _).perp 0 - ((realTx (factorKin K) R l 6 1).propMom e _).perp 0 : ℝ) = (0 : ℂ)
    rw [hm, hm]
    simp
  have hv := fun L => h.tx_y (by decide) rfl (c := 1) (by decide) hc' hq0 (factorKin K) l 6 1 L
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  set W : ℝ := R.loopCoeff (11 : Fin 12) j * (H.loops j).plus with hW
  have hgt := gluonTermsD_nest (W := W) rfl rfl t H η g8 g11 (fun L => by rw [ht]; exact congrArg LC.perp (hv L)) (hv H.loops)
  have hgu := ((factor_rev (t := realTx K R l 6 1) hT).2.2.2.1 H η (8 : Fin 12)).trans hgt
  have LK := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have RK : quarkLineD u (revSplit H) η (5 : Fin 12) = _ := rline_prop (realTx K R l 6 1) hT (fun _ => rfl) hs H η (9 : Fin 12) rfl rfl rfl
  have RQ : quarkLineD u (revSplit H) η (10 : Fin 12) = _ := rline_cut (realTx K R l 6 1) hT (fun _ => rfl) H η (2 : Fin 12) rfl rfl rfl
  have RS : quarkLineD u (revSplit H) η (3 : Fin 12) = _ := rline_prop (realTx K R l 6 1) hT (fun _ => rfl) hs H η (6 : Fin 12) rfl rfl rfl
  rw [hz 9 (by decide)] at LK RK
  rw [hz 2 (by decide)] at LQ RQ
  rw [neg_zero, cvec_lcNeg_eq] at RK
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (4 : Fin 12)) rfl
  have U0 := line_target u hins (revSplit H) η (ho := (1 : Fin 12)) rfl
  have U1 := line_target u hins (revSplit H) η (ho := (7 : Fin 12)) rfl
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have W1 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (5 : Fin 12)) (f := f) rfl
  have W2 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (3 : Fin 12)) (f := f) rfl
  have WY := fun pm => vertex_lin u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have WX := fun pm => vertex_lin u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have hleg := h.tx_leg K l 6 1 H.loops
  have hcl : closedFermionLoops (Γ := outerLeftG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  have hG := outerLeftG_oneGluonChain f
  have hpre := preIntegrandD_nest (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) rfl rfl (realTx K R l 6 1)
    (q := .quark (6 : Fin 12) (1 : Fin 12)) rfl hpdf rfl H η d (hs := [(0 : Fin 12), 6, 2, 9, 4]) (cs := [(1, 4)])
    ((openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested]) (by
      simp (config := {decide := true}) [pairOnTargets]) rfl rfl hG.line.inner hG.line.tgt hcl ((colour_three f).1 _) hgt
    (hard := fun pm => hardFlat t pm (Chain.sideConj false (I * (t.kin.charge f : ℂ))) (propFac t H η (9 : Fin 12)) (Chain.sideConj false (I * (4 * Real.pi : ℝ))) 1 (Chain.sideConj true (I * (t.kin.charge f : ℂ))) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec ⟨-W, 0, 0⟩) (cvec (t.propMom (2 : Fin 12) H.loops)))
    (rung := [(1 / 2 * ((propFac t H η (6 : Fin 12)) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec (t.propMom (6 : Fin 12) H.loops)), .vec (cvec wilsonDir)]),
        (1 / 2 * ((propFac t H η (6 : Fin 12)) * ltCoeff t H.dir (6 : Fin 12) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer t H η pm (0 : Fin 12) 6 2 9 4 _).1.trans ?_
      dsimp only
      rw [LK, LQ, LS, T0, T1]
      have v1 := V1 pm
      have v2 := V2 pm
      have vy := VY pm
      have vx := VX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] fone) (fmul gPlusLine (fmul _ (fmul z (fmul [(1, [])] fone))))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine, wilsonDir]
        try ring_nf
        try trivial)
    (fun pm => labelsPaired_hardFlat t pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat H hx t pm _ _ _ _ _ _ _ _) (flatMatD_rungFlat H hx _ _ _ (t.propMom (6 : Fin 12) H.loops)) hleg.1 hleg.2
  have hrev := preIntegrandD_nest_rev (quarkLineKinds_three f).1 rfl rfl (realTx K R l 6 1) ((colour_three f).1 _) (revTerm T (realTx K R l 6 1))
    (q := .quark (6 : Fin 12) (1 : Fin 12)) rfl hpdf rfl (revSplit H) η d (rev_oneGluonChain_outerLeft f) (cs := [(0, 3)]) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested, FieldKind.dual]) (by
      simp (config := {decide := true}) [pairOnTargets]) (rev_loops f).1 hgu
    (hard := fun pm => hardFlat u pm (Chain.sideConj true (I * (t.kin.charge f : ℂ))) 1 (Chain.sideConj false (I * (4 * Real.pi : ℝ))) (propFac t H η (9 : Fin 12)) (Chain.sideConj false (I * (t.kin.charge f : ℂ))) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec ⟨-W, 0, 0⟩) (-(cvec (t.propMom (9 : Fin 12) H.loops))))
    (rung := [(1 / 2 * ((propFac t H η (6 : Fin 12)) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec (lcNeg (t.propMom (6 : Fin 12) H.loops))), .vec (cvec wilsonDir)]),
        (1 / 2 * ((propFac t H η (6 : Fin 12)) * -ltCoeff t H.dir (6 : Fin 12) * Chain.sideConj true (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer u (revSplit H) η pm (1 : Fin 12) 5 10 3 7 _).2.trans ?_
      dsimp only
      rw [RK, RQ, RS, U0, U1]
      have v1 := W1 pm
      have v2 := W2 pm
      have vy := WY pm
      have vx := WX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] (fmul z (fmul _ fone))) (fmul gPlusLine (fmul [(1, [])] fone))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine, wilsonDir]
        try ring_nf
        try trivial)
    (fun pm => labelsPaired_hardFlat u pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat (revSplit H) hx u pm _ _ _ _ _ _ _ _)
    (flatMatD_rungFlat (revSplit H) hx _ _ _ (lcNeg (t.propMom (6 : Fin 12) H.loops)))
    ((vertexMom_revTerm (t := realTx K R l 6 1) hT _ _).trans hleg.1) ((vertexMom_revTerm (t := realTx K R l 6 1) hT _ _).trans hleg.2)
  refine hrev.trans (Eq.trans ?_ hpre.symm)
  have tr := fun pm => (trace_hardThree_rev t u hPt hPu d (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec ⟨-W, 0, 0⟩) (cvec (t.propMom (2 : Fin 12) H.loops)) pm).1
  have tr1 := tr .metric
  have tr2 := tr .momenta
  have hT2 : (realTx K R l 6 1).kin.T = cjTarget T := hT
  have hSp : (lcNeg (t.propMom (6 : Fin 12) H.loops)).plus = -(t.propMom (6 : Fin 12) H.loops).plus := rfl
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul, hSp]
  rw [hkP.1, hkP.2, hT2, show (revTerm T (realTx K R l 6 1)).kin.T = T from rfl]
  rw [show u.kin.Q = t.kin.Q from rfl, show u.kin.i = t.kin.i from rfl]
  push_cast
  ring

set_option maxHeartbeats 3200000 in
/-- **[P4.h12.a.x.r] The pre-integrand of `T_{T,x} Γ`** on the reversed graph is the one of the graph with the conjugate target:
the interference, gluon from the right target leg. -/
theorem preIntegrandD_topRight_rev {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (hq0 : R.qCoeff (11 : Fin 12) = 0) {K : Kin nf} (hT : K.T = cjTarget T)
    (hpdf : K.pdf = none) (l : List (UVSub (outerRightG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerRightG f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (revTerm T (realTx K R l 0 7)) (revSplit H) η d = preIntegrandD (realTx K R l 0 7) H η d := by
  have hs : ∀ e : Fin 12, (realTx K R l 0 7).lsub ((outerRightG f).g.pair e) = (realTx K R l 0 7).lsub e := fun e =>
    lsub_pair_region (Γ := outerRightG f) _ _ _ (fun _ => rfl) e
  have hc' : ¬ ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 0 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 1 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 6 ∨
    (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 7 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 8) := by decide
  have off : ∀ e : Fin 12, e = 9 ∨ e = 2 → OffX ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] e := by unfold OffX; decide
  set t := (realTx K R l 0 7).factorTerm with ht
  set u := (revTerm T (realTx K R l 0 7)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hkP := (factor_rev (t := realTx K R l 0 7) hT).2.2.2.2
  have hPt : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hPu : u.kin.projectorP = ⟨P, 0, 0⟩ := hkP.1.trans hP
  have hz : ∀ e : Fin 12, e = 9 ∨ e = 2 → ltCoeff t H.dir e = 0 := by
    intro e he
    have hm := fun L => (h.tx_off (by decide) rfl (c := 0) (by decide) hc' (factorKin K) l 0 7 (off e he) L).trans (h.mom_off (by decide) rfl (c := 0) (by decide) hc' (factorKin K) l 0 7 (off e he) L)
    unfold ltCoeff
    dsimp only
    change (((realTx (factorKin K) R l 0 7).propMom e _).perp 0 - ((realTx (factorKin K) R l 0 7).propMom e _).perp 0 : ℝ) = (0 : ℂ)
    rw [hm, hm]
    simp
  have hv := fun L => h.tx_y (by decide) rfl (c := 0) (by decide) hc' hq0 (factorKin K) l 0 7 L
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  set W : ℝ := R.loopCoeff (11 : Fin 12) j * (H.loops j).plus with hW
  have hgt := gluonTermsD_nest (W := W) rfl rfl t H η g8 g11 (fun L => by rw [ht]; exact congrArg LC.perp (hv L)) (hv H.loops)
  have hgu := ((factor_rev (t := realTx K R l 0 7) hT).2.2.2.1 H η (8 : Fin 12)).trans hgt
  have LK := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have RK : quarkLineD u (revSplit H) η (10 : Fin 12) = _ := rline_prop (realTx K R l 0 7) hT (fun _ => rfl) hs H η (2 : Fin 12) rfl rfl rfl
  have RQ : quarkLineD u (revSplit H) η (5 : Fin 12) = _ := rline_cut (realTx K R l 0 7) hT (fun _ => rfl) H η (9 : Fin 12) rfl rfl rfl
  have RS : quarkLineD u (revSplit H) η (7 : Fin 12) = _ := rline_prop (realTx K R l 0 7) hT (fun _ => rfl) hs H η (4 : Fin 12) rfl rfl rfl
  rw [hz 2 (by decide)] at LK RK
  rw [hz 9 (by decide)] at LQ RQ
  rw [neg_zero, cvec_lcNeg_eq] at RK
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (6 : Fin 12)) rfl
  have U0 := line_target u hins (revSplit H) η (ho := (1 : Fin 12)) rfl
  have U1 := line_target u hins (revSplit H) η (ho := (3 : Fin 12)) rfl
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (4 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have VX := fun pm => vertex_lin t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl rfl
  have W1 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (5 : Fin 12)) (f := f) rfl
  have W2 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])], .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])))] (ho := (3 : Fin 12)) (f := f) rfl
  have WY := fun pm => vertex_lin u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have WX := fun pm => vertex_lin u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-(1 / (W : ℂ)))
    (e1 := .lin [(1, [.vec (cvec wilsonDir)])]) (e2 := .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have hleg := h.tx_leg K l 0 7 H.loops
  have hcl : closedFermionLoops (Γ := outerRightG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  have hG := outerRightG_oneGluonChain f
  have hpre := preIntegrandD_nest (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) rfl rfl (realTx K R l 0 7)
    (q := .quark (0 : Fin 12) (7 : Fin 12)) rfl hpdf rfl H η d (hs := [(0 : Fin 12), 2, 9, 4, 6]) (cs := [(0, 3)])
    ((openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested]) (by
      simp (config := {decide := true}) [pairOnTargets]) rfl rfl hG.line.inner hG.line.tgt hcl ((colour_three f).2.1 _) hgt
    (hard := fun pm => hardFlat t pm (Chain.sideConj false (I * (t.kin.charge f : ℂ))) 1 (Chain.sideConj true (I * (4 * Real.pi : ℝ))) (propFac t H η (2 : Fin 12)) (Chain.sideConj true (I * (t.kin.charge f : ℂ))) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec ⟨-W, 0, 0⟩) (cvec (t.propMom (2 : Fin 12) H.loops)))
    (rung := [(1 / 2 * ((propFac t H η (4 : Fin 12)) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec (t.propMom (4 : Fin 12) H.loops)), .vec (cvec wilsonDir)]),
        (1 / 2 * ((propFac t H η (4 : Fin 12)) * ltCoeff t H.dir (4 : Fin 12) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer t H η pm (0 : Fin 12) 2 9 4 6 _).2.trans ?_
      dsimp only
      rw [LK, LQ, LS, T0, T1]
      have v1 := V1 pm
      have v2 := V2 pm
      have vy := VY pm
      have vx := VX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] (fmul z (fmul _ fone))) (fmul gPlusLine (fmul [(1, [])] fone))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine, wilsonDir]
        try ring_nf
        try trivial)
    (fun pm => labelsPaired_hardFlat t pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat H hx t pm _ _ _ _ _ _ _ _) (flatMatD_rungFlat H hx _ _ _ (t.propMom (4 : Fin 12) H.loops)) hleg.1 hleg.2
  have hrev := preIntegrandD_nest_rev (quarkLineKinds_three f).2.1 rfl rfl (realTx K R l 0 7) ((colour_three f).2.1 _) (revTerm T (realTx K R l 0 7))
    (q := .quark (0 : Fin 12) (7 : Fin 12)) rfl hpdf rfl (revSplit H) η d (rev_oneGluonChain_outerRight f) (cs := [(1, 4)]) (by
      simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested, FieldKind.dual]) (by
      simp (config := {decide := true}) [pairOnTargets]) (rev_loops f).2.1 hgu
    (hard := fun pm => hardFlat u pm (Chain.sideConj true (I * (t.kin.charge f : ℂ))) (propFac t H η (2 : Fin 12)) (Chain.sideConj true (I * (4 * Real.pi : ℝ))) 1 (Chain.sideConj false (I * (t.kin.charge f : ℂ))) (-(cvec (t.propMom (2 : Fin 12) H.loops))) (cvec ⟨-W, 0, 0⟩) (cvec (t.propMom (9 : Fin 12) H.loops)))
    (rung := [(1 / 2 * ((propFac t H η (4 : Fin 12)) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .vec (cvec (lcNeg (t.propMom (4 : Fin 12) H.loops))), .vec (cvec wilsonDir)]),
        (1 / 2 * ((propFac t H η (4 : Fin 12)) * -ltCoeff t H.dir (4 : Fin 12) * Chain.sideConj false (I * (4 * Real.pi : ℝ))), [.vec (cvec ⟨0, 1, 0⟩), .lT, .vec (cvec wilsonDir)])])
    (fun pm => by
      refine (pairPieceLines_outer u (revSplit H) η pm (1 : Fin 12) 7 5 10 3 _).1.trans ?_
      dsimp only
      rw [RK, RQ, RS, U0, U1]
      have v1 := W1 pm
      have v2 := W2 pm
      have vy := WY pm
      have vx := WX pm
      refine congrArg₂ (fun x y => [x, y]) ?_ ?_
      · unfold hardFlat
        exact congrArg₂ fmul v2 (congrArg (fmul _) (congrArg₂ fmul vy (congrArg (fmul _) (congrArg₂ fmul v1 rfl))))
      · refine (congrArg (fun z => fmul (fmul [(1, [])] fone) (fmul gPlusLine (fmul _ (fmul z (fmul [(1, [])] fone))))) vx).trans ?_
        simp [fmul, fsmul, fone, gPlusLine, wilsonDir]
        try ring_nf
        try trivial)
    (fun pm => labelsPaired_hardFlat u pm _ _ _ _ _ _ _ _) (by simp [labelsPaired])
    (fun pm => flatMatD_hardFlat (revSplit H) hx u pm _ _ _ _ _ _ _ _)
    (flatMatD_rungFlat (revSplit H) hx _ _ _ (lcNeg (t.propMom (4 : Fin 12) H.loops)))
    ((vertexMom_revTerm (t := realTx K R l 0 7) hT _ _).trans hleg.1) ((vertexMom_revTerm (t := realTx K R l 0 7) hT _ _).trans hleg.2)
  refine hrev.trans (Eq.trans ?_ hpre.symm)
  have tr := fun pm => (trace_hardThree_rev t u hPt hPu d (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec ⟨-W, 0, 0⟩) (cvec (t.propMom (2 : Fin 12) H.loops)) pm).2
  have tr1 := tr .metric
  have tr2 := tr .momenta
  have hT2 : (realTx K R l 0 7).kin.T = cjTarget T := hT
  have hSp : (lcNeg (t.propMom (4 : Fin 12) H.loops)).plus = -(t.propMom (4 : Fin 12) H.loops).plus := rfl
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul, hSp]
  rw [hkP.1, hkP.2, hT2, show (revTerm T (realTx K R l 0 7)).kin.T = T from rfl]
  rw [show u.kin.Q = t.kin.Q from rfl, show u.kin.i = t.kin.i from rfl]
  push_cast
  ring

end Pre

variable {th : QCDTheory}

attribute [local irreducible] CtGraphs.labellings

section Left

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (μ : ℝ) (f : Fin th.nf)
  (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH))

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a.x.e1] The region value of `T_{T,x} Γ`** of the antiquark interference on every labelling, gluon from the left target leg. -/
theorem evalD_topLeft_relabel_anti (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerLeftG f).rev.relabel σV σH)
          (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerLeftG f).g.nV) σV.toEmbedding))
        (disExpr th ct T ((outerLeftG f).rev.relabel σV σH) i x Q μ)) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        (FR.couplingFactor μ ε 2 * limCont (wilU true (x * T.Pplus) (densA true T f) (wilConst true)) ε) := by
  have hPp : 0 < (cjTarget T).Pplus := T.Pplus_pos
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).1
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  obtain ⟨R₀, R₁, -, -, -, hA₁⟩ := (regions_outer f).1
  have h := evalD_rev_chain_gen (isDIS_real f).2.1 (le_of_eq rfl) (outerLeftG_oneGluonChain f) (rev_oneGluonChain_outerLeft f) ct T i x Q μ σV σH
    [({0, 3}, 6, 1)] (by simpa using ⟨t3, t4⟩) fun R' hR' l => by
      obtain ⟨k, j, h⟩ := exists_loopRoute_outerLeft σV σH hR'
      have hq0 := qCoeff_gluon (isDIS_real f).2.1 rfl (.inl rfl) hA₁ σV σH hR'
      exact {
        res := fun _ => rfl
        lsub := lsub_pair_region (Γ := outerLeftG f) _ _ _ (fun _ => rfl) (8 : Fin 12)
        gnum := by
          intro e
          change Fin 12 at e
          fin_cases e <;> simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        mark := by
          rintro ⟨m, -⟩
          revert m
          simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        pair := addPair_pairProj_ne_nil _ _
        blob := rfl
        vsub := by simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        ons := (insertions_outerLeft f _ _ rfl).2
        hard := fun e => Option.some_ne_none k ((topForm_outerLeft h hq0 (disKin th ct (cjTarget T) i x Q μ) rfl l k1 k2 (by positivity)).two.hard.symm.trans e)
        shape := fun e => by
          have e' := h.shape.symm.trans e
          cases e'
        pre := fun H hx η d _ => preIntegrandD_topLeft_rev h hq0 rfl rfl l k2 H hx η d }
  have hd : densW (cjTarget T) f = densA true T f := by
    funext p y
    exact congrFun (treeQuarkDensity_cj T f) _
  have hv := evalD_topLeft_relabel i ct (cjTarget T) (collinearScaling_cjTarget hT) μ hx hQ f σV σH hε
  rw [hd] at hv
  exact (congrFun h ε).trans hv

end Left

section Right

variable (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) {x Q : ℝ} (μ : ℝ) (f : Fin th.nf)
  (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH))

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.a.x.e2] The region value of `T_{T,x} Γ`** of the antiquark interference on every labelling, gluon from the right target leg. -/
theorem evalD_topRight_relabel_anti (hT : T.CollinearScaling) (hx : 0 < x) (hQ : 0 < Q) {ε : ℂ} (hε : ‖ε‖ < 1) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (outerRightG f).rev.relabel σV σH)
          (({(0 : Fin 5), 3} : Finset (Fin 5)).map (β := Fin (outerRightG f).g.nV) σV.toEmbedding))
        (disExpr th ct T ((outerRightG f).rev.relabel σV σH) i x Q μ)) ε =
      (i.weight x : ℂ) * ((th.charge f : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) *
        (FR.couplingFactor μ ε 2 * limCont (wilU false (x * T.Pplus) (densA true T f) (wilConst false)) ε) := by
  have hPp : 0 < (cjTarget T).Pplus := T.Pplus_pos
  obtain ⟨t1, t2, t3, t4⟩ := (quarkAttach_outer f).2
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct (cjTarget T) i x Q μ
  obtain ⟨R₀, R₁, -, -, -, hA₁⟩ := (regions_outer f).2
  have h := evalD_rev_chain_gen (isDIS_real f).2.2.1 (le_of_eq rfl) (outerRightG_oneGluonChain f) (rev_oneGluonChain_outerRight f) ct T i x Q μ σV σH
    [({0, 3}, 0, 7)] (by simpa using ⟨t3, t4⟩) fun R' hR' l => by
      obtain ⟨k, j, h⟩ := exists_loopRoute_outerRight σV σH hR'
      have hq0 := qCoeff_gluon (isDIS_real f).2.2.1 rfl (.inr rfl) hA₁ σV σH hR'
      exact {
        res := fun _ => rfl
        lsub := lsub_pair_region (Γ := outerRightG f) _ _ _ (fun _ => rfl) (8 : Fin 12)
        gnum := by
          intro e
          change Fin 12 at e
          fin_cases e <;> simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        mark := by
          rintro ⟨m, -⟩
          revert m
          simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        pair := addPair_pairProj_ne_nil _ _
        blob := rfl
        vsub := by simp (config := {decide := true}) [regionChain, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard, momProj, Term.base]
        ons := (insertions_outerRight f _ _ rfl).2
        hard := fun e => Option.some_ne_none k ((topForm_outerRight h hq0 (disKin th ct (cjTarget T) i x Q μ) rfl l k1 k2 (by positivity)).two.hard.symm.trans e)
        shape := fun e => by
          have e' := h.shape.symm.trans e
          cases e'
        pre := fun H hx η d _ => preIntegrandD_topRight_rev h hq0 rfl rfl l k2 H hx η d }
  have hd : densW (cjTarget T) f = densA true T f := by
    funext p y
    exact congrFun (treeQuarkDensity_cj T f) _
  have hv := evalD_topRight_relabel i ct (cjTarget T) (collinearScaling_cjTarget hT) μ hx hQ f σV σH hε
  rw [hd] at hv
  exact (congrFun h ε).trans hv

end Right

/-- **[P4.h12.a.x.h1]** [P4.h12.a2.h1] for a reversed graph. -/
theorem sum_region_card_two_rev (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    {R₀ R₁ : Region Γ} (hlt : R₁ < R₀) (hall : ∀ R, R = R₀ ∨ R = R₁) {A : Finset (Fin Γ.g.nV)} (hA : R₁.A = A)
    (h1 : A.card = 2) (h0 : R₀.A.card ≠ 2) (i : StructFn) (x Q μ : ℝ)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (ε : ℂ) :
    (∑ R ∈ (Finset.univ : Finset (Region (Γ.rev.relabel σV σH))).filter (fun R => R.A.card = 2),
      evalD radialDimReg (regionTermExpr th ct T (Γ.rev.relabel σV σH) i x Q μ R) ε) =
    evalD radialDimReg (Finsupp.linearCombination ℂ (approxTerm (Γ := Γ.rev.relabel σV σH) (A.map (β := Fin Γ.g.nV) σV.toEmbedding))
      (disExpr th ct T (Γ.rev.relabel σV σH) i x Q μ)) ε := by
  let S₀ : Region Γ.rev := ⟨R₀.1, CutGraph.IsRegion.rev R₀.2⟩
  let S₁ : Region Γ.rev := ⟨R₁.1, CutGraph.IsRegion.rev R₁.2⟩
  have hlt' : S₁ < S₀ := hlt
  have hall' : ∀ R, R = S₀ ∨ R = S₁ := by
    intro R
    rcases hall ⟨R.1, CutGraph.isRegion_rev_iff.1 R.2⟩ with h | h
    · have e : R.1 = R₀.1 := congrArg Subtype.val h
      exact .inl (Subtype.ext e)
    · have e : R.1 = R₁.1 := congrArg Subtype.val h
      exact .inr (Subtype.ext e)
  exact sum_region_card_two_relabel (Γ := Γ.rev) ct T hlt' hall' hA h1 h0 i x Q μ σV σH ε

/-- **[P4.h12.a.x.i] The interference cuts, antiquark flow:** the region terms are Born times the PDF class `mixed b (!b)`. -/
theorem regionTwoSum_interference_anti (i : StructFn) (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hQ : 0 < Q) (f : Fin th.nf) (b : Bool) {ε : ℂ} (hε : ‖ε‖ < 1) :
    regionTwoSum i ct T ((OrderTwoShape.outer b (!b)).graph f f true) x Q μ ε =
      bornW th i x f * PdfTwo.classSum ct T (ladderParton f true) ((PdfTwo.PdfTwoShape.mixed b (!b)).graph f true) x μ ε := by
  have hc : (labellings (rG true f b)).card = Nat.factorial 5 * Nat.factorial 12 := PdfTwo.PdfTwoShape.card_labellings f true (.mixed b (!b))
  have hv := fun τV τH => pdfGraphValue_rG ct hg T hT true f b τV τH hx μ hε
  have c2 : ({(0 : Fin 5), 3} : Finset (Fin 5)).card = 2 := by decide
  have c1 : ¬ ({(0 : Fin 5)} : Finset (Fin 5)).card = 2 := by decide
  unfold regionTwoSum PdfTwo.classSum bornW
  cases b
  · have hgr : (OrderTwoShape.outer false (!false)).graph f f true = (outerRightG f).rev :=
      (graph_true_eq_rev f _ ⟨rfl, rfl⟩).trans (congrArg CutGraph.rev (graph_eq f f).2.2.1)
    rw [hgr]
    obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).2
    exact sum_labellings_eq_of_value ((card_labellings_real_rev f).2.1.trans hc.symm)
      (F := fun Γ => ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε)
      (G := fun Γ => pdfGraphValue th radialDimReg ct T (ladderParton f true) Γ x μ ε)
      (fun σV σH => (sum_region_card_two_rev ct T hlt hall hA₁ c2 (fun e => c1 ((congrArg Finset.card hA₀).symm.trans e))
        i x Q μ σV σH ε).trans (evalD_topRight_relabel_anti ct T i μ f σV σH hT hx hQ hε)) hv
  · have hgr : (OrderTwoShape.outer true (!true)).graph f f true = (outerLeftG f).rev :=
      (graph_true_eq_rev f _ ⟨rfl, rfl⟩).trans (congrArg CutGraph.rev (graph_eq f f).2.1)
    rw [hgr]
    obtain ⟨R₀, R₁, hlt, hall, hA₀, hA₁⟩ := (regions_outer f).1
    exact sum_labellings_eq_of_value ((card_labellings_real_rev f).1.trans hc.symm)
      (F := fun Γ => ∑ R ∈ (Finset.univ : Finset (Region Γ)).filter (fun R => R.A.card = 2),
        evalD radialDimReg (regionTermExpr th ct T Γ i x Q μ R) ε)
      (G := fun Γ => pdfGraphValue th radialDimReg ct T (ladderParton f true) Γ x μ ε)
      (fun σV σH => (sum_region_card_two_rev ct T hlt hall hA₁ c2 (fun e => c1 ((congrArg Finset.card hA₀).symm.trans e))
        i x Q μ σV σH ε).trans (evalD_topLeft_relabel_anti ct T i μ f σV σH hT hx hQ hε)) hv

/-- **[P4.h12.a.x] One target gluon, all classes:** for both flows the class `outer m s` is Born times the PDF class `mixed m s`. -/
theorem regionTwoSum_eq (i : StructFn) (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (f : Fin th.nf) (a m s : Bool) {ε : ℂ}
    (hε : ‖ε‖ < 1) :
    regionTwoSum i ct T ((OrderTwoShape.outer m s).graph f f a) x Q μ ε =
      bornW th i x f * PdfTwo.classSum ct T (ladderParton f a) ((PdfTwo.PdfTwoShape.mixed m s).graph f a) x μ ε := by
  cases a
  · exact regionTwoSum_quark i ct hg T hT μ hx hx1 hQ f m s hε
  · cases m <;> cases s
    · exact regionTwoSum_vertex i ct hg T hT μ hx hx1 hQ f true false hε
    · exact regionTwoSum_interference_anti i ct hg T hT μ hx hQ f false hε
    · exact regionTwoSum_interference_anti i ct hg T hT μ hx hQ f true hε
    · exact regionTwoSum_vertex i ct hg T hT μ hx hx1 hQ f true true hε

/-- **[P4.h12.a.y] The hypotheses `RegionXClass`** [P4.h15.c.d3] of the order-two assembly, all flavours, flows and cuts. -/
theorem regionXClass (i : StructFn) (ct : CounterTerms th.nf) (hg : th.gaugeParam = 1) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q : ℝ} (μ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (f : Fin th.nf) (a m s : Bool) :
    RegionXClass ct T i x Q μ f a m s := by
  have h1 : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ‖ε‖ < 1 :=
    nhdsWithin_le_nhds ((continuous_norm (E := ℂ)).tendsto' 0 0 norm_zero |>.eventually (gt_mem_nhds zero_lt_one))
  unfold RegionXClass
  filter_upwards [h1] with ε hε
  exact regionTwoSum_eq i ct hg T hT μ hx hx1 hQ f a m s hε

end DISFact.WilsonOne
