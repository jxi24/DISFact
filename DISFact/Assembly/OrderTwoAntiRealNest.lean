import DISFact.Assembly.OrderTwoAntiRealPre

/-!
# [P4.h13.anti.q] The nested term on the reversed interference graphs

The pre-integrand of `T_{T} T_{T,x} Γ` on the reversed graph is the one of the graph with the conjugate target `C T C`.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf} {T : TargetSubgraph nf}

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.anti.q.l] The pre-integrand of `T_{T} T_{T,x} Γ`** on the reversed graph is the one of the graph with the conjugate target:
the interference, gluon from the left target leg. -/
theorem preIntegrandD_nestLeft_rev {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (hq0 : R.qCoeff (8 : Fin 12) = 0) {K : Kin nf} (hT : K.T = cjTarget T)
    (hpdf : K.pdf = none) (l : List (UVSub (outerLeftG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerLeftG f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (revTerm T (realT01 K R l 6 1)) (revSplit H) η d = preIntegrandD (realT01 K R l 6 1) H η d := by
  have hs : ∀ e : Fin 12, (realT01 K R l 6 1).lsub ((outerLeftG f).g.pair e) = (realT01 K R l 6 1).lsub e := fun e =>
    lsub_pair_region (Γ := outerLeftG f) _ _ _ (lsub_pair_region (Γ := outerLeftG f) _ _ _ fun _ => rfl) e
  have hc' : ¬ ((![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 0 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 1 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 6 ∨
    (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 7 ∨ (![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] : Fin 12 → Fin 12) 1 = 8) := by decide
  have off : ∀ e : Fin 12, e = 9 ∨ e = 2 → OffX ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8] e := by unfold OffX; decide
  set t := (realT01 K R l 6 1).factorTerm with ht
  set u := (revTerm T (realT01 K R l 6 1)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hkP := (factor_rev (t := realT01 K R l 6 1) hT).2.2.2.2
  have hPt : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hPu : u.kin.projectorP = ⟨P, 0, 0⟩ := hkP.1.trans hP
  have hz : ∀ e : Fin 12, e = 9 ∨ e = 2 → ltCoeff t H.dir e = 0 := by
    intro e he
    have hm := fun L => h.mom_off (by decide) rfl (c := 1) (by decide) hc' (factorKin K) l 6 1 (off e he) L
    unfold ltCoeff
    dsimp only
    change (((realT01 (factorKin K) R l 6 1).propMom e _).perp 0 - ((realT01 (factorKin K) R l 6 1).propMom e _).perp 0 : ℝ) = (0 : ℂ)
    rw [hm, hm]
    simp
  have hv := fun L => h.vertexMom_y (by decide) rfl (c := 1) (by decide) hc' hq0 (factorKin K) l 6 1 L
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  set W : ℝ := R.loopCoeff (11 : Fin 12) j * (H.loops j).plus with hW
  have hgt := gluonTermsD_nest (W := W) rfl rfl t H η g8 g11 (fun L => by rw [ht]; exact congrArg LC.perp (hv L)) (hv H.loops)
  have hgu := ((factor_rev (t := realT01 K R l 6 1) hT).2.2.2.1 H η (8 : Fin 12)).trans hgt
  have LK := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have RK : quarkLineD u (revSplit H) η (5 : Fin 12) = _ := rline_prop (realT01 K R l 6 1) hT (fun _ => rfl) hs H η (9 : Fin 12) rfl rfl rfl
  have RQ : quarkLineD u (revSplit H) η (10 : Fin 12) = _ := rline_cut (realT01 K R l 6 1) hT (fun _ => rfl) H η (2 : Fin 12) rfl rfl rfl
  have RS : quarkLineD u (revSplit H) η (3 : Fin 12) = _ := rline_prop (realT01 K R l 6 1) hT (fun _ => rfl) hs H η (6 : Fin 12) rfl rfl rfl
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
  have hleg := h.leg_nest K l 6 1 H.loops
  have hcl : closedFermionLoops (Γ := outerLeftG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  have hG := outerLeftG_oneGluonChain f
  have hpre := preIntegrandD_nest (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) rfl rfl (realT01 K R l 6 1)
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
  have hrev := preIntegrandD_nest_rev (quarkLineKinds_three f).1 rfl rfl (realT01 K R l 6 1) ((colour_three f).1 _) (revTerm T (realT01 K R l 6 1))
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
    ((vertexMom_revTerm (t := realT01 K R l 6 1) hT _ _).trans hleg.1) ((vertexMom_revTerm (t := realT01 K R l 6 1) hT _ _).trans hleg.2)
  refine hrev.trans (Eq.trans ?_ hpre.symm)
  have tr := fun pm => (trace_hardThree_rev t u hPt hPu d (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec ⟨-W, 0, 0⟩) (cvec (t.propMom (2 : Fin 12) H.loops)) pm).1
  have tr1 := tr .metric
  have tr2 := tr .momenta
  have hT2 : (realT01 K R l 6 1).kin.T = cjTarget T := hT
  have hSp : (lcNeg (t.propMom (6 : Fin 12) H.loops)).plus = -(t.propMom (6 : Fin 12) H.loops).plus := rfl
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul, hSp]
  rw [hkP.1, hkP.2, hT2, show (revTerm T (realT01 K R l 6 1)).kin.T = T from rfl]
  rw [show u.kin.Q = t.kin.Q from rfl, show u.kin.i = t.kin.i from rfl]
  push_cast
  ring

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.anti.q.r] The pre-integrand of `T_{T} T_{T,x} Γ`** on the reversed graph is the one of the graph with the conjugate target:
the interference, gluon from the right target leg. -/
theorem preIntegrandD_nestRight_rev {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (hq0 : R.qCoeff (11 : Fin 12) = 0) {K : Kin nf} (hT : K.T = cjTarget T)
    (hpdf : K.pdf = none) (l : List (UVSub (outerRightG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerRightG f))
    (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (revTerm T (realT01 K R l 0 7)) (revSplit H) η d = preIntegrandD (realT01 K R l 0 7) H η d := by
  have hs : ∀ e : Fin 12, (realT01 K R l 0 7).lsub ((outerRightG f).g.pair e) = (realT01 K R l 0 7).lsub e := fun e =>
    lsub_pair_region (Γ := outerRightG f) _ _ _ (lsub_pair_region (Γ := outerRightG f) _ _ _ fun _ => rfl) e
  have hc' : ¬ ((![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 0 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 1 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 6 ∨
    (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 7 ∨ (![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] : Fin 12 → Fin 12) 0 = 8) := by decide
  have off : ∀ e : Fin 12, e = 9 ∨ e = 2 → OffX ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8] e := by unfold OffX; decide
  set t := (realT01 K R l 0 7).factorTerm with ht
  set u := (revTerm T (realT01 K R l 0 7)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hkP := (factor_rev (t := realT01 K R l 0 7) hT).2.2.2.2
  have hPt : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hPu : u.kin.projectorP = ⟨P, 0, 0⟩ := hkP.1.trans hP
  have hz : ∀ e : Fin 12, e = 9 ∨ e = 2 → ltCoeff t H.dir e = 0 := by
    intro e he
    have hm := fun L => h.mom_off (by decide) rfl (c := 0) (by decide) hc' (factorKin K) l 0 7 (off e he) L
    unfold ltCoeff
    dsimp only
    change (((realT01 (factorKin K) R l 0 7).propMom e _).perp 0 - ((realT01 (factorKin K) R l 0 7).propMom e _).perp 0 : ℝ) = (0 : ℂ)
    rw [hm, hm]
    simp
  have hv := fun L => h.vertexMom_y (by decide) rfl (c := 0) (by decide) hc' hq0 (factorKin K) l 0 7 L
  have g8 : t.gnum (8 : Fin 12) = .feynman := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  have g11 : t.gnum (11 : Fin 12) = .kGluon := by
    simp (config := {decide := true}) [ht, Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept, hardAttach, onShellHard,
      momProj, Term.base]
  set W : ℝ := R.loopCoeff (11 : Fin 12) j * (H.loops j).plus with hW
  have hgt := gluonTermsD_nest (W := W) rfl rfl t H η g8 g11 (fun L => by rw [ht]; exact congrArg LC.perp (hv L)) (hv H.loops)
  have hgu := ((factor_rev (t := realT01 K R l 0 7) hT).2.2.2.1 H η (8 : Fin 12)).trans hgt
  have LK := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have LQ := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  have LS := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have RK : quarkLineD u (revSplit H) η (10 : Fin 12) = _ := rline_prop (realT01 K R l 0 7) hT (fun _ => rfl) hs H η (2 : Fin 12) rfl rfl rfl
  have RQ : quarkLineD u (revSplit H) η (5 : Fin 12) = _ := rline_cut (realT01 K R l 0 7) hT (fun _ => rfl) H η (9 : Fin 12) rfl rfl rfl
  have RS : quarkLineD u (revSplit H) η (7 : Fin 12) = _ := rline_prop (realT01 K R l 0 7) hT (fun _ => rfl) hs H η (4 : Fin 12) rfl rfl rfl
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
  have hleg := h.leg_nest K l 0 7 H.loops
  have hcl : closedFermionLoops (Γ := outerRightG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  have hG := outerRightG_oneGluonChain f
  have hpre := preIntegrandD_nest (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) rfl rfl (realT01 K R l 0 7)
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
  have hrev := preIntegrandD_nest_rev (quarkLineKinds_three f).2.1 rfl rfl (realT01 K R l 0 7) ((colour_three f).2.1 _) (revTerm T (realT01 K R l 0 7))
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
    ((vertexMom_revTerm (t := realT01 K R l 0 7) hT _ _).trans hleg.1) ((vertexMom_revTerm (t := realT01 K R l 0 7) hT _ _).trans hleg.2)
  refine hrev.trans (Eq.trans ?_ hpre.symm)
  have tr := fun pm => (trace_hardThree_rev t u hPt hPu d (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec ⟨-W, 0, 0⟩) (cvec (t.propMom (2 : Fin 12) H.loops)) pm).2
  have tr1 := tr .metric
  have tr2 := tr .momenta
  have hT2 : (realT01 K R l 0 7).kin.T = cjTarget T := hT
  have hSp : (lcNeg (t.propMom (4 : Fin 12) H.loops)).plus = -(t.propMom (4 : Fin 12) H.loops).plus := rfl
  simp only [smul_mul_assoc, Matrix.trace_smul, tr1, tr2, smul_eq_mul, hSp]
  rw [hkP.1, hkP.2, hT2, show (revTerm T (realT01 K R l 0 7)).kin.T = T from rfl]
  rw [show u.kin.Q = t.kin.Q from rfl, show u.kin.i = t.kin.i from rfl]
  push_cast
  ring

end DISFact.RegionReal
