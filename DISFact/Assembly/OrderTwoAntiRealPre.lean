import DISFact.Assembly.OrderTwoAntiReal

/-!
# [P4.h13.anti.p] The pre-integrands on the reversed interference and struck-line graphs

The chains of the three reversed graphs, and the pre-integrand of `T_{T} Γ` and, for the interference, of `T_{T} T_{T,x} Γ`: each is the
one of the graph with the conjugate target `C T C`.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ}

/-! ### The data of the three graphs -/

/-- **[P4.h13.anti.p.a1]** The colour sums of the three graphs. -/
theorem colour_three (f : Fin nf) :
    (∀ (t : Term (outerLeftG f)) (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (outerLeftG f) => tgtSpinOnly σ),
        colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i) ∧
    (∀ (t : Term (outerRightG f)) (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (outerRightG f) => tgtSpinOnly σ),
        colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i) ∧
    ∀ (t : Term (struckG f)) (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign (struckG f) => tgtSpinOnly σ),
        colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
          (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i := by
  refine ⟨fun t => colourSum_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) f t
      ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) ?_,
    fun t => colourSum_real (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) f t
      ![0, 2, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) ?_,
    fun t => colourSum_real (p := ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8]) (sx := true) (sy := false) f t
      ![0, 2, 0, 0, 2, 2, 1, 0, 0, 2, 1, 0] 6 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide) ?_⟩ <;>
  · intro c hc h23 h45 h h8 h11
    have e0 := hc 0 (by decide) (by decide)
    have e1 := hc 1 (by decide) (by decide)
    have e2 := hc 2 (by decide) (by decide)
    have e4 := hc 4 (by decide) (by decide)
    have e5 := hc 5 (by decide) (by decide)
    have e6 := hc 6 (by decide) (by decide)
    have e9 := hc 9 (by decide) (by decide)
    simp at e0 e1 e2 e4 e5 e6 e9
    fin_cases h <;> simp at h8 h11 ⊢ <;> grind

/-- **[P4.h13.anti.p.a2]** The kinds of the vertices and the gluon line of the three graphs. -/
theorem quarkLineKinds_three (f : Fin nf) :
    QuarkLineKinds (outerLeftG f) ∧ QuarkLineKinds (outerRightG f) ∧ QuarkLineKinds (struckG f) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals first
    | (intro v
       change Fin 5 at v
       fin_cases v <;> simp; done)
    | (refine .inr ⟨(8 : Fin 12), rfl, (by decide : (8 : Fin 12) < 11), (by decide : (3 : Fin 5) ≠ 4), ?_, ?_, ⟨f, rfl⟩, ⟨f, rfl⟩,
        fun v g h => ?_⟩
       · simp (config := {decide := true}) [findField, hList, List.finRange_succ]
       · simp (config := {decide := true}) [findField, hList, List.finRange_succ]
       · change Fin 5 at v
         fin_cases v <;> simp at h ⊢)

/-- **[P4.h13.anti.p.a3]** One gluon line on one open chain [R.15a.3.p2.v59w]: the interference, gluon from the left target leg, reversed. -/
theorem rev_oneGluonChain_outerLeft (f : Fin nf) :
    OneGluonChain (outerLeftG f).rev (0 : Fin 5) (8 : Fin 12) [(1 : Fin 12), 5, 10, 3, 7] where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      sym := by intro h; change Fin 12 at h; fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; change Fin 12 at h; fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual] }
  target := by intro v; change Fin 5 at v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := ⟨(1 : Fin 12), by simp (config := {decide := true}) [FieldKind.dual, hList, List.finRange_succ, List.filter]⟩
  slots v := by
    change Fin 5 at v
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · fin_cases v <;> simp (config := {decide := true}) [FieldKind.dual, hList, List.finRange_succ]
  colour σ h := by
    change Fin 12 at h
    unfold pairColorFactor
    fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    intro h
    change Fin 12 at h
    fin_cases h <;> simp (config := {decide := true})
      [FieldKind.dual, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  verts := by
    simp (config := {decide := true}) [FieldKind.dual, ChainVerts, findField, hList, List.finRange_succ, List.filter]
  sign := by
    simp (config := {decide := true}) [FieldKind.dual, chainSg, vSg, findField, hList, List.finRange_succ, List.filter]
  chain k R hk := by
    simp (config := {decide := true}) [FieldKind.dual, openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, hk, Term.base]

/-- **[P4.h13.anti.p.a3]** One gluon line on one open chain [R.15a.3.p2.v59w]: the interference, gluon from the right target leg, reversed. -/
theorem rev_oneGluonChain_outerRight (f : Fin nf) :
    OneGluonChain (outerRightG f).rev (0 : Fin 5) (8 : Fin 12) [(1 : Fin 12), 7, 5, 10, 3] where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      sym := by intro h; change Fin 12 at h; fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; change Fin 12 at h; fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual] }
  target := by intro v; change Fin 5 at v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := ⟨(1 : Fin 12), by simp (config := {decide := true}) [FieldKind.dual, hList, List.finRange_succ, List.filter]⟩
  slots v := by
    change Fin 5 at v
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · fin_cases v <;> simp (config := {decide := true}) [FieldKind.dual, hList, List.finRange_succ]
  colour σ h := by
    change Fin 12 at h
    unfold pairColorFactor
    fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    intro h
    change Fin 12 at h
    fin_cases h <;> simp (config := {decide := true})
      [FieldKind.dual, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  verts := by
    simp (config := {decide := true}) [FieldKind.dual, ChainVerts, findField, hList, List.finRange_succ, List.filter]
  sign := by
    simp (config := {decide := true}) [FieldKind.dual, chainSg, vSg, findField, hList, List.finRange_succ, List.filter]
  chain k R hk := by
    simp (config := {decide := true}) [FieldKind.dual, openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, hk, Term.base]

/-- **[P4.h13.anti.p.a3]** One gluon line on one open chain [R.15a.3.p2.v59w]: the struck line, reversed. -/
theorem rev_oneGluonChain_struck (f : Fin nf) :
    OneGluonChain (struckG f).rev (0 : Fin 5) (8 : Fin 12) [(1 : Fin 12), 5, 10, 7, 3] where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      sym := by intro h; change Fin 12 at h; fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; change Fin 12 at h; fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual] }
  target := by intro v; change Fin 5 at v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := ⟨(1 : Fin 12), by simp (config := {decide := true}) [FieldKind.dual, hList, List.finRange_succ, List.filter]⟩
  slots v := by
    change Fin 5 at v
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · fin_cases v <;> simp (config := {decide := true}) [FieldKind.dual, hList, List.finRange_succ]
  colour σ h := by
    change Fin 12 at h
    unfold pairColorFactor
    fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    intro h
    change Fin 12 at h
    fin_cases h <;> simp (config := {decide := true})
      [FieldKind.dual, walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  verts := by
    simp (config := {decide := true}) [FieldKind.dual, ChainVerts, findField, hList, List.finRange_succ, List.filter]
  sign := by
    simp (config := {decide := true}) [FieldKind.dual, chainSg, vSg, findField, hList, List.finRange_succ, List.filter]
  chain k R hk := by
    simp (config := {decide := true}) [FieldKind.dual, openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, hk, Term.base]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.p.a4]** No closed fermion loop on the three reversed graphs. -/
theorem rev_loops (f : Fin nf) : closedFermionLoops (Γ := (outerLeftG f).rev) = 0 ∧ closedFermionLoops (Γ := (outerRightG f).rev) = 0 ∧
    closedFermionLoops (Γ := (struckG f).rev) = 0 := by
  refine ⟨closedFermionLoops_of_uncut (a := true) rfl ?_, closedFermionLoops_of_uncut (a := true) rfl ?_,
    closedFermionLoops_of_uncut (a := true) rfl ?_⟩ <;>
  simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ, FieldKind.dual]

/-- **[P4.h13.anti.p.a5]** A hard line without the gluon loop has no regulated coefficient. -/
theorem LoopRoute.lt_zero {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    {R : MomentumRouting (realG f p hp sx sy)} {hq hg : Fin 12} {k j : Fin (realG f p hp sx sy).g.loops} (h : LoopRoute R hq hg k j)
    (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (K : Kin nf) (l : List (UVSub (realG f p hp sx sy))) {e : Fin 12} (he : (e ≠ 0 ∧ e ≠ 1) ∧ p e ≠ 0 ∧ p e ≠ 1)
    (hj : R.loopCoeff e j = 0) (dir : Fin (realG f p hp sx sy).g.loops → ℤ) : ltCoeff (realT0 K R l).factorTerm dir e = 0 := by
  have hm := fun L => h.mom h0 (factorKin K) l he L
  unfold ltCoeff
  dsimp only
  change (((realT0 (factorKin K) R l).propMom e _).perp 0 - ((realT0 (factorKin K) R l).propMom e _).perp 0 : ℝ) = (0 : ℂ)
  rw [hm, hm, hj]
  simp

/-- **[P4.h13.anti.p.a6]** Two factors replaced behind a common one. -/
theorem mul_mul_eq {a b c b' c' : ℂ} (h1 : b = b') (h2 : c = c') : a * (b * c) = a * (b' * c') := by rw [h1, h2]

/-! ### The terms `T_{T} Γ` -/

section Top

variable {f : Fin nf} {T : TargetSubgraph nf}

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.anti.p.b1] The pre-integrand of `T_{T} Γ`** on the reversed graph is the one of the graph with the conjugate target:
the interference, gluon from the left target leg. -/
theorem preIntegrandD_outerLeft_rev {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) {K : Kin nf} (hT : K.T = cjTarget T) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerLeftG f)) (hx : H.extra = true)
    (η : ℝ) {d : ℂ} (hd : d ≠ 4) :
    preIntegrandD (revTerm T (realT0 K R l)) (revSplit H) η d = preIntegrandD (realT0 K R l) H η d := by
  have hs : ∀ e : Fin 12, (realT0 K R l).lsub ((outerLeftG f).g.pair e) = (realT0 K R l).lsub e := fun e =>
    lsub_pair_region (Γ := outerLeftG f) _ _ _ (fun _ => rfl) e
  obtain ⟨E1, E2, E3⟩ := lines_outerLeft h
  set t := (realT0 K R l).factorTerm with ht
  set u := (revTerm T (realT0 K R l)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hkP := (factor_rev (t := realT0 K R l) hT).2.2.2.2
  have hPt : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hPu : u.kin.projectorP = ⟨P, 0, 0⟩ := hkP.1.trans hP
  have hat : photonAtom u .momenta = photonAtom t .momenta := by simp only [photonAtom, hPt, hPu]
  have z3 : ltCoeff t H.dir (9 : Fin 12) = 0 := h.lt_zero (by decide) K l (by decide) (by
    have c := E3.2.1
    rw [c]; simp) H.dir
  have L1 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have K3 := rline_prop (realT0 K R l) hT (fun _ => rfl) hs H η (6 : Fin 12) rfl rfl rfl
  have L2 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have K2 := rline_cut (realT0 K R l) hT (fun _ => rfl) H η (2 : Fin 12) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  have K1 := rline_prop (realT0 K R l) hT (fun _ => rfl) hs H η (9 : Fin 12) rfl rfl rfl
  have V1 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V3 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have W1 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (5 : Fin 12)) (f := f) rfl
  have W2 := fun pm => vertex_qqg u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have W3 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (3 : Fin 12)) (f := f) rfl
  have W4 := fun pm => vertex_qqg u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have tr : ∀ pm, Matrix.trace (flatMatD (revSplit H) d (pairHardLineD u (revSplit H) η pm [1, 5, 10, 3, 7] [((8 : Fin 12), (-1, .label, .label))]) *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = Matrix.trace (hardMat t H η d [0, 6, 2, 9, 4] pm * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := by
    intro pm
    cases pm
    · refine trace_hard_rev t u H hx η d .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) (k0 := (1 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
        K1 K2 K3 (W1 _) (W2 _) (W3 _) (W4 _) (wordMat (crossMat d 0 (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (t.propMom (6 : Fin 12) H.loops))) ((H.lsq * ((d - 2) * (4 - d)) : ℂ) • DiracModel4.γ (cvec (t.propMom (9 : Fin 12) H.loops))) 0) (wordMat (crossMat d 0 (cvec (lcNeg (t.propMom (6 : Fin 12) H.loops))) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops)))) 0 ((H.lsq * ((d - 2) * (4 - d)) : ℂ) • DiracModel4.γ (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops))))) ?_ ?_ ?_
      · intro i j k a ha h3 _ h1
        obtain ⟨n0, n1, n2⟩ := rawMat_crossed H (k := a) (m := 12) (n := 8) hd (.inr ⟨rfl, rfl⟩) (cvec (t.propMom (6 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (9 : Fin 12) H.loops))
        cases i <;> cases j <;> cases k
        · exact n0
        · exact rawMat_odd _ _ a rfl
        · exact rawMat_odd _ _ a rfl
        · exact n1
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
      · intro i j k a ha h3 _ h1
        obtain ⟨n0, n1, n2⟩ := rawMat_crossed (revSplit H) (k := a) (m := 8) (n := 12) hd (.inl ⟨rfl, rfl⟩) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops))) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (6 : Fin 12) H.loops))) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops)))
        cases i <;> cases j <;> cases k
        · exact n0
        · exact absurd z3 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z3 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z3 (h1 rfl)
        · exact n2
        · exact absurd z3 (h1 rfl)
      · have hw := (word_rev d (t.propMom (6 : Fin 12) H.loops) (t.propMom (2 : Fin 12) H.loops) (t.propMom (9 : Fin 12) H.loops) (cvec ⟨1, 0, 0⟩)).1
        intro i j k
        cases i <;> cases j <;> cases k
        · exact hw.trans (one_mul _).symm
        all_goals simp [wordMat, cvec_lcNeg_eq, map_neg]
    · obtain ⟨-, ⟨A0, a0, y0⟩, ⟨A1, a1, y1⟩, -, -⟩ := words_momenta H hd P (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (t.propMom (6 : Fin 12) H.loops))
      obtain ⟨-, -, -, ⟨B0, b0, x0⟩, -⟩ := words_momenta (revSplit H) hd P (cvec (lcNeg (t.propMom (6 : Fin 12) H.loops))) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops)))
      obtain ⟨-, -, -, -, ⟨B1, b1, x1⟩⟩ := words_momenta (revSplit H) hd P (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops))) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops)))
      refine trace_hard_rev t u H hx η d .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) (k0 := (1 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
        K1 K2 K3 ((W1 _).trans (congrArg (fun a => [(_, [a])]) hat)) (W2 _) ((W3 _).trans (congrArg (fun a => [(_, [a])]) hat)) (W4 _) (wordMat A0 A1 0) (wordMat B0 0 B1) ?_ ?_ ?_
      · intro i j k a ha h3 _ h1
        simp only [photonAtom, hPt]
        cases i <;> cases j <;> cases k
        · exact a0 a
        · exact rawMat_odd _ _ a rfl
        · exact rawMat_odd _ _ a rfl
        · exact a1 a
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
      · intro i j k a ha h3 _ h1
        simp only [photonAtom, hPt]
        cases i <;> cases j <;> cases k
        · exact b0 a
        · exact absurd z3 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z3 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z3 (h1 rfl)
        · exact b1 a
        · exact absurd z3 (h1 rfl)
      · intro i j k
        have zA : ∀ i j k, Matrix.trace (wordMat A0 A1 0 i j k * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
          intro i j k
          cases i <;> cases j <;> cases k <;> first | exact y0 | exact y1 | (simp [wordMat]; done)
        have zB : ∀ i j k, Matrix.trace (wordMat B0 0 B1 i j k * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
          intro i j k
          cases i <;> cases j <;> cases k <;> first | exact x0 | exact x1 | (simp [wordMat]; done)
        exact (zB k j i).trans ((congrArg (_ * ·) (zA i j k)).trans (mul_zero _)).symm
  rw [preIntegrandD_outerLeft h K hpdf l H η d]
  have hg : ∀ e, t.gnum e = .feynman := by
    intro e
    rw [ht]
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  have hleg := h.leg K l H.loops
  refine (preIntegrandD_real_rev (quarkLineKinds_three f).1 rfl rfl (realT0 K R l) ((colour_three f).1 _) (revTerm T (realT0 K R l)) ?_ hpdf rfl
    (fun _ => rfl) (revSplit H) η d (rev_oneGluonChain_outerLeft f) (by decide) (rev_loops f).1
    (gluonTermsD_cut u (revSplit H) η (h := (8 : Fin 12)) rfl hg) ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.1)
    ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.2)).trans ?_
  · change (realT0 K R l).pairProj.map revPair = _
    rw [show (realT0 K R l).pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] by
      simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]]
    rfl
  · have px : photonSplit d u.kin.projectorP u.kin.q u.kin.Q u.kin.i =
        photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i := by
      rw [hkP.1, hkP.2]
      rfl
    refine mul_mul_eq ?_ ?_
    · refine Eq.trans ?_ (trace_modes (tr .metric) (tr .momenta) _ _)
      rw [← px]
      rfl
    · rw [hT]
      rfl

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.anti.p.b2] The pre-integrand of `T_{T} Γ`** on the reversed graph is the one of the graph with the conjugate target:
the interference, gluon from the right target leg. -/
theorem preIntegrandD_outerRight_rev {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) {K : Kin nf} (hT : K.T = cjTarget T) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (outerRightG f)) (hx : H.extra = true)
    (η : ℝ) {d : ℂ} (hd : d ≠ 4) :
    preIntegrandD (revTerm T (realT0 K R l)) (revSplit H) η d = preIntegrandD (realT0 K R l) H η d := by
  have hs : ∀ e : Fin 12, (realT0 K R l).lsub ((outerRightG f).g.pair e) = (realT0 K R l).lsub e := fun e =>
    lsub_pair_region (Γ := outerRightG f) _ _ _ (fun _ => rfl) e
  obtain ⟨E1, E2, E3⟩ := lines_outerRight h
  set t := (realT0 K R l).factorTerm with ht
  set u := (revTerm T (realT0 K R l)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hkP := (factor_rev (t := realT0 K R l) hT).2.2.2.2
  have hPt : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hPu : u.kin.projectorP = ⟨P, 0, 0⟩ := hkP.1.trans hP
  have hat : photonAtom u .momenta = photonAtom t .momenta := by simp only [photonAtom, hPt, hPu]
  have z1 : ltCoeff t H.dir (2 : Fin 12) = 0 := h.lt_zero (by decide) K l (by decide) (by
    have c := E1.2.1
    rw [c]; simp) H.dir
  have L1 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have K3 := rline_prop (realT0 K R l) hT (fun _ => rfl) hs H η (2 : Fin 12) rfl rfl rfl
  have L2 := line_cut t hins hres H η (ho := (9 : Fin 12)) rfl rfl rfl
  have K2 := rline_cut (realT0 K R l) hT (fun _ => rfl) H η (9 : Fin 12) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have K1 := rline_prop (realT0 K R l) hT (fun _ => rfl) hs H η (4 : Fin 12) rfl rfl rfl
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V3 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have W1 := fun pm => vertex_qqg u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have W2 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (5 : Fin 12)) (f := f) rfl
  have W3 := fun pm => vertex_qqg u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have W4 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (3 : Fin 12)) (f := f) rfl
  have tr : ∀ pm, Matrix.trace (flatMatD (revSplit H) d (pairHardLineD u (revSplit H) η pm [1, 7, 5, 10, 3] [((8 : Fin 12), (-1, .label, .label))]) *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = Matrix.trace (hardMat t H η d [0, 2, 9, 4, 6] pm * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := by
    intro pm
    cases pm
    · refine trace_hard_rev t u H hx η d .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) (k0 := (1 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
        K1 K2 K3 (W1 _) (W2 _) (W3 _) (W4 _) (wordMat (crossMat d 0 (cvec (t.propMom (4 : Fin 12) H.loops)) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops))) 0 ((H.lsq * ((d - 2) * (4 - d)) : ℂ) • DiracModel4.γ (cvec (t.propMom (2 : Fin 12) H.loops)))) (wordMat (crossMat d 0 (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops))) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (4 : Fin 12) H.loops)))) ((H.lsq * ((d - 2) * (4 - d)) : ℂ) • DiracModel4.γ (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops)))) 0) ?_ ?_ ?_
      · intro i j k a ha h3 _ h1
        obtain ⟨n0, n1, n2⟩ := rawMat_crossed H (k := a) (m := 8) (n := 12) hd (.inl ⟨rfl, rfl⟩) (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (4 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops))
        cases i <;> cases j <;> cases k
        · exact n0
        · exact absurd z1 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z1 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z1 (h1 rfl)
        · exact n2
        · exact absurd z1 (h1 rfl)
      · intro i j k a ha h3 _ h1
        obtain ⟨n0, n1, n2⟩ := rawMat_crossed (revSplit H) (k := a) (m := 12) (n := 8) hd (.inr ⟨rfl, rfl⟩) (cvec (lcNeg (t.propMom (4 : Fin 12) H.loops))) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops))) (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops)))
        cases i <;> cases j <;> cases k
        · exact n0
        · exact rawMat_odd _ _ a rfl
        · exact rawMat_odd _ _ a rfl
        · exact n1
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
      · have hw := (word_rev d (t.propMom (2 : Fin 12) H.loops) (t.propMom (9 : Fin 12) H.loops) (t.propMom (4 : Fin 12) H.loops) (cvec ⟨1, 0, 0⟩)).1
        intro i j k
        cases i <;> cases j <;> cases k
        · exact hw.trans (one_mul _).symm
        all_goals simp [wordMat, cvec_lcNeg_eq, map_neg]
    · obtain ⟨-, -, -, ⟨A0, a0, y0⟩, -⟩ := words_momenta H hd P (cvec (t.propMom (4 : Fin 12) H.loops)) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops))
      obtain ⟨-, -, -, -, ⟨A1, a1, y1⟩⟩ := words_momenta H hd P (cvec (t.propMom (2 : Fin 12) H.loops)) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops))
      obtain ⟨-, ⟨B0, b0, x0⟩, ⟨B1, b1, x1⟩, -, -⟩ := words_momenta (revSplit H) hd P (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops))) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (4 : Fin 12) H.loops)))
      refine trace_hard_rev t u H hx η d .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) (k0 := (1 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
        K1 K2 K3 (W1 _) ((W2 _).trans (congrArg (fun a => [(_, [a])]) hat)) (W3 _) ((W4 _).trans (congrArg (fun a => [(_, [a])]) hat)) (wordMat A0 0 A1) (wordMat B0 B1 0) ?_ ?_ ?_
      · intro i j k a ha h3 _ h1
        simp only [photonAtom, hPt]
        cases i <;> cases j <;> cases k
        · exact a0 a
        · exact absurd z1 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z1 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z1 (h1 rfl)
        · exact a1 a
        · exact absurd z1 (h1 rfl)
      · intro i j k a ha h3 _ h1
        simp only [photonAtom, hPt]
        cases i <;> cases j <;> cases k
        · exact b0 a
        · exact rawMat_odd _ _ a rfl
        · exact rawMat_odd _ _ a rfl
        · exact b1 a
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
      · intro i j k
        have zA : ∀ i j k, Matrix.trace (wordMat A0 0 A1 i j k * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
          intro i j k
          cases i <;> cases j <;> cases k <;> first | exact y0 | exact y1 | (simp [wordMat]; done)
        have zB : ∀ i j k, Matrix.trace (wordMat B0 B1 0 i j k * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
          intro i j k
          cases i <;> cases j <;> cases k <;> first | exact x0 | exact x1 | (simp [wordMat]; done)
        exact (zB k j i).trans ((congrArg (_ * ·) (zA i j k)).trans (mul_zero _)).symm
  rw [preIntegrandD_outerRight h K hpdf l H η d]
  have hg : ∀ e, t.gnum e = .feynman := by
    intro e
    rw [ht]
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  have hleg := h.leg K l H.loops
  refine (preIntegrandD_real_rev (quarkLineKinds_three f).2.1 rfl rfl (realT0 K R l) ((colour_three f).2.1 _) (revTerm T (realT0 K R l)) ?_ hpdf rfl
    (fun _ => rfl) (revSplit H) η d (rev_oneGluonChain_outerRight f) (by decide) (rev_loops f).2.1
    (gluonTermsD_cut u (revSplit H) η (h := (8 : Fin 12)) rfl hg) ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.1)
    ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.2)).trans ?_
  · change (realT0 K R l).pairProj.map revPair = _
    rw [show (realT0 K R l).pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] by
      simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]]
    rfl
  · have px : photonSplit d u.kin.projectorP u.kin.q u.kin.Q u.kin.i =
        photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i := by
      rw [hkP.1, hkP.2]
      rfl
    refine mul_mul_eq ?_ ?_
    · refine Eq.trans ?_ (trace_modes (tr .metric) (tr .momenta) _ _)
      rw [← px]
      rfl
    · rw [hT]
      rfl

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.anti.p.b3] The pre-integrand of `T_{T} Γ`** on the reversed graph is the one of the graph with the conjugate target:
the struck line. -/
theorem preIntegrandD_struck_rev {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) {K : Kin nf} (hT : K.T = cjTarget T) (hpdf : K.pdf = none)
    (l : List (UVSub (struckG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (struckG f)) (hx : H.extra = true)
    (η : ℝ) {d : ℂ} (hd : d ≠ 4) :
    preIntegrandD (revTerm T (realT0 K R l)) (revSplit H) η d = preIntegrandD (realT0 K R l) H η d := by
  have hs : ∀ e : Fin 12, (realT0 K R l).lsub ((struckG f).g.pair e) = (realT0 K R l).lsub e := fun e =>
    lsub_pair_region (Γ := struckG f) _ _ _ (fun _ => rfl) e
  obtain ⟨E1, E2, E3⟩ := lines_struck h
  set t := (realT0 K R l).factorTerm with ht
  set u := (revTerm T (realT0 K R l)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have hkP := (factor_rev (t := realT0 K R l) hT).2.2.2.2
  have hPt : t.kin.projectorP = ⟨P, 0, 0⟩ := hP
  have hPu : u.kin.projectorP = ⟨P, 0, 0⟩ := hkP.1.trans hP
  have hat : photonAtom u .momenta = photonAtom t .momenta := by simp only [photonAtom, hPt, hPu]
  have z1 : ltCoeff t H.dir (2 : Fin 12) = 0 := h.lt_zero (by decide) K l (by decide) (by
    have c := E1.2.1
    rw [c]; simp) H.dir
  have z3 : ltCoeff t H.dir (9 : Fin 12) = 0 := h.lt_zero (by decide) K l (by decide) (by
    have c := E3.2.1
    rw [c]; simp) H.dir
  have L1 := line_prop t hins hres H η (ho := (2 : Fin 12)) rfl rfl
  have K3 := rline_prop (realT0 K R l) hT (fun _ => rfl) hs H η (2 : Fin 12) rfl rfl rfl
  have L2 := line_cut t hins hres H η (ho := (6 : Fin 12)) rfl rfl rfl
  have K2 := rline_cut (realT0 K R l) hT (fun _ => rfl) H η (6 : Fin 12) rfl rfl rfl
  have L3 := line_prop t hins hres H η (ho := (9 : Fin 12)) rfl rfl
  have K1 := rline_prop (realT0 K R l) hT (fun _ => rfl) hs H η (9 : Fin 12) rfl rfl rfl
  have V1 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V3 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have W1 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (5 : Fin 12)) (f := f) rfl
  have W2 := fun pm => vertex_qqg u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have W3 := fun pm => vertex_qqg u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have W4 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (3 : Fin 12)) (f := f) rfl
  have tr : ∀ pm, Matrix.trace (flatMatD (revSplit H) d (pairHardLineD u (revSplit H) η pm [1, 5, 10, 7, 3] [((8 : Fin 12), (-1, .label, .label))]) *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = Matrix.trace (hardMat t H η d [0, 2, 6, 9, 4] pm * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := by
    intro pm
    cases pm
    · refine trace_hard_rev t u H hx η d .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) (k0 := (1 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
        K1 K2 K3 (W1 _) (W2 _) (W3 _) (W4 _) (wordMat (nestMat d (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (6 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops))) 0 0) (wordMat (nestMat d (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops))) (cvec (t.propMom (6 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops)))) 0 0) ?_ ?_ ?_
      · intro i j k a ha h3 _ h1
        have n0 := rawMat_nested H (d := d) (m := 12) (n := 8) ha (by decide) (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (6 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops))
        cases i <;> cases j <;> cases k
        · exact n0
        · exact absurd z1 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z1 (h1 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
      · intro i j k a ha h3 _ h1
        have n0 := rawMat_nested (revSplit H) (d := d) (m := 12) (n := 8) ha (by decide) (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops))) (cvec (t.propMom (6 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops)))
        cases i <;> cases j <;> cases k
        · exact n0
        · exact absurd z3 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z3 (h1 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
      · have hw := (word_rev d (t.propMom (2 : Fin 12) H.loops) (t.propMom (6 : Fin 12) H.loops) (t.propMom (9 : Fin 12) H.loops) (cvec ⟨1, 0, 0⟩)).2
        intro i j k
        cases i <;> cases j <;> cases k
        · exact hw.trans (one_mul _).symm
        all_goals simp [wordMat]
    · obtain ⟨⟨A0, a0, y0⟩, -⟩ := words_momenta H hd P (cvec (t.propMom (9 : Fin 12) H.loops)) (cvec (t.propMom (6 : Fin 12) H.loops)) (cvec (t.propMom (2 : Fin 12) H.loops))
      obtain ⟨⟨B0, b0, x0⟩, -⟩ := words_momenta (revSplit H) hd P (cvec (lcNeg (t.propMom (2 : Fin 12) H.loops))) (cvec (t.propMom (6 : Fin 12) H.loops)) (cvec (lcNeg (t.propMom (9 : Fin 12) H.loops)))
      refine trace_hard_rev t u H hx η d .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) (k0 := (1 : Fin 12)) L1 L2 L3 (V1 _) (V2 _) (V3 _) (V4 _)
        K1 K2 K3 ((W1 _).trans (congrArg (fun a => [(_, [a])]) hat)) (W2 _) (W3 _) ((W4 _).trans (congrArg (fun a => [(_, [a])]) hat)) (wordMat A0 0 0) (wordMat B0 0 0) ?_ ?_ ?_
      · intro i j k a ha h3 _ h1
        simp only [photonAtom, hPt]
        cases i <;> cases j <;> cases k
        · exact a0 a
        · exact absurd z1 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z1 (h1 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
        · exact absurd z3 (h3 rfl)
      · intro i j k a ha h3 _ h1
        simp only [photonAtom, hPt]
        cases i <;> cases j <;> cases k
        · exact b0 a
        · exact absurd z3 (h1 rfl)
        · exact rawMat_odd _ _ a rfl
        · exact absurd z3 (h1 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
        · exact absurd z1 (h3 rfl)
      · intro i j k
        have zA : ∀ i j k, Matrix.trace (wordMat A0 0 0 i j k * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
          intro i j k
          cases i <;> cases j <;> cases k <;> first | exact y0 | exact y0 | (simp [wordMat]; done)
        have zB : ∀ i j k, Matrix.trace (wordMat B0 0 0 i j k * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
          intro i j k
          cases i <;> cases j <;> cases k <;> first | exact x0 | exact x0 | (simp [wordMat]; done)
        exact (zB k j i).trans ((congrArg (_ * ·) (zA i j k)).trans (mul_zero _)).symm
  rw [preIntegrandD_struck h K hpdf l H η d]
  have hg : ∀ e, t.gnum e = .feynman := by
    intro e
    rw [ht]
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  have hleg := h.leg K l H.loops
  refine (preIntegrandD_real_rev (quarkLineKinds_three f).2.2 rfl rfl (realT0 K R l) ((colour_three f).2.2 _) (revTerm T (realT0 K R l)) ?_ hpdf rfl
    (fun _ => rfl) (revSplit H) η d (rev_oneGluonChain_struck f) (by decide) (rev_loops f).2.2
    (gluonTermsD_cut u (revSplit H) η (h := (8 : Fin 12)) rfl hg) ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.1)
    ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.2)).trans ?_
  · change (realT0 K R l).pairProj.map revPair = _
    rw [show (realT0 K R l).pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] by
      simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]]
    rfl
  · have px : photonSplit d u.kin.projectorP u.kin.q u.kin.Q u.kin.i =
        photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i := by
      rw [hkP.1, hkP.2]
      rfl
    refine mul_mul_eq ?_ ?_
    · refine Eq.trans ?_ (trace_modes (tr .metric) (tr .momenta) _ _)
      rw [← px]
      rfl
    · rw [hT]
      rfl

end Top

end DISFact.RegionReal
