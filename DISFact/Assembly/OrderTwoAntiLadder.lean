import DISFact.Assembly.OrderTwoAntiLadderPre

/-!
# [P4.h13.anti.m] The region terms of the reversed rung

On every labelling of the reversed rung, for `F₁` and `F₂`: the terms with `T_{T,x}` or `T_{T,y}` are `0`, and the terms `T_{T} Γ` and
`T_{T} T_{T,x,y} Γ` have the values of the rung [P4.h13.reg.c.u] with the conjugate target `C T C`. Then the class sum.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

/-! ### The hard line -/

section Hard

variable {nf : ℕ}

/-- **[P4.h13.anti.m.a1]** The words of the rung are the values [P4.h13.reg.c5.d1], [P4.h13.reg.c5.d2]. -/
theorem rawMat_rungWord {Γ : CutGraph nf} (H : HardSplit Γ) {d : ℂ} (hd : d ≠ 4) (r k : Fin 4 → ℂ) (i j l : Bool) {a : ℂ} (ha : a ≠ 0) :
    rawMat H d [(a, [.idx 8, lineAtom r i, .idx 12, lineAtom k j, .idx 12, lineAtom r l, .idx 8])] = some (a • rungWord d H.lsq r k i j l) ∧
    ∀ P : Fin 4 → ℂ, DiracModel4.g P P = 0 →
      rawMat H d [(a, [.idx 8, lineAtom r i, .vec P, lineAtom k j, .vec P, lineAtom r l, .idx 8])] =
        some (a • rungWordP d H.lsq P r k i j l) := by
  constructor
  · have n0 := rawMat_nested H (d := d) (m := 8) (n := 12) ha (by decide) r k r
    obtain ⟨n1, n2, -⟩ := rawMat_nested_lT H (k := a) (m := 8) (n := 12) hd (by decide) (.inl rfl) (.inr rfl) r
    obtain ⟨-, -, n3⟩ := rawMat_nested_lT H (k := a) (m := 8) (n := 12) hd (by decide) (.inl rfl) (.inr rfl) k
    cases i <;> cases j <;> cases l
    · exact n0
    · exact rawMat_odd H d a rfl
    · exact rawMat_odd H d a rfl
    · exact n2
    · exact rawMat_odd H d a rfl
    · exact n3
    · exact n1
    · exact rawMat_odd H d a (by simp [ltCount, lineAtom, Atom.isLT, List.countP_cons])
  · intro P hPP
    obtain ⟨n0, n1, n2, -⟩ := rawMat_rung H (k := a) hd hPP r k r r
    obtain ⟨-, -, -, n3⟩ := rawMat_rung H (k := a) hd hPP r k r k
    cases i <;> cases j <;> cases l
    · exact n0
    · exact rawMat_odd H d a rfl
    · exact rawMat_odd H d a rfl
    · exact n2
    · exact rawMat_odd H d a rfl
    · exact n3
    · exact n1
    · exact rawMat_odd H d a (by simp [ltCount, lineAtom, Atom.isLT, List.countP_cons])

/-- **[P4.h13.anti.m.a2]** The words with the opposite momentum on the uncut lines. -/
theorem rungWord_neg (d z : ℂ) (P r k : Fin 4 → ℂ) (i j l : Bool) :
    rungWord d z ((-1 : ℂ) • r) k i j l = (if xor i l then (-1 : ℂ) else 1) • rungWord d z r k i j l ∧
    rungWordP d z P ((-1 : ℂ) • r) k i j l = (if xor i l then (-1 : ℂ) else 1) • rungWordP d z P r k i j l := by
  cases i <;> cases j <;> cases l <;>
    simp [rungWord, rungWordP, nestMat, rungMat, map_neg]

variable {f : Fin nf} {T : TargetSubgraph nf}

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.m.a3] The hard line of the reversed rung** is the one of the rung, if the uncut lines carry one momentum. -/
theorem hardMat_rev (t : Term (ladderG f)) (hT : t.kin.T = cjTarget T) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (hs : ∀ e : Fin 12, t.lsub ((ladderG f).g.pair e) = t.lsub e) (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) {d : ℂ}
    (hd : d ≠ 4) (m64 : t.factorTerm.propMom (6 : Fin 12) H.loops = t.factorTerm.propMom (4 : Fin 12) H.loops)
    (l64 : ltCoeff t.factorTerm H.dir (6 : Fin 12) = ltCoeff t.factorTerm H.dir (4 : Fin 12)) {P : ℝ}
    (hP : t.factorTerm.kin.projectorP = ⟨P, 0, 0⟩) (pm : PhotonMode) :
    flatMatD (revSplit H) d (pairHardLineD (revTerm T t).factorTerm (revSplit H) η pm [(1 : Fin 12), 10, 5, 3, 7]
        [((8 : Fin 12), (-1, .label, .label))]) = hardMat t.factorTerm H η d [0, 6, 2, 4, 9] pm := by
  have hPP : DiracModel4.g (cvec ⟨P, 0, 0⟩) (cvec ⟨P, 0, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
  have hx' : (revSplit H).extra = true := hx
  have hP' : (revTerm T t).factorTerm.kin.projectorP = ⟨P, 0, 0⟩ := (factor_rev hT).2.2.2.2.1.trans hP
  obtain ⟨R10, R3, R5, -, -⟩ := rev_lines t hT hins hres hs H η
  have L6 := line_prop t.factorTerm hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_cut t.factorTerm hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L4 := line_prop t.factorTerm hins hres H η (ho := (4 : Fin 12)) rfl rfl
  rw [m64, l64] at R3 L6
  rw [cvec_lcNeg] at R3 R10
  set S := cvec (t.factorTerm.propMom (4 : Fin 12) H.loops) with hS
  set s := ltCoeff t.factorTerm H.dir (4 : Fin 12) with hs'
  set u := (revTerm T t).factorTerm with hu
  have V6 := fun pm => vertex_qqg t.factorTerm H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t.factorTerm H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_current t.factorTerm H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V9 := fun pm => vertex_qqg t.factorTerm H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have W10 := fun pm => vertex_qqg u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have W5 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (5 : Fin 12)) (f := f) rfl
  have W3 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (3 : Fin 12)) (f := f) rfl
  have W7 := fun pm => vertex_qqg u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have scal : ∀ c a4 a6 q q' g g' : ℂ, c * (g * a6 * q * 1 * q' * a4 * g') = c * (g' * a4 * q' * 1 * q * a6 * g) := by intros; ring
  have mat : ∀ (M M' : Bool → Bool → Bool → Matrix (Fin 4) (Fin 4) ℂ) (z : ℂ), (∀ i j l, M' i j l = (if xor i l then (-1 : ℂ) else 1) • M i j l) →
      M' false false false + (-s) • M' false false true + z • M' false true false + (z * -s) • M' false true true +
        (-s) • M' true false false + (-s * -s) • M' true false true + (-s * z) • M' true true false + (-s * z * -s) • M' true true true =
      M false false false + s • M false false true + z • M false true false + (z * s) • M false true true +
        s • M true false false + (s * s) • M true false true + (s * z) • M true true false + (s * z * s) • M true true true := by
    intro M M' z h
    simp only [h, Bool.xor_false, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, Bool.xor_true, ite_true, ite_false,
      Bool.false_eq_true, smul_smul]
    module
  cases pm
  · refine (chain5_mat u (revSplit H) hx' η d .metric (8 : Fin 12) (-1) (h0 := (1 : Fin 12)) R10 R5 R3 (W10 _) (W5 _) (W3 _) (W7 _)
      (rungWord d H.lsq ((-1 : ℂ) • S) (cvec (t.factorTerm.propMom (2 : Fin 12) H.loops)))
      fun i j l a ha _ _ _ => (rawMat_rungWord (revSplit H) hd _ _ i j l ha).1).trans
      (Eq.trans ?_ (chain5_mat t.factorTerm H hx η d .metric (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L6 L2 L4 (V6 _) (V2 _) (V4 _) (V9 _)
      (rungWord d H.lsq S (cvec (t.factorTerm.propMom (2 : Fin 12) H.loops)))
      fun i j l a ha _ _ _ => (rawMat_rungWord H hd _ _ i j l ha).1).symm)
    exact congrArg₂ (· • ·) (scal _ _ _ _ _ _ _) (mat _ _ _ fun i j l => (rungWord_neg d H.lsq 0 S _ i j l).1)
  · have hw : ∀ {Γ : CutGraph nf} (v : Term Γ), v.kin.projectorP = ⟨P, 0, 0⟩ → photonAtom v .momenta = .vec (cvec ⟨P, 0, 0⟩) := fun v h => by
      simp only [photonAtom, h]
    refine (chain5_mat u (revSplit H) hx' η d .momenta (8 : Fin 12) (-1) (h0 := (1 : Fin 12)) R10 R5 R3 (W10 _) (W5 _) (W3 _) (W7 _)
      (rungWordP d H.lsq (cvec ⟨P, 0, 0⟩) ((-1 : ℂ) • S) (cvec (t.factorTerm.propMom (2 : Fin 12) H.loops)))
      fun i j l a ha _ _ _ => by rw [hw u hP']; exact (rawMat_rungWord (revSplit H) hd _ _ i j l ha).2 _ hPP).trans
      (Eq.trans ?_ (chain5_mat t.factorTerm H hx η d .momenta (8 : Fin 12) (-1) (h0 := (0 : Fin 12)) L6 L2 L4 (V6 _) (V2 _) (V4 _) (V9 _)
      (rungWordP d H.lsq (cvec ⟨P, 0, 0⟩) S (cvec (t.factorTerm.propMom (2 : Fin 12) H.loops)))
      fun i j l a ha _ _ _ => by rw [hw t.factorTerm hP]; exact (rawMat_rungWord H hd _ _ i j l ha).2 _ hPP).symm)
    exact congrArg₂ (· • ·) (scal _ _ _ _ _ _ _) (mat _ _ _ fun i j l => (rungWord_neg d H.lsq _ S _ i j l).2)

end Hard

/-! ### The pre-integrands -/

section Pre

variable {nf : ℕ} {f : Fin nf} {T : TargetSubgraph nf} {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}

/-- **[P4.h13.anti.m.b1]** The two uncut quark lines carry one momentum. -/
theorem mom_six_four (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (u : Term (ladderG f)) (hu : u.route = R)
    (hl : u.lsub (6 : Fin 12) = u.lsub (4 : Fin 12)) :
    (∀ L, u.propMom (6 : Fin 12) L = u.propMom (4 : Fin 12) L) ∧ ∀ dir, ltCoeff u dir (6 : Fin 12) = ltCoeff u dir (4 : Fin 12) := by
  subst hu
  obtain ⟨F6, F4, -⟩ := lines_rung h
  have hm : ∀ L, u.propMom (6 : Fin 12) L = u.propMom (4 : Fin 12) L := by
    intro L
    change lineMomentum u.route u.kin.q (6 : Fin 12) ((u.lsub (6 : Fin 12)).apply L) = lineMomentum u.route u.kin.q (4 : Fin 12) ((u.lsub (4 : Fin 12)).apply L)
    rw [hl, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, F6.1, F6.2.1, F6.2.2, F4.1, F4.2.1, F4.2.2]
  refine ⟨hm, fun dir => ?_⟩
  unfold ltCoeff
  dsimp only
  rw [hm, hm]

/-- **[P4.h13.anti.m.b2]** The line rules of the two terms. -/
theorem lsub_six_four (K : Kin nf) (l : List (UVSub (ladderG f))) :
    ((realT0 K R l).lsub (6 : Fin 12) = (realT0 K R l).lsub (4 : Fin 12) ∧ ∀ e : Fin 12, (realT0 K R l).lsub ((ladderG f).g.pair e) = (realT0 K R l).lsub e) ∧
    (rungTT K R l).lsub (6 : Fin 12) = (rungTT K R l).lsub (4 : Fin 12) ∧ ∀ e : Fin 12, (rungTT K R l).lsub ((ladderG f).g.pair e) = (rungTT K R l).lsub e := by
  refine ⟨⟨?_, fun e => lsub_pair_region (Γ := ladderG f) _ _ _ (fun _ => rfl) e⟩, ?_, fun e => lsub_pair_region (Γ := ladderG f) _ _ _
    (lsub_pair_region (Γ := ladderG f) _ _ _ fun _ => rfl) e⟩ <;>
    simp (config := {decide := true}) [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.m.b3] The pre-integrand of `T_{T} Γ`** on the reversed rung is the one on the rung with the conjugate target. -/
theorem preIntegrandD_ladder_rev (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) {K : Kin nf} (hT : K.T = cjTarget T) (hpdf : K.pdf = none)
    (l : List (UVSub (ladderG f))) {P : ℝ} (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) (H : HardSplit (ladderG f)) (hx : H.extra = true)
    (η : ℝ) {d : ℂ} (hd : d ≠ 4) :
    preIntegrandD (revTerm T (realT0 K R l)) (revSplit H) η d = preIntegrandD (realT0 K R l) H η d := by
  obtain ⟨⟨h64, hs⟩, -⟩ := lsub_six_four (R := R) K l
  obtain ⟨m64, l64⟩ := mom_six_four h (realT0 K R l).factorTerm rfl h64
  have hM := hardMat_rev (realT0 K R l) hT (fun _ => rfl) (fun _ => rfl) hs H hx η hd (m64 _) (l64 _) hP
  rw [preIntegrandD_ladder h K hpdf l H η d]
  set t := revTerm T (realT0 K R l) with ht
  have hG := rev_oneGluonChain f
  have hpp : t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] := by
    change (realT0 K R l).pairProj.map revPair = _
    rw [show (realT0 K R l).pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] by
      simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]]
    rfl
  have hoc : openChain { t with pairProj := [] } = some [(1 : Fin 12), 10, 5, 3, 7] := (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have hon : pairOnTargets (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] [.quark (0 : Fin 12) (1 : Fin 12)] = true := by
    simp (config := {decide := true}) [pairOnTargets, pairFlow, FieldKind.dual]
  have hpc : pairChain t = some [(1 : Fin 12), 10, 5, 3, 7] := by
    simp only [pairChain, hpp, hoc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon, Bool.true_or]
  have hg : ∀ e, (realT0 K R l).factorTerm.gnum e = .feynman := by
    intro e
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  have hgt : gluonTermsD t.factorTerm (revSplit H) η (8 : Fin 12) = [(-1, .label, .label)] := gluonTermsD_cut t.factorTerm (revSplit H) η (h := (8 : Fin 12)) rfl hg
  have hpm : ∀ pm μT, pairHardMatD t.factorTerm (revSplit H) η d pm [(1 : Fin 12), 10, 5, 3, 7] μT =
      hardMat (realT0 K R l).factorTerm H η d [0, 6, 2, 4, 9] pm := by
    intro pm μT
    refine Eq.trans ?_ (hM pm)
    unfold pairHardMatD
    rw [hG.line.inner, hG.line.tgt]
    simp only [List.map_cons, List.map_nil, hgt, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hleg := h.leg K l H.loops
  have hkP := (factor_rev (t := realT0 K R l) hT).2.2.2.2
  rw [preIntegrandD_eq_PPD t hpdf (by rw [hpp]; exact List.cons_ne_nil _ _),
    preIntegrandPPD_of_pairOnTargets _ _ _ hpc (rev_target f).1 (hpp ▸ hon) (revSplit H) η d]
  unfold preIntegrandPPT
  rw [hpp]
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton]
  rw [(rev_target f).2]
  refine congrArg₂ (· * ·) (by rw [pow_zero, mul_one]) ?_
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) ((sum_target_rev (realT0 K R l) t t.factorTerm rfl H.loops
    ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.1) ((vertexMom_revTerm (t := realT0 K R l) hT _ _).trans hleg.2) _).trans
      (by rw [hT]; rfl))
  rw [hpm, hpm]
  refine congrArg _ ?_
  have q0 : quarkLineMat t H.loops η ((ladderG f).rev.g.pair (0 : Fin 12)) = 1 := by
    unfold quarkLineMat; simp [show ∀ e, t.ins e = 1 from fun _ => rfl]
  have q1 : quarkLineMat t H.loops η (1 : Fin 12) = 1 := by
    unfold quarkLineMat; simp [show ∀ e, t.ins e = 1 from fun _ => rfl]
  have hsm := sum_pairSpinFactor_pairFlow_of_antiquark t H.loops η (fun h => spin4 ((ladderG f).rev.g.field h) (σ h).1)
    ((-(photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).1) •
        hardMat (realT0 K R l).factorTerm H η d [0, 6, 2, 4, 9] .metric +
      (photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).2 •
        hardMat (realT0 K R l).factorTerm H η d [0, 6, 2, 4, 9] .momenta)
    (0 : Fin 12) (1 : Fin 12) f rfl (show (7 : Fin 12) ≠ 9 by decide) (show (0 : Fin 12) ≠ 7 by decide) (show (0 : Fin 12) ≠ 9 by decide)
    (show (1 : Fin 12) ≠ 7 by decide) (show (1 : Fin 12) ≠ 9 by decide)
  rw [q0, q1, one_mul, mul_one] at hsm
  rw [hkP.1, hkP.2]
  exact hsm

set_option maxHeartbeats 3200000 in
/-- **[P4.h13.anti.m.b4] The pre-integrand of `T_{T} T_{T,x,y} Γ`** on the reversed rung is the one on the rung with the conjugate
target. -/
theorem preIntegrandD_rungTT_rev (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) {K : Kin nf} (hT : K.T = cjTarget T) (hpdf : K.pdf = none)
    (l : List (UVSub (ladderG f))) (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) {d : ℂ} (hd : d ≠ 4) :
    preIntegrandD (revTerm T (rungTT K R l)) (revSplit H) η d = preIntegrandD (rungTT K R l) H η d := by
  obtain ⟨-, h64, hs⟩ := lsub_six_four (R := R) K l
  obtain ⟨m64, l64⟩ := mom_six_four h (rungTT K R l).factorTerm rfl h64
  have hx' : (revSplit H).extra = true := hx
  set t := (rungTT K R l).factorTerm with ht
  set u := (revTerm T (rungTT K R l)).factorTerm with hu
  have hins : ∀ h, t.ins h = 1 := fun _ => rfl
  have hres : ∀ h, t.res h = none := fun _ => rfl
  have t2 : ltCoeff t H.dir (2 : Fin 12) = 0 := by
    have hm2 := fun L => mom_top_cut h (factorKin K) l L
    unfold ltCoeff
    dsimp only
    change (((rungTT (factorKin K) R l).propMom (2 : Fin 12) _).perp 0 - ((rungTT (factorKin K) R l).propMom (2 : Fin 12) _).perp 0 : ℝ) = (0 : ℂ)
    rw [hm2, hm2]
    simp
  obtain ⟨R10, R3, R5, R1, R7⟩ := rev_lines (T := T) (rungTT K R l) hT hins hres hs H η
  have L6 := line_prop t hins hres H η (ho := (6 : Fin 12)) rfl rfl
  have L2 := line_cut t hins hres H η (ho := (2 : Fin 12)) rfl rfl rfl
  have L4 := line_prop t hins hres H η (ho := (4 : Fin 12)) rfl rfl
  have T0 := line_target t hins H η (ho := (0 : Fin 12)) rfl
  have T1 := line_target t hins H η (ho := (9 : Fin 12)) rfl
  rw [m64, l64] at R3 L6
  rw [t2, mul_zero] at R5 L2
  have V6 := fun pm => vertex_qqg t H pm (ho := (6 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have V2 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (2 : Fin 12)) (f := f) rfl
  have V4 := fun pm => vertex_current t H pm [((8 : Fin 12), (-1, .label, .label))] (ho := (4 : Fin 12)) (f := f) rfl
  have V9 := fun pm => vertex_qqg t H pm (ho := (9 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ]) rfl (by simp)
  have W10 := fun pm => vertex_qqg u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have W5 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (5 : Fin 12)) (f := f) rfl
  have W3 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), (-1, .label, .label))] (ho := (3 : Fin 12)) (f := f) rfl
  have W7 := fun pm => vertex_qqg u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f) (-1) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl (by simp)
  have hg : ∀ e, t.gnum e = .feynman := by
    intro e
    rw [ht]
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  have hgt := gluonTermsD_cut t H η (h := (8 : Fin 12)) rfl hg
  have hgu : gluonTermsD u (revSplit H) η (8 : Fin 12) = [(-1, .label, .label)] := gluonTermsD_cut u (revSplit H) η (h := (8 : Fin 12)) rfl hg
  have hpp : (rungTT K R l).pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] := by
    simp (config := {decide := true}) [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base, sharesEnd, pairEnds]
  have hpr : (revTerm T (rungTT K R l)).pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] := by
    change (rungTT K R l).pairProj.map revPair = _
    rw [hpp]
    rfl
  obtain ⟨-, -, -, c3, o3⟩ := rung_cuts f
  obtain ⟨-, -, -, c3', o3'⟩ := rev_cuts f
  have hG := ladderG_oneGluonChain f
  have hG' := rev_oneGluonChain f
  have hTv : (List.finRange (ladderG f).g.nV).find? (fun v => (ladderG f).g.kind v == .target) = some (0 : Fin 5) := by
    simp (config := {decide := true}) [List.finRange_succ]
  have hoc : openChain { rungTT K R l with pairProj := [] } = some [(0 : Fin 12), 6, 2, 4, 9] :=
    (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have hoc' : openChain { revTerm T (rungTT K R l) with pairProj := [] } = some [(1 : Fin 12), 10, 5, 3, 7] :=
    (openChain_eq_base _ rfl).trans (hG'.chain _ _ hpdf)
  have hcl : closedFermionLoops (Γ := ladderG f) = 0 := by
    refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  have hleg := leg_top h K l H.loops
  have hkP := (factor_rev (t := rungTT K R l) hT).2.2.2.2
  have Q := preIntegrandPPN_three (rungTT K R l) H η d (0 : Fin 5) (hpp ▸ c3) rfl rfl hG.line.inner hG.line.tgt hgt hcl
      (hard := fun pm => fmul [(Chain.sideConj false (I * (t.kin.charge f : ℂ)), [photonAtom t pm])]
        (fmul [(1, [.vec (cvec (t.propMom (2 : Fin 12) H.loops))]), (0, [.lT])]
          (fmul [(Chain.sideConj true (I * (t.kin.charge f : ℂ)), [photonAtom t pm])] fone)))
      (fun pm => (pairPieceLines_rung t H η pm (0 : Fin 12) 6 2 4 9 _).2.trans (congrArg₂ List.cons
        (congrArg₂ fmul (V4 pm) (congrArg₂ fmul L2 (congrArg₂ fmul (V2 pm) rfl)))
        (congrArg₂ List.cons (congrArg₂ fmul (congrArg₂ fmul (V9 pm) (congrArg₂ fmul L4 rfl))
          (congrArg₂ fmul rfl (congrArg₂ fmul (congrArg₂ fmul L6 (congrArg₂ fmul (V6 pm) rfl)) rfl)))
          (congrArg₂ List.cons (congrArg₂ fmul (congrArg₂ fmul T1 rfl) (congrArg₂ fmul rfl (congrArg₂ fmul T0 rfl))) rfl))))
      (fun pm => by cases pm <;> simp [labelsPaired, fmul, fone, photonAtom])
      (by simp [labelsPaired, fmul, fone, gPlusLine, gMinusLine]) (by simp [labelsPaired, fmul, fone, gPlusLine])
      (flatMatD_hardLine H hx t _ _ _) (trace_midPiece H hx hd (Chain.sideConj false (I * (4 * Real.pi : ℝ))) _ _ _ _
        (Chain.sideConj true (I * (4 * Real.pi : ℝ))) _) (flatMatD_outerLine H hx)
  have Q' := preIntegrandPPN_three (revTerm T (rungTT K R l)) (revSplit H) η d (0 : Fin 5) (by rw [hpr]; exact c3') rfl rfl
      hG'.line.inner hG'.line.tgt hgu (rev_target f).2
      (hard := fun pm => fmul [(Chain.sideConj true (I * (t.kin.charge f : ℂ)), [photonAtom u pm])]
        (fmul [(1, [.vec (cvec (t.propMom (2 : Fin 12) H.loops))]), (0, [.lT])]
          (fmul [(Chain.sideConj false (I * (t.kin.charge f : ℂ)), [photonAtom u pm])] fone)))
      (fun pm => (pairPieceLines_rung u (revSplit H) η pm (1 : Fin 12) 10 5 3 7 _).2.trans (congrArg₂ List.cons
        (congrArg₂ fmul (W3 pm) (congrArg₂ fmul R5 (congrArg₂ fmul (W5 pm) rfl)))
        (congrArg₂ List.cons (congrArg₂ fmul (congrArg₂ fmul (W7 pm) (congrArg₂ fmul R3 rfl))
          (congrArg₂ fmul rfl (congrArg₂ fmul (congrArg₂ fmul R10 (congrArg₂ fmul (W10 pm) rfl)) rfl)))
          (congrArg₂ List.cons (congrArg₂ fmul (congrArg₂ fmul R7 rfl) (congrArg₂ fmul rfl (congrArg₂ fmul R1 rfl))) rfl))))
      (fun pm => by cases pm <;> simp [labelsPaired, fmul, fone, photonAtom])
      (by simp [labelsPaired, fmul, fone, gPlusLine, gMinusLine]) (by simp [labelsPaired, fmul, fone, gPlusLine])
      (flatMatD_hardLine (revSplit H) hx' u _ _ _) (trace_midPiece (revSplit H) hx' hd (Chain.sideConj true (I * (4 * Real.pi : ℝ))) _ _ _ _
        (Chain.sideConj false (I * (4 * Real.pi : ℝ))) _) (flatMatD_outerLine (revSplit H) hx')
  rw [preIntegrandD_eq_PPD (rungTT K R l) hpdf (by rw [hpp]; exact List.cons_ne_nil _ _),
    preIntegrandPPD_of_not_pairOnTargets _ _ _ (pairChain_of_pairCuts _ _ _ hoc (hpp ▸ c3)) hTv (hpp ▸ o3) H η _,
    preIntegrandD_eq_PPD (revTerm T (rungTT K R l)) hpdf (by rw [hpr]; exact List.cons_ne_nil _ _),
    preIntegrandPPD_of_not_pairOnTargets _ _ _ (pairChain_of_pairCuts _ _ _ hoc' (by rw [hpr]; exact c3')) (rev_target f).1
      (by rw [hpr]; exact o3') (revSplit H) η _]
  refine Q'.trans (Eq.trans ?_ Q.symm)
  refine congrArg₂ (· * ·) rfl ?_
  refine ((Finset.sum_congr rfl fun σ _ => rfl).trans (sum_target_rev (rungTT K R l) (revTerm T (rungTT K R l)) u rfl H.loops
    ((vertexMom_revTerm (t := rungTT K R l) hT _ _).trans hleg.1) ((vertexMom_revTerm (t := rungTT K R l) hT _ _).trans hleg.2) _)).trans
    (Eq.trans ?_ ((Finset.sum_congr rfl fun σ _ => rfl).trans
    (sum_target (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) rfl rfl (rungTT K R l) t rfl H.loops hleg.1 hleg.2
      (colour_ladder f t) _)).symm)
  have hT2 : (rungTT K R l).kin.T = cjTarget T := hT
  rw [hT2, hkP.1, hkP.2]
  have hn : ‖(lcNeg (t.propMom (4 : Fin 12) H.loops)).perp‖ = ‖(t.propMom (4 : Fin 12) H.loops).perp‖ := by simp [lcNeg]
  refine congrArg₂ (· * ·) ?_ rfl
  rw [hn]
  simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  change _ = (-(photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1 * _ + _) * _ * _
  rw [show u.kin.Q = t.kin.Q from rfl, show u.kin.i = t.kin.i from rfl, show (revSplit H).lsq = H.lsq from rfl]
  ring

end Pre

end DISFact.RegionReal
