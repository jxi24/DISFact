import DISFact.Assembly.HardKernelRegionRealValue

/-!
# [P4.h13.reg.c11] The struck line and the interference cuts: coefficients, two-cut data and pre-integrand

Representative labellings of `struckG`, `outerLeftG`, `outerRightG`, for any `LoopRoute`. A hard line carries
`k̂ − m l + n q̂` with `m, n ∈ {0, 1}`.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P4.h13.reg.c11.d1]** The coefficients of the momentum `k̂ − m l + n q̂` on a hard line. -/
def LineCo {Γ : CutGraph nf} (R : MomentumRouting Γ) (a hg : Fin Γ.g.nH) (k j : Fin Γ.g.loops) (e : Fin Γ.g.nH)
    (m n : ℤ) : Prop :=
  R.loopCoeff e k = R.loopCoeff a k ∧ R.loopCoeff e j = -(m * R.loopCoeff hg j) ∧ R.qCoeff e = n - m * R.qCoeff hg

/-! ### The struck line -/

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c11.a1]** One gluon line on one open chain [R.15a.3.p2.v59w]: the struck line. -/
theorem struckG_oneGluonChain (f : Fin nf) :
    OneGluonChain (struckG f) (0 : Fin 5) (8 : Fin 12) [(0 : Fin 12), 2, 6, 9, 4] where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      sym := by intro h; change Fin 12 at h; fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; change Fin 12 at h; fin_cases h <;> simp (config := {decide := true}) }
  target := by intro v; change Fin 5 at v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := ⟨(0 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
  slots v := by
    change Fin 5 at v
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ]
  colour σ h := by
    change Fin 12 at h
    unfold pairColorFactor
    fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    intro h
    change Fin 12 at h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  verts := by
    simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ, List.filter]
  sign := by
    simp (config := {decide := true}) [chainSg, vSg, findField, hList, List.finRange_succ, List.filter]
  chain k R hk := by
    simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, hk, Term.base]

/-- **[P4.h13.reg.c11.a2]** The momenta of the hard lines: the struck line. -/
theorem lines_struck {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) :
    LineCo R (0 : Fin 12) (8 : Fin 12) k j (2 : Fin 12) 0 1 ∧ LineCo R (0 : Fin 12) (8 : Fin 12) k j (6 : Fin 12) 1 1 ∧ LineCo R (0 : Fin 12) (8 : Fin 12) k j (9 : Fin 12) 0 1 := by
  have Fk := flow_loop f R k
  have Fj := flow_loop f R j
  have Fq := flow_q f R
  have q0 := h.q0
  have gk := h.gk
  have pj := h.pj
  have a0 := Fk.pair 0
  have a1 := Fk.pair 1
  have a2 := Fk.pair 2
  have a5 := Fk.pair 5
  have a6 := Fk.pair 6
  have a8 := Fk.pair 8
  have b0 := Fj.pair 0
  have b1 := Fj.pair 1
  have b2 := Fj.pair 2
  have b5 := Fj.pair 5
  have b6 := Fj.pair 6
  have b8 := Fj.pair 8
  have c0 := Fq.pair 0
  have c1 := Fq.pair 1
  have c2 := Fq.pair 2
  have c5 := Fq.pair 5
  have c6 := Fq.pair 6
  have c8 := Fq.pair 8
  obtain ⟨-, u0, u1, u2, u3, u4⟩ := Fk
  obtain ⟨-, v0, v1, v2, v3, v4⟩ := Fj
  obtain ⟨-, w0, w1, w2, w3, w4⟩ := Fq
  unfold LineCo
  simp at a0 a1 a2 a5 a6 a8 b0 b1 b2 b5 b6 b8 c0 c1 c2 c5 c6 c8 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 q0 gk pj ⊢
  omega

/-- **[P4.h13.reg.c11.a3] Two-cut data [P4.h13.reg.a.d1]** of `T_{T} Γ`: the struck line. -/
theorem twoCutReal_struck {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (struckG f))) :
    TwoCutReal (realT0 K R l) k j (6 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (8 : Fin 12) j) := by
  obtain ⟨c1, c2, c3⟩ : LineCo R (0 : Fin 12) (8 : Fin 12) k j (6 : Fin 12) 1 1 := (lines_struck h).2.1
  refine h.twoCutReal (by decide) K l (.inl ?_) (by decide) (by decide) (by decide) c1 (by rw [c2, one_mul])
    (by rw [c3, one_mul])
  simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]

/-- **[P4.h13.reg.c11.a4] The pre-integrand of `T_{T} Γ`**: the struck line. -/
theorem preIntegrandD_struck {R : MomentumRouting (struckG f)} {k j : Fin (struckG f).g.loops}
    (h : LoopRoute R (6 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (struckG f))) (H : HardSplit (struckG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (realT0 K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).1) •
          hardMat (realT0 K R l).factorTerm H η d [0, 2, 6, 9, 4] .metric +
        (photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).2 •
          hardMat (realT0 K R l).factorTerm H η d [0, 2, 6, 9, 4] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  have hg : ∀ e, (realT0 K R l).factorTerm.gnum e = .feynman := by
    intro e
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  refine preIntegrandD_real (p := ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8]) (sx := true) (sy := false) (by rfl) (by rfl)
    (realT0 K R l) ?_ hpdf rfl (fun _ => rfl) (fun _ => rfl) H η d
    (h1 := 2) (h2 := 6) (h3 := 9) ?_ (by decide) ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl hg)
    (colourSum_real (p := ![3, 4, 7, 0, 1, 9, 10, 2, 11, 5, 6, 8]) (sx := true) (sy := false) f _
      ![0, 2, 0, 0, 2, 2, 1, 0, 0, 2, 1, 0] 6 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (h.leg K l H.loops).1 (h.leg K l H.loops).2
  · simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  · simp (config := {decide := true}) [openChain, pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj,
      Term.base, hList, walkQuark, nextQuark, findField, List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

/-! ### The interference, gluon from the left target leg -/

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c11.b1]** One gluon line on one open chain [R.15a.3.p2.v59w]: the interference, gluon from the left target leg. -/
theorem outerLeftG_oneGluonChain (f : Fin nf) :
    OneGluonChain (outerLeftG f) (0 : Fin 5) (8 : Fin 12) [(0 : Fin 12), 6, 2, 9, 4] where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      sym := by intro h; change Fin 12 at h; fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; change Fin 12 at h; fin_cases h <;> simp (config := {decide := true}) }
  target := by intro v; change Fin 5 at v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := ⟨(0 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
  slots v := by
    change Fin 5 at v
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ]
  colour σ h := by
    change Fin 12 at h
    unfold pairColorFactor
    fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    intro h
    change Fin 12 at h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  verts := by
    simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ, List.filter]
  sign := by
    simp (config := {decide := true}) [chainSg, vSg, findField, hList, List.finRange_succ, List.filter]
  chain k R hk := by
    simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, hk, Term.base]

/-- **[P4.h13.reg.c11.b2]** The momenta of the hard lines: the interference, gluon from the left target leg. -/
theorem lines_outerLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) :
    LineCo R (0 : Fin 12) (8 : Fin 12) k j (6 : Fin 12) 1 0 ∧ LineCo R (0 : Fin 12) (8 : Fin 12) k j (2 : Fin 12) 1 1 ∧ LineCo R (0 : Fin 12) (8 : Fin 12) k j (9 : Fin 12) 0 1 := by
  have Fk := flow_loop f R k
  have Fj := flow_loop f R j
  have Fq := flow_q f R
  have q0 := h.q0
  have gk := h.gk
  have pj := h.pj
  have a0 := Fk.pair 0
  have a1 := Fk.pair 1
  have a2 := Fk.pair 2
  have a3 := Fk.pair 3
  have a5 := Fk.pair 5
  have a8 := Fk.pair 8
  have b0 := Fj.pair 0
  have b1 := Fj.pair 1
  have b2 := Fj.pair 2
  have b3 := Fj.pair 3
  have b5 := Fj.pair 5
  have b8 := Fj.pair 8
  have c0 := Fq.pair 0
  have c1 := Fq.pair 1
  have c2 := Fq.pair 2
  have c3 := Fq.pair 3
  have c5 := Fq.pair 5
  have c8 := Fq.pair 8
  obtain ⟨-, u0, u1, u2, u3, u4⟩ := Fk
  obtain ⟨-, v0, v1, v2, v3, v4⟩ := Fj
  obtain ⟨-, w0, w1, w2, w3, w4⟩ := Fq
  unfold LineCo
  simp at a0 a1 a2 a3 a5 a8 b0 b1 b2 b3 b5 b8 c0 c1 c2 c3 c5 c8 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 q0 gk pj ⊢
  omega

/-- **[P4.h13.reg.c11.b3] Two-cut data [P4.h13.reg.a.d1]** of `T_{T} Γ`: the interference, gluon from the left target leg. -/
theorem twoCutReal_outerLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (outerLeftG f))) :
    TwoCutReal (realT0 K R l) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (8 : Fin 12) j) := by
  obtain ⟨c1, c2, c3⟩ : LineCo R (0 : Fin 12) (8 : Fin 12) k j (2 : Fin 12) 1 1 := (lines_outerLeft h).2.1
  refine h.twoCutReal (by decide) K l (.inl ?_) (by decide) (by decide) (by decide) c1 (by rw [c2, one_mul])
    (by rw [c3, one_mul])
  simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]

/-- **[P4.h13.reg.c11.b4] The pre-integrand of `T_{T} Γ`**: the interference, gluon from the left target leg. -/
theorem preIntegrandD_outerLeft {R : MomentumRouting (outerLeftG f)} {k j : Fin (outerLeftG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerLeftG f))) (H : HardSplit (outerLeftG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (realT0 K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).1) •
          hardMat (realT0 K R l).factorTerm H η d [0, 6, 2, 9, 4] .metric +
        (photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).2 •
          hardMat (realT0 K R l).factorTerm H η d [0, 6, 2, 9, 4] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  have hg : ∀ e, (realT0 K R l).factorTerm.gnum e = .feynman := by
    intro e
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  refine preIntegrandD_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) (by rfl) (by rfl)
    (realT0 K R l) ?_ hpdf rfl (fun _ => rfl) (fun _ => rfl) H η d
    (h1 := 6) (h2 := 2) (h3 := 9) ?_ (by decide) ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl hg)
    (colourSum_real (p := ![7, 4, 10, 6, 1, 9, 3, 0, 11, 5, 2, 8]) (sx := true) (sy := false) f _
      ![0, 2, 1, 1, 2, 2, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (h.leg K l H.loops).1 (h.leg K l H.loops).2
  · simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  · simp (config := {decide := true}) [openChain, pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj,
      Term.base, hList, walkQuark, nextQuark, findField, List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

/-! ### The interference, gluon from the right target leg -/

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.reg.c11.c1]** One gluon line on one open chain [R.15a.3.p2.v59w]: the interference, gluon from the right target leg. -/
theorem outerRightG_oneGluonChain (f : Fin nf) :
    OneGluonChain (outerRightG f) (0 : Fin 5) (8 : Fin 12) [(0 : Fin 12), 2, 9, 4, 6] where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        change Fin 12 at x
        fin_cases x <;> simp (config := {decide := true})
      sym := by intro h; change Fin 12 at h; fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; change Fin 12 at h; fin_cases h <;> simp (config := {decide := true}) }
  target := by intro v; change Fin 5 at v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := ⟨(0 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
  slots v := by
    change Fin 5 at v
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ]
  colour σ h := by
    change Fin 12 at h
    unfold pairColorFactor
    fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    intro h
    change Fin 12 at h
    fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter]
  verts := by
    simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ, List.filter]
  sign := by
    simp (config := {decide := true}) [chainSg, vSg, findField, hList, List.finRange_succ, List.filter]
  chain k R hk := by
    simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, hk, Term.base]

/-- **[P4.h13.reg.c11.c2]** The momenta of the hard lines: the interference, gluon from the right target leg. -/
theorem lines_outerRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) :
    LineCo R (0 : Fin 12) (11 : Fin 12) k j (2 : Fin 12) 0 1 ∧ LineCo R (0 : Fin 12) (11 : Fin 12) k j (9 : Fin 12) 1 1 ∧ LineCo R (0 : Fin 12) (11 : Fin 12) k j (4 : Fin 12) 1 0 := by
  have Fk := flow_loop f R k
  have Fj := flow_loop f R j
  have Fq := flow_q f R
  have q0 := h.q0
  have gk := h.gk
  have pj := h.pj
  have a0 := Fk.pair 0
  have a1 := Fk.pair 1
  have a2 := Fk.pair 2
  have a4 := Fk.pair 4
  have a5 := Fk.pair 5
  have a8 := Fk.pair 8
  have b0 := Fj.pair 0
  have b1 := Fj.pair 1
  have b2 := Fj.pair 2
  have b4 := Fj.pair 4
  have b5 := Fj.pair 5
  have b8 := Fj.pair 8
  have c0 := Fq.pair 0
  have c1 := Fq.pair 1
  have c2 := Fq.pair 2
  have c4 := Fq.pair 4
  have c5 := Fq.pair 5
  have c8 := Fq.pair 8
  obtain ⟨-, u0, u1, u2, u3, u4⟩ := Fk
  obtain ⟨-, v0, v1, v2, v3, v4⟩ := Fj
  obtain ⟨-, w0, w1, w2, w3, w4⟩ := Fq
  unfold LineCo
  simp at a0 a1 a2 a4 a5 a8 b0 b1 b2 b4 b5 b8 c0 c1 c2 c4 c5 c8 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 q0 gk pj ⊢
  omega

/-- **[P4.h13.reg.c11.c3] Two-cut data [P4.h13.reg.a.d1]** of `T_{T} Γ`: the interference, gluon from the right target leg. -/
theorem twoCutReal_outerRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (outerRightG f))) :
    TwoCutReal (realT0 K R l) k j (9 : Fin 12) (11 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (11 : Fin 12) j) := by
  obtain ⟨c1, c2, c3⟩ : LineCo R (0 : Fin 12) (11 : Fin 12) k j (9 : Fin 12) 1 1 := (lines_outerRight h).2.1
  refine h.twoCutReal (by decide) K l (.inl ?_) (by decide) (by decide) (by decide) c1 (by rw [c2, one_mul])
    (by rw [c3, one_mul])
  simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]

/-- **[P4.h13.reg.c11.c4] The pre-integrand of `T_{T} Γ`**: the interference, gluon from the right target leg. -/
theorem preIntegrandD_outerRight {R : MomentumRouting (outerRightG f)} {k j : Fin (outerRightG f).g.loops}
    (h : LoopRoute R (9 : Fin 12) (11 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none)
    (l : List (UVSub (outerRightG f))) (H : HardSplit (outerRightG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (realT0 K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).1) •
          hardMat (realT0 K R l).factorTerm H η d [0, 2, 9, 4, 6] .metric +
        (photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).2 •
          hardMat (realT0 K R l).factorTerm H η d [0, 2, 9, 4, 6] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  have hg : ∀ e, (realT0 K R l).factorTerm.gnum e = .feynman := by
    intro e
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  refine preIntegrandD_real (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) (by rfl) (by rfl)
    (realT0 K R l) ?_ hpdf rfl (fun _ => rfl) (fun _ => rfl) H η d
    (h1 := 2) (h2 := 9) (h3 := 4) ?_ (by decide) ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl hg)
    (colourSum_real (p := ![3, 6, 10, 0, 7, 9, 1, 4, 11, 5, 2, 8]) (sx := false) (sy := true) f _
      ![0, 2, 0, 0, 1, 1, 2, 1, 0, 1, 0, 0] 4 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
      rfl rfl (by decide) (by
      intro c hc h23 h45 h h8 h11
      have e0 := hc 0 (by decide) (by decide)
      have e1 := hc 1 (by decide) (by decide)
      have e2 := hc 2 (by decide) (by decide)
      have e4 := hc 4 (by decide) (by decide)
      have e5 := hc 5 (by decide) (by decide)
      have e6 := hc 6 (by decide) (by decide)
      have e9 := hc 9 (by decide) (by decide)
      simp at e0 e1 e2 e4 e5 e6 e9
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind))
    (h.leg K l H.loops).1 (h.leg K l H.loops).2
  · simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  · simp (config := {decide := true}) [openChain, pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj,
      Term.base, hList, walkQuark, nextQuark, findField, List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

end DISFact.RegionReal
