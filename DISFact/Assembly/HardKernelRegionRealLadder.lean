import DISFact.Assembly.HardKernelRegionRealPre
import DISFact.Assembly.HardKernelRealNum

/-!
# [P4.h13.reg.c4] The region term `T_{T} Γ` of the rung `ladderG`: two-cut data and pre-integrand

Representative labelling. The routing is any `LoopRoute` [P4.h13.reg.c3.d1] for the cut quark line `2`.
-/

namespace DISFact.RegionReal

open Complex MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ} {f : Fin nf}

/-- **[P4.h13.reg.c4.a] Two-cut data [P4.h13.reg.a.d1]** of `T_{T} Γ` for the rung. -/
theorem twoCutReal_ladder {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (ladderG f))) :
    TwoCutReal (realT0 K R l) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k)
      (R.loopCoeff (8 : Fin 12) j) := by
  have r8 := (route_ladder R).eq (8 : Fin 12)
  simp only [show (![(1, 0), (-1, 0), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) 8 = (1, -1) from rfl] at r8
  have rk := r8 k
  have rj := r8 j
  have gk := h.gk
  have pj := h.pj
  refine h.twoCutReal (by decide) K l (.inl ?_) (by decide) (by decide) (by decide) (by omega) (by omega) ?_
  · first
      | rfl
      | decide
      | simp (config := {decide := true}) [cutReps, Canon.isCut, Canon.canonHalf, List.finRange_succ]
      | simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]
  · obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have q0 := h.q0
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p4 := pr 4
    have p8 := pr 8
    simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4 q0 ⊢
    omega

/-- **[P4.h13.reg.c4.b] The pre-integrand of `T_{T} Γ`** for the rung: `C_F`, the density of the target at the full
target momentum, and the projected trace of the hard line. -/
theorem preIntegrandD_ladder {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (l : List (UVSub (ladderG f)))
    (H : HardSplit (ladderG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (realT0 K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).1) •
          hardMat (realT0 K R l).factorTerm H η d [0, 6, 2, 4, 9] .metric +
        (photonSplit d (factorKin K).projectorP (factorKin K).q (factorKin K).Q (factorKin K).i).2 •
          hardMat (realT0 K R l).factorTerm H η d [0, 6, 2, 4, 9] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  have hg : ∀ e, (realT0 K R l).factorTerm.gnum e = .feynman := by
    intro e
    fin_cases e <;> simp (config := {decide := true}) [Term.factorTerm, pairRegionTerm, addPair, kGluonsExcept,
      hardAttach, onShellHard, momProj, Term.base]
  refine preIntegrandD_real (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) (by rfl) (by rfl) (realT0 K R l) ?_ hpdf rfl (fun _ => rfl) (fun _ => rfl) H η d
    (h1 := 6) (h2 := 2) (h3 := 4) ?_ (by decide) ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl hg)
    (colourSum_real (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) f _ ![0, 2, 1, 1, 1, 1, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
