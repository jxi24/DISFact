import DISFact.Assembly.NonVacuityLadderTrace
import DISFact.Assembly.NonVacuityStruckForm

/-!
# [P5.V.1.L2] The pre-integrand of the exact ladder cut

Representative labelling, any routing of the class. The uncut lines carry `r = k - l`, the cut quark line `r + q`. The target
enters through its density at `k`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval

variable {nf : ℕ} {f : Fin nf}

/-- **[P5.V.1.L2.b1]** The target legs of the exact term. -/
theorem leg_exact_ladder {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (l : List (UVSub (ladderG f))) (L : FullLoop (ladderG f)) :
    (exactT K R l).vertexMom (0 : Fin 12) L = ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ ∧
      (exactT K R l).vertexMom (1 : Fin 12) L = lcNeg ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus,
        R.loopCoeff (0 : Fin 12) k * (L k).minus, (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  have q1 : R.qCoeff (1 : Fin 12) = 0 := by
    have := (flow_q f R).v0
    have := h.q0
    omega
  have hv : ∀ e, (exactT K R l).vertexMom e L = lineMomentum R K.q e L := fun e => by
    unfold Term.vertexMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply])
  constructor
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.pj, h.q0]; simp
  · rw [hv, lineMomentum_two _ _ _ h.ne h.all, h.one, h.one, h.pj, q1]; simp [lcNeg]

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L2.b2]** The pre-integrand of the exact ladder cut in terms of the matrices of the hard line. -/
theorem preIntegrandD_exact_ladder {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (ladderG f))) (H : HardSplit (ladderG f)) (η : ℝ) (d : ℂ) :
    preIntegrandD (exactT K R l) H η d = 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) *
      (Matrix.trace (((-(photonSplit d K.projectorP K.q K.Q K.i).1) • hardMat (exactT K R l) H η d [0, 6, 2, 4, 9] .metric +
        (photonSplit d K.projectorP K.q K.Q K.i).2 • hardMat (exactT K R l) H η d [0, 6, 2, 4, 9] .momenta) *
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        (4 / 3 * K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (H.loops k).plus,
          R.loopCoeff (0 : Fin 12) k * (H.loops k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (H.loops k).perp⟩)) := by
  refine preIntegrandD_exact (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) (by rfl) (by rfl)
    (exactT K R l) (factorTerm_exactT K R l) hT hpdf rfl (fun _ => rfl) H η d
    (h1 := 6) (h2 := 2) (h3 := 4) ?_ ?_ ?_ ?_ (gluonTermsD_cut _ H η (h := (8 : Fin 12)) rfl (fun _ => rfl))
    (colourSum_real (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) f _
      ![0, 2, 1, 1, 1, 1, 1, 0, 0, 2, 1, 0] 2 (by decide) (by decide) rfl rfl rfl rfl rfl (by decide)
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
    (leg_exact_ladder h K l H.loops).1 (leg_exact_ladder h K l H.loops).2
  · simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
      List.finRange_succ, List.find?, List.filter, hpdf]
  · simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
  · simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  · refine closedFermionLoops_of_uncut (a := false) rfl ?_
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]

/-- **[P5.V.1.L2.b3]** The coefficients of the two uncut lines agree, and those of all quark lines on the gluon loop. -/
theorem ladder_lines {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) :
    (∀ i, R.loopCoeff (4 : Fin 12) i = R.loopCoeff (6 : Fin 12) i) ∧ R.qCoeff (4 : Fin 12) = R.qCoeff (6 : Fin 12) ∧
      R.qCoeff (2 : Fin 12) = R.qCoeff (6 : Fin 12) + 1 ∧ (∀ i, R.loopCoeff (2 : Fin 12) i = R.loopCoeff (6 : Fin 12) i) ∧
      R.loopCoeff (6 : Fin 12) j = -R.loopCoeff (8 : Fin 12) j ∧
      R.loopCoeff (6 : Fin 12) k = R.loopCoeff (0 : Fin 12) k ∧ R.qCoeff (6 : Fin 12) = -R.qCoeff (8 : Fin 12) := by
  have F : ∀ i, R.loopCoeff (4 : Fin 12) i = R.loopCoeff (6 : Fin 12) i ∧ R.loopCoeff (2 : Fin 12) i = R.loopCoeff (6 : Fin 12) i ∧
      R.loopCoeff (6 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i := by
    intro i
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R i
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p4 := pr 4
    have p8 := pr 8
    simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4 ⊢
    omega
  obtain ⟨q1, q2, q3⟩ : R.qCoeff (4 : Fin 12) = R.qCoeff (6 : Fin 12) ∧ R.qCoeff (2 : Fin 12) = R.qCoeff (6 : Fin 12) + 1 ∧
      R.qCoeff (6 : Fin 12) = -R.qCoeff (8 : Fin 12) := by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have q0 := h.q0
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p4 := pr 4
    have p8 := pr 8
    simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4 q0 ⊢
    omega
  refine ⟨fun i => (F i).1, q1, q2, fun i => (F i).2.1, ?_, ?_, q3⟩
  · rw [(F j).2.2, h.pj]; ring
  · rw [(F k).2.2, h.gk]; ring

/-- **[P5.V.1.L2.b4]** The algebra of the two photon modes. -/
theorem ladder_pre_algebra (M₁ M₂ N : Matrix (Fin 4) (Fin 4) ℂ) {c₀ c₁ A B e F ε dn n₁ n₂ : ℂ}
    (T1 : Matrix.trace (M₁ * N) = -(e / F) * (2 * (2 - (4 - 2 * ε)) ^ 2 * n₁))
    (T2 : Matrix.trace (M₂ * N) = -(e / F) * (2 * (2 - (4 - 2 * ε)) * n₂)) :
    c₀ * c₁ * (Matrix.trace ((-A • M₁ + B • M₂) * N) * (4 / 3 * dn)) =
      c₀ * c₁ * e * (8 * (1 - ε)) * (4 / 3) / F * (A * (1 - ε) * n₁ + B / 2 * n₂) * dn := by
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, T1, T2]
  simp only [smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.L2.b] The pre-integrand of the exact ladder cut**, representative labelling, at `ε ≠ 0`. With
`r` on the uncut lines, `c` on the cut quark line, `X = r² - ρ²` and `D = r·c - ρ²` it is
`C(ε)/(X² + η²) (A (1-ε) N₁ + B/2 N₂)` times the target density at `k`. The numerators are [P5.V.1.L2.d2], [P5.V.1.L2.d3];
`A` and `B` are the weights of the photon modes. `r² - ρ²` never vanishes for a spacelike `k`, so `η → 0` is regular. -/
theorem ladder_pre {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) (8 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (hT : GammaTarget K.T f)
    (l : List (UVSub (ladderG f))) (L : FullLoop (ladderG f)) (ρ η : ℝ) {ε : ℂ} (hε : ε ≠ 0) {r c : LC} {X D : ℝ}
    (hr : lineMomentum R K.q (6 : Fin 12) L = r) (hc : lineMomentum R K.q (2 : Fin 12) L = c)
    (hX : X = LC.dot r r - ρ ^ 2) (hD : D = LC.dot r c - ρ ^ 2) :
    preIntegrandD (exactT K R l) ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      struckC (K.charge f) ε / ((X ^ 2 + η ^ 2 : ℝ) : ℂ) *
        ((photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 * (1 - ε) * (ladN1 X D r c : ℂ) +
          (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 / 2 * (ladN2 X D K.projectorP r c : ℂ)) *
        K.T.treeQuarkDensity f ⟨R.loopCoeff (0 : Fin 12) k * (L k).plus, R.loopCoeff (0 : Fin 12) k * (L k).minus,
          (R.loopCoeff (0 : Fin 12) k : ℝ) • (L k).perp⟩ := by
  obtain ⟨a1, a2, -, a4, a5, -, -⟩ := ladder_lines h
  set H : HardSplit (ladderG f) := ⟨Pi.single j 1, L, -ρ ^ 2, true⟩ with hH
  have hprop : ∀ e, (exactT K R l).propMom e H.loops = lineMomentum R K.q e L := fun e => by
    unfold Term.propMom
    exact congrArg _ (funext fun i => by simp only [Term.base, MomSub.id_apply]; rfl)
  have hlc : ∀ e, ltCoeff (exactT K R l) (Pi.single j 1) e = (R.loopCoeff e j : ℂ) := fun e => by
    rw [ltCoeff_eq_sum _ _ _ rfl, Fintype.sum_eq_add k j h.ne (fun i hi => ((h.all i).elim hi.1 hi.2).elim)]
    simp [h.ne, Term.base]
  have h4 : lineMomentum R K.q (4 : Fin 12) L = r := by
    rw [← hr, lineMomentum_two _ _ _ h.ne h.all, lineMomentum_two _ _ _ h.ne h.all, a1, a1, a2]
  have hσ : (R.loopCoeff (6 : Fin 12) j : ℂ) * (R.loopCoeff (6 : Fin 12) j : ℂ) = 1 := by
    rw [a5]
    rcases h.gj with e | e <;> rw [e] <;> norm_num
  have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
    intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
  obtain ⟨T1, T2⟩ := trace_ladder_exact (exactT K R l) (fun _ => rfl) (fun _ => rfl) H rfl η hd (X := X) hσ
    ((hprop 6).trans hr) ((hprop 2).trans hc) ((hprop 4).trans h4) (hlc 6) ((hlc 2).trans (by rw [a4]))
    ((hlc 4).trans (by rw [a1])) (hX.trans (by rw [hH]; ring)) (P := K.projectorP) rfl
  have hD' : LC.dot r c + H.lsq = D := by rw [hD, hH]; ring
  rw [hD'] at T1 T2
  refine (preIntegrandD_exact_ladder h K hpdf hT l H η (4 - 2 * ε)).trans ?_
  exact ladder_pre_algebra _ _ _ T1 T2

end DISFact.NonVac
