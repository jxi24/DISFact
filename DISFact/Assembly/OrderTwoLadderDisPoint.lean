import DISFact.Assembly.OrderTwoLadderDis

/-!
# [P4.h11.c3.f] The integrand of the DIS ladder at a point: hard factor times the PDF ladder

With the momenta of `OrderTwoLadderDis` the pre-integrand of the region term `{T, x, y}` is the Born trace of
the struck line times the index sum of the PDF ladder.
-/

namespace DISFact

namespace OrderTwo

open CutGraph _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h11.c3.f.h32]** The pre-integrand [GE.E26e] of a term with one cut gluon and one projected pair of
lines, from its two pieces. -/
theorem preIntegrandPPN_two {Γ : CutGraph nf} (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    {hs : List (Fin Γ.g.nH)} (vT : Fin Γ.g.nV) {cs : List (ℕ × ℕ)} {h0 hk r : Fin Γ.g.nH}
    (hcs : pairCuts hs t.pairProj = some cs) (hh : hs.head? = some h0) (hl : hs.getLast? = some hk)
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = [])
    (hg : gluonTermsD t.factorTerm H η r = [(-1, .label, .label)]) (hf : closedFermionLoops (Γ := Γ) = 0)
    {hard rung : PhotonMode → List (Chain.FTerm (Fin 4 → ℂ))}
    (hp : ∀ pm, pairPieceLines t.factorTerm H η pm hs cs [(r, (-1, .label, .label))] = [hard pm, rung pm])
    (h1 : ∀ pm, labelsPaired (hard pm) = true) (h2 : ∀ pm, labelsPaired (rung pm) = true)
    {A : PhotonMode → Matrix (Fin 4) (Fin 4) ℂ} {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : ∀ pm, flatMatD H d (hard pm) = A pm) (hB : ∀ pm, flatMatD H d (rung pm) = B) :
    preIntegrandPPN t H η d hs vT =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * (targetFactor t σ H.loops vT *
            (Matrix.trace (((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
                t.factorTerm.kin.i).1) • A .metric + (photonSplit d t.factorTerm.kin.projectorP
                t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 • A .momenta) *
                ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
              (-1 * B (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1) (spin4 (Γ.g.field h0) (σ h0).1)))) := by
  have htr : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (∑ u : Fin 4, ∑ v : Fin 4, M u v *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)) v u) =
        Matrix.trace (M * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) := fun M => rfl
  unfold preIntegrandPPN
  rw [hcs, hh, hl]
  dsimp only
  rw [hi, ht, hf, pow_zero, mul_one, List.map_cons, List.map_nil, hg]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  have hsec : (([[(-1, .label, .label)].map fun x => (r, x)] : List (List (Fin Γ.g.nH × _))).sections).map
      (fun ch => ch ++ [].map (tgtGluonEntry fun h => spin4 (Γ.g.field h) (σ h).1)) =
        [[(r, ((-1 : ℂ), .label, .label))]] := by
    simp [List.sections]
  rw [hsec]
  simp only [List.all_cons, List.all_nil, Bool.and_true, hp, h1, h2, ↓reduceIte, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, pairNestAmpD, List.reverse_cons, List.reverse_nil,
    List.nil_append, hA, hB, htr, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

variable {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c3.f.h33]** The ladder has no closed quark loop. -/
theorem ladder_fermionLoops (f : Fin nf) (anti : Bool) : closedFermionLoops (Γ := ladderLit f anti) = 0 := by
  have h1 : noSideStep (ladderLit f anti) anti = true := by
    cases anti <;> simp (config := {decide := true}) [noSideStep, List.finRange_succ, repField, FieldKind.dual,
      isPdfOp]
  exact closedFermionLoops_eq_zero_of_oneWay (ladder_oneGluonChain f anti).acyclic h1

/-- **[P4.h11.c3.f.h34] The integrand of the DIS ladder at a point:** the Born trace of the struck line
times the index sum of the PDF ladder. -/
theorem dis_point (K : Kin nf) (hK : K.pdf = none) {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) {X qm : ℝ}
    (hq : (factorKin K).q = ⟨-X, qm, 0⟩) (u : Term (pdfLit f anti)) (ρ : ℝ) (p : LF.Momentum) (lp : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) {d : ℂ} (hd : d ≠ 4) :
    preIntegrandD (topTerm K R) ⟨Pi.single j 1, disMom R k j X ρ p lp v, -ρ ^ 2, true⟩ η d =
      1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        ∑ τ ∈ Finset.univ.filter (fun τ : Assign (pdfLit f anti) => tgtSpinOnly τ),
          colorFactorD u τ * (ladAmp K.T f anti τ (disLeg R k j X p lp).1
              (disMinus R k j X ρ p lp v + pdfGluonMinus X (disLeg R k j X p lp) (disPerp R k j p v) ρ,
                (disLeg R k j X p lp).2) *
            (Matrix.trace (((-(photonSplit d (factorKin K).projectorP (factorKin K).q K.Q K.i).1) •
                ((K.charge f : ℂ) ^ 2 • photonChainMat d (cvec (factorKin K).projectorP) (cvec ⟨0, qm, 0⟩) .metric) +
                (photonSplit d (factorKin K).projectorP (factorKin K).q K.Q K.i).2 •
                ((K.charge f : ℂ) ^ 2 • photonChainMat d (cvec (factorKin K).projectorP) (cvec ⟨0, qm, 0⟩) .momenta)) *
                ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
              (-1 * ((1 * (8 * Real.pi ^ 2 * (2 - d)) *
                ((((2 * X * disMinus R k j X ρ p lp v - ‖disPerp R k j p v‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ) + Complex.I * η) *
                  (((2 * X * disMinus R k j X ρ p lp v - ‖disPerp R k j p v‖ ^ 2 - ρ ^ 2 : ℝ) : ℂ) -
                    Complex.I * η))⁻¹) • ladNum X (disPerp R k j p v) ρ) (ladRow f anti τ) (ladCol f anti τ)))) := by
  set H : HardSplit (ladderRep f anti) := ⟨Pi.single j 1, disMom R k j X ρ p lp v, -ρ ^ 2, true⟩ with hH
  obtain ⟨h1, h2⟩ := ladder_pairCuts f anti
  have hpp : (topTerm K R).pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] := rfl
  have ho : openChain { topTerm K R with pairProj := [] } = some (ladderChain anti) :=
    ladder_openChain f anti _ rfl hK
  have hc : pairChain (topTerm K R) = some (ladderChain anti) := by
    unfold pairChain
    rw [ho, hpp]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [h1, h2]
    rfl
  have hnk : ∀ e : Fin 12, e = 8 ∨ e = 11 → (topTerm K R).factorTerm.gnum e = (Term.base K R).gnum e := by
    intro e he
    refine quarkRegionTerm_gnum_of_not (Γ := ladderRep f anti) (A := ladderTop) (6 : Fin 12)
      (10 : Fin 12) (Term.base K R) (e := e) fun hh => ?_
    have h3 := ((ladder_mem_hardAttach f anti e).1 hh).1
    rcases he with rfl | rfl
    · exact h3 (by decide : (3 : Fin 5) ∈ ladderTop)
    · exact h3 (by decide : (4 : Fin 5) ∈ ladderTop)
  have hg : gluonTermsD (topTerm K R).factorTerm H η (8 : Fin 12) = [(-1, .label, .label)] :=
    GE.gluonTermsD_cut_base (topTerm K R).factorTerm H η (k := K) (R := R)
      (rfl : Canon.isCut (ladderRep f anti) (8 : Fin 12) = true) (hnk 8 (.inl rfl)) (hnk 11 (.inr rfl))
  have hv : (List.finRange (ladderRep f anti).g.nV).find? (fun v => (ladderRep f anti).g.kind v ==
      .target) = some (0 : Fin 5) := rfl
  have hR := dis_rungData K h X ρ p lp v (-ρ ^ 2)
  have hm2 : ∀ L, (topTerm K R).factorTerm.propMom (2 : Fin 12) L = _ := fun L => h.hardMom K (factorKin K).q L
  have hz : ltCoeff (topTerm K R).factorTerm H.dir (2 : Fin 12) = 0 := by
    unfold ltCoeff
    dsimp only
    rw [hm2, hm2]
    simp
  have hq2 : (topTerm K R).factorTerm.propMom (2 : Fin 12) H.loops = ⟨0, qm, 0⟩ := dis_hardMom h K hq ρ p lp v
  have hpc := fun pm => ladder_pieces (topTerm K R).factorTerm H (fun _ => rfl) (fun _ => rfl) pm hR
    (ρ := ρ) rfl η rfl hz
  have hone : ∀ x : List (Chain.FTerm (Fin 4 → ℂ)), fsmul 1 x = x := fun x => by simp [fsmul]
  rw [preIntegrandD_of_pairProj _ hK (by rw [hpp]; simp)]
  unfold preIntegrandPPD
  rw [hc, hv]
  dsimp only
  rw [hpp, h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine (preIntegrandPPN_two (topTerm K R) H η d (0 : Fin 5) (h0 := (pdfEnds anti).1.1)
    (hk := (pdfEnds anti).2.2) (ladder_pairCuts_eq f anti) (by cases anti <;> rfl) (by cases anti <;> rfl)
    (ladder_oneGluonLine f anti).inner (ladder_oneGluonLine f anti).tgt hg (ladder_fermionLoops f anti) hpc
    (fun pm => by cases pm <;> simp [labelsPaired, fmul])
    (fun pm => by simp [labelsPaired, fmul, fsmul, gPlusLine])
    (fun pm => flatMatD_hard H d (K.charge f) _ _ anti 12 pm)
    (fun pm => (congrArg (flatMatD H d) (hone _).symm).trans
      (flatMatD_rungLine H rfl hd 1 8 X _ _ ρ η rfl anti hR.hσ hR.hc))).trans ?_
  refine congrArg _ ((sum_ladder_assign f anti (topTerm K R).factorTerm u _).trans ?_)
  refine Finset.sum_congr rfl fun τ _ => congrArg (colorFactorD u τ * ·) ?_
  obtain ⟨q0, q1, -⟩ := ladder_q_zero h
  have hT := targetFactor_ladder (topTerm K R) rfl H.loops τ (p := (disLeg R k j X p lp).1)
    (y := (disMinus R k j X ρ p lp v + pdfGluonMinus X (disLeg R k j X p lp) (disPerp R k j p v) ρ,
      (disLeg R k j X p lp).2))
    ((dis_vertexMom K R _ (.inl rfl)).trans ((dis_lineMom h _ X ρ p lp v q0).trans
      (by refine lc_ext' ?_ ?_ ?_ <;> simp [ladderFrame])))
    ((congrArg lcNeg ((dis_vertexMom K R _ (.inr rfl)).trans (dis_lineMom h _ X ρ p lp v q1))).trans
      (by refine lc_ext' ?_ ?_ ?_ <;> simp [ladderFrame, lcNeg] <;> ring))
  refine congrArg₂ (· * ·) hT ?_
  rw [hq2]
  cases anti <;> rfl

end OrderTwo

end DISFact
