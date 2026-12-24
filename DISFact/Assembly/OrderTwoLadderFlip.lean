import DISFact.Assembly.OrderTwoLadderTerm
import DISFact.Assembly.PairParity
import DISFact.Assembly.RouteUVValue
import DISFact.Assembly.RelabelVertexFacts
import DISFact.DimReg.SplitReflect

/-!
# [P4.h11.c1] Relabelling invariance of the region term `T_{T,x,y}` of the ladder

The value of every labelling is an integral over the target leg `p` and the gluon `l` of a function
[P4.h11.c1.d7] of the routing on the representative. Two routings differ by signs of `p` and `l`
([P4.h11.c1.w3]), and the integral is even in both.
-/

namespace DISFact

variable {nf : ℕ}

/-- **[P4.h11.c1.g8]** A cut gluon line with the numerator of the base term is `−g^{μν}` [GE.E23a]. -/
theorem GE.gluonTermsD_cut_base {Γ : CutGraph nf} (t : GE.Term Γ) (H : GE.HardSplit Γ) (η : ℝ)
    {k : GE.Kin nf} {R : GE.MomentumRouting Γ} {h : Fin Γ.g.nH} (hc : GE.Canon.isCut Γ h = true)
    (ha : t.gnum h = (GE.Term.base k R).gnum h)
    (hb : t.gnum (Γ.g.pair h) = (GE.Term.base k R).gnum (Γ.g.pair h)) :
    GE.gluonTermsD t H η h = [(-1, .label, .label)] := by
  unfold GE.gluonTermsD
  dsimp only
  rw [if_pos hc, ha, hb]
  rfl

/-- **[P4.h11.c1.w0]** The region term commutes with a signed loop relabelling. -/
theorem GE.LoopFlip.quarkRegionTerm_term {Γ : CutGraph nf} {R R' : GE.MomentumRouting Γ}
    (L : GE.LoopFlip R R') {t : GE.Term Γ} (ht : t.route = R) {A : Finset (Fin Γ.g.nV)}
    (h : targetLoop (L.term (momProj A t)) = (targetLoop (momProj A t)).map L.e)
    (a b : Fin Γ.g.nH) :
    GE.quarkRegionTerm A a b (L.term t) = L.term (GE.quarkRegionTerm A a b t) := by
  unfold GE.quarkRegionTerm
  rw [L.momProj_term ht, L.onShellHard_term h]
  rfl

namespace OrderTwo

open CutGraph GE CtGraphs MeasureTheory

variable {f : Fin nf} {anti : Bool}

/-- **[P4.h11.c1.g6]** The ladder has one gluon line on one open chain, on the literal graph. -/
theorem ladderLit_oneGluonChain (f : Fin nf) (anti : Bool) :
    OneGluonChain (ladderLit f anti) 0 8 (ladderChain anti) where
  line := ladderLit_oneGluonLine f anti
  target := by intro v; fin_cases v <;> simp (config := {decide := true})
  legs := ⟨0, 1, .refl _, rfl, rfl⟩
  start := by
    cases anti
    · exact ⟨0, by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter, repField]⟩
    · exact ⟨1, by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter, repField,
        FieldKind.dual]⟩
  slots v := by
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · cases anti <;> fin_cases v <;>
        simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual, repField]
  colour σ h := by
    cases anti <;> unfold pairColorFactor <;> fin_cases h <;> simp [FieldKind.dual, repField] <;>
      split_ifs <;> simp_all [eq_comm]
  acyclic := by
    cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual,
        repField]
  verts := by
    cases anti <;> simp (config := {decide := true}) [ChainVerts, findField, hList,
      List.finRange_succ, List.filter, FieldKind.dual, ladderChain, repField]
  sign := by
    cases anti <;> simp (config := {decide := true}) [chainSg, vSg, findField, hList,
      List.finRange_succ, List.filter, FieldKind.dual, ladderChain, repField]
  chain k R hk := ladderLit_openChain f anti _ rfl hk

/-- **[P4.h11.c1.g6]** The ladder has one gluon line on one open chain [R.15a.3.p2.v59w]. -/
theorem ladder_oneGluonChain (f : Fin nf) (anti : Bool) :
    OneGluonChain (ladderRep f anti) (0 : Fin 5) (8 : Fin 12) (ladderChain anti) :=
  ladderLit_oneGluonChain f anti

/-- **[P4.h11.c1.g7]** The projection of the region term is on chain lines, not on the target lines. -/
theorem ladder_pairCuts (f : Fin nf) (anti : Bool) :
    pairOnTargets (Γ := ladderRep f anti) (ladderChain anti) [.quark (6 : Fin 12) (10 : Fin 12)] = false ∧
      (pairCuts (Γ := ladderRep f anti) (ladderChain anti)
        [.quark (6 : Fin 12) (10 : Fin 12)]).isSome = true := by
  refine ⟨by cases anti <;> rfl, ?_⟩
  change (pairCuts (Γ := ladderLit f anti) (ladderChain anti) [.quark 6 10]).isSome = true
  cases anti <;> simp (config := {decide := true}) [ladderChain, pairCuts, pairPos, pairFlow,
    pairPosAt, pairNested, repField, FieldKind.dual, List.idxOf_cons]

/-- **[P4.h11.c1.d6]** The region term on the representative, for a routing `R`. -/
noncomputable abbrev topTerm (K : Kin nf) (R : MomentumRouting (ladderRep f anti)) :
    Term (ladderRep f anti) :=
  quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12) (Term.base K R)

/-- **[P4.h11.c1.w1]** The pre-integrand of the region term is even in the regulated direction. -/
theorem topTerm_neg_dir (K : Kin nf) (hK : K.pdf = none) (R : MomentumRouting (ladderRep f anti))
    (H : HardSplit (ladderRep f anti)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (topTerm K R) H.negDir η d = preIntegrandD (topTerm K R) H η d := by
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
      (10 : Fin 12) (Term.base K R) (e := e)
      fun hh => ?_
    have h3 := ((ladder_mem_hardAttach f anti e).1 hh).1
    rcases he with rfl | rfl
    · exact h3 (by decide : (3 : Fin 5) ∈ ladderTop)
    · exact h3 (by decide : (4 : Fin 5) ∈ ladderTop)
  have hg : ∀ h ∈ innerGluonReps (Γ := ladderRep f anti), ∀ H' : HardSplit (ladderRep f anti),
      gluonTermsD (topTerm K R).factorTerm H' η h = [(-1, .label, .label)] := by
    intro h hh H'
    rw [(ladder_oneGluonLine f anti).inner] at hh
    obtain rfl : h = (8 : Fin 12) := List.mem_singleton.1 hh
    exact GE.gluonTermsD_cut_base (topTerm K R).factorTerm H' η (k := K) (R := R)
      (rfl : Canon.isCut (ladderRep f anti) (8 : Fin 12) = true) (hnk 8 (.inl rfl)) (hnk 11 (.inr rfl))
  have hv : (List.finRange (ladderRep f anti).g.nV).find? (fun v => (ladderRep f anti).g.kind v ==
      .target) = some (0 : Fin 5) := rfl
  rw [preIntegrandD_of_pairProj _ hK (by rw [hpp]; simp),
    preIntegrandD_of_pairProj _ hK (by rw [hpp]; simp)]
  unfold preIntegrandPPD
  rw [hc, hv]
  dsimp only
  rw [hpp, h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact preIntegrandPPN_neg_dir _ H hx η d _ _ (ladder_oneGluonLine f anti).tgt hg

/-- **[P4.h11.c1.w2]** Two routings of the ladder differ by a signed loop relabelling. -/
theorem LadderRoute.exists_flip {R R₂ : MomentumRouting (ladderRep f anti)}
    {k j k₂ j₂ : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) (h₂ : LadderRoute R₂ k₂ j₂) :
    ∃ L : LoopFlip R R₂, L.e k = k₂ ∧ L.e j = j₂ ∧
      L.s k = R.loopCoeff (0 : Fin 12) k * R₂.loopCoeff (0 : Fin 12) k₂ ∧
      L.s j = R.loopCoeff (8 : Fin 12) j * R₂.loopCoeff (8 : Fin 12) j₂ := by
  obtain ⟨e, he, he'⟩ : ∃ e : Equiv.Perm (Fin (ladderRep f anti).g.loops), e k = k₂ ∧ e j = j₂ := by
    by_cases hoo : k = k₂
    · subst hoo
      exact ⟨1, rfl, (h₂.all j).resolve_left h.ne.symm⟩
    · refine ⟨Equiv.swap k k₂, Equiv.swap_apply_left _ _, ?_⟩
      have h1 : k₂ = j := (h.all k₂).resolve_left (Ne.symm hoo)
      have h2 : k = j₂ := (h₂.all k).resolve_left hoo
      rw [← h1, Equiv.swap_apply_right, h2]
  have sq1 : ∀ {a : ℤ}, a = 1 ∨ a = -1 → a * a = 1 := by rintro a (rfl | rfl) <;> norm_num
  have p1 := sq1 h.pk
  have p2 := sq1 h₂.pk
  have g1 := sq1 h.gj
  have g2 := sq1 h₂.gj
  refine ⟨⟨e, fun i => if i = k then R.loopCoeff (0 : Fin 12) k * R₂.loopCoeff (0 : Fin 12) k₂
    else R.loopCoeff (8 : Fin 12) j * R₂.loopCoeff (8 : Fin 12) j₂, ?_, ?_,
    (ladderFrame f anti).qCoeff_eq R R₂ (h₂.q0.trans h.q0.symm) (h₂.q8.trans h.q8.symm)⟩, he, he',
    if_pos rfl, if_neg h.ne.symm⟩
  · intro i
    split_ifs
    · linear_combination (R.loopCoeff (0 : Fin 12) k * R.loopCoeff (0 : Fin 12) k) * p2 + p1
    · linear_combination (R.loopCoeff (8 : Fin 12) j * R.loopCoeff (8 : Fin 12) j) * g2 + g1
  · intro x i
    rcases h.all i with rfl | rfl
    · rw [if_pos rfl, he, ladder_loopCoeff R₂ x, ladder_loopCoeff R x, h₂.gk, h.gk]
      linear_combination -((ladderFrame f anti).α x * R₂.loopCoeff (0 : Fin 12) k₂) * p1
    · rw [if_neg h.ne.symm, he', ladder_loopCoeff R₂ x, ladder_loopCoeff R x, h₂.pj, h.pj]
      linear_combination -((ladderFrame f anti).β x * R₂.loopCoeff (8 : Fin 12) j₂) * g1

/-- **[P4.h11.c1.w2a]** The hard-cut coordinate [RG.11.d12] on the representative. -/
theorem LadderRoute.targetLoop_eq {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) (t : Term (ladderRep f anti))
    (ht : t.route = R) : targetLoop t = some k := by
  subst ht
  unfold targetLoop
  rw [if_neg (by
    rw [ladder_cutReps]
    exact fun h2 => absurd (show (2 : ℕ) = 1 from h2) (by decide))]
  have hT : ∀ e : Fin 12, (ladderRep f anti).g.kind ((ladderRep f anti).g.vtx e) = .target →
      e = 0 ∨ e = 1 := by
    intro e he
    fin_cases e <;> first
      | exact .inl rfl
      | exact .inr rfl
      | cases he
  refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
  · unfold tgtLoop
    rw [List.any_eq_true]
    refine ⟨(0 : Fin 12), List.mem_finRange _, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [bne_iff_ne]
    rcases h.pk with hh | hh <;> rw [hh] <;> decide
  · unfold tgtLoop at hi
    rw [List.any_eq_true] at hi
    obtain ⟨e, -, hx⟩ := hi
    rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hx
    refine (h.all i).resolve_right fun hij => hx.2 ?_
    rcases hT e hx.1 with rfl | rfl
    · rw [hij, h.pj]
    · have := ladder_loopCoeff t.route 1 i
      rw [hij, h.pj] at this
      rw [hij]
      simpa [ladderFrame] using this

/-- **[P4.h11.c1.d6a]** The loop momenta of the pair `(p, l)`. -/
def pairMom (k : Fin (ladderRep f anti).g.loops) (p : LF.Momentum) (lp : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : LoopMomenta (ladderRep f anti) :=
  fun i => if i = k then p else (lp, v)

/-- **[P4.h11.c1.d7]** The integrand of `T_{T,x,y}` in the blob variables `p = (p⁻, p_T)` and the gluon's
`(l⁺, l_T)`, for a routing on the representative. -/
noncomputable def topInt (K : Kin nf) (R : MomentumRouting (ladderRep f anti))
    (k j : Fin (ladderRep f anti).g.loops) (η : ℝ) (ε : ℂ) (p : LF.Momentum) (lp : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * (ladderRep f anti).g.loops))⁻¹ * (2 * Real.pi : ℂ) ^ (2 * ε) *
    (LF.cutFactor (R.loopCoeff (8 : Fin 12) j * lp) : ℂ) *
    (((Real.pi * (if 0 < (factorKin K).q.minus then 1 else 0) / |(factorKin K).q.minus| : ℝ) : ℂ) *
      preIntegrandD (topTerm K R) ⟨Pi.single j 1, twoCutMom k j (R.loopCoeff (0 : Fin 12) k)
        (-R.loopCoeff (8 : Fin 12) j) (R.loopCoeff (8 : Fin 12) j) (factorKin K).q.plus ρ
          (pairMom k p lp v), -ρ ^ 2, true⟩ η (4 - 2 * ε))

/-- **[P4.h11.c1.w3] Change of routing in the integrand:** signs of `p` and of `l`. -/
theorem topInt_flip (K : Kin nf) (hK : K.pdf = none) {R R₂ : MomentumRouting (ladderRep f anti)}
    {k j k₂ j₂ : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) (h₂ : LadderRoute R₂ k₂ j₂) :
    ∃ a s : ℝ, (a = 1 ∨ a = -1) ∧ (s = 1 ∨ s = -1) ∧ ∀ η ε p lp v ρ,
      topInt K R₂ k₂ j₂ η ε p lp v ρ = topInt K R k j η ε (a • p) (s * lp) (s • v) ρ := by
  obtain ⟨L, hk, hj, sk, sj⟩ := h.exists_flip h₂
  have hbase : Term.base K R₂ = L.term (Term.base K R) := by
    simp only [LoopFlip.term, Term.base, L.sub_id]
    rfl
  have hterm : topTerm K R₂ = L.term (topTerm K R) := by
    refine (congrArg (quarkRegionTerm (Γ := ladderRep f anti) ladderTop (6 : Fin 12) (10 : Fin 12))
      hbase).trans (L.quarkRegionTerm_term rfl ?_ _ _)
    rw [h₂.targetLoop_eq _ rfl, h.targetLoop_eq _ rfl, Option.map_some, hk]
  have hsk : (L.s k : ℝ) = 1 ∨ (L.s k : ℝ) = -1 := by
    rw [sk]
    rcases h.pk with a | a <;> rcases h₂.pk with b | b <;> rw [a, b] <;> norm_num
  have hsj : L.s j = 1 ∨ L.s j = -1 := by
    rw [sj]
    rcases h.gj with a | a <;> rcases h₂.gj with b | b <;> rw [a, b] <;> norm_num
  refine ⟨L.s k, L.s j, hsk, by rcases hsj with a | a <;> rw [a] <;> norm_num, ?_⟩
  intro η ε p lp v ρ
  have hG : (R₂.loopCoeff (8 : Fin 12) j₂ : ℝ) = R.loopCoeff (8 : Fin 12) j * L.s j := by
    rw [sj]
    rcases h.gj with a | a <;> rw [a] <;> push_cast <;> ring
  have hP : (R₂.loopCoeff (0 : Fin 12) k₂ : ℝ) = R.loopCoeff (0 : Fin 12) k * L.s k := by
    rw [sk]
    rcases h.pk with a | a <;> rw [a] <;> push_cast <;> ring
  have hmom : L.mom (twoCutMom k₂ j₂ (R₂.loopCoeff (0 : Fin 12) k₂) (-R₂.loopCoeff (8 : Fin 12) j₂)
      (R₂.loopCoeff (8 : Fin 12) j₂) (factorKin K).q.plus ρ (pairMom k₂ p lp v)) =
      twoCutMom k j (R.loopCoeff (0 : Fin 12) k) (-R.loopCoeff (8 : Fin 12) j)
        (R.loopCoeff (8 : Fin 12) j) (factorKin K).q.plus ρ
          (pairMom k ((L.s k : ℝ) • p) (L.s j * lp) ((L.s j : ℝ) • v)) := by
    funext i
    unfold LoopFlip.mom twoCutMom pairMom
    rcases h.all i with rfl | rfl
    · rw [hk]
      simp only [if_pos rfl, if_neg h.ne.symm, if_neg h₂.ne.symm, lcZsmul, Int.cast_neg]
      rw [hG, hP]
      congr 1
      rcases hsk with a | a <;> rcases h.pk with b | b <;> rw [a, b] <;> push_cast <;> ring
    · rw [hj]
      simp only [if_neg h.ne.symm, if_neg h₂.ne.symm, lcZsmul]
      rw [hG]
      have hs2 : (L.s i : ℝ) * L.s i = 1 := L.sq_real i
      congr 1
      rw [smul_smul, mul_assoc (R.loopCoeff (8 : Fin 12) i : ℝ) (L.s i : ℝ) lp]
      linear_combination (R.loopCoeff (8 : Fin 12) i : ℝ) * (LF.onShellMinus
        ((R.loopCoeff (8 : Fin 12) i : ℝ) * (L.s i * lp))
        (((R.loopCoeff (8 : Fin 12) i : ℝ) * (L.s i : ℝ)) • v) +
          ρ ^ 2 / (2 * ((R.loopCoeff (8 : Fin 12) i : ℝ) * (L.s i * lp)))) * hs2
  unfold topInt
  rw [hterm, L.preIntegrandD_term rfl _ hK, hG, mul_assoc (R.loopCoeff (8 : Fin 12) j : ℝ)]
  refine congrArg _ (congrArg _ ?_)
  unfold LoopFlip.split
  dsimp only
  rw [hmom, ← hj]
  rcases hsj with a | a
  · rw [L.dirOf_single a]
  · have hd : L.dirOf (Pi.single (L.e j) 1) = -Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [LoopFlip.dirOf, a]
      · simp [LoopFlip.dirOf, hi]
    rw [hd]
    exact topTerm_neg_dir K hK R ⟨Pi.single j 1, _, -ρ ^ 2, true⟩ rfl η _

/-- **[P4.h11.c1.d8]** The integral of the region term over `p` and `l`. -/
noncomputable def topValue (K : Kin nf) (R : MomentumRouting (ladderRep f anti))
    (k j : Fin (ladderRep f anti).g.loops) (η : ℝ) (ε : ℂ) : ℂ :=
  ∫ p : LF.Momentum, ∫ lp : ℝ, radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
    topInt K R k j η ε p lp v ρ

/-- **[P4.h11.c1.w4] The integral does not depend on the routing.** -/
theorem topValue_eq (K : Kin nf) (hK : K.pdf = none) {R R₂ : MomentumRouting (ladderRep f anti)}
    {k j k₂ j₂ : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) (h₂ : LadderRoute R₂ k₂ j₂)
    (η : ℝ) (ε : ℂ) : topValue K R₂ k₂ j₂ η ε = topValue K R k j η ε := by
  obtain ⟨a, s, ha, hs, hF⟩ := topInt_flip K hK h h₂
  have hD : ∀ F : DRIntegrand 2, radialDimReg.integral (FR.transverseDim ε) 2 (fun v ρ => F (s • v) ρ) =
      radialDimReg.integral (FR.transverseDim ε) 2 F := by
    intro F
    rcases hs with rfl | rfl
    · simp only [one_smul]
    · simp only [neg_smul, one_smul]
      exact congrFun (DR.splitDR_reflect F) _
  have hL : ∀ F : ℝ → ℂ, ∫ lp, F (s * lp) = ∫ lp, F lp := by
    intro F
    rcases hs with rfl | rfl
    · simp only [one_mul]
    · simp only [neg_mul, one_mul]
      exact integral_neg_eq_self F volume
  have hP : ∀ F : LF.Momentum → ℂ, ∫ p, F (a • p) = ∫ p, F p := by
    intro F
    rcases ha with rfl | rfl
    · simp only [one_smul]
    · simp only [neg_smul, one_smul]
      have hm : MeasurePreserving (fun p : LF.Momentum => -p) volume volume :=
        (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
          (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      exact hm.integral_comp (MeasurableEquiv.neg LF.Momentum).measurableEmbedding F
  unfold topValue
  simp only [hF]
  rw [hP fun p => ∫ lp : ℝ, radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
    topInt K R k j η ε p (s * lp) (s • v) ρ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [hL fun lp => radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
    topInt K R k j η ε p lp (s • v) ρ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun lp => ?_)
  exact hD fun v ρ => topInt K R k j η ε p lp v ρ

end OrderTwo

end DISFact
