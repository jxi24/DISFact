import DISFact.Assembly.OrderTwoLadderFlip

/-!
# [P4.h11.c1] The value of `T_{T,x,y}` on every labelling of the ladder

The hard shape, the absence of UV subtractions and of on-shell insertions, and the value as the continued
limit of [P4.h11.c1.d8].
-/

namespace DISFact

variable {nf : ℕ}

namespace OrderTwo

open CutGraph GE MeasureTheory

variable {f : Fin nf} {anti : Bool}
  (σV : Equiv.Perm (Fin (ladderRep f anti).g.nV)) (σH : Equiv.Perm (Fin (ladderRep f anti).g.nH))

/-- **[P4.h11.c1.v1]** The hard loop [GE.E27g] of every labelling is the gluon loop. -/
theorem ladder_hardShape_relabel {R' : MomentumRouting ((ladderRep f anti).relabel σV σH)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R'.unrelabel k j) :
    hardShape R' = .one j (Pi.single j 1) := by
  refine hardShape_of_hardDirs R' _ j ((hardDirs_unrelabel R').trans (ladder_hardShape h))
    (fun i _ => ladder_eikCoord σV σH R' i) ?_
  refine find?_eq_some_of_unique (List.mem_finRange _) ?_ fun i _ hi => ?_
  · rw [ladder_eikCoord σV σH R' j]
    simp
  · by_contra hne
    rw [Bool.and_eq_true, bne_iff_ne] at hi
    exact hi.1 (Pi.single_eq_of_ne hne _)

/-- **[P4.h11.c1.v2]** No UV subtraction on a labelling of the ladder. -/
theorem ladder_uvSubsOf_relabel {R' : MomentumRouting ((ladderRep f anti).relabel σV σH)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R'.unrelabel k j) : uvSubsOf R' = [] := by
  have hfix := (ladder_oneGluonLine f anti).fix
  have hp : ∀ e, ((ladderRep f anti).relabel σV σH).g.pair (σH e) ≠ σH e := fun e hh => by
    rw [relabel_pair] at hh
    exact hfix e (σH.injective hh)
  refine uvSubsOf_eq_nil_of_lines R' fun u => ?_
  rcases h.all u with rfl | rfl
  · refine ⟨σH (0 : Fin 12), ?_, hp _, .inl ?_⟩
    · change R'.unrelabel.loopCoeff (0 : Fin 12) u ≠ 0
      rcases h.pk with hh | hh <;> rw [hh] <;> decide
    · rw [relabel_vtx, relabel_kind]
      rfl
  · refine ⟨σH (8 : Fin 12), ?_, hp _, .inr ?_⟩
    · change R'.unrelabel.loopCoeff (8 : Fin 12) u ≠ 0
      rcases h.gj with hh | hh <;> rw [hh] <;> decide
    · rw [isCut_relabel]
      rfl

/-- **[P4.h11.c1.v3]** The ladder has no on-shell self-energy insertion [GE.E27b]: the uncut quark lines
carry `p − l` without `q`. -/
theorem ladder_onShellInsertion (K : Kin nf) {R : MomentumRouting (ladderRep f anti)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R k j) :
    onShellInsertion (Term.base K R) = false := by
  rw [Bool.eq_false_iff]
  intro H
  unfold onShellInsertion at H
  simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, true_implies] at H
  obtain ⟨e, ⟨⟨⟨c1, c2⟩, c3⟩, -⟩, e', ⟨c5, -⟩, hs⟩ := H
  change Fin 12 at e e'
  have hu : e = 3 ∨ e = 4 ∨ e = 6 ∨ e = 10 := by
    clear hs c5
    fin_cases e <;> first
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr (.inl rfl))
      | exact .inr (.inr (.inr rfl))
      | exact absurd c1 Bool.false_ne_true
      | exact absurd c2 Bool.false_ne_true
      | exact absurd c3 Bool.false_ne_true
  have hc : e' = 2 ∨ e' = 5 ∨ e' = 8 ∨ e' = 11 := by
    clear hs c1 c2 c3 hu
    fin_cases e' <;> first
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr (.inl rfl))
      | exact .inr (.inr (.inr rfl))
      | exact absurd c5 Bool.false_ne_true
  -- the photon momentum
  have key : ∀ y : Fin 12 → ℤ,
      ∑ x ∈ Finset.univ.filter (fun x : Fin 12 => repVtx x = 0), y x = 0 →
      ∑ x ∈ Finset.univ.filter (fun x : Fin 12 => repVtx x = 3), y x = 0 →
      ∑ x ∈ Finset.univ.filter (fun x : Fin 12 => repVtx x = 4), y x = 0 →
      y 0 + y 1 = 0 ∧ y 6 + (y 7 + y 8) = 0 ∧ y 9 + (y 10 + y 11) = 0 := by
    intro y h0 h3 h4
    have s0 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 0) = {0, 1} := by decide
    have s3 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 3) = {6, 7, 8} := by decide
    have s4 : (Finset.univ.filter fun h : Fin 12 => repVtx h = 4) = {9, 10, 11} := by decide
    rw [s0, Finset.sum_pair (by decide)] at h0
    rw [s3, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h3
    rw [s4, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h4
    exact ⟨h0, h3, h4⟩
  obtain ⟨k0, k3, k4⟩ := key R.qCoeff (R.cons_q (0 : Fin 5)) (R.cons_q (3 : Fin 5))
    (R.cons_q (4 : Fin 5))
  have q7 : R.qCoeff (7 : Fin 12) = -R.qCoeff (0 : Fin 12) := R.pair_q (0 : Fin 12)
  have q9 : R.qCoeff (9 : Fin 12) = -R.qCoeff (1 : Fin 12) := R.pair_q (1 : Fin 12)
  have q11 : R.qCoeff (11 : Fin 12) = -R.qCoeff (8 : Fin 12) := R.pair_q (8 : Fin 12)
  have q3 : R.qCoeff (3 : Fin 12) = -R.qCoeff (6 : Fin 12) := R.pair_q (6 : Fin 12)
  have q4 : R.qCoeff (4 : Fin 12) = -R.qCoeff (10 : Fin 12) := R.pair_q (10 : Fin 12)
  have q5 : R.qCoeff (5 : Fin 12) = -R.qCoeff (2 : Fin 12) := R.pair_q (2 : Fin 12)
  have q0 := h.q0
  have q8 := h.q8
  have q2 := h.q2
  have hq : R.qCoeff e = 0 := by
    rcases hu with rfl | rfl | rfl | rfl
    · change R.qCoeff (3 : Fin 12) = 0; omega
    · change R.qCoeff (4 : Fin 12) = 0; omega
    · change R.qCoeff (6 : Fin 12) = 0; omega
    · change R.qCoeff (10 : Fin 12) = 0; omega
  have hck : ∀ x : Fin 12, R.loopCoeff x k =
      (![1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -1, 0] : Fin 12 → ℤ) x * R.loopCoeff (0 : Fin 12) k :=
    fun x => by
      have := ladder_loopCoeff R x k
      rw [h.gk, mul_zero, add_zero] at this
      exact this
  have hpk : R.loopCoeff (0 : Fin 12) k ≠ 0 := by rcases h.pk with hh | hh <;> rw [hh] <;> decide
  have hek : R.loopCoeff e k ≠ 0 := by
    rw [hck]
    refine mul_ne_zero ?_ hpk
    rcases hu with rfl | rfl | rfl | rfl <;> decide
  have hpl : R.loopCoeff ((ladderRep f anti).g.pair e') k = -R.loopCoeff e' k :=
    congrFun (R.pair_loop e') k
  have hpq : R.qCoeff ((ladderRep f anti).g.pair e') = -R.qCoeff e' := R.pair_q e'
  have h1 : (R.loopCoeff e' k = 0) ∨ R.qCoeff e' ≠ 0 := by
    rcases hc with rfl | rfl | rfl | rfl
    · right; change R.qCoeff (2 : Fin 12) ≠ 0; omega
    · right; change R.qCoeff (5 : Fin 12) ≠ 0; omega
    · left; exact h.gk
    · left; rw [hck]; simp
  rcases hs with ⟨hl, hq'⟩ | ⟨hl, hq'⟩
  · have hl := beq_iff_eq.1 (hl k)
    have hq' := beq_iff_eq.1 hq'
    change R.loopCoeff e k = R.loopCoeff e' k at hl
    change R.qCoeff e = R.qCoeff e' at hq'
    rcases h1 with h1 | h1
    · exact hek (hl.trans h1)
    · exact h1 (hq'.symm.trans hq)
  · have hl := beq_iff_eq.1 (hl k)
    have hq' := beq_iff_eq.1 hq'
    change R.loopCoeff e k = R.loopCoeff ((ladderRep f anti).g.pair e') k at hl
    change R.qCoeff e = R.qCoeff ((ladderRep f anti).g.pair e') at hq'
    rw [hpl] at hl
    rw [hpq] at hq'
    rcases h1 with h1 | h1
    · exact hek (by rw [hl, h1, neg_zero])
    · exact h1 (by rw [hq] at hq'; omega)

/-- **[P4.h11.c1.v4]** The pre-integrand of the region term transports to the representative. -/
theorem ladderTerm_preIntegrandD (K : Kin nf) (hK : K.pdf = none)
    (R' : MomentumRouting ((ladderRep f anti).relabel σV σH))
    (dir : Fin (ladderRep f anti).g.loops → ℤ) (L : FullLoop (ladderRep f anti)) (lsq η : ℝ) (d : ℂ) :
    preIntegrandD (ladderTerm σV σH K R') ⟨dir, L, lsq, true⟩ η d =
      preIntegrandD (topTerm K R'.unrelabel) ⟨dir, L, lsq, true⟩ η d := by
  let Q : Fin (ladderRep f anti).g.nH → Fin (ladderRep f anti).g.nH → Prop := fun a b =>
    (pairOnTargets (Γ := ladderRep f anti) (ladderChain anti) [.quark a b] ||
      (pairCuts (Γ := ladderRep f anti) (ladderChain anti) [.quark a b]).isSome) = true
  have hQ : Q (6 : Fin 12) (10 : Fin 12) := by
    obtain ⟨h1, h2⟩ := ladder_pairCuts f anti
    change (_ || _) = true
    rw [h1, h2]
    rfl
  have hP : PairClass Q (0 : Fin 5) (8 : Fin 12) (ladderTerm σV σH K R').unrelabel := by
    rw [ladderTerm_unrelabel]
    exact (PairClass.base Q (0 : Fin 5) (8 : Fin 12) K R'.unrelabel []).approx
      (by decide : (0 : Fin 5) ∈ ladderTop) (ladder_gluon_not_mem_hardAttach f anti) hQ
  have h := hP.preIntegrandD (ladder_oneGluonChain f anti) (fun _ _ h => h) hK
    ⟨dir, L, lsq, true⟩ rfl η d
  rw [ladderTerm_unrelabel] at h
  exact h

/-- **[P4.h11.c1.v5]** The hard loop's value [GE.E29n] of the region term. -/
theorem ladderTerm_hardValueOne {th : QCDTheory} {f : Fin th.nf} {anti : Bool}
    (σV : Equiv.Perm (Fin (ladderRep f anti).g.nV)) (σH : Equiv.Perm (Fin (ladderRep f anti).g.nH))
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ)
    {R' : MomentumRouting ((ladderRep f anti).relabel σV σH)}
    {k j : Fin (ladderRep f anti).g.loops} (h : LadderRoute R'.unrelabel k j)
    (b : {i : Fin (ladderRep f anti).g.loops // i ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) :
    hardValueOne radialDimReg (ladderTerm σV σH (disKin th ct T i x Q μ) R') j (Pi.single j 1) b η ε =
      ∫ lp : ℝ, radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
        topInt (disKin th ct T i x Q μ) R'.unrelabel k j η ε (b ⟨k, h.ne⟩) lp v ρ := by
  have hq := (factorKin_disKin_q_projectorP ct T i x Q μ).1
  have hT := ladderTerm_twoCut σV σH (disKin th ct T i x Q μ) (by rw [hq]) h
  have hkin : (ladderTerm σV σH (disKin th ct T i x Q μ) R').factorTerm.kin.q =
      (factorKin (disKin th ct T i x Q μ)).q := rfl
  have hw : ∀ lp v, withHard (Γ := (ladderRep f anti).relabel σV σH) j b lp v =
      pairMom k (b ⟨k, h.ne⟩) lp v := by
    intro lp v
    funext i
    unfold withHard pairMom
    rcases h.all i with rfl | rfl
    · rw [dif_neg h.ne, if_pos rfl]
    · rw [dif_pos rfl, if_neg h.ne.symm]
  unfold hardValueOne
  rw [pinPlus_dis _ rfl, hT.hard]
  dsimp only
  refine congrArg _ (funext fun lp => congrArg _ (funext fun v => funext fun ρ => ?_))
  rw [hT.termEvalDBlobAt_eq, hw, hkin, ladderTerm_preIntegrandD σV σH _ rfl]
  unfold topInt
  have hj : pairMom k (b ⟨k, h.ne⟩) lp v j = (lp, v) := if_neg h.ne.symm
  rw [hj]
  rfl

/-- **[P4.h11.c1.v6] The value of `T_{T,x,y}` on a labelling of the ladder** as a continued limit of
[P4.h11.c1.d8]. -/
theorem evalD_ladder_relabel {th : QCDTheory} {f : Fin th.nf} {anti : Bool}
    (σV : Equiv.Perm (Fin (ladderRep f anti).g.nV)) (σH : Equiv.Perm (Fin (ladderRep f anti).g.nH))
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) :
    ∃ (R : MomentumRouting (ladderRep f anti)) (k j : Fin (ladderRep f anti).g.loops),
      LadderRoute R k j ∧ ∀ ε : ℂ,
      evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (ladderRep f anti).relabel σV σH)
          ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σV.toEmbedding))
        (disExpr th ct T ((ladderRep f anti).relabel σV σH) i x Q μ)) ε =
      ctCoeff (Term.base (disKin th ct T i x Q μ) R) ε *
        FR.couplingFactor μ ε ((ladderRep f anti).g.gPower - 2 * ctOrderSum (Γ := ladderRep f anti)) *
        DR.limCont (topValue (disKin th ct T i x Q μ) R k j) ε := by
  have hD : (ladderRep f anti).IsDIS :=
    ((Set.Finite.mem_toFinset _).mp (OrderTwoShape.ladder.graph_mem_disGraphs f f anti)).1
  obtain ⟨R', hR⟩ := CtGraphs.exists_routing_relabel hD.wf (Nat.succ_pos 4 : 0 < 5)
    (by
      have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
        rw [Fin.sum_univ_five]; exact h
      exact key (qSource (ladderRep f anti)) rfl)
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, h⟩ := exists_ladderRoute σV σH hR
  refine ⟨R'.unrelabel, k, j, h, fun ε => ?_⟩
  have hL : quarkAttach ((ladderRep f anti).relabel σV σH)
      ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σV.toEmbedding) true =
        {σH (6 : Fin 12)} := by
    rw [quarkAttach_relabel]
    erw [ladder_quarkAttach f anti true, Finset.map_singleton]
    rfl
  have hR' : quarkAttach ((ladderRep f anti).relabel σV σH)
      ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σV.toEmbedding) false =
        {σH (10 : Fin 12)} := by
    rw [quarkAttach_relabel]
    erw [ladder_quarkAttach f anti false, Finset.map_singleton]
    rfl
  refine (evalD_approx_disExpr_of_one radialDimReg ct T i x Q μ hR
    (ladder_hardShape_relabel σV σH h) (ladder_uvSubsOf_relabel σV σH h) _ (σH (6 : Fin 12))
    (σH (10 : Fin 12)) (by rw [hL, Finset.toList_singleton]) (by rw [hR', Finset.toList_singleton])
    (by rw [onShellInsertion_unrelabel]; exact ladder_onShellInsertion _ h) ε).trans ?_
  rw [ctCoeff_relabel (ladderRep f anti) σV σH (Term.base (disKin th ct T i x Q μ) R')
    (Term.base (disKin th ct T i x Q μ) R'.unrelabel) rfl, couplingFactor_relabel]
  refine congrArg _ (congrArg (fun F => DR.limCont F ε) (funext fun η => funext fun ε' => ?_))
  rw [pinMeasure_of_none _ fun i => pinPlus_dis _ rfl _]
  have hF : ∀ b : {i : Fin (ladderRep f anti).g.loops // i ≠ j} → LF.Momentum,
      hardValueOne radialDimReg (ladderTerm σV σH (disKin th ct T i x Q μ) R') j (Pi.single j 1) b
        η ε' = _ := fun b => ladderTerm_hardValueOne σV σH ct T i x Q μ h b η ε'
  refine (integral_congr_ae (Filter.Eventually.of_forall hF)).trans ?_
  letI : Unique {i : Fin (ladderRep f anti).g.loops // i ≠ j} :=
    ⟨⟨⟨k, h.ne⟩⟩, fun i => Subtype.ext ((h.all i.1).resolve_right i.2)⟩
  exact (volume_preserving_funUnique {i : Fin (ladderRep f anti).g.loops // i ≠ j}
    LF.Momentum).integral_comp' fun p : LF.Momentum =>
      ∫ lp : ℝ, radialDimReg.integral (FR.transverseDim ε') 2 fun v ρ =>
        topInt (disKin th ct T i x Q μ) R'.unrelabel k j η ε' p lp v ρ

/-- **[P4.h11.c1.v7]** Two labellings of the ladder have the same value of `T_{T,x,y}`, at every `ε`. -/
theorem evalD_ladder_relabel_eq {th : QCDTheory} {f : Fin th.nf} {anti : Bool}
    (σ τ : Equiv.Perm (Fin (ladderRep f anti).g.nV) × Equiv.Perm (Fin (ladderRep f anti).g.nH))
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ) :
    evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (ladderRep f anti).relabel σ.1 σ.2)
          ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σ.1.toEmbedding))
        (disExpr th ct T ((ladderRep f anti).relabel σ.1 σ.2) i x Q μ)) ε =
      evalD radialDimReg (Finsupp.linearCombination ℂ
        (approxTerm (Γ := (ladderRep f anti).relabel τ.1 τ.2)
          ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map τ.1.toEmbedding))
        (disExpr th ct T ((ladderRep f anti).relabel τ.1 τ.2) i x Q μ)) ε := by
  obtain ⟨R, k, j, h, h1⟩ := evalD_ladder_relabel σ.1 σ.2 ct T i x Q μ
  obtain ⟨R₂, k₂, j₂, h₂, h3⟩ := evalD_ladder_relabel τ.1 τ.2 ct T i x Q μ
  rw [h1, h3]
  have e : topValue (disKin th ct T i x Q μ) R₂ k₂ j₂ = topValue (disKin th ct T i x Q μ) R k j :=
    funext fun η => funext fun ε' => topValue_eq _ rfl h h₂ η ε'
  rw [e]
  rfl

/-- **[P4.h11.c1.v8]** A graph with the skeleton of the ladder is a labelling of the representative, and its
region `{T, x, y}` is the image. -/
theorem ladder_labelling {Γ : CutGraph nf} (hwf : Γ.g.WellFormed) {V : Fin 5 → Fin Γ.g.nV}
    (H : HasSkel Γ V (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next anti)
      OrderTwoShape.ladder.joined
      ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2]) :
    ∃ σ : Equiv.Perm (Fin (ladderRep f anti).g.nV) × Equiv.Perm (Fin (ladderRep f anti).g.nH),
      ∃ hΓ : (ladderRep f anti).relabel σ.1 σ.2 = Γ, skelSet V (true, true) =
        hΓ ▸ ((ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σ.1.toEmbedding) := by
  have hm := mem_labellings_of_hasSkel (OrderTwoShape.ladder.graph_spec f f anti).1 hwf
    (ladderRep_hasSkel (f := f) (anti := anti)) H
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hm
  refine ⟨σ, rfl, ?_⟩
  obtain ⟨-, -, -, hV⟩ := H.shape_unique hwf
    ((ladderRep_hasSkel (f := f) (anti := anti)).map (CutGraph.relabelIso _ σ.1 σ.2))
  change _ = (ladderTop : Finset (Fin (ladderRep f anti).g.nV)).map σ.1.toEmbedding
  ext v
  obtain ⟨i, rfl⟩ := H.bij.surjective v
  rw [mem_skelSet H.bij.injective, hV]
  change _ ↔ σ.1 i ∈ _
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  change _ ↔ i ∈ ladderTop
  revert i
  decide

end OrderTwo

end DISFact
