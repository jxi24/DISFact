import DISFact.Assembly.OrderTwoAntiRegion

/-!
# [P4.h13.anti.l] The reversed rung

The chain, the pair cuts, the colour and target sums and the zero terms of the rung [P4.h13.g1] with the quark line reversed.
-/

namespace DISFact.RegionReal

open Complex Chain MeasureTheory Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs
  _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal

variable {nf : ℕ}

/-! ### Lines -/

section Lines

variable {Γ : CutGraph nf}

/-- **[P4.h13.anti.l.a1]** A cut quark line whose outgoing half-edge is right of the cut. As [P4.h13.reg.c2.h3]. -/
theorem line_cut_right (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (H : HardSplit Γ) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = true) (hs : Γ.side (Γ.g.vtx ho) = false) :
    quarkLineD t H η ho = [(1, [.vec (cvec (t.propMom (Γ.g.pair ho) H.loops))]), (1 * ltCoeff t H.dir (Γ.g.pair ho), [.lT])] := by
  simp [quarkLineD, hT, hc, hs, hres, hins, matLine_one, fone, fmul, momLine]

/-- **[P4.h13.anti.l.a2]** The regulated coefficient at the other end of a line. -/
theorem ltCoeff_pair_neg (u : Term Γ) (h : Fin Γ.g.nH) (hs : u.lsub (Γ.g.pair h) = u.lsub h) (dir : Fin Γ.g.loops → ℤ) :
    ltCoeff u dir (Γ.g.pair h) = -ltCoeff u dir h := by
  unfold ltCoeff
  dsimp only
  rw [propMom_pair_term u h hs, propMom_pair_term u h hs]
  simp only [lcNeg, PiLp.neg_apply]
  push_cast
  ring

/-- **[P4.h13.anti.l.a3]** The regulated square at the other end of a line. -/
theorem sqD_pair (u : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) (hs : u.lsub (Γ.g.pair h) = u.lsub h) :
    sqD u H (Γ.g.pair h) = sqD u H h := by
  unfold sqD
  rw [propMom_pair_term u h hs, ltCoeff_pair_neg u h hs, dot_lcNeg, neg_sq]

/-- **[P4.h13.anti.l.a4]** The momenta and the gluon terms of the reversed term. -/
theorem factor_rev {T : TargetSubgraph nf} {t : Term Γ} (hT : t.kin.T = cjTarget T) :
    (∀ h L, (revTerm T t).factorTerm.propMom h L = t.factorTerm.propMom h L) ∧
    (∀ dir h, ltCoeff (revTerm T t).factorTerm dir h = ltCoeff t.factorTerm dir h) ∧
    (∀ H h, sqD (revTerm T t).factorTerm (revSplit H) h = sqD t.factorTerm H h) ∧
    (∀ H η r, gluonTermsD (revTerm T t).factorTerm (revSplit H) η r = gluonTermsD t.factorTerm H η r) ∧
    (revTerm T t).factorTerm.kin.projectorP = t.factorTerm.kin.projectorP ∧ (revTerm T t).factorTerm.kin.q = t.factorTerm.kin.q := by
  obtain ⟨⟨c1, c2, c3, T', c5, c6, c7, c8, c9, c10⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := t
  obtain rfl : T' = cjTarget T := hT
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩

/-- **[P4.h13.anti.l.a4b]** The vertex momenta of the reversed term. -/
theorem vertexMom_revTerm {T : TargetSubgraph nf} {t : Term Γ} (hT : t.kin.T = cjTarget T) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (revTerm T t).vertexMom h L = t.vertexMom h L := by
  obtain ⟨⟨c1, c2, c3, T', c5, c6, c7, c8, c9, c10⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := t
  obtain rfl : T' = cjTarget T := hT
  rfl

/-- **[P4.h13.anti.l.a5]** The approximators keep the symmetry of the line rules. -/
theorem lsub_pair_region (q : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (u : Term Γ) (hu : ∀ e, u.lsub (Γ.g.pair e) = u.lsub e) (e : Fin Γ.g.nH) :
    (pairRegionTerm q A u).lsub (Γ.g.pair e) = (pairRegionTerm q A u).lsub e := by
  simp only [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, hu, Γ.g.pair_invol, and_comm]

end Lines

/-! ### The chain -/

/-- **[P4.h13.anti.l.b1] The reversed rung** is the antiquark representative [P4.h11.c1]. -/
theorem ladderRep_true_eq (f : Fin nf) : ladderRep f true = (ladderG f).rev := by
  have hF : (ladderRep f true).g.field = fun h => ((ladderG f).g.field h).dual := by
    funext h
    change Fin 12 at h
    fin_cases h <;> rfl
  have key : ∀ F F' : Fin 12 → FieldKind nf, F = F' →
      ({ (ladderG f) with g := { (ladderG f).g with field := F } } : CutGraph nf) =
        { (ladderG f) with g := { (ladderG f).g with field := F' } } := by
    rintro F _ rfl
    rfl
  exact key _ _ hF

/-- **[P4.h13.anti.l.b2]** One gluon line on one open chain [R.15a.3.p2.v59w]: the reversed rung. -/
theorem rev_oneGluonChain (f : Fin nf) : OneGluonChain (ladderG f).rev (0 : Fin 5) (8 : Fin 12) [(1 : Fin 12), 10, 5, 3, 7] := by
  have key : ∀ (Γ : CutGraph nf) (h : ladderRep f true = Γ),
      OneGluonChain Γ (cast (congrArg (fun G : CutGraph nf => Fin G.g.nV) h) (0 : Fin 5))
        (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (8 : Fin 12))
        (cast (congrArg (fun G : CutGraph nf => List (Fin G.g.nH)) h) (ladderChain true)) := by
    rintro _ rfl
    exact ladder_oneGluonChain f true
  exact key _ (ladderRep_true_eq f)

/-- **[P4.h13.anti.l.b3]** The skeleton of the reversed rung. -/
theorem rev_hasSkel (f : Fin nf) : HasSkel (ladderG f).rev (id : Fin 5 → Fin 5) (OrderTwoShape.ladder.flav f f)
    (OrderTwoShape.ladder.next true) OrderTwoShape.ladder.joined
    ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2] := by
  have key : ∀ (Γ : CutGraph nf) (h : ladderRep f true = Γ),
      HasSkel Γ (cast (congrArg (fun G : CutGraph nf => Fin 5 → Fin G.g.nV) h) (id : Fin 5 → Fin 5))
        (OrderTwoShape.ladder.flav f f) (OrderTwoShape.ladder.next true) OrderTwoShape.ladder.joined
        ![true, true, false, OrderTwoShape.ladder.sides.1, OrderTwoShape.ladder.sides.2] := by
    rintro _ rfl
    exact ladderRep_hasSkel
  exact key _ (ladderRep_true_eq f)

/-- **[P4.h13.anti.l.b4]** The colour data of the rung [P4.h13.i10]. -/
theorem quarkLineKinds_ladder (f : Fin nf) : QuarkLineKinds (ladderG f) where
  kinds v := by
    change Fin 5 at v
    fin_cases v <;> simp
  gluon := by
    refine .inr ⟨(8 : Fin 12), rfl, (by decide : (8 : Fin 12) < 11), (by decide : (3 : Fin 5) ≠ 4), ?_, ?_, ⟨f, rfl⟩, ⟨f, rfl⟩, fun v g h => ?_⟩
    · simp (config := {decide := true}) [findField, hList, List.finRange_succ]
    · simp (config := {decide := true}) [findField, hList, List.finRange_succ]
    · change Fin 5 at v
      fin_cases v <;> simp at h ⊢

/-- **[P4.h13.anti.l.b5]** The places of the projected pairs on the reversed chain. -/
theorem rev_cuts (f : Fin nf) :
    (pairCuts (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] [.quark (6 : Fin 12) (1 : Fin 12)] = some [(0, 3)] ∧
      pairOnTargets (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] [.quark (6 : Fin 12) (1 : Fin 12)] = false) ∧
    (pairCuts (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] [.quark (0 : Fin 12) (10 : Fin 12)] = some [(1, 4)] ∧
      pairOnTargets (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] [.quark (0 : Fin 12) (10 : Fin 12)] = false) ∧
    (pairCuts (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] [.quark (6 : Fin 12) (10 : Fin 12)] = some [(1, 3)] ∧
      pairOnTargets (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] [.quark (6 : Fin 12) (10 : Fin 12)] = false) ∧
    pairCuts (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7]
      [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] = some [(0, 4), (1, 3)] ∧
    pairOnTargets (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7]
      [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)] = false := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [pairCuts, pairPos, pairFlow, pairPosAt, pairNested, pairOnTargets, FieldKind.dual]

/-- **[P4.h13.anti.l.b6]** The target vertex and the closed loops of the reversed rung. -/
theorem rev_target (f : Fin nf) :
    (List.finRange (ladderG f).rev.g.nV).find? (fun v => (ladderG f).rev.g.kind v == .target) = some (0 : Fin 5) ∧
      closedFermionLoops (Γ := (ladderG f).rev) = 0 := by
  refine ⟨by simp (config := {decide := true}) [List.finRange_succ], closedFermionLoops_of_uncut (a := true) rfl ?_⟩
  simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ, FieldKind.dual]

/-! ### The target sum -/

/-- **[P4.h13.anti.l.c1]** The colour sum of the rung [P4.h13.reg.c3.e]. -/
theorem colour_ladder (f : Fin nf) (t : Term (ladderG f)) (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ladderG f) => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.quark f) (σ (0 : Fin 12)).1) (spin4 (.antiquark f) (σ (1 : Fin 12)).1)
        (col3 (.quark f) (σ (0 : Fin 12)).2) (col3 (.antiquark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i :=
  colourSum_real (p := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]) (sx := true) (sy := false) f t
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
      fin_cases h <;> simp at h8 h11 ⊢ <;> grind) F

/-- **[P4.h13.anti.l.c2]** The colour sum of the reversed rung. -/
theorem colour_rev (f : Fin nf) (t₀ : Term (ladderG f)) (t : Term (ladderG f).rev) (F : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ladderG f).rev => tgtSpinOnly σ),
      colorFactorD t σ * F (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (spin4 (.quark f) (σ (1 : Fin 12)).1)
        (col3 (.antiquark f) (σ (0 : Fin 12)).2) (col3 (.quark f) (σ (1 : Fin 12)).2) = 4 / 3 * ∑ s, ∑ r, ∑ i, F s r i i := by
  refine Eq.trans ?_ (colour_ladder f t₀ F)
  refine (Finset.sum_equiv (revAssign (ladderG f)) (fun σ => ?_) fun σ _ => ?_).symm
  · have ht : tgtSpinOnly (revAssign (ladderG f) σ) ↔ tgtSpinOnly σ :=
      forall_congr' fun h => imp_congr Iff.rfl (Eq.congr_left (dualIdx_labels _ (σ h)).1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht.symm
  · rw [colorFactorD_rev (quarkLineKinds_ladder f) t₀ t σ]
    rfl

set_option maxRecDepth 4000 in
/-- **[P4.h13.anti.l.c3] The target sum of the reversed rung:** `C_F` and the tree density of the conjugate target. As [P4.h13.reg.c3.e]. -/
theorem sum_target_rev {f : Fin nf} (t₀ : Term (ladderG f)) (t t' : Term (ladderG f).rev) (hb : t.blobMap = none) (L : FullLoop (ladderG f).rev)
    {m : LC} (m0 : t.vertexMom (0 : Fin 12) L = m) (m1 : t.vertexMom (1 : Fin 12) L = lcNeg m) (c : ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign (ladderG f).rev => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t σ L (0 : Fin 5) *
        (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (.antiquark f) (σ (0 : Fin 12)).1)
          (spin4 (.quark f) (σ (1 : Fin 12)).1)) = c * (4 / 3 * (cjTarget t.kin.T).treeQuarkDensity f m) := by
  have he : targetFactorEdges t (0 : Fin 5) = [(0 : Fin 12), (1 : Fin 12)] := by
    simp (config := {decide := true}) [targetFactorEdges, hList, List.finRange_succ]
    rfl
  have h1 := colour_rev f t₀ t' fun s r i i' => t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
    (Fin.cons s (Fin.cons r finZeroElim)) (Fin.cons i (Fin.cons i' finZeroElim)) *
      (c * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s r)
  have h2 := (sum_handbagAmp_gammaPlus t.kin f m).2
  have h3 : flowDensity false t.kin.T f m = (cjTarget t.kin.T).treeQuarkDensity f m := (congrFun (treeQuarkDensity_cj t.kin.T f) m).symm
  rw [h3] at h2
  have htf : ∀ σ : Assign (ladderG f).rev, targetFactor t σ L (0 : Fin 5) =
      t.kin.T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
        (Fin.cons (spin4 (.antiquark f) (σ (0 : Fin 12)).1) (Fin.cons (spin4 (.quark f) (σ (1 : Fin 12)).1) finZeroElim))
        (Fin.cons (col3 (.antiquark f) (σ (0 : Fin 12)).2) (Fin.cons (col3 (.quark f) (σ (1 : Fin 12)).2) finZeroElim)) := by
    intro σ
    have e1 : lcNeg (t.vertexMom (1 : Fin 12) L) = m := (congrArg lcNeg m1).trans (lcNeg_lcNeg_eq _)
    rw [targetFactor_eq_on_of_edges he (by simp)]
    unfold targetFactorOn
    simp only [hb, reduceCtorEq, ite_false]
    refine congr (congr (congrArg _ ?_) ?_) ?_
    · funext x
      match x with
      | ⟨0, _⟩ => exact m0
      | ⟨1, _⟩ => exact e1
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    · funext x
      match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) (h1.trans ?_)
  · rw [htf σ, mul_assoc]
  · have h4 : ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp t.kin f m m x *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) x.2.1 x.2.2 = ∑ s, ∑ r, ∑ i, antiHandbagAmp t.kin f m m (i, s, r) *
          ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) s r := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [← h2, h4, mul_left_comm]
    refine congrArg _ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    exact mul_left_comm _ _ _

/-! ### The zero terms -/

section Zero

variable {f : Fin nf} {R : MomentumRouting (ladderG f)} {T : TargetSubgraph nf}

/-- **[P4.h13.anti.l.z1]** The pre-integrand of a term on the reversed chain is `0` if its pieces are. As [P4.h13.reg.c.z.d1]. -/
theorem preIntegrandD_rev_zero (t : Term (ladderG f).rev) (hpdf : t.kin.pdf = none) (H : HardSplit (ladderG f).rev) (η : ℝ) (d : ℂ)
    {cs : List (ℕ × ℕ)} (hcs : pairCuts (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] t.pairProj = some cs)
    (hon : pairOnTargets (Γ := (ladderG f).rev) [(1 : Fin 12), 10, 5, 3, 7] t.pairProj = false) {e : ℂ × GEnd × GEnd}
    (hg : gluonTermsD t.factorTerm H η (8 : Fin 12) = [e])
    (hz : ∀ pm a b, pairNestAmpD H d (pairPieceLines (Γ := (ladderG f).rev) t.factorTerm H η pm [(1 : Fin 12), 10, 5, 3, 7] cs
      [((8 : Fin 12), e)]) a b = 0) : preIntegrandD t H η d = 0 := by
  have hG := rev_oneGluonChain f
  have hne : t.pairProj ≠ [] := by
    intro h
    rw [h] at hcs
    exact absurd hcs (by simp [pairCuts])
  have hoc : openChain { t with pairProj := [] } = some [(1 : Fin 12), 10, 5, 3, 7] :=
    (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  rw [preIntegrandD_eq_PPD t hpdf hne,
    preIntegrandPPD_of_not_pairOnTargets _ _ _ (pairChain_of_pairCuts t _ cs hoc hcs) (rev_target f).1 hon H η d]
  exact preIntegrandPPN_zero t H η d (0 : Fin 5) hcs rfl rfl hG.line.inner hG.line.tgt hg hz

/-- **[P4.h13.anti.l.z2]** The lines of the reversed rung, for a term with plain insertions. -/
theorem rev_lines (t : Term (ladderG f)) (hT : t.kin.T = cjTarget T) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (hs : ∀ e : Fin 12, t.lsub ((ladderG f).g.pair e) = t.lsub e) (H : HardSplit (ladderG f)) (η : ℝ) :
    let u := (revTerm T t).factorTerm
    let H' : HardSplit (ladderG f).rev := revSplit H
    quarkLineD u H' η (10 : Fin 12) = [(propFac t.factorTerm H η (4 : Fin 12), [.vec (cvec (lcNeg (t.factorTerm.propMom (4 : Fin 12) H.loops)))]),
        (propFac t.factorTerm H η (4 : Fin 12) * -ltCoeff t.factorTerm H.dir (4 : Fin 12), [.lT])] ∧
    quarkLineD u H' η (3 : Fin 12) = [(propFac t.factorTerm H η (6 : Fin 12), [.vec (cvec (lcNeg (t.factorTerm.propMom (6 : Fin 12) H.loops)))]),
        (propFac t.factorTerm H η (6 : Fin 12) * -ltCoeff t.factorTerm H.dir (6 : Fin 12), [.lT])] ∧
    quarkLineD u H' η (5 : Fin 12) = [(1, [.vec (cvec (t.factorTerm.propMom (2 : Fin 12) H.loops))]),
        (1 * ltCoeff t.factorTerm H.dir (2 : Fin 12), [.lT])] ∧
    quarkLineD u H' η (1 : Fin 12) = [(1, [])] ∧ quarkLineD u H' η (7 : Fin 12) = [(1, [])] := by
  intro u H'
  obtain ⟨p, l, q, -, -, -⟩ := factor_rev hT
  have hi : ∀ h, u.ins h = 1 := hins
  have hr : ∀ h, u.res h = none := fun _ => rfl
  have h4 := propMom_pair_term t.factorTerm (4 : Fin 12) (hs 4) H.loops
  have h6 := propMom_pair_term t.factorTerm (6 : Fin 12) (hs 6) H.loops
  have l4 := ltCoeff_pair_neg t.factorTerm (4 : Fin 12) (hs 4) H.dir
  have l6 := ltCoeff_pair_neg t.factorTerm (6 : Fin 12) (hs 6) H.dir
  have q4 := sqD_pair t.factorTerm H (4 : Fin 12) (hs 4)
  have q6 := sqD_pair t.factorTerm H (6 : Fin 12) (hs 6)
  refine ⟨?_, ?_, ?_, line_target u hi H' η rfl, line_target u hi H' η rfl⟩
  · refine (line_prop u hi hr H' η (ho := (10 : Fin 12)) rfl rfl).trans ?_
    have e1 : propFac u H' η (10 : Fin 12) = propFac t.factorTerm H η (4 : Fin 12) := by
      unfold propFac
      rw [show sqD u H' (10 : Fin 12) = sqD t.factorTerm H (4 : Fin 12) from (q H 10).trans q4]
      rfl
    rw [e1, show u.propMom (10 : Fin 12) H'.loops = _ from (p 10 H.loops).trans h4,
      show ltCoeff u H'.dir (10 : Fin 12) = _ from (l H.dir 10).trans l4]
  · refine (line_prop u hi hr H' η (ho := (3 : Fin 12)) rfl rfl).trans ?_
    have e1 : propFac u H' η (3 : Fin 12) = propFac t.factorTerm H η (6 : Fin 12) := by
      unfold propFac
      rw [show sqD u H' (3 : Fin 12) = sqD t.factorTerm H (6 : Fin 12) from (q H 3).trans q6]
      rfl
    rw [e1, show u.propMom (3 : Fin 12) H'.loops = _ from (p 3 H.loops).trans h6,
      show ltCoeff u H'.dir (3 : Fin 12) = _ from (l H.dir 3).trans l6]
  · refine (line_cut_right u hi hr H' η (ho := (5 : Fin 12)) rfl rfl rfl).trans ?_
    rw [show u.propMom ((ladderG f).rev.g.pair (5 : Fin 12)) H'.loops = _ from p 2 H.loops,
      show ltCoeff u H'.dir ((ladderG f).rev.g.pair (5 : Fin 12)) = _ from l H.dir 2]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.l.z3]** On the reversed rung every term with `T_{T,x}` has pre-integrand `0`. As [P4.h13.reg.c.z.x]. -/
theorem preIntegrandD_rev_x {t : Term (ladderG f)} (h : RungNull R 11 8 4 t) (hT : t.kin.T = cjTarget T)
    (hs : ∀ e : Fin 12, t.lsub ((ladderG f).g.pair e) = t.lsub e) (q11 : R.qCoeff (11 : Fin 12) = 0)
    (q4 : R.qCoeff (4 : Fin 12) = 0) (hpdf : t.kin.pdf = none)
    (hp : t.pairProj = [.quark (6 : Fin 12) (1 : Fin 12)] ∨ t.pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] ∨
      t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)])
    (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) : preIntegrandD (revTerm T t) (revSplit H) η d = 0 := by
  obtain ⟨⟨B, mS⟩, tS, tQ, hv, W, hW⟩ := h.mom q4 q11 H.loops H.dir
  have hx' : (revSplit H).extra = true := hx
  set u := (revTerm T t).factorTerm with hu
  have hgt : gluonTermsD u (revSplit H) η (8 : Fin 12) = _ := ((factor_rev hT).2.2.2.1 H η (8 : Fin 12)).trans
    (gluonTermsD_nest rfl rfl t.factorTerm H η h.other h.mark hv hW)
  obtain ⟨LS, LT, LQ, T0, T1⟩ := rev_lines t hT h.ins h.res hs H η
  rw [mS, tS, neg_zero, mul_zero] at LS
  rw [tQ, mul_zero] at LQ
  set e : ℂ × GEnd × GEnd := (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec wilsonDir)])],
      .lin (fsmul (-1) [(1, [.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])])) with he
  have V1 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), e)] (ho := (5 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), e)] (ho := (3 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have VX := fun pm => vertex_lin u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have pv : ∀ s : ℂ, fsmul s (fsmul (-1) [(1, [Atom.vec (cvec ⟨-W, 0, 0⟩)]), (-0, [.lT])]) = pureLine (s * (-1)) (cvec ⟨-W, 0, 0⟩) := by
    intro s; simp [fsmul, pureLine]
  have pw : ∀ s : ℂ, fsmul s [(1, [Atom.vec (cvec wilsonDir)])] = [(s, [.vec (cvec wilsonDir)])] := by
    intro s; simp [fsmul]
  rw [pv] at VY
  rw [pw] at VX
  have hB : lcNeg ⟨B, 0, 0⟩ = ⟨-B, 0, 0⟩ := by simp [lcNeg]
  rw [hB] at LS
  have hab := gamma_plus_mul (-B) (-W)
  obtain ⟨⟨c1, o1⟩, -, ⟨c2, o2⟩, c3, o3⟩ := rev_cuts f
  have hpr : (revTerm T t).pairProj = t.pairProj.map revPair := rfl
  rcases hp with hp | hp | hp <;> rw [hp] at hpr
  · refine preIntegrandD_rev_zero (revTerm T t) hpdf (revSplit H) η d (by rw [hpr]; exact c1) (by rw [hpr]; exact o1) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD (revSplit H) d z a b) (pairPieceLines_outer u (revSplit H) η pm (1 : Fin 12) 10 5 3 7 _).2).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) (revSplit H) d a b).1 ?_
    refine (congrArg (flatMatD (revSplit H) d) (congrArg₂ fmul (V2 pm) (congrArg₂ fmul LQ (congrArg₂ fmul (V1 pm)
      (congrArg₂ fmul LS (congrArg₂ fmul (VY pm) rfl)))))).trans ?_
    exact (flatMatD_hard_zero (revSplit H) hab _ u hx' _ _ _ _ _ pm).2
  · refine preIntegrandD_rev_zero (revTerm T t) hpdf (revSplit H) η d (by rw [hpr]; exact c2) (by rw [hpr]; exact o2) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD (revSplit H) d z a b) (pairPieceLines_rung u (revSplit H) η pm (1 : Fin 12) 10 5 3 7 _).1).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) (revSplit H) d a b).2.1 ?_
    refine (congrArg (flatMatD (revSplit H) d) (congrArg₂ fmul (congrArg₂ fmul T1 (congrArg₂ fmul (VX pm) (congrArg₂ fmul LT rfl)))
      (congrArg₂ fmul rfl (congrArg₂ fmul LS (congrArg₂ fmul (VY pm) (congrArg₂ fmul T0 rfl)))))).trans ?_
    exact (flatMatD_outer_zero (revSplit H) hab hx' _ _ _ _ _ _ _).2
  · refine preIntegrandD_rev_zero (revTerm T t) hpdf (revSplit H) η d (by rw [hpr]; exact c3) (by rw [hpr]; exact o3) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD (revSplit H) d z a b) (pairPieceLines_rung u (revSplit H) η pm (1 : Fin 12) 10 5 3 7 _).2).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (revSplit H) d a b).2.2 ?_
    refine (congrArg (flatMatD (revSplit H) d) (congrArg₂ fmul (congrArg₂ fmul (VX pm) (congrArg₂ fmul LT rfl))
      (congrArg₂ fmul rfl (congrArg₂ fmul (congrArg₂ fmul LS (congrArg₂ fmul (VY pm) rfl)) rfl)))).trans ?_
    exact (flatMatD_mid_zero (revSplit H) hab hx' _ _ _ _ _ _ _).2

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.anti.l.z4]** On the reversed rung every term with `T_{T,y}` has pre-integrand `0`. As [P4.h13.reg.c.z.y]. -/
theorem preIntegrandD_rev_y {t : Term (ladderG f)} (h : RungNull R 8 11 6 t) (hT : t.kin.T = cjTarget T)
    (hs : ∀ e : Fin 12, t.lsub ((ladderG f).g.pair e) = t.lsub e) (q8 : R.qCoeff (8 : Fin 12) = 0)
    (q6 : R.qCoeff (6 : Fin 12) = 0) (hpdf : t.kin.pdf = none)
    (hp : t.pairProj = [.quark (0 : Fin 12) (10 : Fin 12)] ∨ t.pairProj = [.quark (6 : Fin 12) (10 : Fin 12)] ∨
      t.pairProj = [.quark (0 : Fin 12) (1 : Fin 12), .quark (6 : Fin 12) (10 : Fin 12)])
    (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) : preIntegrandD (revTerm T t) (revSplit H) η d = 0 := by
  obtain ⟨⟨B, mS⟩, tS, tQ, hv, W, hW⟩ := h.mom q6 q8 H.loops H.dir
  have hx' : (revSplit H).extra = true := hx
  set u := (revTerm T t).factorTerm with hu
  have hgt : gluonTermsD u (revSplit H) η (8 : Fin 12) = _ := ((factor_rev hT).2.2.2.1 H η (8 : Fin 12)).trans
    (gluonTermsD_markLeft t.factorTerm H η h.mark hv hW)
  obtain ⟨LT, LS, LQ, T0, T1⟩ := rev_lines t hT h.ins h.res hs H η
  rw [mS, tS, neg_zero, mul_zero] at LS
  rw [tQ, mul_zero] at LQ
  set e : ℂ × GEnd × GEnd := (-(1 / (W : ℂ)), .lin [(1, [.vec (cvec ⟨W, 0, 0⟩)]), (0, [.lT])],
      .lin [(1, [.vec (cvec wilsonDir)])]) with he
  have V1 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), e)] (ho := (5 : Fin 12)) (f := f) rfl
  have V2 := fun pm => vertex_current u (revSplit H) pm [((8 : Fin 12), e)] (ho := (3 : Fin 12)) (f := f) rfl
  have VY := fun pm => vertex_lin u (revSplit H) pm (ho := (10 : Fin 12)) (hg := (11 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have VX := fun pm => vertex_lin u (revSplit H) pm (ho := (7 : Fin 12)) (hg := (8 : Fin 12)) (r := (8 : Fin 12)) (f := f)
    (-(1 / (W : ℂ))) (e1 := e.2.1) (e2 := e.2.2) rfl
    (by simp (config := {decide := true}) [findField, hList, List.finRange_succ, FieldKind.dual]) rfl rfl
  have pv : ∀ s : ℂ, fsmul s [(1, [Atom.vec (cvec ⟨W, 0, 0⟩)]), (0, [.lT])] = pureLine s (cvec ⟨W, 0, 0⟩) := by
    intro s; simp [fsmul, pureLine]
  have pw : ∀ s : ℂ, fsmul s [(1, [Atom.vec (cvec wilsonDir)])] = [(s, [.vec (cvec wilsonDir)])] := by
    intro s; simp [fsmul]
  rw [pv] at VX
  rw [pw] at VY
  have hB : lcNeg ⟨B, 0, 0⟩ = ⟨-B, 0, 0⟩ := by simp [lcNeg]
  rw [hB] at LS
  have hab := gamma_plus_mul W (-B)
  obtain ⟨-, ⟨c1, o1⟩, ⟨c2, o2⟩, c3, o3⟩ := rev_cuts f
  have hpr : (revTerm T t).pairProj = t.pairProj.map revPair := rfl
  rcases hp with hp | hp | hp <;> rw [hp] at hpr
  · refine preIntegrandD_rev_zero (revTerm T t) hpdf (revSplit H) η d (by rw [hpr]; exact c1) (by rw [hpr]; exact o1) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD (revSplit H) d z a b) (pairPieceLines_outer u (revSplit H) η pm (1 : Fin 12) 10 5 3 7 _).1).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) (revSplit H) d a b).1 ?_
    refine (congrArg (flatMatD (revSplit H) d) (congrArg₂ fmul (VX pm) (congrArg₂ fmul LS (congrArg₂ fmul (V2 pm)
      (congrArg₂ fmul LQ (congrArg₂ fmul (V1 pm) rfl)))))).trans ?_
    exact (flatMatD_hard_zero (revSplit H) hab _ u hx' _ _ _ _ _ pm).1
  · refine preIntegrandD_rev_zero (revTerm T t) hpdf (revSplit H) η d (by rw [hpr]; exact c2) (by rw [hpr]; exact o2) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD (revSplit H) d z a b) (pairPieceLines_rung u (revSplit H) η pm (1 : Fin 12) 10 5 3 7 _).1).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (m := []) (revSplit H) d a b).2.1 ?_
    refine (congrArg (flatMatD (revSplit H) d) (congrArg₂ fmul (congrArg₂ fmul T1 (congrArg₂ fmul (VX pm) (congrArg₂ fmul LS rfl)))
      (congrArg₂ fmul rfl (congrArg₂ fmul LT (congrArg₂ fmul (VY pm) (congrArg₂ fmul T0 rfl)))))).trans ?_
    exact (flatMatD_outer_zero (revSplit H) hab hx' _ _ _ _ _ _ _).1
  · refine preIntegrandD_rev_zero (revTerm T t) hpdf (revSplit H) η d (by rw [hpr]; exact c3) (by rw [hpr]; exact o3) hgt fun pm a b => ?_
    refine (congrArg (fun z => pairNestAmpD (revSplit H) d z a b) (pairPieceLines_rung u (revSplit H) η pm (1 : Fin 12) 10 5 3 7 _).2).trans ?_
    dsimp only
    refine (pairNestAmpD_zero (revSplit H) d a b).2.2 ?_
    refine (congrArg (flatMatD (revSplit H) d) (congrArg₂ fmul (congrArg₂ fmul (VX pm) (congrArg₂ fmul LS rfl))
      (congrArg₂ fmul rfl (congrArg₂ fmul (congrArg₂ fmul LT (congrArg₂ fmul (VY pm) rfl)) rfl)))).trans ?_
    exact (flatMatD_mid_zero (revSplit H) hab hx' _ _ _ _ _ _ _).1

end Zero

end DISFact.RegionReal
