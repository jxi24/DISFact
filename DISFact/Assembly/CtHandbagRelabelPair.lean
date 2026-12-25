import DISFact.Assembly.CtHandbagRelabelApprox

/-!
# Pair-projected integrand along relabellings ([R.15a.3.p2i.r1] helpers)

Term-generic transport of the `d`-dimensional chain factors [GE.E24f], the hard matrix [GE.E24x],
the pair-projection factor [GE.E24v] and the target-line pre-integrand [GE.E26d] along a
relabelling [GE.E33y], for two terms whose momenta, insertions and kinematics correspond under
`σH` (B63, Claude session 7). The approximated base terms of [R.15a.3.p2i.r1.h33] are such a pair.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
  {σH : Equiv.Perm (Fin Γ.g.nH)} (t₀ : Term Γ) (tR : Term (Γ.relabel σV σH))

/-- **[R.15a.3.p2i.r1.h46]** The regulated coefficient [GE.E21a] transports along `σH` when the
propagator momenta do. -/
theorem ltCoeff_unrelabel_of
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) :
    ltCoeff tR dir (σH h) = ltCoeff t₀ dir h := by
  simp only [ltCoeff]
  erw [hp h (fun _ => ⟨0, 0, 0⟩), hp h
      (fun j => ⟨0, 0, ((dir j : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩)]

/-- **[R.15a.3.p2i.r1.h47]** The quark line [GE.E22] transports along `σH` when the propagator
momenta and the insertions do. -/
theorem quarkLineD_unrelabel_of
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (ho : Fin Γ.g.nH) :
    quarkLineD tR H η (σH ho) =
      quarkLineD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η ho := by
  have hpo := hp ho H.loops
  have hpi := hp (Γ.g.pair ho) H.loops
  have hlo := ltCoeff_unrelabel_of t₀ tR hp H.dir ho
  have hli := ltCoeff_unrelabel_of t₀ tR hp H.dir (Γ.g.pair ho)
  have hro : tR.res (σH ho) = none := hrR (σH ho)
  simp only [quarkLineD, relabel_pair, relabel_vtx, relabel_kind, relabel_side, isCut_relabel,
    sqD, momLine, hins, hr₀, hro]
  cases hs : Γ.side (Γ.g.vtx ho) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hpo, hlo, hpi, hli]

/-- **[R.15a.3.p2i.r1.h48]** The counterterm vertex line [GE.E24i] transports along `σH`. -/
theorem ctVertexLineD_unrelabel_of (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (H : HardSplit (Γ.relabel σV σH)) (pm : PhotonMode) (ho : Fin Γ.g.nH) :
    ctVertexLineD tR H pm (σH ho) =
      ctVertexLineD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ pm ho := by
  have hvo := hv ho H.loops
  have hlo := ltCoeff_unrelabel_of t₀ tR hp H.dir ho
  simp only [ctVertexLineD, relabel_vtx, relabel_kind, relabel_side, momLine, hkin]
  cases Γ.g.kind (Γ.g.vtx ho) <;> simp only [hvo, hlo]
  rfl

/-- **[R.15a.3.p2i.r1.h49]** Without gluon terms, the vertex line [GE.E24c] transports along
`σV` when the kinematics agree. -/
theorem vertexLineD_nil_unrelabel_of (hkin : tR.kin = t₀.kin) (pm : PhotonMode)
    (v : Fin Γ.g.nV) :
    vertexLineD tR pm [] (σV v) = vertexLineD t₀ pm [] v := by
  rcases tR with ⟨kR⟩
  rcases t₀ with ⟨k₀⟩
  simp only at hkin
  subst hkin
  simp only [vertexLineD, relabel_kind, relabel_side, List.find?_nil]
  rcases Γ.g.kind v <;> try rfl
  all_goals (congr 1; repeat' split)
  all_goals rfl

/-- **[R.15a.3.p2i.r1.h50]** Without gluon terms, the chain factors [GE.E24f] along the
transported flow transport along the relabelling. -/
theorem chainElemsD_nil_unrelabel_of (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) :
    chainElemsD tR H η pm (hs.map σH) [] =
      chainElemsD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm hs [] := by
  cases hs with
  | nil => rfl
  | cons h0 rest =>
    change chainElemsD tR H η pm (σH h0 :: rest.map σH) [] = _
    simp only [chainElemsD]
    erw [← List.map_reverse, List.flatMap_map]
    simp only [quarkLineD_unrelabel_of t₀ tR hp hins hr₀ hrR, ctVertexLineD_unrelabel_of t₀ tR hkin hp hv,
      relabel_vtx, vertexLineD_nil_unrelabel_of t₀ tR hkin]

/-- **[R.15a.3.p2i.r1.h51]** Without gluon half-edges, the hard matrix [GE.E24x] along the
transported flow transports along the relabelling. -/
theorem pairHardMatD_unrelabel_of_noGluon (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl) (hg : ∀ h, Γ.g.field h ≠ .gluon)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT μT' : Fin Γ.g.nH → Fin 4) :
    pairHardMatD tR H η d pm (hs.map σH) μT =
      pairHardMatD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d pm hs μT' := by
  have hg' : ∀ h, (Γ.relabel σV σH).g.field h ≠ .gluon := fun h => by
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [relabel_field]
    exact hg a
  simp only [pairHardMatD, innerGluonReps, tgtGluonReps, gluonReps_eq_nil hg,
    gluonReps_eq_nil hg', List.filter_nil, List.map_nil, List.sections, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, pairHardLineD]
  erw [chainElemsD_nil_unrelabel_of t₀ tR hkin hp hv hins hr₀ hrR]
  rfl

/-- **[R.15a.3.p2i.r1.h52]** The line matrix [GE.E10a] transports along `σH`. -/
theorem quarkLineMat_unrelabel_of
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl) (L : FullLoop Γ) (η : ℝ) (ho : Fin Γ.g.nH) :
    quarkLineMat tR L η (σH ho) = quarkLineMat t₀ L η ho := by
  have hpo := hp ho L
  have hpi := hp (Γ.g.pair ho) L
  have hro : tR.res (σH ho) = none := hrR (σH ho)
  simp only [quarkLineMat, relabel_pair, relabel_vtx, relabel_kind, relabel_side, isCut_relabel,
    hins, hr₀, hro]
  cases hs : Γ.side (Γ.g.vtx ho) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hpo, hpi]

/-- **[R.15a.3.p2i.r1.h53]** The spin part of the quark pair-projection factor [GE.E24v] in the
fermion-flow orientation [GE.E10c.h1] transports along `σH`. -/
theorem pairSpinFactor_pairFlow_unrelabel_of
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl) (L : FullLoop Γ) (η : ℝ)
    (sp : Fin Γ.g.nH → Fin 4) (sp₀ : Fin Γ.g.nH → Fin 4) (hsp : ∀ h, sp (σH h) = sp₀ h)
    (a b : Fin Γ.g.nH) :
    pairSpinFactor tR L η sp (pairFlow (Γ := Γ.relabel σV σH) (.quark (σH a) (σH b))) =
      pairSpinFactor t₀ L η sp₀ (pairFlow (.quark a b)) := by
  have key : ∀ x y : Fin Γ.g.nH, pairSpinFactor tR L η sp (.quark (σH x) (σH y)) =
      pairSpinFactor t₀ L η sp₀ (.quark x y) := fun x y => by
    simp only [pairSpinFactor, relabel_pair, hsp, quarkLineMat_unrelabel_of t₀ tR hp hins hr₀ hrR]
  simp only [pairFlow, relabel_field]
  cases Γ.g.field a <;> exact key _ _

/-- **[R.15a.3.p2i.r1.h54]** The target amplitude [GE.E11] on two legs of a term without a mapped
blob leg, in explicit form (as [GE.E33ab.t31] `targetFactorOn_pair` for base terms). -/
theorem targetFactorOn_pair_of (t : Term Γ) (hb : t.blobMap = none) (σ : Assign Γ)
    (ℓ : FullLoop Γ) (a c : Fin Γ.g.nH) :
    targetFactorOn t σ ℓ [a, c] = t.kin.T.amp
      [(Γ.g.field a, Γ.side (Γ.g.vtx (Γ.g.pair a))), (Γ.g.field c, Γ.side (Γ.g.vtx (Γ.g.pair c)))]
      ![if Γ.side (Γ.g.vtx (Γ.g.pair a)) then t.vertexMom a ℓ else lcNeg (t.vertexMom a ℓ),
        if Γ.side (Γ.g.vtx (Γ.g.pair c)) then t.vertexMom c ℓ else lcNeg (t.vertexMom c ℓ)]
      (Fin.cons (σ a).1 (Fin.cons (σ c).1 finZeroElim))
      (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ c).2) finZeroElim)) := by
  dsimp only [targetFactorOn]
  congr 1
  all_goals funext j; fin_cases j <;> first | rfl | (simp only [hb, reduceCtorEq, ↓reduceIte]; rfl)

/-- **[R.15a.3.p2i.r1.h55a]** The target factor [GE.E11] at the transported assignment transports
along the relabelling for a target with one leg on each side of the cut (B66 (A)), for terms
without a mapped blob leg whose vertex momenta and kinematics correspond. -/
theorem targetFactor_unrelabel_two_of (hkin : tR.kin = t₀.kin)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hb₀ : t₀.blobMap = none) (hbR : tR.blobMap = none)
    (σ : Assign Γ) (L : FullLoop Γ) (vT : Fin Γ.g.nV) {a c : Fin Γ.g.nH}
    (hp : (hList Γ vT).Perm [a, c])
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (hc : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    targetFactor tR (fun h' => σ (σH.symm h') : Assign (Γ.relabel σV σH)) L (σV vT) =
      targetFactor t₀ σ L vT := by
  obtain ⟨h1, h2⟩ := targetFactorEdges_relabel_two t₀ tR vT hp ha hc
  have key : ∀ (x0 x1 : Fin Γ.g.nH) (s0 s1 : Bool) (m : Fin 2 → LC), x0 = a → x1 = c →
      s0 = Γ.side (Γ.g.vtx (Γ.g.pair a)) → s1 = Γ.side (Γ.g.vtx (Γ.g.pair c)) →
      m = ![if Γ.side (Γ.g.vtx (Γ.g.pair a)) then t₀.vertexMom a L
            else lcNeg (t₀.vertexMom a L),
          if Γ.side (Γ.g.vtx (Γ.g.pair c)) then t₀.vertexMom c L
            else lcNeg (t₀.vertexMom c L)] →
      t₀.kin.T.amp [(Γ.g.field x0, s0), (Γ.g.field x1, s1)] m
        (Fin.cons (σ x0).1 (Fin.cons (σ x1).1 finZeroElim))
        (Fin.cons (toColorIdx _ (σ x0).2) (Fin.cons (toColorIdx _ (σ x1).2) finZeroElim)) =
      targetFactorOn t₀ σ L [a, c] := by
    rintro _ _ _ _ _ rfl rfl rfl rfl rfl
    exact (targetFactorOn_pair_of t₀ hb₀ σ _ _ _).symm
  have hs : ∀ h, (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx
      ((Γ.relabel σV σH).g.pair (σH h))) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := fun h => by
    erw [relabel_pair, relabel_vtx, relabel_side]
  rw [targetFactor_eq_on_of_edges h1 (by simp)]
  refine (targetFactor_eq_on_of_edges h2 (Nat.le_succ 2) _ L).trans ?_
  refine (targetFactorOn_pair_of tR hbR _ L _ _).trans ?_
  rw [hkin]
  refine key _ _ _ _ _ (σH.symm_apply_apply a) (σH.symm_apply_apply c) (hs a) (hs c) ?_
  funext j
  fin_cases j
  · change (if _ then _ else _) = (if _ then _ else _)
    erw [hs a, hv a]
  · change (if _ then _ else _) = (if _ then _ else _)
    erw [hs c, hv c]

/-- **[R.15a.3.p2i.r1.h56] The target-line pre-integrand [GE.E26d] along a relabelling**: for
terms with corresponding momenta, insertions, kinematics, colour and target factors and the
transported quark pair projection, on a graph without gluons, along the transported chain. -/
theorem preIntegrandPPT_unrelabel_of (hkin : tR.kin = t₀.kin)
    (hlp : tR.leadingPower = t₀.leadingPower)
    (hpF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L)
    (hvF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.vertexMom (σH h) L = t₀.factorTerm.vertexMom h L)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl) (hg : ∀ h, Γ.g.field h ≠ .gluon)
    {hl hr : Fin Γ.g.nH} (hpR : tR.pairProj = [.quark (σH hl) (σH hr)])
    (hp₀ : t₀.pairProj = [.quark hl hr])
    (hcl : closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ))
    (hcol : ∀ σ : Assign Γ,
      colorFactorD tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀ σ)
    (vT : Fin Γ.g.nV)
    (htf : ∀ (σ : Assign Γ) (L : FullLoop Γ),
      targetFactor tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) L (σV vT) =
        targetFactor t₀ σ L vT)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (hs : List (Fin Γ.g.nH)) :
    preIntegrandPPT tR H η d (hs.map σH) (σV vT) =
      preIntegrandPPT t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d hs vT := by
  have hkinF : tR.factorTerm.kin = t₀.factorTerm.kin := by
    simp only [Term.factorTerm, hkin, hlp]
  have hcolF : ∀ σ : Assign Γ, colorFactorD tR.factorTerm
      (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀.factorTerm σ := hcol
  unfold preIntegrandPPT
  rw [hpR, hp₀]
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  dsimp only [Option.map]
  rw [hcl, sum_assign_unrelabel, hkinF]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [hcolF σ, htf σ H.loops]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  have hM := fun pm => pairHardMatD_unrelabel_of_noGluon t₀.factorTerm tR.factorTerm hkinF hpF hvF hins hr₀ hrR hg H η d pm hs
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1)
  refine congrArg₂ (· * ·) ?_ ?_
  · erw [hM .metric, hM .momenta]
  · refine pairSpinFactor_pairFlow_unrelabel_of t₀ tR hp hins hr₀ hrR H.loops η _ _ (fun h => ?_) hl hr
    erw [relabel_pair]
    by_cases e2 : h = Γ.g.pair h0
    · subst e2
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e2), Function.update_of_ne e2]
    by_cases e1 : h = hk
    · subst e1
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e1), Function.update_of_ne e1]
    have key : ∀ x, x = h → spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field h) (σ h).1 := by
      rintro _ rfl
      rfl
    exact key _ (σH.symm_apply_apply h)

/-- **[R.15a.3.p2i.r1.h57]** Without gluon terms, the pieces [GE.E24z2] of a pair-projected chain
along the transported flow transport along the relabelling. -/
theorem pairPieceLines_nil_unrelabel_of (hkin : tR.kin = t₀.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (cs : List (ℕ × ℕ)) :
    pairPieceLines tR H η pm (hs.map σH) cs [] =
      pairPieceLines t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm hs cs [] := by
  simp only [pairPieceLines]
  erw [chainElemsD_nil_unrelabel_of t₀ tR hkin hp hv hins hr₀ hrR, List.length_map]

/-- **[R.15a.3.p2i.r1.h58] The nested pre-integrand [GE.E26e] along a relabelling**, under the
hypotheses of [R.15a.3.p2i.r1.h56]. -/
theorem preIntegrandPPN_unrelabel_of (hkin : tR.kin = t₀.kin)
    (hlp : tR.leadingPower = t₀.leadingPower)
    (hpF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L)
    (hvF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.vertexMom (σH h) L = t₀.factorTerm.vertexMom h L)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl) (hg : ∀ h, Γ.g.field h ≠ .gluon)
    {hl hr : Fin Γ.g.nH} (hpR : tR.pairProj = [.quark (σH hl) (σH hr)])
    (hp₀ : t₀.pairProj = [.quark hl hr])
    (hcl : closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ))
    (hcol : ∀ σ : Assign Γ,
      colorFactorD tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀ σ)
    (vT : Fin Γ.g.nV)
    (htf : ∀ (σ : Assign Γ) (L : FullLoop Γ),
      targetFactor tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) L (σV vT) =
        targetFactor t₀ σ L vT)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) (hs : List (Fin Γ.g.nH)) :
    preIntegrandPPN tR H η d (hs.map σH) (σV vT) =
      preIntegrandPPN t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d hs vT := by
  have hg' : ∀ h, (Γ.relabel σV σH).g.field h ≠ .gluon := fun h => by
    obtain ⟨a, rfl⟩ := σH.surjective h
    erw [relabel_field]
    exact hg a
  have hkinF : tR.factorTerm.kin = t₀.factorTerm.kin := by
    simp only [Term.factorTerm, hkin, hlp]
  have hcolF : ∀ σ : Assign Γ, colorFactorD tR.factorTerm
      (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀.factorTerm σ := hcol
  unfold preIntegrandPPN
  rw [hpR, hp₀]
  erw [pairCuts_relabel, List.head?_map, List.getLast?_map]
  cases pairCuts hs [.quark hl hr] with
  | none => rfl
  | some cs =>
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  dsimp only [Option.map]
  rw [hcl, sum_assign_unrelabel, hkinF]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [hcolF σ, htf σ H.loops]
  refine congrArg₂ (· * ·) rfl ?_
  have key : ∀ x y : Fin Γ.g.nH, x = y →
      spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field y) (σ y).1 := by
    rintro _ _ rfl
    rfl
  have ha₀ : spin4 ((Γ.relabel σV σH).g.field ((Γ.relabel σV σH).g.pair (σH hk)))
      (σ (σH.symm ((Γ.relabel σV σH).g.pair (σH hk)))).1 =
        spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1 := by
    erw [relabel_pair]
    exact key _ _ (σH.symm_apply_apply _)
  have hb₀ : spin4 ((Γ.relabel σV σH).g.field (σH h0)) (σ (σH.symm (σH h0))).1 =
      spin4 (Γ.g.field h0) (σ h0).1 := key _ _ (σH.symm_apply_apply _)
  simp only [innerGluonReps, tgtGluonReps, gluonReps_eq_nil hg, gluonReps_eq_nil hg',
    List.filter_nil, List.map_nil, List.sections, List.map_cons, List.append_nil,
    pairPieceLines_nil_unrelabel_of t₀.factorTerm tR.factorTerm hkinF hpF hvF hins hr₀ hrR]
  erw [ha₀, hb₀]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    pairPieceLines_nil_unrelabel_of t₀.factorTerm tR.factorTerm hkinF hpF hvF hins hr₀ hrR]
  rfl

/-- **[R.15a.3.p2i.r1.h59] The pair-projected pre-integrand [GE.E26c] along a relabelling**,
under the hypotheses of [R.15a.3.p2i.r1.h56], for transported chains [GE.E24u] and a unique
target vertex. -/
theorem preIntegrandPPD_unrelabel_of (hkin : tR.kin = t₀.kin)
    (hlp : tR.leadingPower = t₀.leadingPower)
    (hpF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L)
    (hvF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.vertexMom (σH h) L = t₀.factorTerm.vertexMom h L)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L)
    (hins : ∀ h, tR.ins (σH h) = t₀.ins h)
    (hr₀ : ∀ h, t₀.res h = none := by exact fun _ => rfl)
    (hrR : ∀ h, tR.res h = none := by exact fun _ => rfl) (hg : ∀ h, Γ.g.field h ≠ .gluon)
    {hl hr : Fin Γ.g.nH} (hpR : tR.pairProj = [.quark (σH hl) (σH hr)])
    (hp₀ : t₀.pairProj = [.quark hl hr])
    (hcl : closedFermionLoops (Γ := Γ.relabel σV σH) = closedFermionLoops (Γ := Γ))
    (hcol : ∀ σ : Assign Γ,
      colorFactorD tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀ σ)
    {vT : Fin Γ.g.nV} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (htf : ∀ (σ : Assign Γ) (L : FullLoop Γ),
      targetFactor tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) L (σV vT) =
        targetFactor t₀ σ L vT)
    {hs : List (Fin Γ.g.nH)} (hc₀ : pairChain t₀ = some hs)
    (hcR : pairChain tR = some (hs.map σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandPPD tR H η d = preIntegrandPPD t₀ ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) ht
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl])
      (fun v _ hv => (ht v).1 (by simpa using hv))
  unfold preIntegrandPPD
  rw [hcR, hc₀, hf1, hf2]
  dsimp only
  rw [hpR, hp₀]
  erw [pairOnTargets_relabel]
  split_ifs
  · exact preIntegrandPPT_unrelabel_of t₀ tR hkin hlp hpF hvF hp hv hins hr₀ hrR hg hpR hp₀ hcl hcol vT htf H η d hs
  · exact preIntegrandPPN_unrelabel_of t₀ tR hkin hlp hpF hvF hp hv hins hr₀ hrR hg hpR hp₀ hcl hcol vT htf H η d hs

end DISFact.GE

namespace DISFact.CtGraphs

open DISFact.GE

/-- **[R.15a.3.p2i.r1.h60] Pair analogue of [R.15a.3.p2i.h44]**: the pre-integrand [GE.E26] of
the approximated base term [R.15a.3.p2i.r1.h23] of a labelling of a counterterm handbag at the
mapped region equals that of the approximated base term of the handbag with the pulled-back
routing, at the same hard split. -/
theorem preIntegrandD_approx_ctHandbag_relabel {nf : ℕ} (f : Fin nf) {Γ : CutGraph nf}
    (hΓ : Γ = ctCurrentLeft f ∨ Γ = ctCurrentRight f ∨ Γ = ctQuarkLeft f ∨ Γ = ctQuarkRight f ∨
      Γ = antiCtCurrentLeft f ∨ Γ = antiCtCurrentRight f ∨ Γ = antiCtQuarkLeft f ∨
      Γ = antiCtQuarkRight f)
    {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) :
    preIntegrandD (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
            (Term.base k R))))) H η d =
      preIntegrandD (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R.unrelabel))))) ⟨H.dir, H.loops, H.lsq, H.extra⟩
        η d := by
  have hn : 0 < Γ.g.nV := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  let vT : Fin Γ.g.nV := ⟨0, hn⟩
  have ht : ∀ v, Γ.g.kind v = .target ↔ v = vT := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro v <;> fin_cases v <;> simp (config := {decide := true})
  have hT : ∃ a c, (hList Γ vT).Perm [a, c] ∧ Γ.side (Γ.g.vtx (Γ.g.pair a)) = true ∧
      Γ.side (Γ.g.vtx (Γ.g.pair c)) = false := by
    dsimp only [vT]
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, _, .refl _, by simp (config := {decide := true}),
        by simp (config := {decide := true})⟩
  obtain ⟨a, c, hpe, ha, hc⟩ := hT
  have hg : ∀ h, Γ.g.field h ≠ .gluon := by
    rcases hΓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro h <;> fin_cases h <;> simp (config := {decide := true}) [FieldKind.dual]
  obtain ⟨hs, h2, h1⟩ := openChain_ctHandbag_relabel f hΓ (σV := σV) k hk R
  obtain ⟨hz1, hz2⟩ := closedFermionLoops_ctHandbag_relabel f hΓ σV σH
  set t₀ : Term Γ := addPair (.quark hl hr) (kGluonsExcept A ∅
    (onShellHard (momProj A (Term.base k R.unrelabel)))) with ht₀
  set tR : Term (Γ.relabel σV σH) := addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
    (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
      (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
        (Term.base k R)))) with htR
  have hkin : tR.kin = t₀.kin := rfl
  have hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.propMom (σH h) L = t₀.propMom h L :=
    fun h L => propMom_approx_relabel k R A hl hr h L
  have hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), tR.vertexMom (σH h) L = t₀.vertexMom h L :=
    fun h L => vertexMom_momProj_base_unrelabel k R A h L
  have hpF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.propMom (σH h) L = t₀.factorTerm.propMom h L :=
    fun h L => propMom_approx_relabel { k with leadingPower := k.leadingPower || true } R A hl hr h L
  have hvF : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ),
      tR.factorTerm.vertexMom (σH h) L = t₀.factorTerm.vertexMom h L :=
    fun h L => vertexMom_momProj_base_unrelabel { k with leadingPower := k.leadingPower || true } R A h L
  have hins : ∀ h, tR.ins (σH h) = t₀.ins h := fun _ => rfl
  have hpR : tR.pairProj = [.quark (σH hl) (σH hr)] := rfl
  have hp₀ : t₀.pairProj = [.quark hl hr] := rfl
  have hcol : ∀ σ : Assign Γ,
      colorFactorD tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) = colorFactorD t₀ σ :=
    fun σ => colorFactorD_ctHandbag_relabel f hΓ σV σH t₀ tR hkin σ
  have htf : ∀ (σ : Assign Γ) (L : FullLoop Γ),
      targetFactor tR (fun e => σ (σH.symm e) : Assign (Γ.relabel σV σH)) L (σV vT) =
        targetFactor t₀ σ L vT :=
    fun σ L => targetFactor_unrelabel_two_of t₀ tR hkin hv rfl rfl σ L vT hpe ha hc
  have hc := pairChain_approx_relabel k R A hl hr hs h1 h2
  rw [preIntegrandD_of_pairProj tR hk (by simp [hpR]),
    preIntegrandD_of_pairProj t₀ hk (by simp [hp₀])]
  cases hc₀ : pairChain t₀ with
  | none =>
    have hcR : pairChain tR = none := by erw [hc, hc₀]; rfl
    unfold preIntegrandPPD
    rw [hcR, hc₀]
    simp only [preIntegrandGD, openChainG_eq_none_of_pairProj tR (by simp [hpR]),
      openChainG_eq_none_of_pairProj t₀ (by simp [hp₀])]
  | some hs' =>
    have hcR : pairChain tR = some (hs'.map σH) := by erw [hc, hc₀]; rfl
    exact preIntegrandPPD_unrelabel_of t₀ tR hkin rfl hpF hvF hp hv hins (fun _ => rfl)
      (fun _ => rfl) hg hpR hp₀ (hz1.trans hz2.symm)
      hcol ht htf hc₀ hcR H η d

end DISFact.CtGraphs
