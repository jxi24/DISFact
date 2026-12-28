import DISFact.Assembly.RelabelRemainder
import DISFact.Graphs.BridgeGggFour
import DISFact.Assembly.CtHandbagRelabelApprox

/-!
# Term transport along a relabelling (V6 step (A) of [R.15a.3.p2] at k = 2)

The structural transport `Term (Γ.relabel σV σH) → Term Γ` ([R.15a.3.p2.v49]) moves every field of a
factorized term [GE.12] along the vertex / half-edge relabelling (same loops), and commutes with the
approximator [RG.11.d8] ([R.15a.3.p2.v54]). Ladder: `NOTES/blockers/B62.md`, "V6 route".
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}
  {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v49a]** A residue rule [GE.11g] of the relabelled graph, pulled back. -/
def LineRes.unrelabel : LineRes (Γ.relabel σV σH) → LineRes Γ
  | .cut => .cut
  | .prop => .prop
  | .num g => .num (σH.symm g)

/-- **[R.15a.3.p2.v49b]** A pair projection [GE.11d] of the relabelled graph, pulled back. -/
def PairProj.unrelabel : PairProj (Γ.relabel σV σH) → PairProj Γ
  | .quark hL hR => .quark (σH.symm hL) (σH.symm hR)
  | .gluon hL hR => .gluon (σH.symm hL) (σH.symm hR)

/-- **[R.15a.3.p2.v49e]** The pull-back [R.15a.3.p2.v49b] of a quark pair at mapped labels. -/
theorem PairProj.unrelabel_quark (a b : Fin Γ.g.nH) :
    PairProj.unrelabel (σV := σV) (σH := σH) (.quark (σH a) (σH b)) = .quark a b :=
  congrArg₂ PairProj.quark (σH.symm_apply_apply a) (σH.symm_apply_apply b)

/-- **[R.15a.3.p2.v49f]** The pull-back [R.15a.3.p2.v49b] of a gluon pair at mapped labels. -/
theorem PairProj.unrelabel_gluon (a b : Fin Γ.g.nH) :
    PairProj.unrelabel (σV := σV) (σH := σH) (.gluon (σH a) (σH b)) = .gluon a b :=
  congrArg₂ PairProj.gluon (σH.symm_apply_apply a) (σH.symm_apply_apply b)

/-- **[R.15a.3.p2.v49c]** A PDF-counterterm replacement [GE.11c] of the relabelled graph, pulled
back. -/
def PdfCt.unrelabel (p : PdfCt (Γ.relabel σV σH)) : PdfCt Γ :=
  ⟨p.A.map σV.symm.toEmbedding, p.b, p.kernel⟩

/-- **[R.15a.3.p2.v49d]** A UV subtraction [GE.11f] of the relabelled graph (same loops). -/
def UVSub.unrelabel (u : UVSub (Γ.relabel σV σH)) : UVSub Γ := ⟨u.loop, u.kind⟩

/-- **[R.15a.3.p2.v49] Term transport along a relabelling:** a term [GE.12] of `Γ.relabel σV σH`,
pulled back to `Γ` (same loops): the routing by [GE.E33ab.h9], vertex data at `σV v`, half-edge data
at `σH h`, half-edge labels by `σH⁻¹`, vertex sets by `σV⁻¹`. -/
def Term.unrelabel (t : Term (Γ.relabel σV σH)) : Term Γ where
  kin := t.kin
  route := t.route.unrelabel
  vsub v := t.vsub (σV v)
  lsub h := t.lsub (σH h)
  ins h := t.ins (σH h)
  gnum h := t.gnum (σH h)
  pdfCt := t.pdfCt.map PdfCt.unrelabel
  pairProj := t.pairProj.map PairProj.unrelabel
  uvSub := t.uvSub.map UVSub.unrelabel
  blobMap := t.blobMap.map σH.symm
  hardPlus := t.hardPlus
  leadingPower := t.leadingPower
  res h := (t.res (σH h)).map LineRes.unrelabel

/-- **[R.15a.3.p2.v50]** The hard-cut coordinate [RG.11.d12] reads only the routing. -/
theorem targetLoop_congr_route {G : CutGraph nf} {t t' : Term G} (h : t.route = t'.route) :
    targetLoop t = targetLoop t' := by
  have hc : coordLoop t = coordLoop t' := by funext x; simp only [coordLoop, h]
  have hs : solveStep t = solveStep t' := by
    funext a b x; simp only [solveStep, hc, h]
  have hg : tgtLoop t = tgtLoop t' := by funext j; simp only [tgtLoop, h]
  have hG : solveLoopsGreedy t = solveLoopsGreedy t' := by simp only [solveLoopsGreedy, hc, hs]
  have hM : solveMat t = solveMat t' := by funext l a b; simp only [solveMat, h]
  have hC : solveCands t = solveCands t' := by simp only [solveCands, h]
  simp only [targetLoop, solveLoops, hG, hM, hC, hg]

/-- **[R.15a.3.p2.v51]** The hard-cut coordinate of a pulled-back term is that of the term. -/
theorem targetLoop_unrelabel (t : Term (Γ.relabel σV σH)) :
    targetLoop t.unrelabel = targetLoop t :=
  (targetLoop_congr_route (t' := Term.base t.kin t.route.unrelabel) rfl).trans
    ((targetLoop_base_unrelabel t.kin t.route).symm.trans (targetLoop_congr_route rfl))

/-- **[R.15a.3.p2.v52a]** The momentum projection [RG.11.d5] commutes with the pull-back. -/
theorem momProj_unrelabel (A : Finset (Fin Γ.g.nV)) (t : Term (Γ.relabel σV σH)) :
    (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t).unrelabel = momProj A t.unrelabel := by
  have hs := hardSub_unrelabel t.route A
  simp only [Term.unrelabel, momProj]
  congr 1
  · funext v
    have e : (σV v ∈ (A.map σV.toEmbedding : Finset (Fin (Γ.relabel σV σH).g.nV))) ↔ v ∈ A :=
      Finset.mem_map' σV.toEmbedding
    rw [hs]
    split_ifs with h1 h2 h2
    · exact (ite_eq_left h2).symm
    · exact absurd (e.1 h1) h2
    · exact absurd (e.2 h2) h1
    · exact (ite_eq_right h2).symm
  · funext h
    have e : ((Γ.relabel σV σH).g.vtx (σH h) ∉
          (A.map σV.toEmbedding : Finset (Fin (Γ.relabel σV σH).g.nV)) ∧
        (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) ∉
          (A.map σV.toEmbedding : Finset (Fin (Γ.relabel σV σH).g.nV))) ↔
        (Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A) := by
      simp only [relabel_pair, relabel_vtx]
      exact and_congr (not_congr (Finset.mem_map' _)) (not_congr (Finset.mem_map' _))
    rw [hs]
    split_ifs with h1 h2 h2
    · exact (ite_eq_left h2).symm
    · exact absurd (e.1 h1) h2
    · exact absurd (e.2 h2) h1
    · exact (ite_eq_right h2).symm

/-- **[R.15a.3.p2.v52b]** The on-shell hard kinematics [RG.11.d13] commutes with the pull-back. -/
theorem onShellHard_unrelabel (t : Term (Γ.relabel σV σH)) :
    (onShellHard t).unrelabel = onShellHard t.unrelabel := by
  unfold onShellHard
  rw [targetLoop_unrelabel]
  rfl

/-- **[R.15a.3.p2.v52c]** The K-gluon marking [RG.11.d6] commutes with the pull-back. -/
theorem kGluonsExcept_unrelabel (A : Finset (Fin Γ.g.nV)) (S : Finset (Fin Γ.g.nH))
    (t : Term (Γ.relabel σV σH)) :
    (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) (S.map σH.toEmbedding)
      t).unrelabel =
      kGluonsExcept A S t.unrelabel := by
  have hA := (CutGraph.relabelIso Γ σV σH).hardAttach_map A
  simp only [Term.unrelabel, kGluonsExcept]
  congr 1
  funext h
  have e1 : (σH h ∈ hardAttach (Γ.relabel σV σH) (A.map σV.toEmbedding)) ↔
      h ∈ hardAttach Γ A := by
    erw [hA]; exact Finset.mem_map' σH.toEmbedding
  have e2 : (σH h ∈ (S.map σH.toEmbedding : Finset (Fin (Γ.relabel σV σH).g.nH))) ↔ h ∈ S :=
    Finset.mem_map' σH.toEmbedding
  have e : (σH h ∈ hardAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) ∧
      (Γ.relabel σV σH).g.field (σH h) = .gluon ∧
        σH h ∉ (S.map σH.toEmbedding : Finset (Fin (Γ.relabel σV σH).g.nH))) ↔
      (h ∈ hardAttach Γ A ∧ Γ.g.field h = .gluon ∧ h ∉ S) := by
    rw [relabel_field]; exact and_congr e1 (and_congr Iff.rfl (not_congr e2))
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.1 h1) h2
  · exact absurd (e.2 h2) h1
  · rfl

/-- **[R.15a.3.p2.v52d]** Adding a pair projection [RG.11.d7] commutes with the pull-back. -/
theorem addPair_unrelabel (p : PairProj (Γ.relabel σV σH)) (t : Term (Γ.relabel σV σH)) :
    (addPair p t).unrelabel = addPair p.unrelabel t.unrelabel := by
  have h : ((addPair p t).unrelabel).pairProj = (addPair p.unrelabel t.unrelabel).pairProj := by
    refine (addPair_pairProj_map PairProj.unrelabel σH.symm σH.symm.injective (fun q y => ?_) p rfl).symm
    have key : ∀ a b : Fin (Γ.relabel σV σH).g.nH,
        y ∈ [σH.symm a, Γ.g.pair (σH.symm a), σH.symm b, Γ.g.pair (σH.symm b)] ↔
          ∃ x ∈ [a, (Γ.relabel σV σH).g.pair a, b, (Γ.relabel σV σH).g.pair b], σH.symm x = y := by
      intro a b
      have hp : ∀ c : Fin (Γ.relabel σV σH).g.nH,
          σH.symm ((Γ.relabel σV σH).g.pair c) = Γ.g.pair (σH.symm c) := fun c => σH.symm_apply_apply _
      constructor
      · intro h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h | h
        · exact ⟨a, by simp, h.symm⟩
        · exact ⟨_, by simp, (hp a).trans h.symm⟩
        · exact ⟨b, by simp, h.symm⟩
        · exact ⟨_, by simp, (hp b).trans h.symm⟩
      · rintro ⟨x, hx, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact List.mem_cons_self
        · rw [hp]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rw [hp]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    cases q with
    | quark a b => exact key a b
    | gluon a b => exact key a b
  exact congrArg (fun ps => { t.unrelabel with pairProj := ps }) h

/-- **[R.15a.3.p2.v53a]** Quark attachments [RG.11.d9] transport along the relabelling. -/
theorem quarkAttach_relabel (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) s =
      (quarkAttach Γ A s).map σH.toEmbedding := by
  have hatt := (CutGraph.relabelIso Γ σV σH).attachments_map A s
  ext h'
  obtain ⟨h, rfl⟩ := σH.surjective h'
  have e1 : σH h ∈ (Γ.relabel σV σH).attachments (A.map σV.toEmbedding) s ↔
      h ∈ Γ.attachments A s := by
    erw [hatt]; exact Finset.mem_map' σH.toEmbedding
  refine Iff.trans ?_ (Finset.mem_map' σH.toEmbedding).symm
  unfold quarkAttach
  refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
  exact and_congr e1 (Iff.of_eq (congrArg CutGraph.isQuarkLike (relabel_field Γ σV σH h)))

/-- **[R.15a.3.p2.v53b]** Gluon attachments [RG.11.d10] transport along the relabelling. -/
theorem gluonAttach_relabel (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    gluonAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) s =
      (gluonAttach Γ A s).map σH.toEmbedding := by
  have hatt := (CutGraph.relabelIso Γ σV σH).attachments_map A s
  ext h'
  obtain ⟨h, rfl⟩ := σH.surjective h'
  have e1 : σH h ∈ (Γ.relabel σV σH).attachments (A.map σV.toEmbedding) s ↔
      h ∈ Γ.attachments A s := by
    erw [hatt]; exact Finset.mem_map' σH.toEmbedding
  refine Iff.trans ?_ (Finset.mem_map' σH.toEmbedding).symm
  unfold gluonAttach
  refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
  exact and_congr e1 (Iff.of_eq (congrArg (· = FieldKind.gluon) (relabel_field Γ σV σH h)))

/-- **[R.15a.3.p2.v53c]** Physical-gluon candidates [RG.11.d14] transport along the relabelling. -/
theorem physGluonAttach_relabel (A : Finset (Fin Γ.g.nV)) (s : Bool) :
    physGluonAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) s =
      (physGluonAttach Γ A s).map σH.toEmbedding := by
  have hg := gluonAttach_relabel (σV := σV) (σH := σH) A s
  ext h'
  obtain ⟨h, rfl⟩ := σH.surjective h'
  have e1 : σH h ∈ gluonAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) s ↔
      h ∈ gluonAttach Γ A s := by
    erw [hg]; exact Finset.mem_map' σH.toEmbedding
  refine Iff.trans ?_ (Finset.mem_map' σH.toEmbedding).symm
  unfold physGluonAttach
  refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
  exact and_congr e1 (not_congr ((CutGraph.relabelIso Γ σV σH).isCut_iff h))

/-- **[R.15a.3.p2.v54a]** [RG.11.d8] with one quark attachment on each side. -/
theorem approxTerm_eq_quark {G : CutGraph nf} (A : Finset (Fin G.g.nV)) (t : Term G)
    {a b : Fin G.g.nH} (hL : quarkAttach G A true = {a}) (hR : quarkAttach G A false = {b}) :
    approxTerm A t =
      Finsupp.single (addPair (.quark a b) (kGluonsExcept A ∅ (onShellHard (momProj A t)))) 1 := by
  unfold approxTerm
  rw [hL, hR, Finset.toList_singleton, Finset.toList_singleton]

/-- **[R.15a.3.p2.v54b]** [RG.11.d8] without quark attachments. -/
theorem approxTerm_eq_empty {G : CutGraph nf} (A : Finset (Fin G.g.nV)) (t : Term G)
    (hL : quarkAttach G A true = ∅) (hR : quarkAttach G A false = ∅) :
    approxTerm A t = if t.pairProj.isEmpty then
      ∑ gl ∈ physGluonAttach G A true, ∑ gr ∈ physGluonAttach G A false, Finsupp.single
        (addPair (.gluon gl gr) (kGluonsExcept A {G.g.pair gl, G.g.pair gr}
          (onShellHard (momProj A t)))) 1
    else Finsupp.single (kGluonsExcept A ∅ (onShellHard (momProj A t))) 1 := by
  unfold approxTerm
  rw [hL, hR, Finset.toList_empty]

/-- **[R.15a.3.p2.v54c]** [RG.11.d8] in the remaining case. -/
theorem approxTerm_eq_else {G : CutGraph nf} (A : Finset (Fin G.g.nV)) (t : Term G)
    (h1 : ¬ ∃ a b, quarkAttach G A true = {a} ∧ quarkAttach G A false = {b})
    (h2 : ¬ (quarkAttach G A true = ∅ ∧ quarkAttach G A false = ∅)) :
    approxTerm A t = Finsupp.single (kGluonsExcept A ∅ (onShellHard (momProj A t))) 1 := by
  unfold approxTerm
  split
  next hl hr hL hR =>
    exact absurd ⟨hl, hr, Finset.toList_eq_singleton_iff.1 hL,
      Finset.toList_eq_singleton_iff.1 hR⟩ h1
  next hL hR => exact absurd ⟨Finset.toList_eq_nil.1 hL, Finset.toList_eq_nil.1 hR⟩ h2
  · rfl

/-- **[R.15a.3.p2.v54] The approximator commutes with the pull-back:** the terms of
[RG.11.d8] for the mapped vertex set of the relabelled graph, pulled back, are the terms of
[RG.11.d8] for `A` of the pulled-back term. -/
theorem approxTerm_unrelabel (A : Finset (Fin Γ.g.nV)) (t : Term (Γ.relabel σV σH)) :
    Finsupp.mapDomain Term.unrelabel
        (approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t) =
      approxTerm A t.unrelabel := by
  have h1 : (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t)).unrelabel =
      onShellHard (momProj A t.unrelabel) := by
    rw [onShellHard_unrelabel, momProj_unrelabel]
  have hk : ∀ S : Finset (Fin Γ.g.nH), (kGluonsExcept (Γ := Γ.relabel σV σH)
      (A.map σV.toEmbedding) (S.map σH.toEmbedding)
        (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t))).unrelabel =
      kGluonsExcept A S (onShellHard (momProj A t.unrelabel)) := fun S => by
    rw [kGluonsExcept_unrelabel, h1]
  have h0 : (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
      (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t))).unrelabel =
      kGluonsExcept A ∅ (onShellHard (momProj A t.unrelabel)) := hk ∅
  have hq := fun s => quarkAttach_relabel (σV := σV) (σH := σH) A s
  have hpg := fun s => physGluonAttach_relabel (σV := σV) (σH := σH) A s
  by_cases hQ : ∃ a b, quarkAttach Γ A true = {a} ∧ quarkAttach Γ A false = {b}
  · obtain ⟨a, b, ha, hb⟩ := hQ
    rw [approxTerm_eq_quark A t.unrelabel ha hb,
      approxTerm_eq_quark (G := Γ.relabel σV σH) (A.map σV.toEmbedding) t (a := σH a) (b := σH b)
        (by rw [hq, ha]; exact Finset.map_singleton _ _)
        (by rw [hq, hb]; exact Finset.map_singleton _ _),
      Finsupp.mapDomain_single, addPair_unrelabel, h0]
    exact congrArg (fun p => Finsupp.single (addPair p _) (1 : ℂ)) (PairProj.unrelabel_quark a b)
  by_cases hE : quarkAttach Γ A true = ∅ ∧ quarkAttach Γ A false = ∅
  · rw [approxTerm_eq_empty A t.unrelabel hE.1 hE.2,
      approxTerm_eq_empty (G := Γ.relabel σV σH) (A.map σV.toEmbedding) t
        (by rw [hq, hE.1]; exact Finset.map_empty _) (by rw [hq, hE.2]; exact Finset.map_empty _)]
    have hp : t.unrelabel.pairProj.isEmpty = t.pairProj.isEmpty := by
      simp [Term.unrelabel]
    rw [hp]
    split_ifs
    · rw [Finsupp.mapDomain_finsetSum, hpg true]
      refine (Finset.sum_map _ σH.toEmbedding _).trans ?_
      refine Finset.sum_congr rfl fun gl _ => ?_
      rw [Finsupp.mapDomain_finsetSum, hpg false]
      refine (Finset.sum_map _ σH.toEmbedding _).trans ?_
      refine Finset.sum_congr rfl fun gr _ => ?_
      rw [Finsupp.mapDomain_single, addPair_unrelabel]
      have hS : ({(Γ.relabel σV σH).g.pair (σH.toEmbedding gl),
          (Γ.relabel σV σH).g.pair (σH.toEmbedding gr)} : Finset (Fin (Γ.relabel σV σH).g.nH)) =
          ({Γ.g.pair gl, Γ.g.pair gr} : Finset (Fin Γ.g.nH)).map σH.toEmbedding := by
        rw [Finset.map_insert, Finset.map_singleton]
        simp only [Equiv.coe_toEmbedding, relabel_pair]
        rfl
      exact congrArg₂ (fun p u => Finsupp.single (addPair p u) (1 : ℂ))
        (PairProj.unrelabel_gluon gl gr)
        ((congrArg (fun S => (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) S
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t))).unrelabel)
          hS).trans (hk _))
    · rw [Finsupp.mapDomain_single, h0]
  · rw [approxTerm_eq_else A t.unrelabel hQ hE,
      approxTerm_eq_else (G := Γ.relabel σV σH) (A.map σV.toEmbedding) t ?_ ?_,
      Finsupp.mapDomain_single, h0]
    · rintro ⟨a, b, ha, hb⟩
      apply hQ
      obtain ⟨a0, rfl⟩ := σH.surjective a
      obtain ⟨b0, rfl⟩ := σH.surjective b
      refine ⟨a0, b0, ?_, ?_⟩
      · exact Finset.map_injective σH.toEmbedding
          ((hq true).symm.trans (ha.trans (Finset.map_singleton σH.toEmbedding a0).symm))
      · exact Finset.map_injective σH.toEmbedding
          ((hq false).symm.trans (hb.trans (Finset.map_singleton σH.toEmbedding b0).symm))
    · rintro ⟨ha, hb⟩
      exact hE ⟨Finset.map_eq_empty.1 ((hq true).symm.trans ha),
        Finset.map_eq_empty.1 ((hq false).symm.trans hb)⟩

/-- **[R.15a.3.p2.v55a]** Over the representatives `h < p h` of a fixed-point free involution `p`,
an `any` test of pair-symmetric predicates sees every element. -/
theorem any_pairReps {n : ℕ} (p : Fin n → Fin n) (hinv : ∀ h, p (p h) = h) (hne : ∀ h, p h ≠ h)
    (c f : Fin n → Bool) (hc : ∀ h, c (p h) = c h) (hf : ∀ h, f (p h) = f h) :
    (((List.finRange n).filter fun h => decide (h < p h) && c h).any f = true) ↔
      ∃ h, c h = true ∧ f h = true := by
  simp only [List.any_eq_true, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h, ⟨-, h1⟩, h2⟩
    exact ⟨h, h1, h2⟩
  · rintro ⟨h, h1, h2⟩
    rcases lt_or_gt_of_ne (hne h) with hl | hl
    · exact ⟨p h, ⟨by rw [hinv]; exact hl, by rw [hc]; exact h1⟩, by rw [hf]; exact h2⟩
    · exact ⟨h, ⟨hl, h1⟩, h2⟩

/-- **[R.15a.3.p2.v55b]** The representatives `h < p h` of a fixed-point free involution are half
of the elements. -/
theorem two_mul_length_pairReps {n : ℕ} (p : Fin n → Fin n) (hinv : ∀ h, p (p h) = h)
    (hne : ∀ h, p h ≠ h) (c : Fin n → Bool) (hc : ∀ h, c (p h) = c h) :
    2 * ((List.finRange n).filter fun h => decide (h < p h) && c h).length =
      (Finset.univ.filter fun h => c h = true).card := by
  have hl : ((List.finRange n).filter fun h => decide (h < p h) && c h).length =
      (Finset.univ.filter fun h => h < p h ∧ c h = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext h
    simp
  have h2 : (Finset.univ.filter fun h => p h < h ∧ c h = true).card =
      (Finset.univ.filter fun h => h < p h ∧ c h = true).card := by
    refine Finset.card_bij' (fun h _ => p h) (fun h _ => p h) ?_ ?_ ?_ ?_
    · intro h hh
      simpa [hinv, hc] using hh
    · intro h hh
      simpa [hinv, hc] using hh
    · intro h _
      exact hinv h
    · intro h _
      exact hinv h
  have h3 : (Finset.univ.filter fun h => c h = true) =
      (Finset.univ.filter fun h => h < p h ∧ c h = true) ∪
        (Finset.univ.filter fun h => p h < h ∧ c h = true) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases lt_or_gt_of_ne (hne h) with hl | hl
    · simp [hl]
    · simp [hl]
  rw [h3, Finset.card_union_of_disjoint, h2, hl, two_mul]
  rw [Finset.disjoint_filter]
  rintro h - ⟨h1, -⟩ ⟨h4, -⟩
  exact lt_asymm h1 h4

/-- **[R.15a.3.p2.v55c]** The `any` test [R.15a.3.p2.v55a] is invariant under a bijection
intertwining the involutions. -/
theorem any_pairReps_equiv {n n' : ℕ} (σ : Fin n ≃ Fin n') (p : Fin n → Fin n)
    (p' : Fin n' → Fin n') (hp : ∀ h, p' (σ h) = σ (p h)) (hinv : ∀ h, p (p h) = h)
    (hne : ∀ h, p h ≠ h) (c f : Fin n → Bool) (c' f' : Fin n' → Bool) (hcc : ∀ h, c' (σ h) = c h)
    (hff : ∀ h, f' (σ h) = f h) (hc : ∀ h, c (p h) = c h) (hf : ∀ h, f (p h) = f h) :
    ((List.finRange n').filter fun h => decide (h < p' h) && c' h).any f' =
      ((List.finRange n).filter fun h => decide (h < p h) && c h).any f := by
  rw [Bool.eq_iff_iff, any_pairReps p hinv hne c f hc hf, any_pairReps p' (σ.forall_congr_right.1
    fun h => by rw [hp, hp, hinv]) (σ.forall_congr_right.1 fun h => by
      rw [hp]; exact fun e => hne h (σ.injective e)) c' f'
    (σ.forall_congr_right.1 fun h => by rw [hp, hcc, hcc, hc])
    (σ.forall_congr_right.1 fun h => by rw [hp, hff, hff, hf])]
  rw [← σ.exists_congr_right]
  simp only [hcc, hff]

/-- **[R.15a.3.p2.v55d]** The number of representatives [R.15a.3.p2.v55b] is invariant under a
bijection intertwining the involutions. -/
theorem length_pairReps_equiv {n n' : ℕ} (σ : Fin n ≃ Fin n') (p : Fin n → Fin n)
    (p' : Fin n' → Fin n') (hp : ∀ h, p' (σ h) = σ (p h)) (hinv : ∀ h, p (p h) = h)
    (hne : ∀ h, p h ≠ h) (c : Fin n → Bool) (c' : Fin n' → Bool) (hcc : ∀ h, c' (σ h) = c h)
    (hc : ∀ h, c (p h) = c h) :
    ((List.finRange n').filter fun h => decide (h < p' h) && c' h).length =
      ((List.finRange n).filter fun h => decide (h < p h) && c h).length := by
  have h1 := two_mul_length_pairReps p hinv hne c hc
  have h2 := two_mul_length_pairReps p' (σ.forall_congr_right.1
    fun h => by rw [hp, hp, hinv]) (σ.forall_congr_right.1 fun h => by
      rw [hp]; exact fun e => hne h (σ.injective e)) c'
    (σ.forall_congr_right.1 fun h => by rw [hp, hcc, hcc, hc])
  have h3 : (Finset.univ.filter fun h => c' h = true).card =
      (Finset.univ.filter fun h => c h = true).card :=
    (Finset.card_equiv σ fun h => by simp [hcc]).symm
  omega

/-- **[R.15a.3.p2.v55e]** The decision of [GE.19a] on one loop, as a function of its five tests and
the number of lines. -/
def uvSubPick {G : CutGraph nf} (u : Fin G.g.loops) (bT bCut bQ bG bJ : Bool) (n : ℕ) :
    Option (UVSub G) :=
  if bT || bCut then none
  else if n == 2 && bQ && bG then some ⟨u, .selfEnergy⟩
  else if n == 3 && bJ then some ⟨u, .vertex⟩
  else none

/-- **[R.15a.3.p2.v55f]** [R.15a.3.p2.v55e] commutes with the pull-back [R.15a.3.p2.v49d]. -/
theorem uvSubPick_unrelabel (u : Fin Γ.g.loops) (bT bCut bQ bG bJ : Bool) (n : ℕ) :
    (uvSubPick (G := Γ.relabel σV σH) u bT bCut bQ bG bJ n).map UVSub.unrelabel =
      uvSubPick (G := Γ) u bT bCut bQ bG bJ n := by
  unfold uvSubPick
  split_ifs <;> rfl

/-- **[R.15a.3.p2.v55g]** The quark-line test of [GE.19a]. -/
def isQuarkB : FieldKind nf → Bool
  | .quark _ | .antiquark _ => true
  | _ => false

/-- **[R.15a.3.p2.v55h]** The lines of loop `u` in [GE.19a]. -/
def loopLines {G : CutGraph nf} (R : MomentumRouting G) (u : Fin G.g.loops) : List (Fin G.g.nH) :=
  (List.finRange G.g.nH).filter fun h => decide (h < G.g.pair h) && R.loopCoeff h u != 0

/-- **[R.15a.3.p2.v55i]** [GE.19a] in terms of [R.15a.3.p2.v55e]. -/
theorem uvSubsOf_eq_pick {G : CutGraph nf} (R : MomentumRouting G) :
    uvSubsOf R = (List.finRange G.g.loops).filterMap fun u => uvSubPick u
      ((loopLines R u).any fun h =>
        G.g.kind (G.g.vtx h) == .target || G.g.kind (G.g.vtx (G.g.pair h)) == .target)
      ((loopLines R u).any (Canon.isCut G))
      ((loopLines R u).any fun h => isQuarkB (G.g.field h))
      ((loopLines R u).any fun h => G.g.field h == .gluon)
      ((loopLines R u).any fun h => (G.g.kind (G.g.vtx h)).photonFlavor.isSome ||
        (G.g.kind (G.g.vtx (G.g.pair h))).photonFlavor.isSome)
      (loopLines R u).length := rfl

/-- **[R.15a.3.p2.v55j]** A pair-symmetric `any` test on the lines of a loop is invariant under the
relabelling. -/
theorem any_loopLines_unrelabel (hne : ∀ h, Γ.g.pair h ≠ h) (R : MomentumRouting (Γ.relabel σV σH))
    (u : Fin Γ.g.loops) (f : Fin Γ.g.nH → Bool) (f' : Fin (Γ.relabel σV σH).g.nH → Bool)
    (hff : ∀ h, f' (σH h) = f h) (hf : ∀ h, f (Γ.g.pair h) = f h) :
    (loopLines R u).any f' = (loopLines R.unrelabel u).any f :=
  any_pairReps_equiv σH Γ.g.pair (Γ.relabel σV σH).g.pair (fun h => relabel_pair Γ σV σH h)
    Γ.g.pair_invol hne (fun h => R.unrelabel.loopCoeff h u != 0) f (fun h => R.loopCoeff h u != 0)
    f' (fun _ => rfl) hff
    (fun h => by rw [R.unrelabel.pair_loop h, Pi.neg_apply, Bool.eq_iff_iff]; simp) hf

/-- **[R.15a.3.p2.v55k]** The number of lines of a loop is invariant under the relabelling. -/
theorem length_loopLines_unrelabel (hne : ∀ h, Γ.g.pair h ≠ h)
    (R : MomentumRouting (Γ.relabel σV σH)) (u : Fin Γ.g.loops) :
    (loopLines R u).length = (loopLines R.unrelabel u).length :=
  length_pairReps_equiv σH Γ.g.pair (Γ.relabel σV σH).g.pair (fun h => relabel_pair Γ σV σH h)
    Γ.g.pair_invol hne (fun h => R.unrelabel.loopCoeff h u != 0) (fun h => R.loopCoeff h u != 0)
    (fun _ => rfl)
    (fun h => by rw [R.unrelabel.pair_loop h, Pi.neg_apply, Bool.eq_iff_iff]; simp)

/-- **[R.15a.3.p2.v55l] The UV subtractions [GE.19a] commute with the pull-back** on a well-formed
graph: the representative `h < pair h` of a line changes under relabelling, so the tests must be
pair-symmetric, which uses `field (pair h) = dual`. -/
theorem uvSubsOf_unrelabel (hwf : Γ.g.WellFormed) (R : MomentumRouting (Γ.relabel σV σH)) :
    (uvSubsOf R).map UVSub.unrelabel = uvSubsOf R.unrelabel := by
  rw [uvSubsOf_eq_pick, uvSubsOf_eq_pick, List.map_filterMap]
  refine List.filterMap_congr fun u _ => ?_
  refine (uvSubPick_unrelabel (Γ := Γ) (σV := σV) (σH := σH) u _ _ _ _ _ _).trans ?_
  have hne := hwf.no_external
  rw [length_loopLines_unrelabel hne R u]
  congr 1
  · refine any_loopLines_unrelabel hne R u _ _ (fun h => ?_) fun h => ?_
    · simp only [relabel_pair, relabel_vtx, relabel_kind]
    · simp only [Γ.g.pair_invol]; exact Bool.or_comm _ _
  · exact any_loopLines_unrelabel hne R u _ _ (fun h => isCut_relabel Γ σV σH h)
      fun h => isCut_pair h
  · refine any_loopLines_unrelabel hne R u _ _ (fun h => ?_) fun h => ?_
    · exact congrArg isQuarkB (relabel_field Γ σV σH h)
    · rw [hwf.dual]; cases Γ.g.field h <;> rfl
  · refine any_loopLines_unrelabel hne R u _ _ (fun h => ?_) fun h => ?_
    · exact congrArg (· == FieldKind.gluon) (relabel_field Γ σV σH h)
    · rw [hwf.dual]; cases Γ.g.field h <;> rfl
  · refine any_loopLines_unrelabel hne R u _ _ (fun h => ?_) fun h => ?_
    · simp only [relabel_pair, relabel_vtx, relabel_kind]
    · simp only [Γ.g.pair_invol]; exact Bool.or_comm _ _

end GE

open Subtraction in
/-- **[R.15a.3.p2.v55] Structural transport of the remainder UV value, from the value of one term**
for a well-formed graph: it holds if [R.15a.d1b] is invariant
under the pull-back [R.15a.3.p2.v49] on a class `P` of terms that contains the base term and is
stable under [RG.11.d8]. -/
theorem remainderUVValueDAt_unrelabel_of_term (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (Γ : CutGraph th.nf)
    (hwf : Γ.g.WellFormed) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (i : StructFn) (x Q μr : ℝ) (R' : GE.MomentumRouting (Γ.relabel σV σH))
    (P : GE.Term (Γ.relabel σV σH) → Prop)
    (hbase : P { GE.Term.base (GE.disKin th ct T i x Q μr) R' with uvSub := GE.uvSubsOf R' })
    (hstep : ∀ (R : Region (Γ.relabel σV σH)) (t : GE.Term (Γ.relabel σV σH)), P t →
      ∀ t' ∈ (approxTerm R.A t).support, P t')
    (hval : ∀ t, P t → termUVValueD D t.unrelabel = termUVValueD D t) :
    remainderUVValueDAt D th ct T (Γ.relabel σV σH) i x Q μr R' =
      remainderUVValueDAt D th ct T Γ i x Q μr R'.unrelabel := by
  classical
  let φ : GE.GraphExpr (Γ.relabel σV σH) →+ GE.GraphExpr Γ :=
    Finsupp.mapDomain.addMonoidHom GE.Term.unrelabel
  let S : Submodule ℂ (GE.GraphExpr (Γ.relabel σV σH)) := Finsupp.supported ℂ ℂ {t | P t}
  let e : Region (Γ.relabel σV σH) ≃o Region Γ := (CutGraph.relabelIso Γ σV σH).regionIso.symm
  have hb : (Finsupp.single { GE.Term.base (GE.disKin th ct T i x Q μr) R'.unrelabel with
      uvSub := GE.uvSubsOf R'.unrelabel } 1 : GE.GraphExpr Γ) =
      φ (Finsupp.single { GE.Term.base (GE.disKin th ct T i x Q μr) R' with
        uvSub := GE.uvSubsOf R' } 1) := by
    refine Eq.trans ?_ (Finsupp.mapDomain_single).symm
    rw [← GE.uvSubsOf_unrelabel hwf R']
    rfl
  have hT : ∀ R m, (approx T Γ (e R) x Q).toAddMonoidHom (φ m) =
      φ ((approx T (Γ.relabel σV σH) R x Q).toAddMonoidHom m) := by
    intro R m
    obtain ⟨R, rfl⟩ := e.symm.surjective R
    rw [OrderIso.apply_symm_apply]
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single t c =>
      change approx T Γ R x Q (Finsupp.mapDomain _ (Finsupp.single t c)) =
        Finsupp.mapDomain _ (approx T (Γ.relabel σV σH) (e.symm R) x Q (Finsupp.single t c))
      rw [Finsupp.mapDomain_single, approx_single, approx_single, Finsupp.mapDomain_smul]
      exact congrArg (c • ·) (GE.approxTerm_unrelabel R.1 t).symm
  have hS : ∀ R, ∀ m ∈ S.toAddSubgroup,
      (approx T (Γ.relabel σV σH) R x Q).toAddMonoidHom m ∈ S.toAddSubgroup := by
    intro R m hm
    change approx T (Γ.relabel σV σH) R x Q m ∈ S
    rw [approx, Finsupp.linearCombination_apply]
    exact S.sum_mem fun t ht => S.smul_mem _ (hstep R t (hm ht))
  have hmem := Subtraction.remainder_mem S.toAddSubgroup
    (fun R => (approx T (Γ.relabel σV σH) R x Q).toAddMonoidHom) hS
    (Finsupp.single_mem_supported ℂ (1 : ℂ) hbase)
  unfold remainderUVValueDAt
  rw [hb, Subtraction.remainder_map _ _ e φ hT]
  refine Eq.trans ?_ (Finsupp.linearCombination_mapDomain ℂ GE.Term.unrelabel _).symm
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_congr fun t ht => congrArg _ (hval t (hmem ht)).symm

/-- **[R.15a.3.p2.v57] (V6, class form)** The input `hvtx` of [R.15a.3.p2.v29] for
`V = remainderUVValueD …` on the labellings of a well-formed graph `Γ₀` with a vertex, total `q`
source `0` and no cut Wilson line, from the structural transport `hterm` on this class (supplied by
[R.15a.3.p2.v55]) and the routing change `hroute`. Every labelling has a routing
([R.15a.3.p2i.h46]). -/
theorem remainderUVValueD_labellings_of_transport (D : DimReg) (th : QCDTheory)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ₀ : CutGraph th.nf}
    (hwf : Γ₀.g.WellFormed) (hV : 0 < Γ₀.g.nV) (hq : ∑ v, GE.qSource Γ₀ v = 0)
    (hW : GE.Canon.hasCutWilson Γ₀ = false) (i : StructFn) (x Q μr : ℝ)
    (hterm : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)), GE.routing (Γ₀.relabel σV σH) = some R' →
      remainderUVValueDAt D th ct T (Γ₀.relabel σV σH) i x Q μr R' =
        remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel)
    (hroute : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
      (R' : GE.MomentumRouting (Γ₀.relabel σV σH)), GE.routing (Γ₀.relabel σV σH) = some R' →
      remainderUVValueDAt D th ct T Γ₀ i x Q μr R'.unrelabel =
        remainderUVValueD D th ct T Γ₀ i x Q μr) :
    ∀ Γ ∈ CtGraphs.labellings Γ₀,
      remainderUVValueD D th ct T Γ i x Q μr = remainderUVValueD D th ct T Γ₀ i x Q μr := by
  classical
  intro Γ hΓ
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hΓ
  obtain ⟨R', hR'⟩ := CtGraphs.exists_routing_relabel hwf hV hq hW σ.1 σ.2
  rw [remainderUVValueD_eq_at D th ct T _ i x Q μr R' hR', hterm σ.1 σ.2 R' hR',
    hroute σ.1 σ.2 R' hR']

end DISFact
