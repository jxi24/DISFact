import DISFact.Assembly.RelabelRemainder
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
  simp only [targetLoop, solveLoops, hc, hs, hg]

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
    · exact (ite_cond_eq_true _ _ (eq_true h2)).symm
    · exact absurd (e.1 h1) h2
    · exact absurd (e.2 h2) h1
    · exact (ite_cond_eq_false _ _ (eq_false h2)).symm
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
    · exact (ite_cond_eq_true _ _ (eq_true h2)).symm
    · exact absurd (e.1 h1) h2
    · exact absurd (e.2 h2) h1
    · exact (ite_cond_eq_false _ _ (eq_false h2)).symm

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
  simp only [Term.unrelabel, addPair, List.isEmpty_map]
  congr 1
  split_ifs <;> simp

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
  simp only [Finset.mem_filter]
  exact and_congr e1 (by rw [relabel_field])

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
  simp only [Finset.mem_filter]
  exact and_congr e1 (by rw [relabel_field])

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
  simp only [Finset.mem_filter]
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
  have h0 := hk ∅
  rw [Finset.map_empty] at h0
  have hq := fun s => quarkAttach_relabel (σV := σV) (σH := σH) A s
  have hpg := fun s => physGluonAttach_relabel (σV := σV) (σH := σH) A s
  by_cases hQ : ∃ a b, quarkAttach Γ A true = {a} ∧ quarkAttach Γ A false = {b}
  · obtain ⟨a, b, ha, hb⟩ := hQ
    rw [approxTerm_eq_quark A t.unrelabel ha hb,
      approxTerm_eq_quark (A.map σV.toEmbedding) t (a := σH a) (b := σH b)
        (by rw [hq, ha]; exact Finset.map_singleton _ _)
        (by rw [hq, hb]; exact Finset.map_singleton _ _),
      Finsupp.mapDomain_single, addPair_unrelabel, h0]
    rfl
  by_cases hE : quarkAttach Γ A true = ∅ ∧ quarkAttach Γ A false = ∅
  · rw [approxTerm_eq_empty A t.unrelabel hE.1 hE.2,
      approxTerm_eq_empty (A.map σV.toEmbedding) t
        (by rw [hq, hE.1]; exact Finset.map_empty _) (by rw [hq, hE.2]; exact Finset.map_empty _)]
    have hp : t.unrelabel.pairProj.isEmpty = t.pairProj.isEmpty := by
      simp [Term.unrelabel]
    rw [hp]
    split_ifs
    · rw [Finsupp.mapDomain_finset_sum, hpg true, Finset.sum_map]
      refine Finset.sum_congr rfl fun gl _ => ?_
      rw [Finsupp.mapDomain_finset_sum, hpg false, Finset.sum_map]
      refine Finset.sum_congr rfl fun gr _ => ?_
      rw [Finsupp.mapDomain_single, addPair_unrelabel]
      have hS : ({(Γ.relabel σV σH).g.pair (σH.toEmbedding gl),
          (Γ.relabel σV σH).g.pair (σH.toEmbedding gr)} : Finset (Fin (Γ.relabel σV σH).g.nH)) =
          ({Γ.g.pair gl, Γ.g.pair gr} : Finset (Fin Γ.g.nH)).map σH.toEmbedding := by
        rw [Finset.map_insert, Finset.map_singleton]
        simp only [Equiv.coe_toEmbedding, relabel_pair]
      rw [hS, hk]
      rfl
    · rw [Finsupp.mapDomain_single, h0]
  · rw [approxTerm_eq_else A t.unrelabel hQ hE, approxTerm_eq_else (A.map σV.toEmbedding) t ?_ ?_,
      Finsupp.mapDomain_single, h0]
    · rintro ⟨a, b, ha, hb⟩
      apply hQ
      obtain ⟨a0, rfl⟩ := σH.surjective a
      obtain ⟨b0, rfl⟩ := σH.surjective b
      refine ⟨a0, b0, ?_, ?_⟩
      · apply Finset.map_injective σH.toEmbedding
        rw [← hq, ha]; exact (Finset.map_singleton _ _).symm
      · apply Finset.map_injective σH.toEmbedding
        rw [← hq, hb]; exact (Finset.map_singleton _ _).symm
    · rintro ⟨ha, hb⟩
      exact hE ⟨Finset.map_eq_empty.1 ((hq true).symm.trans ha),
        Finset.map_eq_empty.1 ((hq false).symm.trans hb)⟩

end GE

end DISFact
