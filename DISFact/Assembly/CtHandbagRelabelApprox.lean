import DISFact.Assembly.CtHandbagRelabelRegion

/-!
# Approximated terms of relabelled graphs ([R.15a.3.p2i.r1] helpers)

The approximator [RG.11.d8] of a relabelled graph [GE.E33y] at the mapped region `σV A`, applied
to a base term, transports along the pulled-back routing `R.unrelabel` [GE.E33ab.h9]: hard-end
attachments [RG.11.d2], inflow loops [RG.11.d3], the hard-part substitution [RG.11.d4], the
target-leg loop [RG.11.d12], the momenta of the projected term [RG.11.d5] and the quark pair
projection of the approximated term. These are the term-level inputs of the pair-projected
analogue of [R.15a.3.p2i.h44] (B63, Claude session 6).
-/

namespace DISFact

namespace CutGraph.RelabelIso

variable {nf : ℕ} {Γ Γ' : CutGraph nf} (e : RelabelIso Γ Γ')

/-- **[R.15a.3.p2i.r1.h15]** Hard-end attachments [RG.11.d2] transport along an isomorphism. -/
theorem hardAttach_map (A : Finset (Fin Γ.g.nV)) :
    hardAttach Γ' (A.map e.eV.toEmbedding) = (hardAttach Γ A).map e.eH.toEmbedding := by
  ext h'
  obtain ⟨h, rfl⟩ := e.eH.surjective h'
  simp [hardAttach, e.vtx, e.pair]

end CutGraph.RelabelIso

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}
  {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2i.r1.h16a]** Membership in a mapped vertex set of the relabelled graph. -/
theorem mem_map_relabel_iff (A : Finset (Fin Γ.g.nV)) (v : Fin Γ.g.nV) :
    (σV v ∈ (A.map σV.toEmbedding : Finset (Fin (Γ.relabel σV σH).g.nV))) ↔ v ∈ A :=
  Finset.mem_map' σV.toEmbedding

/-- **[R.15a.3.p2i.r1.h16]** The inflow loops [RG.11.d3] of the mapped vertex set for a routing
of the relabelled graph are those of `A` for the pulled-back routing. -/
theorem mem_inflowLoops_unrelabel (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (j : Fin Γ.g.loops) :
    j ∈ inflowLoops (Γ := Γ.relabel σV σH) R (A.map σV.toEmbedding) ↔
      j ∈ inflowLoops R.unrelabel A := by
  have hA := (CutGraph.relabelIso Γ σV σH).hardAttach_map A
  have e1 := Finset.mem_filter (s := (Finset.univ : Finset (Fin (Γ.relabel σV σH).g.loops)))
    (p := fun j => ∃ h ∈ hardAttach (Γ.relabel σV σH) (A.map σV.toEmbedding),
      R.loopCoeff h j ≠ 0) (a := j)
  have e2 := Finset.mem_filter (s := (Finset.univ : Finset (Fin Γ.g.loops)))
    (p := fun j => ∃ h ∈ hardAttach Γ A, R.unrelabel.loopCoeff h j ≠ 0) (a := j)
  refine e1.trans (Iff.trans ?_ e2.symm)
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨h', hh, hne⟩
    erw [hA] at hh
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hh
    exact ⟨a, ha, hne⟩
  · rintro ⟨h, hh, hne⟩
    refine ⟨σH h, ?_, hne⟩
    erw [hA]
    exact Finset.mem_map.2 ⟨h, hh, rfl⟩

/-- **[R.15a.3.p2i.r1.h17]** The hard-part substitution [RG.11.d4] transports along the
relabelling. -/
theorem hardSub_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) (A : Finset (Fin Γ.g.nV)) :
    hardSub (Γ := Γ.relabel σV σH) R (A.map σV.toEmbedding) = hardSub R.unrelabel A := by
  funext j k
  have hc := mem_inflowLoops_unrelabel R A j
  simp only [hardSub]
  by_cases hjk : j = k
  · refine (ite_eq_left hjk).trans (Eq.trans ?_ (ite_eq_left hjk).symm)
    by_cases hm : j ∈ inflowLoops R.unrelabel A
    · exact (ite_eq_left (hc.2 hm)).trans (ite_eq_left hm).symm
    · exact (ite_eq_right (mt hc.1 hm)).trans (ite_eq_right hm).symm
  · exact (ite_eq_right hjk).trans (ite_eq_right hjk).symm

/-- **[RG.11.d12c]** The coordinate test for a cut line commutes with relabelling. -/
private theorem coordLoop_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (c : Fin Γ.g.nH) :
    coordLoop (Term.base k R) (σH c) = coordLoop (Term.base k R.unrelabel) c := by
  unfold coordLoop
  apply List.find?_congr
  intro j _
  have hc (h : Fin Γ.g.nH) : (R.coord j == σH h) = (R.unrelabel.coord j == h) := by
    obtain ⟨y, hy⟩ := σH.surjective (R.coord j)
    show (@BEq.beq (Fin Γ.g.nH) _ (R.coord j) (σH h)) = (σH.symm (R.coord j) == h)
    rw [← hy, Equiv.symm_apply_apply]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact σH.injective.eq_iff)
  simp only [Term.base, relabel_pair, hc]
  rw [eikCoord_unrelabel R j]
  try rfl

/-- **[GE.E14g4]** With a single cut line, the solve loops are its single solve step. -/
private theorem solveLoops_single {G : CutGraph nf} (t : Term G) {x : Fin G.g.nH}
    (hx : cutReps (Γ := G) = [x]) :
    solveLoops t = solveStep t (coordLoop t x).toList [] x := by
  simp only [solveLoops, hx, List.foldl_cons, List.foldl_nil, List.filterMap_cons,
    List.filterMap_nil]
  cases h : coordLoop t x <;> simp [h]

/-- **[R.15a.3.p2i.r1.h18]** The hard-cut coordinate [RG.11.d12] of a relabelled base term is that of
the pulled-back routing. -/
theorem targetLoop_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) :
    targetLoop (Term.base k R) = targetLoop (Term.base k R.unrelabel) := by
  have hlen : (cutReps (Γ := Γ.relabel σV σH)).length = (cutReps (Γ := Γ)).length :=
    (cutReps_relabel_perm (Γ := Γ) (σV := σV) (σH := σH)).length_eq.trans (List.length_map _)
  have he : eikCoord R = eikCoord R.unrelabel := funext fun j => eikCoord_unrelabel R j
  simp only [targetLoop, hlen]
  split
  · rename_i hc1
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hc1
    have hc' : cutReps (Γ := Γ.relabel σV σH) = [(σH c : Fin (Γ.relabel σV σH).g.nH)] :=
      cutReps_relabel_singleton (σV := σV) (σH := σH) hc
    rw [solveLoops_single _ hc', solveLoops_single _ hc]
    unfold solveStep
    rw [coordLoop_base_unrelabel]
    generalize coordLoop (Term.base k R.unrelabel) c = o
    cases o with
    | some j => first | rfl | simp
    | none =>
      simp only [Term.base, he]
      split
      · rename_i j hj
        erw [hj]
        try rfl
      · rename_i hj
        erw [hj]
        try rfl
  apply List.find?_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [tgtLoop, Term.base, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨h, hh⟩
    obtain ⟨a, rfl⟩ := σH.surjective h
    exact ⟨a, by simpa only [relabel_vtx, relabel_kind, MomentumRouting.unrelabel] using! hh⟩
  · rintro ⟨a, ha⟩
    exact ⟨σH a, by
      simpa only [relabel_vtx, relabel_kind, MomentumRouting.unrelabel] using! ha⟩

/-- **[R.15a.3.p2i.r1.h19]** The line substitution of the momentum projection [RG.11.d5] of a
relabelled base term on the image of a half-edge is that of the pulled-back routing. -/
theorem lsub_momProj_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) :
    (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) (Term.base k R)).lsub (σH h) =
      (momProj A (Term.base k R.unrelabel)).lsub h := by
  have hc : ((Γ.relabel σV σH).g.vtx (σH h) ∉ A.map σV.toEmbedding ∧
      (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) ∉
        A.map σV.toEmbedding) ↔
        (Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A) := by
    rw [relabel_pair, relabel_vtx, relabel_vtx]
    exact and_congr (not_congr (mem_map_relabel_iff (σV := σV) (σH := σH) A _))
      (not_congr (mem_map_relabel_iff (σV := σV) (σH := σH) A _))
  simp only [momProj, Term.base]
  erw [hardSub_unrelabel]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

/-- **[R.15a.3.p2i.r1.h20]** The vertex substitution of the momentum projection [RG.11.d5] of a
relabelled base term at the image of a vertex is that of the pulled-back routing. -/
theorem vsub_momProj_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (v : Fin Γ.g.nV) :
    (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) (Term.base k R)).vsub (σV v) =
      (momProj A (Term.base k R.unrelabel)).vsub v := by
  have hc := mem_map_relabel_iff (σV := σV) (σH := σH) A v
  simp only [momProj, Term.base]
  erw [hardSub_unrelabel]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

/-- **[R.15a.3.p2i.r1.h21]** The propagator momentum [GE.12c] of the momentum projection of a
relabelled base term on the image of a half-edge is that of the pulled-back routing. -/
theorem propMom_momProj_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) (Term.base k R)).propMom (σH h) L =
      (momProj A (Term.base k R.unrelabel)).propMom h L := by
  have hl := lsub_momProj_base_unrelabel k R A h
  simp only [Term.propMom] at hl ⊢
  rw [hl]
  rfl

/-- **[R.15a.3.p2i.r1.h22]** The vertex momentum [GE.12b] of the momentum projection of a
relabelled base term at the image of a half-edge is that of the pulled-back routing. -/
theorem vertexMom_momProj_base_unrelabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) (Term.base k R)).vertexMom
        (σH h) L =
      (momProj A (Term.base k R.unrelabel)).vertexMom h L := by
  have hv := vsub_momProj_base_unrelabel k R A (Γ.g.vtx h)
  simp only [Term.vertexMom, relabel_vtx] at hv ⊢
  rw [hv]
  rfl

/-- **[R.15a.3.p2i.r1.h23] The approximated base term of a labelling** [RG.11.d8]: if the
region `A` of `Γ` has the quark attachments `{hl}` and `{hr}`, the approximator of the mapped
region on a base term of the relabelled graph is the single term with the quark pair projection
on `σH hl`, `σH hr`. -/
theorem approxTerm_map_of_quark (A : Finset (Fin Γ.g.nV)) {hl hr : Fin Γ.g.nH}
    (hL : quarkAttach Γ A true = {hl}) (hR : quarkAttach Γ A false = {hr})
    (t : Term (Γ.relabel σV σH)) :
    approxTerm (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t =
      Finsupp.single (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
        (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) t)))) 1 := by
  have h1 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A true
  have h2 := (CutGraph.relabelIso Γ σV σH).quarkAttach_map A false
  rw [hL] at h1
  rw [hR] at h2
  have h1' : (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) true).toList = [σH hl] := by
    erw [h1, Finset.map_singleton, Finset.toList_singleton]
    rfl
  have h2' :
      (quarkAttach (Γ.relabel σV σH) (A.map σV.toEmbedding) false).toList = [σH hr] := by
    erw [h2, Finset.map_singleton, Finset.toList_singleton]
    rfl
  unfold approxTerm
  rw [h1', h2']

/-- **[R.15a.3.p2i.r1.h25]** Membership test of a mapped chain. -/
theorem contains_map_relabel (hs : List (Fin Γ.g.nH)) (a : Fin Γ.g.nH) :
    (hs.map σH : List (Fin (Γ.relabel σV σH).g.nH)).contains (σH a) = hs.contains a := by
  apply Bool.eq_iff_iff.mpr
  change (hs.map σH).contains (σH a) = true ↔ hs.contains a = true
  simp [σH.injective.eq_iff]

/-- **[R.15a.3.p2i.r1.h26]** Position in a mapped chain. -/
theorem idxOf_map_relabel (hs : List (Fin Γ.g.nH)) (a : Fin Γ.g.nH) :
    (hs.map σH : List (Fin (Γ.relabel σV σH).g.nH)).idxOf (σH a) = hs.idxOf a := by
  change (hs.map σH).idxOf (σH a) = hs.idxOf a
  induction hs with
  | nil => rfl
  | cons b t ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases hb : b = a
    · subst hb
      simp
    · have hb' : σH b ≠ σH a := fun h => hb (σH.injective h)
      simp [hb, hb']

/-- **[R.15a.3.p2i.r1.h26a]** Equality test of mapped half-edges. -/
theorem beq_relabel (x y : Fin Γ.g.nH) :
    ((σH x : Fin (Γ.relabel σV σH).g.nH) == σH y) = (x == y) := by
  simp [σH.injective.eq_iff]

/-- **[R.15a.3.p2i.r1.h27]** Chain positions [GE.E24y1.h1] transport along the relabelling. -/
theorem pairPosAt_relabel (hs : List (Fin Γ.g.nH)) (hO hI : Fin Γ.g.nH) :
    pairPosAt (Γ := Γ.relabel σV σH) (hs.map σH) (σH hO) (σH hI) = pairPosAt hs hO hI := by
  unfold pairPosAt
  rw [relabel_pair, contains_map_relabel, contains_map_relabel]
  erw [idxOf_map_relabel, idxOf_map_relabel]

/-- **[R.15a.3.p2i.r1.h28]** Chain positions of a quark pair projection [GE.E24y1] transport
along the relabelling. -/
theorem pairPos_relabel (hs : List (Fin Γ.g.nH)) (hL hR : Fin Γ.g.nH) :
    pairPos (Γ := Γ.relabel σV σH) (hs.map σH) (.quark (σH hL) (σH hR)) =
      pairPos hs (.quark hL hR) := by
  simp only [pairPos, pairFlow, relabel_field]
  cases Γ.g.field hL <;> exact pairPosAt_relabel _ _ _

/-- **[R.15a.3.p2i.r1.h29]** Cut positions [GE.E24y3] of a single quark projection transport
along the relabelling. -/
theorem pairCuts_relabel (hs : List (Fin Γ.g.nH)) (hL hR : Fin Γ.g.nH) :
    pairCuts (Γ := Γ.relabel σV σH) (hs.map σH) [.quark (σH hL) (σH hR)] =
      pairCuts hs [.quark hL hR] := by
  have hm : [PairProj.quark (Γ := Γ.relabel σV σH) (σH hL) (σH hR)].mapM
      (pairPos (Γ := Γ.relabel σV σH) (hs.map σH)) =
        [PairProj.quark hL hR].mapM (pairPos hs) := by
    simp only [List.mapM_cons, List.mapM_nil]
    rw [pairPos_relabel]
  unfold pairCuts
  rw [hm]

/-- **[R.15a.3.p2i.r1.h30]** The target-line test [GE.E24u] of a single quark projection
transports along the relabelling. -/
theorem pairOnTargets_relabel (hs : List (Fin Γ.g.nH)) (hL hR : Fin Γ.g.nH) :
    pairOnTargets (Γ := Γ.relabel σV σH) (hs.map σH) [.quark (σH hL) (σH hR)] =
      pairOnTargets hs [.quark hL hR] := by
  simp only [pairOnTargets]
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? <;> cases hs.getLast? <;> try rfl
  rename_i a b
  have hb : ∀ x y : Fin Γ.g.nH, (σH x == σH y) = (x == y) := fun x y => by
    by_cases h : x = y <;> simp [h, σH.injective.eq_iff]
  change ((σH hL == σH a || σH hL == (Γ.relabel σV σH).g.pair (σH a)) &&
      (σH hR == σH b || σH hR == (Γ.relabel σV σH).g.pair (σH b)) ||
      (σH hL == σH b || σH hL == (Γ.relabel σV σH).g.pair (σH b)) &&
      (σH hR == σH a || σH hR == (Γ.relabel σV σH).g.pair (σH a))) = _
  rw [relabel_pair, relabel_pair]
  simp only [hb]

/-- **[R.15a.3.p2i.r1.h31]** The chain [GE.E24u] of a term with a single pair projection is the
open chain of the term without it, if the projection is on the target lines or has cut
positions. -/
theorem pairChain_of_single {t : Term Γ} {p : PairProj Γ} {hs : List (Fin Γ.g.nH)}
    (hp : t.pairProj = [p]) (ho : openChain { t with pairProj := [] } = some hs) :
    pairChain t =
      if pairOnTargets hs [p] || (pairCuts hs [p]).isSome then some hs else none := by
  unfold pairChain
  rw [ho, hp]
  rfl

/-- **[R.15a.3.p2i.r1.h32] The chain of the approximated base term of a labelling**
[GE.E24u]: the image under `σH` of the chain of the approximated base term of `Γ` with the
pulled-back routing. -/
theorem pairChain_approx_relabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH) (hs : List (Fin Γ.g.nH))
    (ho : openChain (Term.base k R) = some (hs.map σH))
    (ho' : openChain (Term.base k R.unrelabel) = some hs) :
    pairChain (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
            (Term.base k R))))) =
      (pairChain (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R.unrelabel)))))).map (List.map σH) := by
  have h0 := pairChain_of_single (t := addPair (.quark hl hr) (kGluonsExcept A ∅
    (onShellHard (momProj A (Term.base k R.unrelabel))))) rfl
    ((openChain_congr _ _ rfl rfl).trans ho')
  refine (pairChain_of_single rfl ((openChain_congr _ (Term.base k R) rfl rfl).trans ho)).trans ?_
  rw [h0]
  erw [pairOnTargets_relabel, pairCuts_relabel]
  split_ifs <;> rfl

/-- **[R.15a.3.p2i.r1.h33]** The propagator momentum [GE.12c] of the approximated base term of a
labelling on the image of a half-edge is that of the approximated base term of `Γ` with the
pulled-back routing (the pair projection, K-gluons and on-shell hard map do not move momenta). -/
theorem propMom_approx_relabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (hl hr h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
            (Term.base k R))))).propMom (σH h) L =
      (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R.unrelabel))))).propMom h L :=
  propMom_momProj_base_unrelabel k R A h L

/-- **[R.15a.3.p2i.r1.h34]** The on-shell hard loop [RG.11.d13] of the approximated base term of
a labelling is that of the approximated base term of `Γ` with the pulled-back routing. -/
theorem hardPlus_approx_relabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (A : Finset (Fin Γ.g.nV)) (hl hr : Fin Γ.g.nH) :
    (addPair (Γ := Γ.relabel σV σH) (.quark (σH hl) (σH hr))
        (kGluonsExcept (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding) ∅
          (onShellHard (momProj (Γ := Γ.relabel σV σH) (A.map σV.toEmbedding)
            (Term.base k R))))).hardPlus =
      (addPair (.quark hl hr) (kGluonsExcept A ∅
          (onShellHard (momProj A (Term.base k R.unrelabel))))).hardPlus :=
  targetLoop_base_unrelabel k R

end GE

end DISFact
