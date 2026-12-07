import DISFact.Graphs.GraphExprExamples
import DISFact.Graphs.GraphValues

namespace DISFact

namespace CutGraph

variable {nf : ℕ}

/-- **[GE.E33y] Relabelling of a cut graph** by a permutation `σV` of the vertices and `σH` of
the half-edges: vertex `σV v` and half-edge `σH h` of the new graph are vertex `v` and half-edge
`h` of `Γ`. -/
def relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    CutGraph nf where
  g :=
    { nV := Γ.g.nV
      nH := Γ.g.nH
      vtx := fun h => σV (Γ.g.vtx (σH.symm h))
      kind := fun v => Γ.g.kind (σV.symm v)
      pair := fun h => σH (Γ.g.pair (σH.symm h))
      pair_invol := fun h => by simp [Γ.g.pair_invol]
      field := fun h => Γ.g.field (σH.symm h) }
  side := fun v => Γ.side (σV.symm v)

/-- **[GE.E33ab.h8]** The half-edges at a vertex of a relabelled graph are the images of those
at the original vertex. -/
theorem halfEdgesAt_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (v : Fin (Γ.relabel σV σH).g.nV) :
    (Γ.relabel σV σH).g.halfEdgesAt v = (Γ.g.halfEdgesAt (σV.symm v)).map σH.toEmbedding := by
  ext h
  constructor
  · intro hh
    have h1 : (Γ.relabel σV σH).g.vtx h = v := (Finset.mem_filter.mp hh).2
    refine Finset.mem_map_equiv.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [← h1]
    exact (σV.symm_apply_apply _).symm
  · intro hh
    have h1 : Γ.g.vtx (σH.symm h) = σV.symm v :=
      (Finset.mem_filter.mp (Finset.mem_map_equiv.mp hh)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show σV (Γ.g.vtx (σH.symm h)) = v
    rw [h1]
    exact σV.apply_symm_apply v

/-- **[GE.E33ab.h2]** Relabelling preserves the PDF membership conditions. -/
theorem IsPDF.relabel {Γ : CutGraph nf} {b : Parton nf} (H : Γ.IsPDF b)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (Γ.relabel σV σH).IsPDF b := by
  have hcut (h : Fin Γ.g.nH) : (Γ.relabel σV σH).IsCut h ↔ Γ.IsCut (σH.symm h) := by
    simp [IsCut, CutGraph.relabel]
  have hlegs := halfEdgesAt_relabel Γ σV σH
  have hpath {P : Fin Γ.g.nH → Prop} {P' : Fin Γ.g.nH → Prop}
      (hP : ∀ h, P h → P' (σH h)) {v w : Fin Γ.g.nV}
      (hp : Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
        Γ.g.vtx (Γ.g.pair h) = b ∧ P h) v w) :
      Relation.ReflTransGen (fun a b => ∃ h, σV (Γ.g.vtx (σH.symm h)) = a ∧
        σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b ∧ P' h) (σV v) (σV w) :=
    hp.lift σV (fun a b ⟨h, ha, hb, hh⟩ => ⟨σH h, by simp [ha], by simp [hb], hP h hh⟩)
  obtain ⟨v₀, w₀, hvw, hv, hw, hl, hr, huniq⟩ := H.ops
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h e
    apply H.wf.no_external (σH.symm h)
    simpa [CutGraph.relabel] using congrArg σH.symm e
  · intro h
    simpa [CutGraph.relabel] using H.wf.dual (σH.symm h)
  · intro h
    simpa [CutGraph.relabel] using H.wf.no_target_selfloop (σH.symm h)
  · intro v sig hs
    have key : ((Γ.relabel σV σH).g.halfEdgesAt v).val.map (Γ.relabel σV σH).g.field =
        (Γ.g.halfEdgesAt (σV.symm v)).val.map Γ.g.field := by
      rw [hlegs]
      simp [Finset.map_val, Multiset.map_map, Function.comp_def, CutGraph.relabel]
    rw [key]
    exact H.wf.signature (σV.symm v) sig hs
  · exact fun v => H.wf.ct_pos (σV.symm v)
  · intro (v : Fin Γ.g.nV) (w : Fin Γ.g.nV)
    show Relation.ReflTransGen (fun a b => ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = a ∧
      σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b) v w
    have := hpath (P := fun _ => True) (P' := fun _ => True) (fun _ _ => trivial)
      (v := σV.symm v) (w := σV.symm w)
      ((H.wf.connected _ _).lift id fun a b ⟨h, ha, hb⟩ => ⟨h, ha, hb, trivial⟩)
    simpa using this
  · have htarget : (Finset.univ.filter fun v : Fin Γ.g.nV => Γ.g.kind (σV.symm v) = .target) =
        (Γ.verticesOfKind .target).map σV.toEmbedding := by
      ext v
      simp [verticesOfKind]
    show (Finset.univ.filter fun v : Fin Γ.g.nV => Γ.g.kind (σV.symm v) = .target).card = 1
    rw [htarget, Finset.card_map]
    exact H.one_target
  · refine ⟨σV v₀, σV w₀, fun e => hvw (σV.injective e), ?_, ?_, ?_, ?_, ?_⟩
    · simpa [CutGraph.relabel] using hv
    · simpa [CutGraph.relabel] using hw
    · simpa [CutGraph.relabel] using hl
    · simpa [CutGraph.relabel] using hr
    · intro u a hu
      rcases huniq (σV.symm u) a hu with he | he
      · exact Or.inl ((Equiv.symm_apply_eq σV).mp he)
      · exact Or.inr ((Equiv.symm_apply_eq σV).mp he)
  · exact fun v => H.no_current (σV.symm v)
  · intro h hk he
    simpa [CutGraph.relabel] using
      H.op_orient (σH.symm h) (by simpa [CutGraph.relabel] using hk) he
  · exact fun h hh => H.cut_ok (σH.symm h) ((hcut h).mp hh)
  · exact fun v hv => H.target_side (σV.symm v) hv
  · intro (v : Fin Γ.g.nV) (t : Fin Γ.g.nV) ht
    show Relation.ReflTransGen (fun a b => ∃ h : Fin Γ.g.nH, σV (Γ.g.vtx (σH.symm h)) = a ∧
      σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b ∧
        ¬(Γ.relabel σV σH).IsCutEikonal h) v t
    have := hpath (P := fun h => ¬Γ.IsCutEikonal h)
      (P' := fun h => ¬(Γ.relabel σV σH).IsCutEikonal h)
      (fun h hh hc => hh (by
        obtain ⟨h1, h2⟩ := hc
        have := (hcut (σH h)).mp h1
        simp only [Equiv.symm_apply_apply] at this
        exact ⟨this, by simpa [CutGraph.relabel] using h2⟩))
      (H.wilson_reach (σV.symm v) (σV.symm t) ht)
    simpa only [Equiv.apply_symm_apply] using this

/-- **[GE.E33ab.h3]** The coupling order is invariant under a relabelling. -/
theorem gPower_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) : (Γ.relabel σV σH).g.gPower = Γ.g.gPower :=
  σV.symm.sum_comp (fun v => (Γ.g.kind v).gPower)

end CutGraph

namespace GE

variable {nf : ℕ}

open Classical in
/-- **[GE.E33z] The labellings of the tree PDF graph** `pdfTree b` [GE.27]: its relabellings
[GE.E33y] by all `3!` vertex and `6!` half-edge permutations. -/
noncomputable def pdfTreeLabellings (b : Parton nf) : Finset (CutGraph nf) :=
  (Finset.univ : Finset (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 6))).image
    fun σ => (pdfTree b).relabel σ.1 σ.2

/-- **[GE.E33ab.h4]** Each labelling belongs to the corresponding order-zero PDF class. -/
theorem pdfTreeLabellings_subset_pdfGraphs_zero (b : Parton nf) :
    pdfTreeLabellings b ⊆ pdfGraphs nf b 0 := by
  classical
  intro Γ hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  apply (Set.Finite.mem_toFinset _).mpr
  refine ⟨CutGraph.IsPDF.relabel (Γ := pdfTree b) ?_ σV σH, ?_⟩
  · by_cases hb : b = .gluon
    · subst b; exact pdfTree_gluon_isPDF
    · exact pdfTree_isPDF b hb
  · rw [CutGraph.gPower_relabel]
    simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]

namespace Canon

variable {Γ : CutGraph nf}

/-- **[GE.7.w6]** A path from an unvisited vertex to a visited vertex has a frontier edge. -/
private theorem wilson_frontier_of_path (vis : VisMap Γ) {v w : Fin Γ.g.nV}
    (path : Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
      Γ.g.vtx (Γ.g.pair h) = b ∧ ¬Γ.IsCutEikonal h) v w)
    (hv : vis v = none) (hw : vis w ≠ none) :
    ∃ h, (!cutWilson Γ h) = true ∧ vis (Γ.g.vtx h) = none ∧
      vis (Γ.g.vtx (Γ.g.pair h)) ≠ none := by
  induction path with
  | refl => exact (hw hv).elim
  | @tail u w _ h ih =>
    by_cases hu : vis u = none
    · obtain ⟨e, he, he', hallowed⟩ := h
      refine ⟨e, ?_, he ▸ hu, he' ▸ hw⟩
      cases hc : cutWilson Γ e
      · rfl
      · exact absurd ((cutWilson_iff Γ e).mp hc) hallowed
    · exact ih hu

/-- **[GE.7.w7]** In a PDF graph the search that omits cut Wilson lines visits every vertex. -/
private theorem bfsSeed_complete_pdf {b : Parton nf} (hp : Γ.IsPDF b)
    (hcut : hasCutWilson Γ = true) : ∀ v, bfsSeed Γ v ≠ none := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hp.one_target
  have htk : Γ.g.kind t = .target := by
    have : t ∈ Γ.verticesOfKind .target := by simp [ht]
    simpa [CutGraph.verticesOfKind] using this
  obtain ⟨r, hr⟩ := root_exists (Γ := Γ) (Fin.pos t)
  have hs : rootInit Γ r ≠ none := by simp [rootInit, (hr r).mpr rfl]
  unfold bfsSeed
  rw [ite_eq_left hcut]
  let init := bfsFrom Γ (fun h => !atTarget Γ h && !cutWilson Γ h) (rootInit Γ) Γ.g.nV
  have hi : init r ≠ none := by
    change bfsFrom Γ _ _ _ r ≠ none
    rwa [bfsFrom_mono _ _ _ r hs]
  have frontier (vis : VisMap Γ) (a b : Fin Γ.g.nV) (ha : vis a ≠ none)
      (hb : vis b = none) : ∃ h, (!cutWilson Γ h) = true ∧ vis (Γ.g.vtx h) = none ∧
        vis (Γ.g.vtx (Γ.g.pair h)) ≠ none := by
    by_cases ht' : vis t = none
    · let R := fun a b => ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b ∧
          ¬Γ.IsCutEikonal h
      haveI : Std.Symm R := ⟨fun a b ⟨h, he, he', hall⟩ => by
        refine ⟨Γ.g.pair h, he', by simpa [Γ.g.pair_invol] using he, ?_⟩
        simpa [← cutWilson_iff, cutWilson_pair Γ hp.wf] using hall⟩
      have hpath : Relation.ReflTransGen R a t := hp.wilson_reach a t htk
      exact wilson_frontier_of_path (Γ := Γ) vis (symm hpath) ht' ha
    · exact wilson_frontier_of_path vis (hp.wilson_reach b t htk) hb ht'
  rcases bfsFrom_cover_of_frontier (fun h => !cutWilson Γ h) frontier init r hi Γ.g.nV with h | h
  · exact h
  · have := Finset.card_le_univ (visitedSet (bfsFrom Γ
      (fun h => !cutWilson Γ h) init Γ.g.nV))
    simp only [Fintype.card_fin] at this
    omega

/-- **[GE.7.w8]** A search only records half-edges allowed by its predicate or inherited from
its initial state. -/
private theorem bfsFrom_records {allowed : Fin Γ.g.nH → Bool}
    {init : VisMap Γ} (n : ℕ) (v : Fin Γ.g.nV) (h : Fin Γ.g.nH)
    (hv : bfsFrom Γ allowed init n v = some (some h)) :
    allowed h = true ∨ init v = some (some h) := by
  induction n with
  | zero => exact Or.inr hv
  | succ n ih =>
    change bfsStep Γ allowed (bfsFrom Γ allowed init n) v = some (some h) at hv
    rw [bfsStep_eq] at hv
    have fold_records (l : List (Fin Γ.g.nH)) (vis : VisMap Γ)
        (hv : l.foldl (stepFn Γ allowed) vis v = some (some h)) :
        allowed h = true ∨ vis v = some (some h) := by
      induction l generalizing vis with
      | nil => exact Or.inr hv
      | cons e es ih =>
        rw [List.foldl_cons] at hv
        rcases ih _ hv with hall | he
        · exact Or.inl hall
        · rcases stepFn_cases allowed vis e with hs | ⟨ha, -, -, hs⟩
          · exact Or.inr (hs ▸ he)
          · rw [hs] at he
            by_cases he' : v = Γ.g.vtx e
            · subst v
              simp only [Function.update_self, Option.some.injEq] at he
              subst e
              exact Or.inl ha
            · exact Or.inr (by simpa [Function.update_of_ne he'] using he)
    rcases fold_records _ _ hv with h | h
    · exact Or.inl h
    · exact ih h

/-- **[GE.7.w9]** A cut Wilson line in a PDF graph is a chord of the canonical tree. -/
theorem isTree_eq_false_of_pdf_cutWilson {b : Parton nf} (hp : Γ.IsPDF b) (h : Fin Γ.g.nH)
    (hw : cutWilson Γ h = true) : isTree Γ h = false := by
  have hhas : hasCutWilson Γ = true := List.any_eq_true.mpr ⟨h, List.mem_finRange _, hw⟩
  have hno (e : Fin Γ.g.nH) (he : cutWilson Γ e = true) :
      up Γ (Γ.g.vtx e) ≠ some e := by
    intro hu
    unfold up bfs at hu
    rw [bfsFrom_mono _ _ _ _ (bfsSeed_complete_pdf hp hhas _)] at hu
    obtain ⟨x, hx, he'⟩ := Option.bind_eq_some_iff.mp hu
    simp only [id] at he'
    rw [he'] at hx
    unfold bfsSeed at hx
    rw [ite_eq_left hhas] at hx
    rcases bfsFrom_records Γ.g.nV _ _ hx with hab | hab
    · simp [he] at hab
    · rcases bfsFrom_records Γ.g.nV _ _ hab with hab' | hab'
      · simp [he] at hab'
      · simp [rootInit] at hab'
  simp [isTree, hno h hw, hno _ (by rwa [cutWilson_pair Γ hp.wf])]

end Canon

/-- **[GE.7.w10]** The routing of a PDF graph takes each left cut Wilson half-edge as a
coordinate, with zero external momentum coefficients. -/
theorem routing_pdf_cutWilson {Γ : CutGraph nf} {b : Parton nf} (hp : Γ.IsPDF b)
    (h : Fin Γ.g.nH) (hw : Canon.cutWilson Γ h = true) (hl : Γ.side (Γ.g.vtx h) = true) :
    ∃ R ∈ routing Γ, (∃ j, R.coord j = h) ∧ ∀ e, R.qCoeff e = 0 := by
  have hhas : Canon.hasCutWilson Γ = true := List.any_eq_true.mpr ⟨h, List.mem_finRange _, hw⟩
  have hz (v) : qSource Γ v = 0 := by unfold qSource; rw [hp.no_current v]; rfl
  have hq (e) : Canon.qCoeff (Γ := Γ) ∅ e = 0 := by
    simp [Canon.qCoeff, Canon.subQ, hz]
  have hn : 0 < Γ.g.nV := Fin.pos (Γ.g.vtx h)
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ) hn
  have hlen := Canon.chords_length hp.wf hn r (Canon.up_isTree hp.wf r hr)
  have hc := Canon.checks_empty hp.wf hn (by simp [hz]) hlen
  let R : MomentumRouting Γ :=
    ⟨Canon.loopCoeff hlen, Canon.qCoeff ∅, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      Canon.coord hlen, hc.2.2.2.2⟩
  have hR : canonicalRouting Γ = some R := by
    unfold canonicalRouting canonicalRoutingAvoiding
    rw [dite_eq_left hlen, dite_eq_left hc]
  have ht := Canon.isTree_eq_false_of_pdf_cutWilson hp h hw
  have inChords (e : Fin Γ.g.nH) (he : e < Γ.g.pair e) (ht' : Canon.isTree Γ e = false) :
      e ∈ Canon.chords Γ := by simp [Canon.chords, he, ht']
  have coordOf {e : Fin Γ.g.nH} (he : e ∈ Canon.chords Γ) : ∃ j, R.coord j = e := by
    obtain ⟨i, hi⟩ := List.get_of_mem he
    exact ⟨⟨i.val, by simpa [← hlen] using i.isLt⟩, hi⟩
  refine ⟨R.orientWilson, by simp [routing, hhas, hR], ?_, hq⟩
  rcases lt_or_gt_of_ne ((hp.wf.no_external h).symm) with hh | hh
  · obtain ⟨j, hj⟩ := coordOf (inChords h hh ht)
    refine ⟨j, ?_⟩
    change (if Canon.cutWilson Γ (R.coord j) && !Γ.side (Γ.g.vtx (R.coord j))
      then Γ.g.pair (R.coord j) else R.coord j) = h
    simp [hj, hl]
  · have hright : Γ.side (Γ.g.vtx (Γ.g.pair h)) = false := by
      have hne := ((Canon.cutWilson_iff Γ h).mp hw).1.2.2
      rw [hl] at hne
      exact Bool.eq_false_iff.mpr (Ne.symm hne)
    have hm := inChords (Γ.g.pair h) (by rwa [Γ.g.pair_invol])
      (by rwa [Canon.isTree_pair])
    obtain ⟨j, hj⟩ := coordOf hm
    refine ⟨j, ?_⟩
    change (if Canon.cutWilson Γ (R.coord j) && !Γ.side (Γ.g.vtx (R.coord j))
      then Γ.g.pair (R.coord j) else R.coord j) = h
    simp [hj, hright, Γ.g.pair_invol, Canon.cutWilson_pair Γ hp.wf, hw]

/-- **[GE.E33ab.h9]** A momentum routing of a relabelled graph [GE.E33y], pulled back to the
original graph: half-edge `h` gets the coefficients of `σH h`, coordinate `j` is `σH⁻¹` of the
relabelled coordinate. -/
def MomentumRouting.unrelabel {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (R : MomentumRouting (Γ.relabel σV σH)) :
    MomentumRouting Γ where
  loopCoeff h := R.loopCoeff (σH h)
  qCoeff h := R.qCoeff (σH h)
  pair_loop h := (congrArg R.loopCoeff (pair_relabel h)).trans (R.pair_loop (σH h))
  pair_q h := (congrArg R.qCoeff (pair_relabel h)).trans (R.pair_q (σH h))
  cons_loop v := by
    have h2 := (congrArg (fun s : Finset (Fin (Γ.relabel σV σH).g.nH) => ∑ h ∈ s, R.loopCoeff h)
      (CutGraph.halfEdgesAt_relabel Γ σV σH (σV v))).symm.trans (R.cons_loop (σV v))
    rw [hv v] at h2
    exact (Finset.sum_map (Γ.g.halfEdgesAt v) σH.toEmbedding R.loopCoeff).symm.trans h2
  cons_q v := by
    have h2 := (congrArg (fun s : Finset (Fin (Γ.relabel σV σH).g.nH) => ∑ h ∈ s, R.qCoeff h)
      (CutGraph.halfEdgesAt_relabel Γ σV σH (σV v))).symm.trans (R.cons_q (σV v))
    rw [hv v] at h2
    refine (Finset.sum_map (Γ.g.halfEdgesAt v) σH.toEmbedding R.qCoeff).symm.trans (h2.trans ?_)
    show (if (Γ.g.kind (σV.symm (σV v))).photonFlavor.isSome then
      (if Γ.side (σV.symm (σV v)) then 1 else -1) else 0) = qSource Γ v
    rw [σV.symm_apply_apply]
    rfl
  coord j := σH.symm (R.coord j)
  coord_loop j := (congrArg R.loopCoeff (σH.apply_symm_apply (R.coord j))).trans (R.coord_loop j)
where
  hv (v : Fin Γ.g.nV) : Γ.g.halfEdgesAt (σV.symm (σV v)) = Γ.g.halfEdgesAt v := by
    rw [σV.symm_apply_apply]
  pair_relabel (h : Fin Γ.g.nH) : σH (Γ.g.pair h) = (Γ.relabel σV σH).g.pair (σH h) := by
    show _ = σH (Γ.g.pair (σH.symm (σH h)))
    rw [σH.symm_apply_apply]

/-- **[GE.E33ab.h6]** Relabelling preserves the cut Wilson-line test [GE.7a6]. -/
theorem Canon.cutWilson_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (h : Fin Γ.g.nH) :
    Canon.cutWilson (Γ.relabel σV σH) (σH h) = Canon.cutWilson Γ h := by
  apply Bool.eq_iff_iff.mpr
  refine (Canon.cutWilson_iff (Γ.relabel σV σH) (σH h)).trans
    (Iff.trans ?_ (Canon.cutWilson_iff Γ h).symm)
  simp [CutGraph.IsCutEikonal, CutGraph.IsCut, CutGraph.relabel]

/-- **[GE.E33ab.h7]** Relabelling preserves the side of a half-edge's vertex. -/
theorem side_vtx_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (h : Fin Γ.g.nH) :
    (Γ.relabel σV σH).side ((Γ.relabel σV σH).g.vtx (σH h)) = Γ.side (Γ.g.vtx h) := by
  simp [CutGraph.relabel]

/-- **[GE.E33ab.h5] The routing of a labelling of the tree graph** [GE.7]: its coordinate is
`σH 3`, the image of the tree's left cut Wilson half-edge, and `q` flows nowhere (B35/B39). -/
theorem routing_relabel_pdfTree (b : Parton nf) (hb : b ≠ .gluon) (σV : Equiv.Perm (Fin 3))
    (σH : Equiv.Perm (Fin 6)) :
    ∃ R ∈ routing ((pdfTree b).relabel σV σH), (∃ j, R.coord j = σH 3) ∧
      ∀ e, R.qCoeff e = 0 := by
  have hp := CutGraph.IsPDF.relabel (pdfTree_isPDF b hb) σV σH
  refine routing_pdf_cutWilson hp (σH 3) ?_ ?_
  · rw [Canon.cutWilson_relabel]
    simp (config := {decide := true}) [Canon.cutWilson, Canon.isCut]
  · rw [side_vtx_relabel]
    rfl

/-- **[GE.E33ab.h1]** The canonical tree already lists its target legs left first. -/
theorem targetFactorEdges_pdfTree {nf : ℕ} (b : Parton nf) (t : Term (pdfTree b)) :
    targetFactorEdges t 0 = [0, 1] := by
  unfold targetFactorEdges
  split <;> rfl

/-- **[GE.E33ab.v1]** An antisymmetric, source-free flow is zero on a bridge.
The vertex set `S` is the component on the half-edge's side after deleting the bridge. -/
private theorem bridge_flow_zero {Γ : CutGraph nf} (S : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH)
    (hbridge : ∀ e, (Γ.g.vtx e ∈ S ∧ Γ.g.vtx (Γ.g.pair e) ∉ S) ↔ e = h)
    (f : Fin Γ.g.nH → ℤ) (hpair : ∀ e, f (Γ.g.pair e) = -f e)
    (hcons : ∀ v, ∑ e ∈ Γ.g.halfEdgesAt v, f e = 0) : f h = 0 := by
  let inside := fun e => if Γ.g.vtx e ∈ S ∧ Γ.g.vtx (Γ.g.pair e) ∈ S then f e else 0
  have hinside : ∑ e, inside e = 0 :=
    Canon.sum_pair_antisymm _ (fun e => by
      by_cases h1 : Γ.g.vtx e ∈ S <;> by_cases h2 : Γ.g.vtx (Γ.g.pair e) ∈ S <;>
        simp [inside, Γ.g.pair_invol, hpair, h1, h2])
  have hsum : ∑ e, (if Γ.g.vtx e ∈ S then f e else 0) = 0 := by
    rw [← Canon.sum_halfEdgesAt]
    apply Finset.sum_eq_zero
    intro v _
    calc
      (∑ e ∈ Γ.g.halfEdgesAt v, if Γ.g.vtx e ∈ S then f e else 0) =
          ∑ e ∈ Γ.g.halfEdgesAt v, if v ∈ S then f e else 0 := by
        apply Finset.sum_congr rfl
        intro e he
        rw [(Finset.mem_filter.mp he).2]
      _ = 0 := by by_cases hv : v ∈ S <;> simp [hv, hcons]
  have hsplit (e : Fin Γ.g.nH) :
      (if Γ.g.vtx e ∈ S then f e else 0) = inside e + if e = h then f e else 0 := by
    have hb := hbridge e
    by_cases h1 : Γ.g.vtx e ∈ S <;> by_cases h2 : Γ.g.vtx (Γ.g.pair e) ∈ S <;>
      simp only [h1, h2, true_and, not_true_eq_false, not_false_eq_true, and_false, false_and,
        and_true, true_iff, false_iff] at hb <;> first | (subst hb; simp [inside, h1, h2]) | simp [inside, h1, h2, hb]
  simpa only [hsplit, Finset.sum_add_distrib, hinside, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsum

/-- **[GE.E33ab.v2]** In the absence of a current, every routing gives a bridge zero plus momentum,
for every loop-momentum assignment. -/
theorem lineMomentum_plus_eq_zero_of_bridge {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (S : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH)
    (hbridge : ∀ e, (Γ.g.vtx e ∈ S ∧ Γ.g.vtx (Γ.g.pair e) ∉ S) ↔ e = h)
    (hno : ∀ v, (Γ.g.kind v).photonFlavor = none) (q : LC) (L : FullLoop Γ) :
    (lineMomentum R q h L).plus = 0 := by
  have hl (j : Fin Γ.g.loops) : R.loopCoeff h j = 0 :=
    bridge_flow_zero S h hbridge (fun e => R.loopCoeff e j)
      (fun e => congrFun (R.pair_loop e) j)
      (fun v => by simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun (R.cons_loop v) j)
  have hq : R.qCoeff h = 0 :=
    bridge_flow_zero S h hbridge R.qCoeff R.pair_q
      (fun v => by
        have hv := R.cons_q v
        unfold qSource at hv
        rw [hno v] at hv
        exact hv)
  simp [lineMomentum, lcAdd, lcZsmul, zlin, hl, hq]

/-- **[GE.E33ab.v] A cut Wilson-line bridge vanishes under the PDF plus constraint** (decision B39
"both", project lead 2026-12-07). Let `h` be a cut Wilson-line half-edge [G.21a] of a graph without
current vertices which is a bridge: `h` is the only half-edge leaving the vertex set `S`. For every
momentum routing `R`, every `q` and every loop momentum `L`, the routed momentum of `h` has plus
component `0` ([GE.E33ab.v2]), so at `ξ > 0` the constraint `k⁺ = ξP⁺` of the PDF's Wilson line
is never met: the constraint set is empty and every integrand `F` restricted to it is `0`. Hence
such a graph contributes `0` once the constraint is imposed. These graphs fail
`IsPDF.wilson_reach` [G.21] and are not in `pdfGraphs`; the evaluator [GE.15] is unchanged. -/
theorem bridge_plus_constraint_eq_zero {Γ : CutGraph nf} (T : TargetSubgraph nf) (ξ : ℝ)
    (hξ : 0 < ξ) (h : Fin Γ.g.nH) (_hw : Γ.IsCutEikonal h) (R : MomentumRouting Γ)
    (S : Finset (Fin Γ.g.nV))
    (hbridge : ∀ e, (Γ.g.vtx e ∈ S ∧ Γ.g.vtx (Γ.g.pair e) ∉ S) ↔ e = h)
    (hno : ∀ v, (Γ.g.kind v).photonFlavor = none) (q : LC) (F : FullLoop Γ → ℂ) :
    {L : FullLoop Γ | (lineMomentum R q h L).plus = ξ * T.Pplus} = ∅ ∧
      {L : FullLoop Γ | (lineMomentum R q h L).plus = ξ * T.Pplus}.indicator F = 0 := by
  have he : {L : FullLoop Γ | (lineMomentum R q h L).plus = ξ * T.Pplus} = ∅ := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      lineMomentum_plus_eq_zero_of_bridge R S h hbridge hno q L]
    intro h0
    have := mul_pos hξ T.Pplus_pos
    linarith
  exact ⟨he, by rw [he, Set.indicator_empty]; rfl⟩

end GE

end DISFact
