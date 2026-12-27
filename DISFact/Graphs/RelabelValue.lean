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

/-- **[G.20c7]** Relabelling preserves the absence of corrections on a target leg [G.20c]. -/
theorem NoTargetLegCorrection.relabel {Γ : CutGraph nf} (H : Γ.NoTargetLegCorrection)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    (Γ.relabel σV σH).NoTargetLegCorrection := by
  intro (X : Finset (Fin Γ.g.nV)) hX
  have hmem (v : Fin Γ.g.nV) : v ∈ X.map σV.symm.toEmbedding ↔ σV v ∈ X := by
    simp [Finset.mem_map_equiv]
  have conv (h : Fin Γ.g.nH) (hh : Γ.g.vtx h ∈ X.map σV.symm.toEmbedding ∧
      Γ.g.vtx (Γ.g.pair h) ∉ X.map σV.symm.toEmbedding ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) :
      (Γ.relabel σV σH).g.vtx (σH h) ∈ X ∧
        (Γ.relabel σV σH).g.vtx ((Γ.relabel σV σH).g.pair (σH h)) ∉ X ∧
        (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx
          ((Γ.relabel σV σH).g.pair (σH h))) ≠ .target := by
    obtain ⟨h1, h2, h3⟩ := hh
    rw [hmem] at h1 h2
    exact ⟨by simpa [CutGraph.relabel] using h1, by simpa [CutGraph.relabel] using h2,
      by simpa [CutGraph.relabel] using h3⟩
  refine H (X.map σV.symm.toEmbedding) ⟨fun v hv => ?_, ?_, ?_, fun h h' hh hh' => ?_⟩
  · simpa [LegVertexOK, CutGraph.relabel] using hX.vertex_ok (σV v) ((hmem v).1 hv)
  · obtain ⟨r, hr, hc⟩ := hX.connected
    refine ⟨σV.symm r, (hmem _).2 (by
      rw [show σV (σV.symm r) = r from σV.apply_symm_apply r]; exact hr), fun v hv => ?_⟩
    have step : ∀ a b : Fin Γ.g.nV, (a ∈ X ∧ b ∈ X ∧ ∃ h : Fin Γ.g.nH,
        σV (Γ.g.vtx (σH.symm h)) = a ∧
          σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b) →
        (σV.symm a ∈ X.map σV.symm.toEmbedding ∧ σV.symm b ∈ X.map σV.symm.toEmbedding ∧
          ∃ h, Γ.g.vtx h = σV.symm a ∧ Γ.g.vtx (Γ.g.pair h) = σV.symm b) := by
      rintro a b ⟨ha, hb, h, h1, h2⟩
      exact ⟨(hmem _).2 (by simpa using ha), (hmem _).2 (by simpa using hb), σH.symm h,
        (Equiv.eq_symm_apply σV).2 h1, (Equiv.eq_symm_apply σV).2 (by simpa using h2)⟩
    have h0 : Relation.ReflTransGen (fun a b : Fin Γ.g.nV => a ∈ X ∧ b ∈ X ∧ ∃ h : Fin Γ.g.nH,
        σV (Γ.g.vtx (σH.symm h)) = a ∧
          σV (Γ.g.vtx (σH.symm (σH (Γ.g.pair (σH.symm h))))) = b) (σV v) r :=
      hc (σV v) ((hmem v).1 hv)
    have : Relation.ReflTransGen (fun a b => a ∈ X.map σV.symm.toEmbedding ∧
        b ∈ X.map σV.symm.toEmbedding ∧ ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b)
        (σV.symm (σV v)) (σV.symm r) := h0.lift σV.symm step
    simpa only [Equiv.symm_apply_apply] using this
  · obtain ⟨h, h1, h2⟩ := hX.target_line
    exact ⟨σH.symm h, (hmem _).2 h1, by simpa [CutGraph.relabel] using h2⟩
  · exact σH.injective (hX.one_line (σH h) (σH h') (conv h hh) (conv h' hh'))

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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    H.no_target_leg.relabel σV σH⟩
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
  · intro h hh
    obtain ⟨root, near, stop, hroot, heik, hstart, hnear, hend, hstop⟩ :=
      H.wilson_paths (σH.symm h) hh
    have step (j k : Fin Γ.g.nH) (hj : Γ.WilsonStep j k) :
        (Γ.relabel σV σH).WilsonStep (σH j) (σH k) := by
      simpa [WilsonStep, CutGraph.relabel, IsCut] using hj
    refine ⟨σH root, σH near, σH stop, ?_, ?_, hstart.lift σH step, ?_,
      hend.lift σH step, ?_⟩
    · simpa [CutGraph.relabel] using hroot
    · simpa [CutGraph.relabel] using heik
    · rcases hnear with he | he
      · exact Or.inl (((Equiv.symm_apply_eq σH).mp he.symm).symm)
      · exact Or.inr (congrArg σH he)
    · simpa [IsCutEikonal, IsCut, CutGraph.relabel] using hstop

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

/-- **[GE.7.w10]** Graph properties used by the Wilson routing proof,
independent of the operator's local field signature. -/
structure WilsonRoutingData (Γ : CutGraph nf) : Prop where
  no_external : ∀ h, Γ.g.pair h ≠ h
  dual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual
  connected : Γ.g.Connected
  one_target : (Γ.verticesOfKind .target).card = 1
  no_current : ∀ v, (Γ.g.kind v).photonFlavor = none
  wilson_reach : ∀ v t, Γ.g.kind t = .target →
    Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
      Γ.g.vtx (Γ.g.pair h) = b ∧ ¬Γ.IsCutEikonal h) v t

/-- **[GE.7.w10]** Ordinary PDF graphs provide the Wilson routing hypotheses. -/
theorem WilsonRoutingData.of_pdf {Γ : CutGraph nf} {b : Parton nf} (hp : Γ.IsPDF b) :
    WilsonRoutingData Γ :=
  ⟨hp.wf.no_external, hp.wf.dual, hp.wf.connected, hp.one_target, hp.no_current, hp.wilson_reach⟩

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

/-- **[GE.7.w7]** Wilson reachability makes the initial search complete. -/
private theorem bfsSeed_complete_wilson (hp : WilsonRoutingData Γ)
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
        simpa [← cutWilson_iff, cutWilson_pair_of_dual Γ hp.dual] using hall⟩
      have hpath : Relation.ReflTransGen R a t := hp.wilson_reach a t htk
      exact wilson_frontier_of_path (Γ := Γ) vis (symm hpath) ht' ha
    · exact wilson_frontier_of_path vis (hp.wilson_reach b t htk) hb ht'
  rcases bfsFrom_cover_of_frontier (fun h => !cutWilson Γ h) frontier init r hi Γ.g.nV with h | h
  · exact h
  · have := Finset.card_le_univ (visitedSet (bfsFrom Γ
      (fun h => !cutWilson Γ h) init Γ.g.nV))
    simp only [Fintype.card_fin] at this
    omega

/-- **[GE.7.w7]** In a PDF graph the search that omits cut Wilson lines visits every vertex. -/
private theorem bfsSeed_complete_pdf {b : Parton nf} (hp : Γ.IsPDF b)
    (hcut : hasCutWilson Γ = true) : ∀ v, bfsSeed Γ v ≠ none :=
  bfsSeed_complete_wilson (WilsonRoutingData.of_pdf hp) hcut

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

/-- **[GE.7.w9]** The initial search omits both ends of the cut Wilson line. -/
theorem isTree_eq_false_of_wilson (hp : WilsonRoutingData Γ) (h : Fin Γ.g.nH)
    (hw : cutWilson Γ h = true) : isTree Γ h = false := by
  have hhas : hasCutWilson Γ = true := List.any_eq_true.mpr ⟨h, List.mem_finRange _, hw⟩
  have hno (e : Fin Γ.g.nH) (he : cutWilson Γ e = true) :
      up Γ (Γ.g.vtx e) ≠ some e := by
    intro hu
    unfold up bfs at hu
    rw [bfsFrom_mono _ _ _ _ (bfsSeed_complete_wilson hp hhas _)] at hu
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
  simp [isTree, hno h hw, hno _ (by rwa [cutWilson_pair_of_dual Γ hp.dual])]

/-- **[GE.7.w9]** A cut Wilson line in a PDF graph is a chord of the canonical tree. -/
theorem isTree_eq_false_of_pdf_cutWilson {b : Parton nf} (hp : Γ.IsPDF b) (h : Fin Γ.g.nH)
    (hw : cutWilson Γ h = true) : isTree Γ h = false :=
  isTree_eq_false_of_wilson (WilsonRoutingData.of_pdf hp) h hw

end Canon

/-- **[GE.7.w10]** A left cut Wilson end is a coordinate for any admissible signature. -/
theorem routing_of_wilson {Γ : CutGraph nf} (hp : WilsonRoutingData Γ)
    (h : Fin Γ.g.nH) (hw : Canon.cutWilson Γ h = true) (hl : Γ.side (Γ.g.vtx h) = true) :
    ∃ R ∈ routing Γ, (∃ j, R.coord j = h) ∧ ∀ e, R.qCoeff e = 0 := by
  have hhas : Canon.hasCutWilson Γ = true := List.any_eq_true.mpr ⟨h, List.mem_finRange _, hw⟩
  have hz (v) : qSource Γ v = 0 := by unfold qSource; rw [hp.no_current v]; rfl
  have hq (e) : Canon.qCoeff (Γ := Γ) ∅ e = 0 := by
    simp [Canon.qCoeff, Canon.subQ, hz]
  have hn : 0 < Γ.g.nV := Fin.pos (Γ.g.vtx h)
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ) hn
  have hlen := Canon.chords_length_of_pair (Γ := Γ) hp.no_external hn r
    (Canon.up_isTree_of_connected (Γ := Γ) hp.connected r hr)
  have hc := Canon.checks_empty_of_incidence (Γ := Γ) hp.connected hp.no_external hn (by simp [hz]) hlen
  let R : MomentumRouting Γ :=
    ⟨Canon.loopCoeff hlen, Canon.qCoeff ∅, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      Canon.coord hlen, hc.2.2.2.2⟩
  have hR : canonicalRouting Γ = some R := by
    unfold canonicalRouting canonicalRoutingAvoiding
    rw [dite_eq_left hlen, dite_eq_left hc]
  have ht := Canon.isTree_eq_false_of_wilson hp h hw
  have inChords (e : Fin Γ.g.nH) (he : e < Γ.g.pair e) (ht' : Canon.isTree Γ e = false) :
      e ∈ Canon.chords Γ := by simp [Canon.chords, he, ht']
  have coordOf {e : Fin Γ.g.nH} (he : e ∈ Canon.chords Γ) : ∃ j, R.coord j = e := by
    obtain ⟨i, hi⟩ := List.get_of_mem he
    exact ⟨⟨i.val, by simpa [← hlen] using i.isLt⟩, hi⟩
  refine ⟨R.orientWilson, by simp [routing, hhas, hR], ?_, hq⟩
  rcases lt_or_gt_of_ne ((hp.no_external h).symm) with hh | hh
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
    simp [hj, hright, Γ.g.pair_invol, Canon.cutWilson_pair_of_dual Γ hp.dual, hw]

/-- **[GE.7.w10]** The routing of a PDF graph takes each left cut Wilson half-edge as a
coordinate, with zero external momentum coefficients. -/
theorem routing_pdf_cutWilson {Γ : CutGraph nf} {b : Parton nf} (hp : Γ.IsPDF b)
    (h : Fin Γ.g.nH) (hw : Canon.cutWilson Γ h = true) (hl : Γ.side (Γ.g.vtx h) = true) :
    ∃ R ∈ routing Γ, (∃ j, R.coord j = h) ∧ ∀ e, R.qCoeff e = 0 :=
  routing_of_wilson (WilsonRoutingData.of_pdf hp) h hw hl

/-- **[GE.E31d]** In a PDF graph every cut Wilson line has a nonzero loop coefficient in the
chosen routing. The left half-edge is a coordinate and the right has the opposite coefficient. -/
theorem pdfExpr_guard_false {Γ : CutGraph nf} {b : Parton nf} (hp : Γ.IsPDF b)
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (pplus : ℝ) :
    ¬ ∃ h, Γ.IsCutEikonal h ∧ R.loopCoeff h = 0 ∧ R.qCoeff h = 0 ∧ pplus ≠ 0 := by
  rintro ⟨h, hw, hz, -, -⟩
  have hne (e : Fin Γ.g.nH) (he : Canon.cutWilson Γ e = true)
      (hl : Γ.side (Γ.g.vtx e) = true) : R.loopCoeff e ≠ 0 := by
    obtain ⟨R', hR', ⟨j, rfl⟩, -⟩ := routing_pdf_cutWilson hp e he hl
    have hroute : R' = R := Option.some.inj (hR'.symm.trans hR)
    subst R'
    intro hzero
    rw [R.coord_loop] at hzero
    simpa [Pi.single_apply] using congrFun hzero j
  have hcut := (Canon.cutWilson_iff Γ h).mpr hw
  cases hs : Γ.side (Γ.g.vtx h) with
  | true => exact hne h hcut hs hz
  | false =>
    have hpSide : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true := by
      simpa [hs] using hw.1.2.2
    apply hne (Γ.g.pair h) (by rw [Canon.cutWilson_pair Γ hp.wf, hcut]) hpSide
    rw [R.pair_loop, hz, neg_zero]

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
  have h : (hList (pdfTree b) 0).length = 2 := rfl
  simp only [targetFactorEdges, h, show ¬ ((3 : ℕ) ≤ 2) by decide,
    Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.or_true, ite_true]
  rfl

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

/-- **[GE.E33ab.v3]** In the absence of a current, all routed momentum coefficients on a bridge
vanish. -/
theorem routing_coeff_eq_zero_of_bridge {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (S : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH)
    (hbridge : ∀ e, (Γ.g.vtx e ∈ S ∧ Γ.g.vtx (Γ.g.pair e) ∉ S) ↔ e = h)
    (hno : ∀ v, (Γ.g.kind v).photonFlavor = none) :
    R.loopCoeff h = 0 ∧ R.qCoeff h = 0 := by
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
  exact ⟨funext hl, hq⟩

/-- **[GE.E33ab.v2]** In the absence of a current, every routing gives a bridge zero plus momentum,
for every loop-momentum assignment. -/
theorem lineMomentum_plus_eq_zero_of_bridge {Γ : CutGraph nf} (R : MomentumRouting Γ)
    (S : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH)
    (hbridge : ∀ e, (Γ.g.vtx e ∈ S ∧ Γ.g.vtx (Γ.g.pair e) ∉ S) ↔ e = h)
    (hno : ∀ v, (Γ.g.kind v).photonFlavor = none) (q : LC) (L : FullLoop Γ) :
    (lineMomentum R q h L).plus = 0 := by
  obtain ⟨hl, hq⟩ := routing_coeff_eq_zero_of_bridge R S h hbridge hno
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

/-! ### [GE.E33ab.r*] Evaluator pieces of a relabelled graph -/

section RelabelEval

variable (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))

/-- **[GE.E33ab.r1]** Vertex of a relabelled half-edge. -/
@[simp] theorem relabel_vtx (h : Fin Γ.g.nH) :
    (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) := by
  simp [CutGraph.relabel]

/-- **[GE.E33ab.r2]** Partner of a relabelled half-edge. -/
@[simp] theorem relabel_pair (h : Fin Γ.g.nH) :
    (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) := by
  simp [CutGraph.relabel]

/-- **[GE.E33ab.r3]** Species of a relabelled half-edge. -/
@[simp] theorem relabel_field (h : Fin Γ.g.nH) :
    (Γ.relabel σV σH).g.field (σH h) = Γ.g.field h := by
  simp [CutGraph.relabel]

/-- **[GE.E33ab.r4]** Kind of a relabelled vertex. -/
@[simp] theorem relabel_kind (v : Fin Γ.g.nV) :
    (Γ.relabel σV σH).g.kind (σV v) = Γ.g.kind v := by
  simp [CutGraph.relabel]

/-- **[GE.E33ab.r5]** Side of a relabelled vertex. -/
@[simp] theorem relabel_side (v : Fin Γ.g.nV) :
    (Γ.relabel σV σH).side (σV v) = Γ.side v := by
  simp [CutGraph.relabel]

/-- **[GE.E33ab.r6]** The cut test [GE.7a''] of a relabelled half-edge. -/
theorem isCut_relabel (h : Fin Γ.g.nH) :
    Canon.isCut (Γ.relabel σV σH) (σH h) = Canon.isCut Γ h := by
  simp [Canon.isCut]

/-- **[GE.E33ab.r7]** Relabelling does not create counterterm vertices. -/
theorem hasCt_relabel : hasCt (Γ := Γ.relabel σV σH) = hasCt (Γ := Γ) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasCt, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv⟩; exact ⟨σV.symm v, hv⟩
  · rintro ⟨v, hv⟩; exact ⟨σV v, by simpa [CutGraph.relabel] using hv⟩

/-- **[GE.E33ab.r8]** Relabelling a graph without cut lines [GE.E14f] gives none. -/
theorem cutReps_relabel_nil (h0 : cutReps (Γ := Γ) = []) :
    cutReps (Γ := Γ.relabel σV σH) = [] := by
  rw [cutReps, List.filter_eq_nil_iff] at h0 ⊢
  intro x _
  have := h0 (σH.symm x) (List.mem_finRange _)
  obtain ⟨y, rfl⟩ := σH.surjective x
  simpa [Canon.isCut] using this

variable {Γ σV σH}

/-- **[GE.E33ab.r9]** The eikonal-cut test [GE.E8c] of a routing and of its pull-back. -/
theorem eikCoord_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) (k : Fin Γ.g.loops) :
    eikCoord R k = eikCoord R.unrelabel k := by
  simp only [eikCoord, MomentumRouting.unrelabel]
  obtain ⟨y, hy⟩ := σH.surjective (R.coord k)
  rw [← hy, isCut_relabel, relabel_field, σH.symm_apply_apply]

/-- **[GE.E33ab.r10]** The target-annihilation test [GE.E27c] of a routing and of its pull-back. -/
theorem annihTarget_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) (c : Fin Γ.g.loops → ℤ) :
    annihTarget R c = annihTarget R.unrelabel c := by
  apply Bool.eq_iff_iff.mpr
  simp only [annihTarget, List.all_eq_true, List.mem_finRange, true_imp_iff]
  constructor
  · intro H h
    have := H (σH h)
    simp only [relabel_vtx, relabel_kind] at this
    exact this
  · intro H x
    obtain ⟨h, rfl⟩ := σH.surjective x
    simp only [relabel_vtx, relabel_kind]
    exact H h

/-- **[GE.E33ab.r10a]** Whether a target leg carries a loop momentum [GE.E27g1], for a routing and its
pull-back. -/
theorem tgtCarriesLoop_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) :
    tgtCarriesLoop R = tgtCarriesLoop R.unrelabel := by
  apply Bool.eq_iff_iff.mpr
  simp only [tgtCarriesLoop, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h, rfl⟩ := σH.surjective x
    refine ⟨h, ?_⟩
    simp only [relabel_vtx, relabel_kind] at hx
    exact hx
  · rintro ⟨h, hx⟩
    refine ⟨σH h, ?_⟩
    simp only [relabel_vtx, relabel_kind]
    exact hx

/-- **[GE.E33ab.r11]** The candidate directions [GE.E27d] of a routing and of its pull-back. -/
theorem hardDirs_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) :
    hardDirs R = hardDirs R.unrelabel := by
  simp only [hardDirs]
  exact List.filter_congr fun c _ => annihTarget_unrelabel R c

/-- **[GE.E33ab.r12]** The target rows [GE.E27f] of a routing: its pull-back's, permuted. -/
theorem targetRows_unrelabel (R : MomentumRouting (Γ.relabel σV σH)) :
    targetRows R = (targetRows R.unrelabel).submatrix σH.symm (Equiv.refl _) := by
  funext x k
  obtain ⟨h, rfl⟩ := σH.surjective x
  change _ = targetRows R.unrelabel (σH.symm (σH h)) k
  rw [σH.symm_apply_apply]
  simp [targetRows, MomentumRouting.unrelabel]

/-- **[GE.E33ab.r13]** A routing whose pull-back has the tree shape [GE.E27g] has the tree shape. -/
theorem hardShape_tree_of_unrelabel (R : MomentumRouting (Γ.relabel σV σH))
    (h : hardShape R.unrelabel = .tree) : hardShape R = .tree := by
  have hd := hardDirs_unrelabel R
  have hr : (targetRows R).rank = (targetRows R.unrelabel).rank := by
    rw [targetRows_unrelabel]; exact Matrix.rank_submatrix _ _ _
  unfold hardShape at h ⊢
  rcases hD : hardDirs R.unrelabel with _ | ⟨c, _ | _⟩
  · rw [hD] at h
    rw [hd.trans hD]
    simp only [hr]
    exact h
  · rw [hD] at h
    exfalso
    dsimp only at h
    split at h <;> cases h
  · rw [hD] at h
    dsimp only at h
    cases h

end RelabelEval

/-! ### [GE.E33ab.l*] Lists with a unique matching element -/

section UniqueFind

variable {α : Type*}

/-- **[GE.E33ab.l1]** `find?` returns the unique element of the list that satisfies the test. -/
theorem find?_eq_some_of_unique {p : α → Bool} {l : List α} {x : α} (hx : x ∈ l)
    (hp : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) : l.find? p = some x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases ha : p a = true
    · rw [List.find?_cons_of_pos ha, hu a (List.mem_cons_self) ha]
    · rw [List.find?_cons_of_neg ha]
      have hxa : x ≠ a := fun e => ha (e ▸ hp)
      exact ih ((List.mem_cons.mp hx).resolve_left hxa) fun y hy => hu y (List.mem_cons_of_mem _ hy)

/-- **[GE.E33ab.l2]** Filtering a list without duplicates by a test with a unique solution. -/
theorem filter_eq_singleton_of_unique {p : α → Bool} {l : List α} {x : α} (hl : l.Nodup)
    (hx : x ∈ l) (hp : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) : l.filter p = [x] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (hl.filter p) (List.nodup_singleton x)).mpr
  intro y
  simp only [List.mem_filter, List.mem_singleton]
  constructor
  · rintro ⟨hy, hpy⟩; exact hu y hy hpy
  · rintro rfl; exact ⟨hx, hp⟩

/-- **[GE.E33ab.l3]** Filtering a list by a test no element satisfies. -/
theorem filter_eq_nil_of_none {p : α → Bool} {l : List α} (h : ∀ y ∈ l, p y = false) :
    l.filter p = [] :=
  List.filter_eq_nil_iff.mpr fun y hy => by simp [h y hy]

end UniqueFind

/-- **[GE.E33ab.l4]** The half-edges at a relabelled vertex [GE.E6] are, up to order, the images of
those at the original vertex. -/
theorem hList_relabel_perm (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (v : Fin Γ.g.nV) :
    (hList (Γ.relabel σV σH) (σV v)).Perm ((hList Γ v).map σH) := by
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map σH.injective)).mpr
  intro y
  obtain ⟨z, rfl⟩ := σH.surjective y
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  constructor
  · intro h
    have h2 := (List.mem_filter.mp h).2
    simp only [decide_eq_true_eq, relabel_vtx] at h2
    have h3 : Γ.g.vtx z = v := σV.injective h2
    simpa using h3
  · intro h
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    simp only [decide_eq_true_eq]
    have h3 : Γ.g.vtx z = v := by simpa using h
    exact (relabel_vtx Γ σV σH z).trans (congrArg σV h3)

/-- **[GE.E11]** The three-leg ordering key is independent of half-edge labels. -/
theorem targetLegOrderKey_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (h : Fin Γ.g.nH) :
    targetLegOrderKey (Γ := Γ.relabel σV σH) (σH h) = targetLegOrderKey h := by
  simp only [targetLegOrderKey, relabel_pair, relabel_field, side_vtx_relabel]

/-- **[GE.E11]** For a three-leg target with distinct side/species keys, the
ordered slots are transported by any relabelling in either evaluator. -/
theorem targetFactorEdges_relabel_three {Γ : CutGraph nf}
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))
    (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (vT : Fin Γ.g.nV)
    (hlen : (hList Γ vT).length = 3)
    (hkey : ∀ a ∈ hList Γ vT, ∀ b ∈ hList Γ vT,
      targetLegOrderKey a = targetLegOrderKey b → a = b) :
    targetFactorEdges t' (σV vT) = (targetFactorEdges t vT).map σH := by
  have hp := hList_relabel_perm Γ σV σH vT
  have hlen' : (hList (Γ.relabel σV σH) (σV vT)).length = 3 := by
    exact hp.length_eq.trans ((List.length_map (as := hList Γ vT) σH).trans hlen)
  simp only [targetFactorEdges, hlen, hlen', le_refl, ite_true]
  let le {G : CutGraph nf} (a b : Fin G.g.nH) : Bool :=
    decide (targetLegOrderKey (Γ := G) a ≤ targetLegOrderKey b)
  have sorted {G : CutGraph nf} (xs : List (Fin G.g.nH)) :
      (xs.mergeSort (le (G := G))).Pairwise (fun a b => le (G := G) a b = true) := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [le, decide_eq_true_eq]
      exact le_trans
    · intro a b
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  refine List.Perm.eq_of_pairwise (le := fun a b => le (G := Γ.relabel σV σH) a b = true)
    ?_ (sorted _) (List.pairwise_map.mpr ?_) ?_
  · intro a b ha hb hab hba
    obtain ⟨a, rfl⟩ := σH.surjective a
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    have ha' : a ∈ hList Γ vT := by
      obtain ⟨a', ha', he⟩ := List.mem_map.mp (hp.mem_iff.mp (List.mem_mergeSort.mp ha))
      exact (σH.injective he) ▸ ha'
    simp only [le, decide_eq_true_eq, targetLegOrderKey_relabel] at hab hba
    exact congrArg σH (hkey a ha' b' (List.mem_mergeSort.mp hb') (le_antisymm hab hba))
  · exact (sorted (hList Γ vT)).imp fun h => by
      simpa only [le, targetLegOrderKey_relabel] using h
  · exact (List.mergeSort_perm _ _).trans (hp.trans ((List.mergeSort_perm _ _).map σH).symm)


end GE

end DISFact
