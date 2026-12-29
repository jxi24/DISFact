import DISFact.Regions.Examples

/-! #349. A spectator rescattering example against the current DIS and region predicates. -/

namespace DISFact.SpectatorCheck

set_option maxHeartbeats 2000000

/-- **[G.20]** Vertices T, cL, cR, x, y, a, b. Active line T-cL-a-b-cR-T,
spectator T-x-y-T and gluons x-a and y-b. -/
abbrev graph : CutGraph 2 where
  g :=
    { nV := 7
      nH := 20
      vtx := ![0,0,0,0,1,1,2,2,3,3,3,4,4,4,5,5,5,6,6,6]
      kind := ![.target,.current 0,.current 0,.qqg 1,.qqg 1,.qqg 0,.qqg 0]
      pair := ![5,6,9,11,15,0,1,17,12,2,16,3,8,19,18,4,10,7,14,13]
      pair_invol := by decide
      field := ![.quark 0,.antiquark 0,.quark 1,.antiquark 1,
        .quark 0,.antiquark 0,.quark 0,.antiquark 0,
        .quark 1,.antiquark 1,.gluon,.quark 1,.antiquark 1,.gluon,
        .quark 0,.antiquark 0,.gluon,.quark 0,.antiquark 0,.gluon] }
  side := ![true,true,false,true,false,true,false]

/-- **[G.20c]** Any eligible set touching T contains x or y. Each included spectator
vertex has an exit towards its current. If only one is included the cut is a second exit. -/
theorem noLeg : graph.NoTargetLegCorrection := by
  intro X h
  have l : 1 ∉ X := fun m => (by simp [CutGraph.LegVertexOK] : ¬ graph.LegVertexOK 1) (h.vertex_ok 1 m)
  have r : 2 ∉ X := fun m => (by simp [CutGraph.LegVertexOK] : ¬ graph.LegVertexOK 2) (h.vertex_ok 2 m)
  obtain ⟨e, he, ht⟩ := h.target_line
  have near : ∀ i, graph.g.kind (graph.g.vtx (graph.g.pair i)) = .target →
      graph.g.vtx i = 1 ∨ graph.g.vtx i = 2 ∨ graph.g.vtx i = 3 ∨ graph.g.vtx i = 4 := by decide
  have xy : 3 ∈ X ∨ 4 ∈ X := by
    rcases near e ht with a|a|a|a <;> rw [a] at he
    · exact (l he).elim
    · exact (r he).elim
    · exact .inl he
    · exact .inr he
  let exits := fun i : Fin 20 => graph.g.vtx i ∈ X ∧ graph.g.vtx (graph.g.pair i) ∉ X ∧
    graph.g.kind (graph.g.vtx (graph.g.pair i)) ≠ .target
  have left : 3 ∈ X → ∃ i, (i = 10 ∨ i = 15) ∧ exits i := by
    intro hx
    by_cases ha : 5 ∈ X
    · exact ⟨15, .inr rfl, ha, l, by decide⟩
    · exact ⟨10, .inl rfl, hx, ha, by decide⟩
  have right : 4 ∈ X → ∃ i, (i = 13 ∨ i = 17) ∧ exits i := by
    intro hy
    by_cases hb : 6 ∈ X
    · exact ⟨17, .inr rfl, hb, r, by decide⟩
    · exact ⟨13, .inl rfl, hy, hb, by decide⟩
  by_cases hx : 3 ∈ X
  · obtain ⟨i, hi, ei⟩ := left hx
    by_cases hy : 4 ∈ X
    · obtain ⟨j, hj, ej⟩ := right hy
      have eq := h.one_line i j ei ej
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> revert eq <;> decide
    · have eq := h.one_line i 8 ei ⟨hx, hy, by decide⟩
      rcases hi with rfl|rfl <;> revert eq <;> decide
  · have hy := xy.resolve_left hx
    obtain ⟨i, hi, ei⟩ := right hy
    have eq := h.one_line i 12 ei ⟨hy, hx, by decide⟩
    rcases hi with rfl|rfl <;> revert eq <;> decide

/-- **[G.20]** The spectator graph passes the full DIS predicate. -/
theorem valid : graph.IsDIS where
  wf :=
    { no_external := by decide
      dual := by decide
      no_target_selfloop := by decide
      signature := by intro v sig h; fin_cases v <;> cases h <;> exact .inl rfl
      ct_pos := by intro v j; fin_cases v <;> simp [graph, VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩
        · exact .single ⟨2, rfl, rfl⟩
        · exact .single ⟨3, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail (.single ⟨0, rfl, rfl⟩) ⟨4, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail (.single ⟨1, rfl, rfl⟩) ⟨7, rfl, rfl⟩ }
  one_target := by decide
  currents := ⟨0, 0, 1, 2, by decide, rfl, rfl, rfl, rfl, by decide⟩
  no_eikonal := by decide
  no_pdfOp := by intro v a; fin_cases v <;> simp [graph]
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by decide
  target_cut := by decide
  photon_reach := by
    intro v hv
    fin_cases v
    · exact (hv rfl).elim
    · exact ⟨1, 0, rfl, .refl⟩
    · exact ⟨2, 0, rfl, .refl⟩
    · exact ⟨1, 0, rfl, Relation.ReflTransGen.tail
        (.single ⟨by decide, by decide, 10, rfl, rfl⟩) ⟨by decide, by decide, 15, rfl, rfl⟩⟩
    · exact ⟨2, 0, rfl, Relation.ReflTransGen.tail
        (.single ⟨by decide, by decide, 13, rfl, rfl⟩) ⟨by decide, by decide, 17, rfl, rfl⟩⟩
    · exact ⟨1, 0, rfl, .single ⟨by decide, by decide, 15, rfl, rfl⟩⟩
    · exact ⟨2, 0, rfl, .single ⟨by decide, by decide, 17, rfl, rfl⟩⟩
  no_target_leg := noLeg

/-- **[G.25]** This graph occurs at power four. -/
theorem member : graph ∈ disGraphs 2 4 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨valid, by decide⟩

/-- **[RG.5]** The two left target legs contradict the same clause for every A. -/
theorem noRegion (A : Finset (Fin 7)) : ¬ graph.IsRegion A := by
  intro h
  exact (by decide : (0 : Fin 20) ≠ 2)
    (h.target_one_quark true 0 (by decide) 2 (by decide) trivial trivial)


/-- **[RG.5]** The proposed collinear set consists of T and both spectator vertices. -/
abbrev collinear : Finset (Fin 7) := {0, 3, 4}

/-- **[RG.5]** Every other region clause holds for the spectator set. -/
theorem remaining :
    (∀ v, graph.g.kind v = .target → v ∈ collinear) ∧
    (∀ v f, (graph.g.kind v).photonFlavor = some f → v ∉ collinear) ∧
    graph.g.InducedConnected collinear ∧ graph.g.InducedConnected collinearᶜ ∧
    (∀ s, (graph.attachments collinear s).Nonempty) ∧
    (∀ s, ∀ h ∈ graph.attachments collinear s, CutGraph.isParton (graph.g.field h)) ∧
    (∀ s, ∀ h ∈ graph.attachments collinear s, ∀ h' ∈ graph.attachments collinear s,
      CutGraph.isQuarkLike (graph.g.field h) → CutGraph.isQuarkLike (graph.g.field h') → h = h') ∧
    (∀ s, ∀ h ∈ graph.attachments collinear s,
      CutGraph.isQuarkLike (graph.g.field h) → ¬ graph.IsCut h) ∧
    (∀ s, ∀ h ∈ graph.targetLegs s, ¬ CutGraph.isGhostLike (graph.g.field h)) ∧
    graph.NoTargetSelfEnergy collinear ∧ graph.HardPhoton collinear := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, by decide, by decide, by decide,
    by decide, ?_, by decide⟩
  · apply FGraph.inducedConnected_of_root _ _ 0
    intro v hv
    fin_cases v <;> simp [collinear] at hv
    · rfl
    · exact .single ⟨by decide, by decide, 2, rfl, rfl⟩
    · exact .single ⟨by decide, by decide, 3, rfl, rfl⟩
  · apply FGraph.inducedConnected_of_root _ _ 5
    intro v hv
    fin_cases v <;> simp [collinear] at hv
    · exact .single ⟨by decide, by decide, 15, rfl, rfl⟩
    · exact Relation.ReflTransGen.tail (.single ⟨by decide, by decide, 14, rfl, rfl⟩)
        ⟨by decide, by decide, 17, rfl, rfl⟩
    · rfl
    · exact .single ⟨by decide, by decide, 14, rfl, rfl⟩
  · intro s
    cases s
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · intro h ha hb hc W _ hm hn closed
    have hits : ∀ i, graph.g.vtx i ∉ collinear → graph.g.vtx (graph.g.pair i) ∉ collinear →
        ¬ graph.IsCut i → i = 4 ∨ i = 7 ∨ i = 15 ∨ i = 17 := by decide
    left
    rcases hits h ha hb hc with rfl|rfl|rfl|rfl
    · exact ⟨1, hm, rfl⟩
    · exact ⟨2, hm, rfl⟩
    · have b := closed 14 (by decide) (by decide) hm (by decide)
      exact ⟨2, closed 17 (by decide) (by decide) b (by decide), rfl⟩
    · have a := closed 18 (by decide) (by decide) hm (by decide)
      exact ⟨1, closed 15 (by decide) (by decide) a (by decide), rfl⟩

end DISFact.SpectatorCheck
