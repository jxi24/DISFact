import DISFact.Assembly.CtGraphs

/-!
# The `k = 2` UV skeletons of p3 ([R.15a.3.p3] h4 (ii), B62)

At `k = 2` a graph with a [GE.19a] entry is a `k = 0` handbag with one one-loop insertion on an
uncut line off the target ([R.15a.3.p3.h4d], [R.15a.3.p3.h4p], [R.15a.3.p3.h4q]; B62 "k = 2
infrastructure"). The quark-line representatives are defined here: the vertex correction `V` at the
left/right photon vertex and the self-energy `S` on the left/right target line. Vertices: `0`
target, `1` left current, `2` right current, `3`, `4` the two `qqg` vertices; at each vertex the
half-edges are ordered quark, antiquark (, gluon), as in [R.15a.3.c1].
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

/-- **[R.15a.3.p3.h4r] Vertex-correction handbag on the left** for flavor `f`: the quark line runs
target → `3` → `1` (left current) → `4` → `2` (right current, across the cut `4`–`2`) → target, with
the gluon `3`–`4` around the left photon vertex (the graph `V` of B62/B65). -/
abbrev vertexLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 3, 3, 3, 1, 1, 4, 4, 4, 2, 2]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f,
        .quark f, .antiquark f, .gluon, .quark f, .antiquark f] }
  side := ![true, true, false, true, true]

/-- **[R.15a.3.p3.h4s] Self-energy handbag on the left** for flavor `f`: the quark line runs target
→ `3` → `4` → `1` (left current) → `2` (right current, across the cut) → target, with the gluon
`3`–`4` (the graph `S` of B62/B65). -/
abbrev selfEnergyLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 3, 3, 3, 4, 4, 4, 1, 1, 2, 2]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![3, 10, 6, 0, 7, 9, 2, 4, 11, 5, 1, 8]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f,
        .gluon, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, true, true]

/-- **[R.15a.3.p3.h4t]** The left vertex-correction handbag is a DIS cut graph with `gPower = 2`. -/
theorem vertexLeft_mem_disGraphs (f : Fin nf) : vertexLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .single ⟨0, rfl, rfl⟩
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨4, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 2, rfl, rfl⟩⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 8, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h4u]** The left self-energy handbag is a DIS cut graph with `gPower = 2`. -/
theorem selfEnergyLeft_mem_disGraphs (f : Fin nf) : selfEnergyLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .tail (.tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩) ⟨5, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .single ⟨0, rfl, rfl⟩
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨2, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨1, f, rfl, .tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩)
        ⟨by simp, by simp, 5, rfl, rfl⟩⟩
      · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 5, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h4v] Vertex-correction handbag on the right** for flavor `f`: the quark line runs
target → `1` (left current) → `4` (across the cut `1`–`4`) → `2` (right current) → `3` → target,
with the gluon `3`–`4` around the right photon vertex (mirror of [R.15a.3.p3.h4r]). -/
abbrev vertexRight (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 3, 3, 3, 1, 1, 4, 4, 4, 2, 2]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![6, 2, 1, 10, 9, 8, 0, 11, 5, 4, 3, 7]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f,
        .quark f, .antiquark f, .gluon, .quark f, .antiquark f] }
  side := ![true, true, false, false, false]

/-- **[R.15a.3.p3.h4w] Self-energy handbag on the right** for flavor `f`: the quark line runs target
→ `1` (left current) → `2` (right current, across the cut) → `4` → `3` → target, with the gluon
`3`–`4` (mirror of [R.15a.3.p3.h4s]). -/
abbrev selfEnergyRight (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 3, 3, 3, 4, 4, 4, 1, 1, 2, 2]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![9, 2, 1, 5, 7, 3, 10, 4, 11, 0, 6, 8]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .gluon, .quark f, .antiquark f,
        .gluon, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false, false, false]

/-- **[R.15a.3.p3.h4x]** The right vertex-correction handbag is a DIS cut graph with `gPower = 2`.
-/
theorem vertexRight_mem_disGraphs (f : Fin nf) : vertexRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨3, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨4, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 3, rfl, rfl⟩⟩
      · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 7, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h4y]** The right self-energy handbag is a DIS cut graph with `gPower = 2`. -/
theorem selfEnergyRight_mem_disGraphs (f : Fin nf) : selfEnergyRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by
          intro v sig hsig
          fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j hj; fin_cases v <;> simp_all [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .tail (.tail (.single ⟨1, rfl, rfl⟩) ⟨3, rfl, rfl⟩) ⟨6, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨3, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all [VertexKind.photonFlavor]⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .tail (.single ⟨by simp, by simp, 3, rfl, rfl⟩)
        ⟨by simp, by simp, 6, rfl, rfl⟩⟩
      · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 6, rfl, rfl⟩⟩ }

/-- **[R.15a.3.p3.h4z1] Antiquark-flow `vertexLeft`** for flavor `f`: [R.15a.3.p3.h4r] with every
field replaced by its `dual` (same vertices, pairing and sides), as [R.15a.3.c10]. -/
abbrev antiVertexLeft (f : Fin nf) : CutGraph nf :=
  ⟨{ (vertexLeft f).g with field := fun h => ((vertexLeft f).g.field h).dual },
    (vertexLeft f).side⟩

/-- **[R.15a.3.p3.h4z2] Antiquark-flow `selfEnergyLeft`** for flavor `f`: [R.15a.3.p3.h4s] with
every field replaced by its `dual` (same vertices, pairing and sides), as [R.15a.3.c10]. -/
abbrev antiSelfEnergyLeft (f : Fin nf) : CutGraph nf :=
  ⟨{ (selfEnergyLeft f).g with field := fun h => ((selfEnergyLeft f).g.field h).dual },
    (selfEnergyLeft f).side⟩

/-- **[R.15a.3.p3.h4z3] Antiquark-flow `vertexRight`** for flavor `f`: [R.15a.3.p3.h4v] with every
field replaced by its `dual` (same vertices, pairing and sides), as [R.15a.3.c10]. -/
abbrev antiVertexRight (f : Fin nf) : CutGraph nf :=
  ⟨{ (vertexRight f).g with field := fun h => ((vertexRight f).g.field h).dual },
    (vertexRight f).side⟩

/-- **[R.15a.3.p3.h4z4] Antiquark-flow `selfEnergyRight`** for flavor `f`: [R.15a.3.p3.h4w] with
every field replaced by its `dual` (same vertices, pairing and sides), as [R.15a.3.c10]. -/
abbrev antiSelfEnergyRight (f : Fin nf) : CutGraph nf :=
  ⟨{ (selfEnergyRight f).g with field := fun h => ((selfEnergyRight f).g.field h).dual },
    (selfEnergyRight f).side⟩

/-- **[R.15a.3.p3.h4z5]** The antiquark-flow graph [R.15a.3.p3.h4z1] is a DIS cut graph with `gPower
= 2`. -/
theorem antiVertexLeft_mem_disGraphs (f : Fin nf) : antiVertexLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    vertexLeft_mem_disGraphs f : (vertexLeft f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.p3.h4z6]** The antiquark-flow graph [R.15a.3.p3.h4z2] is a DIS cut graph with `gPower
= 2`. -/
theorem antiSelfEnergyLeft_mem_disGraphs (f : Fin nf) : antiSelfEnergyLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    selfEnergyLeft_mem_disGraphs f : (selfEnergyLeft f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.p3.h4z7]** The antiquark-flow graph [R.15a.3.p3.h4z3] is a DIS cut graph with `gPower
= 2`. -/
theorem antiVertexRight_mem_disGraphs (f : Fin nf) : antiVertexRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    vertexRight_mem_disGraphs f : (vertexRight f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

/-- **[R.15a.3.p3.h4z8]** The antiquark-flow graph [R.15a.3.p3.h4z4] is a DIS cut graph with `gPower
= 2`. -/
theorem antiSelfEnergyRight_mem_disGraphs (f : Fin nf) :
    antiSelfEnergyRight f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := (by simpa only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
    selfEnergyRight_mem_disGraphs f : (selfEnergyRight f).IsDIS ∧ _)
  refine ⟨{ h.1 with wf := ?_, cut_ok := ?_ }, h.2⟩
  · exact {
      no_external := by intro i; fin_cases i <;> simp
      dual := by intro i; fin_cases i <;> rfl
      no_target_selfloop := h.1.wf.no_target_selfloop
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig
        all_goals
          apply Or.inl
          first
          | (change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
          | (change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
             exact Multiset.cons_swap _ _ _)
      ct_pos := h.1.wf.ct_pos
      connected := h.1.wf.connected }
  · intro i _
    fin_cases i <;> trivial

end CtGraphs

end DISFact
