import DISFact.Assembly.CtGraphs
import DISFact.Regions.Approximator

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
  { no_target_leg := CutGraph.noTargetLegCorrection_of_rung _ (x := (3 : Fin 5)) (y := (4 : Fin 5))
      (l := (2 : Fin 12)) (l' := (7 : Fin 12)) (m := (4 : Fin 12)) (by simp)
      (by intro v hv; fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢) (by simp) (by simp)
      rfl rfl rfl rfl (by simp) (by simp) (by simp [CutGraph.LegVertexOK])
      (by simp [CutGraph.LegVertexOK])
    wf :=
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

/-- **[R.15a.3.p3.h4u]** The left self-energy handbag satisfies `IsDISBase` with `gPower = 2`
(old → new after #211: not a DIS graph under Q-TLEG, a correction on a target leg). -/
theorem selfEnergyLeft_isDISBase (f : Fin nf) :
    (selfEnergyLeft f).IsDISBase ∧ (selfEnergyLeft f).g.gPower = 2 := by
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
  { no_target_leg := CutGraph.noTargetLegCorrection_of_rung _ (x := (3 : Fin 5)) (y := (4 : Fin 5))
      (l := (3 : Fin 12)) (l' := (8 : Fin 12)) (m := (4 : Fin 12)) (by simp)
      (by intro v hv; fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢) (by simp) (by simp)
      rfl rfl rfl rfl (by simp) (by simp) (by simp [CutGraph.LegVertexOK])
      (by simp [CutGraph.LegVertexOK])
    wf :=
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

/-- **[R.15a.3.p3.h4y]** The right self-energy handbag satisfies `IsDISBase` with `gPower = 2`
(old → new after #211: not a DIS graph under Q-TLEG, a correction on a target leg). -/
theorem selfEnergyRight_isDISBase (f : Fin nf) :
    (selfEnergyRight f).IsDISBase ∧ (selfEnergyRight f).g.gPower = 2 := by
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
  refine ⟨{ h.1 with
    wf := ?_
    cut_ok := ?_
    no_target_leg := fun X hX => h.1.no_target_leg X ⟨hX.1, hX.2, hX.3, hX.4⟩ }, h.2⟩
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

/-- **[R.15a.3.p3.h4z6]** The antiquark-flow graph [R.15a.3.p3.h4z2] satisfies `IsDISBase` with `gPower = 2`
(old → new after #211: not a DIS graph under Q-TLEG). -/
theorem antiSelfEnergyLeft_isDISBase (f : Fin nf) :
    (antiSelfEnergyLeft f).IsDISBase ∧ (antiSelfEnergyLeft f).g.gPower = 2 := by
  have h := selfEnergyLeft_isDISBase f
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
  refine ⟨{ h.1 with
    wf := ?_
    cut_ok := ?_
    no_target_leg := fun X hX => h.1.no_target_leg X ⟨hX.1, hX.2, hX.3, hX.4⟩ }, h.2⟩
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

/-- **[R.15a.3.p3.h4z8]** The antiquark-flow graph [R.15a.3.p3.h4z4] satisfies `IsDISBase` with `gPower = 2`
(old → new after #211: not a DIS graph under Q-TLEG). -/
theorem antiSelfEnergyRight_isDISBase (f : Fin nf) :
    (antiSelfEnergyRight f).IsDISBase ∧ (antiSelfEnergyRight f).g.gPower = 2 := by
  have h := selfEnergyRight_isDISBase f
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

/-! ### Inflow loops on `vertexLeft` ([R.15a.3.p3] h4 (ii) (c), B62) -/

/-- **[R.15a.3.p3.h4z9] Inflow loops of the target on `vertexLeft`:** for any routing, the inflow
loops [RG.11.d3] of `A₀ = {0}` (the target) are the loops in the momentum of the target line
`0`–`3` (the other `A₀`–`H` line `0`–`2` carries minus that momentum, by conservation at `0`). -/
theorem inflowLoops_vertexLeft_target (f : Fin nf) (R : GE.MomentumRouting (vertexLeft f)) :
    inflowLoops R {0} = Finset.univ.filter fun j => R.loopCoeff 3 j ≠ 0 := by
  have hA : hardAttach (vertexLeft f) {0} = {3, 10} := by
    ext h; fin_cases h <;> simp [hardAttach]
  ext j
  have c0 : R.loopCoeff 0 j + R.loopCoeff 1 j = 0 := by
    have h := congrFun (R.cons_loop 0) j
    simp only [FGraph.halfEdgesAt, Finset.sum_apply, Finset.sum_filter, Fin.sum_univ_succ,
      Fin.sum_univ_zero] at h
    simp at h
    exact h
  have p0 : R.loopCoeff 3 j = -R.loopCoeff 0 j := congrFun (R.pair_loop 0) j
  have p1 : R.loopCoeff 10 j = -R.loopCoeff 1 j := congrFun (R.pair_loop 1) j
  have h10 : R.loopCoeff 10 j = -R.loopCoeff 3 j := by rw [p0, p1]; linarith
  simp only [inflowLoops, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, h10, neg_ne_zero, or_self]

/-- **[R.15a.3.p3.h4z10] Inflow loops of target plus vertex on `vertexLeft`:** for any routing, the
inflow loops [RG.11.d3] of `A₁ = {0, 3}` are all loops: a loop absent from the `A₁`–`H` lines
`3`–`1`, `3`–`4` (gluon), `0`–`2` would be absent from every line, contradicting its coordinate
half-edge. -/
theorem inflowLoops_vertexLeft_targetVertex (f : Fin nf) (R : GE.MomentumRouting (vertexLeft f)) :
    inflowLoops R {0, 3} = Finset.univ := by
  have hA : hardAttach (vertexLeft f) {0, 3} = {6, 9, 10} := by
    ext h; fin_cases h <;> simp [hardAttach]
  ext j
  simp only [inflowLoops, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, iff_true]
  by_contra hj
  simp only [not_or, not_not] at hj
  obtain ⟨h6, h9, h10⟩ := hj
  have cv : ∀ v : Fin 5, ∑ h ∈ (vertexLeft f).g.halfEdgesAt v, R.loopCoeff h j = 0 := fun v => by
    rw [← Finset.sum_apply]; exact congrFun (R.cons_loop v) j
  have c0 := cv 0
  have c1 := cv 1
  have c2 := cv 2
  have c3 := cv 3
  have c4 := cv 4
  simp only [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    at c0 c1 c2 c3 c4
  simp at c0 c1 c2 c3 c4
  have p0 : R.loopCoeff 3 j = -R.loopCoeff 0 j := congrFun (R.pair_loop 0) j
  have p1 : R.loopCoeff 10 j = -R.loopCoeff 1 j := congrFun (R.pair_loop 1) j
  have p2 : R.loopCoeff 6 j = -R.loopCoeff 2 j := congrFun (R.pair_loop 2) j
  have p4 : R.loopCoeff 9 j = -R.loopCoeff 4 j := congrFun (R.pair_loop 4) j
  have p5 : R.loopCoeff 8 j = -R.loopCoeff 5 j := congrFun (R.pair_loop 5) j
  have p7 : R.loopCoeff 11 j = -R.loopCoeff 7 j := congrFun (R.pair_loop 7) j
  have hz : ∀ h, R.loopCoeff h j = 0 := by
    intro h; fin_cases h <;> simp <;> omega
  have hc := congrFun (R.coord_loop j) j
  rw [hz, Pi.single_eq_same] at hc
  exact zero_ne_one hc

end CtGraphs

end DISFact
