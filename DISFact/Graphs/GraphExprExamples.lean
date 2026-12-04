import DISFact.Regions.Examples
import DISFact.Graphs.GraphExpr

/-!
# Chapter 3 — Examples: the canonical routing of the example cut graphs

The computable spanning-tree routing [GE.7p] passes its checks on the handbag
and on the one-loop real-emission graph, so `GE.routing` is the canonical routing there and
`GE.disExpr` is a single explicit term.
-/

namespace DISFact

namespace GE

set_option maxRecDepth 20000

/-- **[GE.21]** The handbag has a canonical momentum routing. -/
theorem canonicalRouting_handbag_isSome : (canonicalRouting (handbag (0 : Fin 1))).isSome = true := by
  decide

/-- **[GE.22]** The one-loop real-emission graph has a canonical momentum routing. -/
theorem canonicalRouting_realEmission_isSome :
    (canonicalRouting (realEmission (0 : Fin 1))).isSome = true := by
  decide

/-- **[GE.23]** In the canonical routing of the real-emission graph, `q` avoids the collinear
region `A = {target, both quark–gluon vertices}` ([RG.ex2c]; interface Q-I6). -/
theorem canonicalRouting_realEmission_qAvoids :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)), R.QAvoids ({0, 3, 4} : Finset (Fin 5)) := by
  decide

/-- **[GE.24]** In the canonical routing of the real-emission graph every cut line is a loop
coordinate (a chord), so each cut `δ⁺` fixes the minus component of one loop variable ([LF.9]). -/
theorem canonicalRouting_realEmission_cut_coord :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)), ∀ h,
      Canon.isCut (realEmission (0 : Fin 1)) h = true →
        ∃ j, R.coord j = h ∨ R.coord j = (realEmission (0 : Fin 1)).g.pair h := by
  decide

/-! ### Q-I6: a labelling for which the canonical `q` path runs through the target -/

variable {nf : ℕ}

/-- **[GE.25] Left vertex correction, relabelled.** Vertices: `0` target, `1` current (left),
`2` current (right), `3`, `4` quark–gluon vertices (left). Quark line: target → `3` → `1` → `4` →
(cut) → `2` → target; gluon `3`–`4`. The half-edges are numbered so that the breadth-first sweep
from the left photon vertex reaches the target (through `3`) before the right photon vertex. -/
abbrev vertexCorrLeft (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![3, 3, 0, 2, 0, 1, 1, 2, 4, 4, 3, 4]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![6, 2, 1, 4, 3, 9, 0, 8, 7, 5, 11, 10]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .antiquark f, .quark f, .antiquark f, .gluon, .gluon] }
  side := ![true, true, false, true, true]

/-- **[GE.25a]** It is a DIS cut graph. -/
theorem vertexCorrLeft_isDIS (f : Fin nf) : (vertexCorrLeft f).IsDIS where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp
      signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> rfl
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact Relation.ReflTransGen.tail (.single ⟨2, rfl, rfl⟩) ⟨0, rfl, rfl⟩
        · exact .single ⟨4, rfl, rfl⟩
        · exact .single ⟨2, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail (.single ⟨2, rfl, rfl⟩) ⟨0, rfl, rfl⟩) ⟨5, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all⟩
  no_eikonal := by intro v; fin_cases v <;> simp
  no_pdfOp := by intro v a; fin_cases v <;> simp
  cut_ok := by intro h _; fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all

/-- **[GE.25b]** It is in `disGraphs nf 2`. -/
theorem vertexCorrLeft_mem_disGraphs (f : Fin nf) : vertexCorrLeft f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨vertexCorrLeft_isDIS f, by simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]⟩

/-- **[GE.25c]** `A = {target}` is a region of it. -/
theorem vertexCorrLeft_isRegion (f : Fin nf) :
    (vertexCorrLeft f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (vertexCorrLeft f).attachments ({0} : Finset (Fin 5)) true = {2} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (vertexCorrLeft f).attachments ({0} : Finset (Fin 5)) false = {4} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 5, rfl, rfl⟩)
          ⟨by simp, by simp, 8, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 6, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 5, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        trivial
    attach_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    attach_not_cut := by
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.IsCut] }

/-- **[GE.25d] The canonical routing violates Q-I6 here:** it exists, and it puts `q` on a
half-edge at the target, so it does not avoid the region `A = {target}` [GE.25c]. The canonical
`q` path is a breadth-first search through all lines, and its sweeps visit half-edges in index
order, so whether it avoids `A` depends on the labelling. -/
theorem canonicalRouting_vertexCorrLeft_not_qAvoids :
    ∃ R ∈ canonicalRouting (vertexCorrLeft (0 : Fin 1)), ¬ R.QAvoids ({0} : Finset (Fin 5)) := by
  decide

/-- **[GE.25e]** The routing avoiding the region `A = {target}` [GE.7p'] exists on the same graph,
and keeps `q` off `A` by [GE.7s]. -/
theorem canonicalRoutingAvoiding_vertexCorrLeft :
    (canonicalRoutingAvoiding (vertexCorrLeft (0 : Fin 1)) {0}).isSome = true ∧
      ∀ R ∈ canonicalRoutingAvoiding (vertexCorrLeft (0 : Fin 1)) {0},
        R.QAvoids ({0} : Finset (Fin 5)) :=
  ⟨by decide, canonicalRoutingAvoiding_qAvoids _ _⟩

end GE

end DISFact
