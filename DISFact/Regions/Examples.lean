import DISFact.Regions.RegionDec

/-!
# Chapters 3 and 5 — examples of DIS cut graphs and their regions (non-vacuity checks)

Concrete DIS cut graphs, used to check that the definitions [G.16], [G.20] and [G.25] are not
vacuous:
* `handbag f`: the tree-level handbag graph (target → quark `f` → photon vertex → cut quark →
  photon vertex → target), `gPower = 0`; its only region is `{T}`;
* `realEmission f`: the one-loop initial-state real-emission graph (the incoming quark emits a cut
  gluon on each side of the cut before absorbing the photon), `gPower = 2`; its regions are
  `{T}`, `{T, a}`, `{T, b}` and `{T, a, b}` (B29 (a), 2026-12-06: the cut gluon may be an `A`–`H`
  line; under the old Q-D3 clause only `{T}` and `{T, a, b}` were regions);
* `catEars f`: a `gPower = 0` graph in which both quark lines of each current vertex run into the
  target blob (four target legs); it is a DIS graph with no region ([RG.ex1]);
* `targetTadpole f`: the handbag with a gluon two-point counterterm hanging on the target blob
  alone; it is not a DIS graph (`photon_reach`, B32 (e)) and shows why ([RG.ex5]);
* `handbagFlip f`: the handbag with the target blob on the right of the cut; it is not a DIS graph
  (decision Q-D1b, 2026-12-02), so the double counting of [G.25] is gone.

Vertex `0` is always the target blob.
-/

namespace DISFact

variable {nf : ℕ}

namespace FGraph

/-- **[G.42a]** The propagator relation on vertices is symmetric (propagators are undirected). -/
theorem adj_symm (G : FGraph nf) (S : Set (Fin G.nV)) {a b : Fin G.nV}
    (h : a ∈ S ∧ b ∈ S ∧ ∃ e, G.vtx e = a ∧ G.vtx (G.pair e) = b) :
    b ∈ S ∧ a ∈ S ∧ ∃ e, G.vtx e = b ∧ G.vtx (G.pair e) = a := by
  obtain ⟨ha, hb, e, rfl, rfl⟩ := h
  exact ⟨hb, ha, G.pair e, rfl, by rw [G.pair_invol]⟩

/-- **[G.42b]** A graph is connected if every vertex is reachable from one root. -/
theorem connected_of_root (G : FGraph nf) (r : Fin G.nV)
    (h : ∀ v, Relation.ReflTransGen (fun a b => ∃ e, G.vtx e = a ∧ G.vtx (G.pair e) = b) r v) :
    G.Connected := by
  have hsymm : ∀ a b, Relation.ReflTransGen
      (fun a b => ∃ e, G.vtx e = a ∧ G.vtx (G.pair e) = b) a b →
      Relation.ReflTransGen (fun a b => ∃ e, G.vtx e = a ∧ G.vtx (G.pair e) = b) b a := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head
        (G.adj_symm Set.univ ⟨trivial, trivial, hbc⟩).2.2 ih
  intro v w
  exact (hsymm _ _ (h v)).trans (h w)

/-- **[G.42c]** A vertex set induces a connected subgraph if every member is reachable from one
member inside the set. -/
theorem inducedConnected_of_root (G : FGraph nf) (S : Finset (Fin G.nV)) (r : Fin G.nV)
    (h : ∀ v ∈ S, Relation.ReflTransGen
      (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ e, G.vtx e = a ∧ G.vtx (G.pair e) = b) r v) :
    G.InducedConnected S := by
  have hsymm : ∀ a b, Relation.ReflTransGen
      (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ e, G.vtx e = a ∧ G.vtx (G.pair e) = b) a b →
      Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ e, G.vtx e = a ∧ G.vtx (G.pair e) = b) b a := by
    intro a b hab
    induction hab with
    | refl => rfl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head (G.adj_symm (S : Set (Fin G.nV)) hbc) ih
  intro v hv w hw
  exact (hsymm _ _ (h v hv)).trans (h w hw)

end FGraph

/-- **[G.43] Tree-level handbag graph** for quark flavor `f`. Vertices: `0` target, `1` current
(left of the cut), `2` current (right). Propagators: target–`1` (incoming quark, left),
`1`–`2` (the cut final-state quark), `2`–target (incoming quark, right). -/
abbrev handbag (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 6
      vtx := ![0, 0, 1, 1, 2, 2]
      kind := ![.target, .current f, .current f]
      pair := ![3, 4, 5, 0, 1, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f] }
  side := ![true, true, false]

/-- **[G.43a]** The handbag graph is a DIS cut graph. -/
theorem handbag_isDIS (f : Fin nf) : (handbag f).IsDIS where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp [handbag]
      signature := by
        intro v sig hsig
        fin_cases v <;> cases hsig <;> exact .inl rfl
      ct_pos := by intro v j; fin_cases v <;> simp [handbag, VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all [handbag]⟩
  no_eikonal := by intro v; fin_cases v <;> simp [handbag]
  no_pdfOp := by intro v a; fin_cases v <;> simp [handbag]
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
  no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
    fin_cases v <;> simp [CutGraph.LegVertexOK] at hv

/-- **[G.43b]** The handbag graph carries `g_s^0` (decision Q-D6, 2026-12-02: graphs are indexed
by their power of `g_s`). -/
theorem handbag_gPower (f : Fin nf) : (handbag f).g.gPower = 0 := by
  simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]

/-- **[G.43c]** The handbag graph has one loop (the momentum of the target's quark legs). -/
theorem handbag_loops (f : Fin nf) : (handbag f).g.loops = 1 := by simp [FGraph.loops]

/-- **[G.43d] Non-vacuity of [G.25] at `k = 0`:** the handbag graph is a DIS graph with
`gPower = 0`. -/
theorem handbag_mem_disGraphs (f : Fin nf) : handbag f ∈ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨handbag_isDIS f, handbag_gPower f⟩

/-- **[G.44] One-loop real-emission graph** for quark flavor `f`. Vertices: `0` target, `1`
current (left), `2` current (right), `3` quark–gluon vertex (left), `4` quark–gluon vertex
(right). Quark line: target → `3` → `1` → (cut) → `2` → `4` → target; gluon `3`–`4` (cut).
Half-edges are numbered so that at each vertex they come in the order of its signature
(quark, antiquark, gluon). -/
abbrev realEmission (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .current f, .current f, .qqg f, .qqg f]
      pair := ![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f, .gluon, .quark f, .antiquark f, .gluon] }
  side := ![true, true, false, true, false]

/-- **[G.44a]** The real-emission graph is a DIS cut graph. -/
theorem realEmission_isDIS (f : Fin nf) : (realEmission f).IsDIS where
  wf :=
    { no_external := by intro h; fin_cases h <;> simp
      dual := by intro h; fin_cases h <;> rfl
      no_target_selfloop := by intro h; fin_cases h <;> simp
      signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        fin_cases v
        · rfl
        · exact Relation.ReflTransGen.tail (.single ⟨0, rfl, rfl⟩) ⟨6, rfl, rfl⟩
        · exact Relation.ReflTransGen.tail (.single ⟨1, rfl, rfl⟩) ⟨10, rfl, rfl⟩
        · exact .single ⟨0, rfl, rfl⟩
        · exact .single ⟨1, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all⟩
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
    · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 6, rfl, rfl⟩⟩
    · exact ⟨2, f, rfl, .single ⟨by simp, by simp, 10, rfl, rfl⟩⟩
  no_target_leg := CutGraph.noTargetLegCorrection_of_rung _ (x := (3 : Fin 5)) (y := (4 : Fin 5))
    (l := (6 : Fin 12)) (l' := (10 : Fin 12)) (m := (8 : Fin 12)) (by simp)
    (by intro v hv; fin_cases v <;> simp [CutGraph.LegVertexOK] at hv ⊢) (by simp) (by simp)
    rfl rfl rfl rfl (by simp) (by simp) (by simp [CutGraph.LegVertexOK])
    (by simp [CutGraph.LegVertexOK])

/-- **[G.44b]** The real-emission graph carries `g_s^2` (one loop; decision Q-D6, 2026-12-02). -/
theorem realEmission_gPower (f : Fin nf) : (realEmission f).g.gPower = 2 := by
  simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]

/-- **[G.44c]** The real-emission graph has two loops (target-leg momentum and gluon momentum). -/
theorem realEmission_loops (f : Fin nf) : (realEmission f).g.loops = 2 := by simp [FGraph.loops]

/-- **[G.44d] Non-vacuity of [G.25] at `k = 2`:** the real-emission graph is a DIS graph with
`gPower = 2` (decision Q-D6, 2026-12-02). -/
theorem realEmission_mem_disGraphs (f : Fin nf) : realEmission f ∈ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨realEmission_isDIS f, realEmission_gPower f⟩

/-- **[G.43e]** The handbag graph with the (physically irrelevant) side of the target blob
flipped; excluded from `disGraphs` by `target_side` (decision Q-D1b, 2026-12-02). -/
abbrev handbagFlip (f : Fin nf) : CutGraph nf := ⟨(handbag f).g, ![false, true, false]⟩

/-- **[G.43f] No double counting in [G.25]** (decision Q-D1b, 2026-12-02): the handbag graph
with the target blob on the right of the cut is not a DIS graph (`target_side`). -/
theorem handbagFlip_not_isDIS (f : Fin nf) : ¬ (handbagFlip f).IsDIS := fun h => by
  have := h.target_side 0 rfl
  simp at this

/-- **[G.43g]** The flipped handbag graph is not in `disGraphs nf 0`. -/
theorem handbagFlip_not_mem_disGraphs (f : Fin nf) : handbagFlip f ∉ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and]
  exact fun h => absurd h (handbagFlip_not_isDIS f)

/-! ### Regions of the real-emission graph -/

/-- **[RG.ex2a]** The hard region `A = {target}` of the real-emission graph. -/
theorem realEmission_isRegion_hard (f : Fin nf) :
    (realEmission f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (realEmission f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (realEmission f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (realEmission f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (realEmission f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 3, rfl, rfl⟩
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 3, rfl, rfl⟩)
          ⟨by simp, by simp, 8, rfl, rfl⟩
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
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[RG.ex2b] `{T, a}` is a region** of the real-emission graph (B29 option (a), decision of the
project lead, 2026-12-06; old statement: `{T, a}` is not a region, by Q-D3): the cut gluon runs
from `A` (left) to `H` (right), which [RG.5] now allows for a gluon. -/
theorem realEmission_isRegion_left (f : Fin nf) :
    (realEmission f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  have hT : (realEmission f).attachments ({0, 3} : Finset (Fin 5)) true = {6} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (realEmission f).attachments ({0, 3} : Finset (Fin 5)) false = {1, 8} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (realEmission f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (realEmission f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 0, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
      · exact Relation.ReflTransGen.tail (.single ⟨by simp, by simp, 2, rfl, rfl⟩)
          ⟨by simp, by simp, 4, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> first | rfl | exact hq.elim | exact hq'.elim
    attach_not_cut := by
      intro s h hh hq
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;>
        first | (simp [CutGraph.IsCut]; done) | exact absurd hq (by simp [CutGraph.isQuarkLike])
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[RG.ex2b']** Symmetrically, `{T, b}` is a region of the real-emission graph (B29 (a); old
statement: not a region). -/
theorem realEmission_isRegion_right (f : Fin nf) :
    (realEmission f).IsRegion ({0, 4} : Finset (Fin 5)) := by
  have hT : (realEmission f).attachments ({0, 4} : Finset (Fin 5)) true = {0, 11} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (realEmission f).attachments ({0, 4} : Finset (Fin 5)) false = {10} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (realEmission f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (realEmission f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 1, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 3, rfl, rfl⟩
    attach_nonempty := by intro s; cases s <;> simp [hT, hF]
    attach_parton := by
      intro s h hh; cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> first | rfl | exact hq.elim | exact hq'.elim
    attach_not_cut := by
      intro s h hh hq
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;>
        first | (simp [CutGraph.IsCut]; done) | exact absurd hq (by simp [CutGraph.isQuarkLike])
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[RG.ex2c]** The collinear region `A = {target, both quark–gluon vertices}` of the
real-emission graph. -/
theorem realEmission_isRegion_coll (f : Fin nf) :
    (realEmission f).IsRegion ({0, 3, 4} : Finset (Fin 5)) := by
  have hT : (realEmission f).attachments ({0, 3, 4} : Finset (Fin 5)) true = {6} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (realEmission f).attachments ({0, 3, 4} : Finset (Fin 5)) false = {10} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (realEmission f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (realEmission f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 0, rfl, rfl⟩
      · exact .single ⟨by simp, by simp, 1, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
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
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[RG.ex2] Regions of the real-emission graph** (decision Q-D3, 2026-12-02, relaxed by B29 (a),
2026-12-06): every region is `{T}`, `{T, a}`, `{T, b}` or `{T, a, b}` (old statement: `{T}` or
`{T, a, b}`). -/
theorem realEmission_regions (f : Fin nf) (R : Region (realEmission f)) :
    R.A = {0} ∨ R.A = {0, 3} ∨ R.A = {0, 4} ∨ R.A = {0, 3, 4} := by
  obtain ⟨A, hA⟩ := R
  change A = {0} ∨ A = {0, 3} ∨ A = {0, 4} ∨ A = {0, 3, 4}
  have h0 : (0 : Fin 5) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 5) ∉ A := hA.current_not_mem 1 f rfl
  have h2 : (2 : Fin 5) ∉ A := hA.current_not_mem 2 f rfl
  by_cases h3 : (3 : Fin 5) ∈ A <;> by_cases h4 : (4 : Fin 5) ∈ A
  · right; right; right; ext v; fin_cases v <;> simp [h0, h1, h2, h3, h4]
  · right; left; ext v; fin_cases v <;> simp [h0, h1, h2, h3, h4]
  · right; right; left; ext v; fin_cases v <;> simp [h0, h1, h2, h3, h4]
  · left; ext v; fin_cases v <;> simp [h0, h1, h2, h3, h4]

/-! ### The handbag graph has exactly one region -/

-- B65 (c): for S, with 3 and 4 the self-energy vertices, only {0, 3, 4} survives.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
example :
    let S : CutGraph 1 :=
      { g :=
          { nV := 5
            nH := 12
            vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
            kind := ![.target, .current 0, .current 0, .qqg 0, .qqg 0]
            pair := ![7, 4, 5, 10, 1, 2, 9, 0, 11, 6, 3, 8]
            pair_invol := by decide
            field := ![.quark 0, .antiquark 0, .quark 0, .antiquark 0,
              .quark 0, .antiquark 0, .quark 0, .antiquark 0, .gluon,
              .antiquark 0, .quark 0, .gluon] }
        side := ![true, true, false, true, true] }
    ∀ A, S.IsRegion A ↔ A = {0, 3, 4} := by
  decide

/-- **[RG.ex3a]** `A = {target}` is a region of the handbag graph. -/
theorem handbag_isRegion (f : Fin nf) : (handbag f).IsRegion ({0} : Finset (Fin 3)) := by
  have hT : (handbag f).attachments ({0} : Finset (Fin 3)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (handbag f).attachments ({0} : Finset (Fin 3)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (handbag f).targetLegs true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (handbag f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv; rfl
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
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
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' _ _
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh']
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_singleton] at hh <;> subst hh <;>
        simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[RG.ex3]** The handbag graph has exactly one region, `A = {target}`. -/
theorem handbag_region_unique (f : Fin nf) (R : Region (handbag f)) :
    R = ⟨{0}, handbag_isRegion f⟩ := by
  obtain ⟨A, hA⟩ := R
  apply Subtype.ext
  change A = {0}
  ext v
  fin_cases v
  · simpa using hA.target_mem 0 rfl
  · simpa using hA.current_not_mem 1 f rfl
  · simpa using hA.current_not_mem 2 f rfl

/-! ### A `gPower = 0` DIS graph with no region -/

/-- **[G.45] "Cat's ears" graph** for flavor `f`: both quark lines of each current vertex run
into the target blob (four target legs). Vertices: `0` target, `1` current (left), `2` current
(right). Physically: the photon is absorbed by a `q q̄` pair that both belong to the target
subgraph (a higher-twist, four-quark contribution). -/
abbrev catEars (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 8
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2]
      kind := ![.target, .current f, .current f]
      pair := ![5, 4, 7, 6, 1, 0, 3, 2]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .quark f, .antiquark f] }
  side := ![true, true, false]

/-- **[G.45a]** The cat's-ears graph is a DIS cut graph with `gPower = 0`. -/
theorem catEars_mem_disGraphs (f : Fin nf) : catEars f ∈ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> exact .inl rfl
        ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
        connected := FGraph.connected_of_root _ 0 fun v => by
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨2, rfl, rfl⟩ }
    one_target := Finset.card_eq_one.mpr ⟨0, by
      ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
    currents := ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
      intro u f'' hu; fin_cases u <;> simp_all⟩
    no_eikonal := by intro v; fin_cases v <;> simp
    no_pdfOp := by intro v a; fin_cases v <;> simp
    cut_ok := by intro h _; fin_cases h <;> trivial
    target_side := by intro v hv; fin_cases v <;> simp_all
    target_cut := by
      intro v hv s; fin_cases v <;> simp at hv
      cases s; exacts [⟨2, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
    photon_reach := by
      intro v hv; fin_cases v
      · simp at hv
      · exact ⟨1, f, rfl, .refl⟩
      · exact ⟨2, f, rfl, .refl⟩
    no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
      fin_cases v <;> simp [CutGraph.LegVertexOK] at hv }

/-- **[RG.ex1]** The cat's-ears graph has no region: on the left of the cut both legs of the
current vertex attach to `A ∋ target`, and both are quark-like. -/
theorem catEars_isEmpty_region (f : Fin nf) : IsEmpty (Region (catEars f)) := by
  constructor
  rintro ⟨A, hA⟩
  have h0 : (0 : Fin 3) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 3) ∉ A := hA.current_not_mem 1 f rfl
  have m0 : (0 : Fin 8) ∈ (catEars f).attachments A true := by
    simp [CutGraph.attachments, h0, h1]
  have m1 : (1 : Fin 8) ∈ (catEars f).attachments A true := by
    simp [CutGraph.attachments, h0, h1]
  exact absurd (hA.attach_one_quark true 0 m0 1 m1 trivial trivial) (by simp)

/-! ### B32: a QCD vertex hanging on the target (not a DIS graph since B32 (e)) -/

/-- **[G.46] Target tadpole** for flavor `f`: the handbag graph [G.43] with a gluon two-point
counterterm vertex `ctGluon 1` both of whose gluon legs run into the target blob. Vertices: `0`
target, `1` current (left), `2` current (right), `3` the counterterm vertex (left). Its target
legs lie on both sides of the cut (B32 (d)), but it is not a DIS graph ([G.46a], B32 (e)): it
illustrates why the vertices hanging on the target alone are excluded. -/
abbrev targetTadpole (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 1, 1, 2, 2, 0, 0, 3, 3]
      kind := ![.target, .current f, .current f, .ctGluon 1]
      pair := ![3, 4, 5, 0, 1, 2, 8, 9, 6, 7]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .quark f, .antiquark f,
        .gluon, .gluon, .gluon, .gluon] }
  side := ![true, true, false, true]

/-- **[G.46a] The target tadpole is not a DIS graph** (B32 (e), decision of the project lead,
2026-12-07): the counterterm vertex reaches the photon vertices only through the target blob, so
`photon_reach` fails. It satisfies every other clause of [G.20] and has `gPower = 2`; before (e)
it was in `disGraphs nf 2` and broke [P4.d1.2] ([RG.ex5]). -/
theorem targetTadpole_not_isDIS (f : Fin nf) : ¬ (targetTadpole f).IsDIS := fun hD => by
  obtain ⟨w, f', hw, hp⟩ := hD.photon_reach 3 (by simp)
  have key : ∀ y, Relation.ReflTransGen (fun a b => (targetTadpole f).g.kind a ≠ .target ∧
      (targetTadpole f).g.kind b ≠ .target ∧ ∃ h, (targetTadpole f).g.vtx h = a ∧
        (targetTadpole f).g.vtx ((targetTadpole f).g.pair h) = b) 3 y → y = 3 := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨-, hb, h, hh, hh'⟩ := hst
      subst ih
      fin_cases h <;> simp at hh <;> subst hh' <;> simp_all
  rw [key w hp] at hw
  simp at hw

/-- **[G.46b]** The target tadpole is not in `disGraphs nf 2` (B32 (e)). -/
theorem targetTadpole_not_mem_disGraphs (f : Fin nf) : targetTadpole f ∉ disGraphs nf 2 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and]
  exact fun h => absurd h (targetTadpole_not_isDIS f)

/-- **[RG.ex5a]** `A = {target, counterterm vertex}` is a region of the target tadpole. -/
theorem targetTadpole_isRegion (f : Fin nf) :
    (targetTadpole f).IsRegion ({0, 3} : Finset (Fin 4)) := by
  have hT : (targetTadpole f).attachments ({0, 3} : Finset (Fin 4)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (targetTadpole f).attachments ({0, 3} : Finset (Fin 4)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hLT : (targetTadpole f).targetLegs true = {0, 6, 7} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  have hLF : (targetTadpole f).targetLegs false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.targetLegs]
  exact
  { target_mem := by intro v hv; fin_cases v <;> simp_all
    current_not_mem := by intro v f' hv; fin_cases v <;> simp_all
    A_connected := FGraph.inducedConnected_of_root _ _ 0 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 6, rfl, rfl⟩
    H_connected := FGraph.inducedConnected_of_root _ _ 1 fun v hv => by
      fin_cases v <;> simp at hv
      · rfl
      · exact .single ⟨by simp, by simp, 2, rfl, rfl⟩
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
        simp [CutGraph.IsCut]
    target_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> simp only [hLT, hLF, Finset.mem_insert, Finset.mem_singleton] at hh hh'
      · rw [hh, hh']
      · rcases hh with rfl | rfl | rfl <;> rcases hh' with rfl | rfl | rfl <;>
          first
          | rfl
          | simp [CutGraph.isQuarkLike] at hq hq'
    target_no_ghost := by
      intro s h hh
      cases s <;> simp only [hLT, hLF, Finset.mem_insert, Finset.mem_singleton] at hh
      · subst hh; simp [CutGraph.isGhostLike]
      · rcases hh with rfl | rfl | rfl <;> simp [CutGraph.isGhostLike]
    no_target_selfEnergy := of_decide_eq_true rfl
    H_photon := of_decide_eq_true rfl }

/-- **[RG.ex5] The target tadpole has exactly one region, `A = {target, counterterm vertex}`**
(B32): the counterterm vertex reaches the photon vertices only through the target, so it lies in
`A(R)` of every region. Its `A` carries `g_s^2`, so the region is top with `K_H ≠ 0` and nothing
cancels its PDF counterterm: this is why [G.20] requires `photon_reach` (B32 (e), project lead,
2026-12-07), which excludes the graph ([G.46a]). -/
theorem targetTadpole_region_unique (f : Fin nf) (R : Region (targetTadpole f)) :
    R.A = {0, 3} := by
  obtain ⟨A, hA⟩ := R
  change A = {0, 3}
  have h0 : (0 : Fin 4) ∈ A := hA.target_mem 0 rfl
  have h1 : (1 : Fin 4) ∉ A := hA.current_not_mem 1 f rfl
  have h2 : (2 : Fin 4) ∉ A := hA.current_not_mem 2 f rfl
  have h3 : (3 : Fin 4) ∈ A := by
    by_contra h3
    have key : ∀ y, Relation.ReflTransGen (fun a b => a ∈ Aᶜ ∧ b ∈ Aᶜ ∧
        ∃ h, (targetTadpole f).g.vtx h = a ∧ (targetTadpole f).g.vtx
          ((targetTadpole f).g.pair h) = b) 3 y → y = 3 := by
      intro y hy
      induction hy with
      | refl => rfl
      | tail _ hst ih =>
        obtain ⟨-, hb, h, hh, hh'⟩ := hst
        subst ih
        fin_cases h <;> simp at hh <;> subst hh' <;> simp_all
    exact absurd (key 1 (hA.H_connected 3 (by simpa using h3) 1 (by simpa using h1)))
      (by simp)
  ext v
  fin_cases v <;> simp [h0, h1, h2, h3]

/-- **[RG.ex4] A DIS graph without a top region** (formerly the RG.17 counterexamples; RG.17 was
deleted, decision Q-RG17, 2026-12-02): for every theory with a quark flavor, the cat's-ears graph
in `disGraphs th.nf 0` has no region, hence no greatest one. H4/H5 cover it with `λ* = Q`. -/
theorem exists_disGraph_without_topRegion (th : QCDTheory) (f : Fin th.nf) :
    ∃ Γ ∈ disGraphs th.nf 0, ¬ ∃ top : Region Γ, IsTop top ∧ ∀ R : Region Γ, R ≠ top →
      IsMin R := by
  refine ⟨catEars f, catEars_mem_disGraphs f, ?_⟩
  rintro ⟨top, -⟩
  exact (catEars_isEmpty_region f).false top

end DISFact
