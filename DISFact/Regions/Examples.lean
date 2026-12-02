import DISFact.Regions.Region

/-!
# Chapters 3 and 5 — examples of DIS cut graphs and their regions (non-vacuity checks)

Concrete DIS cut graphs, used to check that the definitions [G.16], [G.20] and [G.25] are not
vacuous:
* `handbag f`: the tree-level handbag graph (target → quark `f` → photon vertex → cut quark →
  photon vertex → target), order 0;
* `realEmission f`: the one-loop initial-state real-emission graph (the incoming quark emits a cut
  gluon on each side of the cut before absorbing the photon), order 1;
* `catEars f`: an order-0 graph in which both quark lines of each current vertex run into the
  target blob (four target legs); it is a DIS graph with no region ([RG.ex1]).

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
        fin_cases v <;> cases hsig <;> rfl
      ct_pos := by intro v j; fin_cases v <;> simp [handbag, VertexKind.ctOrder]
      even := by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]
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

/-- **[G.43b]** The handbag graph has order 0. -/
theorem handbag_order (f : Fin nf) : (handbag f).g.order = 0 := by
  simp [FGraph.order, FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]

/-- **[G.43c]** The handbag graph has one loop (the momentum of the target's quark legs). -/
theorem handbag_loops (f : Fin nf) : (handbag f).g.loops = 1 := by simp [FGraph.loops]

/-- **[G.43d] Non-vacuity of [G.25] at order 0:** the handbag graph is an order-0 DIS graph. -/
theorem handbag_mem_disGraphs (f : Fin nf) : handbag f ∈ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨handbag_isDIS f, handbag_order f⟩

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
      signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> rfl
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      even := by
        simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]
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

/-- **[G.44b]** The real-emission graph has order 1. -/
theorem realEmission_order (f : Fin nf) : (realEmission f).g.order = 1 := by
  simp [FGraph.order, FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]

/-- **[G.44c]** The real-emission graph has two loops (target-leg momentum and gluon momentum). -/
theorem realEmission_loops (f : Fin nf) : (realEmission f).g.loops = 2 := by simp [FGraph.loops]

/-- **[G.44d] Non-vacuity of [G.25] at order 1:** the real-emission graph is an order-1 DIS
graph. -/
theorem realEmission_mem_disGraphs (f : Fin nf) : realEmission f ∈ disGraphs nf 1 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨realEmission_isDIS f, realEmission_order f⟩

/-- **[G.43e]** The handbag graph with the (physically irrelevant) side of the target blob
flipped. -/
abbrev handbagFlip (f : Fin nf) : CutGraph nf := ⟨(handbag f).g, ![false, true, false]⟩

/-- **[G.43f] Double counting in [G.25]:** the side of the target blob is free data of a
`CutGraph`, so every DIS cut graph appears twice in `disGraphs` (here: the handbag graph). The
graph values must include a factor `1/2`, or `IsDIS` must fix the side of the target. -/
theorem handbagFlip_mem_disGraphs (f : Fin nf) :
    handbagFlip f ∈ disGraphs nf 0 ∧ handbagFlip f ≠ handbag f := by
  refine ⟨?_, fun h => ?_⟩
  swap
  · have key : ∀ Γ : CutGraph nf, Γ = handbagFlip f →
        ∃ v, Γ.g.kind v = .target ∧ Γ.side v = false := by
      rintro _ rfl; exact ⟨0, rfl, rfl⟩
    obtain ⟨v, hv, hs⟩ := key (handbag f) h.symm
    fin_cases v <;> simp_all
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have H := handbag_isDIS f
  exact ⟨⟨H.wf, H.one_target, ⟨f, f, 1, 2, by simp, rfl, rfl, rfl, rfl, by
    intro u f'' hu; fin_cases u <;> simp_all⟩, H.no_eikonal, H.no_pdfOp,
    by intro h _; fin_cases h <;> trivial⟩, handbag_order f⟩

/-! ### Regions of the real-emission graph -/

/-- **[RG.ex2a]** The hard region `A = {target}` of the real-emission graph. -/
theorem realEmission_isRegion_hard (f : Fin nf) :
    (realEmission f).IsRegion ({0} : Finset (Fin 5)) := by
  have hT : (realEmission f).attachments ({0} : Finset (Fin 5)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (realEmission f).attachments ({0} : Finset (Fin 5)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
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
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh'] }

/-- **[RG.ex2b]** The region `A = {target, left quark–gluon vertex}` of the real-emission graph:
the cut gluon runs from `A` (left) to `H` (right). -/
theorem realEmission_isRegion_left (f : Fin nf) :
    (realEmission f).IsRegion ({0, 3} : Finset (Fin 5)) := by
  have hT : (realEmission f).attachments ({0, 3} : Finset (Fin 5)) true = {6} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (realEmission f).attachments ({0, 3} : Finset (Fin 5)) false = {1, 8} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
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
      intro s h hh
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh <;>
        rcases hh with rfl | rfl <;> trivial
    attach_one_quark := by
      intro s h hh h' hh' hq hq'
      cases s <;> simp only [hT, hF, Finset.mem_insert, Finset.mem_singleton] at hh hh' <;>
        rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;>
        first | rfl | exact absurd hq id | exact absurd hq' id }

/-- **[RG.ex2c]** The collinear region `A = {target, both quark–gluon vertices}` of the
real-emission graph. -/
theorem realEmission_isRegion_coll (f : Fin nf) :
    (realEmission f).IsRegion ({0, 3, 4} : Finset (Fin 5)) := by
  have hT : (realEmission f).attachments ({0, 3, 4} : Finset (Fin 5)) true = {6} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (realEmission f).attachments ({0, 3, 4} : Finset (Fin 5)) false = {10} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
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
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh'] }

/-- **[RG.ex2] RG.17 fails at order 1.** The region poset of the one-loop real-emission graph
contains the chain `{T, a, b} < {T, a} < {T}` (with `a`, `b` its quark–gluon vertices), so it is
not of the form "a top element and minimal elements". -/
theorem realEmission_not_topMin (f : Fin nf) :
    ¬ ∃ top : Region (realEmission f), IsTop top ∧ ∀ R : Region (realEmission f), R ≠ top →
      IsMin R := by
  rintro ⟨top, htop, hmin⟩
  let R0 : Region (realEmission f) := ⟨{0}, realEmission_isRegion_hard f⟩
  let R1 : Region (realEmission f) := ⟨{0, 3}, realEmission_isRegion_left f⟩
  let R2 : Region (realEmission f) := ⟨{0, 3, 4}, realEmission_isRegion_coll f⟩
  have h21 : R2 ≤ R1 := (Region.le_iff R2 R1).mpr (by
    intro v hv; simp only [R1, R2, Region.A, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    omega)
  have hne : R2 ≠ R1 := by
    intro h
    have := congrArg (fun R : Region (realEmission f) => (4 : Fin 5) ∈ R.A) h
    simp [R1, R2, Region.A] at this
  have hR1 : R1 = top := by
    by_contra h
    exact ((hmin R1 h).not_lt (lt_of_le_of_ne h21 hne)).elim
  have h01 : R0 ≤ R1 := hR1 ▸ htop R0
  have := (Region.le_iff R0 R1).mp h01 (by simp [R1, Region.A] : (3 : Fin 5) ∈ R1.A)
  simp [R0, Region.A] at this

/-! ### The handbag graph has exactly one region -/

/-- **[RG.ex3a]** `A = {target}` is a region of the handbag graph. -/
theorem handbag_isRegion (f : Fin nf) : (handbag f).IsRegion ({0} : Finset (Fin 3)) := by
  have hT : (handbag f).attachments ({0} : Finset (Fin 3)) true = {0} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
  have hF : (handbag f).attachments ({0} : Finset (Fin 3)) false = {1} := by
    ext h; fin_cases h <;> simp [CutGraph.attachments]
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
      cases s <;> simp only [hT, hF, Finset.mem_singleton] at hh hh' <;> rw [hh, hh'] }

/-- **[RG.ex3] RG.17 holds for the handbag graph:** its only region is `A = {target}`. -/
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

/-! ### An order-0 DIS graph with no region -/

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

/-- **[G.45a]** The cat's-ears graph is an order-0 DIS cut graph. -/
theorem catEars_mem_disGraphs (f : Fin nf) : catEars f ∈ disGraphs nf 0 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  refine ⟨?_, by simp [FGraph.order, FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]⟩
  exact
  { wf :=
      { no_external := by intro h; fin_cases h <;> simp
        dual := by intro h; fin_cases h <;> rfl
        no_target_selfloop := by intro h; fin_cases h <;> simp
        signature := by intro v sig hsig; fin_cases v <;> cases hsig <;> rfl
        ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
        even := by simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]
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
    cut_ok := by intro h _; fin_cases h <;> trivial }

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

/-- **[RG.ex4] The statement of RG.17 (`regions_oneLoop`) fails for every theory with a quark
flavor**, at order 0 (cat's-ears graph: no region, so no top) and at order 1 (real-emission
graph: a three-element chain of regions). -/
theorem regions_oneLoop_counterexamples (th : QCDTheory) (f : Fin th.nf) :
    (∃ Γ ∈ disGraphs th.nf 0, ¬ ∃ top : Region Γ, IsTop top ∧ ∀ R : Region Γ, R ≠ top →
      IsMin R) ∧
    (∃ Γ ∈ disGraphs th.nf 1, ¬ ∃ top : Region Γ, IsTop top ∧ ∀ R : Region Γ, R ≠ top →
      IsMin R) := by
  refine ⟨⟨catEars f, catEars_mem_disGraphs f, ?_⟩,
    ⟨realEmission f, realEmission_mem_disGraphs f, realEmission_not_topMin f⟩⟩
  rintro ⟨top, -⟩
  exact (catEars_isEmpty_region f).false top

end DISFact
