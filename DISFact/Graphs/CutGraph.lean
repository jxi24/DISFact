import DISFact.Graphs.Graph

/-!
# Chapter 3 — Feynman graphs: cut graphs

A cut graph is a half-edge graph with an assignment of each vertex to the left (amplitude) or
right (conjugate amplitude) of the final-state cut. The target subgraph straddles the cut, so its
side is physically irrelevant; DIS and PDF graphs fix it to `true` (`target_side`, decision Q-D1b,
2026-12-02), so that no graph is counted twice. A propagator whose ends lie on opposite sides and
neither of whose ends is the target is *cut* (a final-state line).

Two classes of cut graphs are used:
* **DIS graphs** (forward virtual Compton amplitude, cut): exactly one target blob, one current
  vertex on each side of the cut, no Wilson-line or operator vertices;
* **PDF graphs** for parton `a`: exactly one target blob, one `pdfOp a` vertex on each side,
  no current vertices.

Graphs are labelled (vertices and half-edges are `Fin`-indexed). Each graph value carries the
labelling factor `1/(nV! · nH!)`, so that the sum over labellings of one isomorphism class gives
the standard symmetry factor `1/|Aut|` (decision Q-D2, 2026-12-02). Graphs are indexed by their
total power `k` of `g_s` (decision Q-D6, 2026-12-02); each `k` has finitely many graphs
([G.23], [G.24]), so all sums are finite.

**Convention (pending, `NOTES/questions.md` Q6):** which species may be cut. In covariant gauge
with the `−g^{μν}` polarization sum, ghost/antighost final states are included here.
-/

namespace DISFact

/-- **[G.17] Cut graph:** a graph and a side (`true` = left of the cut) for each vertex. -/
structure CutGraph (nf : ℕ) where
  /-- the underlying graph -/
  g : FGraph nf
  /-- the side of the cut of each vertex (`true` = left) -/
  side : Fin g.nV → Bool

namespace CutGraph

variable {nf : ℕ} (Γ : CutGraph nf)

/-- **[G.18]** A half-edge lies on a cut propagator: its two ends are on opposite sides and
neither end is the target blob. -/
def IsCut (h : Fin Γ.g.nH) : Prop :=
  Γ.g.kind (Γ.g.vtx h) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target ∧
    Γ.side (Γ.g.vtx h) ≠ Γ.side (Γ.g.vtx (Γ.g.pair h))

/-- **[G.21a]** A half-edge of a Wilson-line propagator crossing the cut. -/
def IsCutEikonal (h : Fin Γ.g.nH) : Prop :=
  Γ.IsCut h ∧ Γ.g.field h = .eikonal

/-- **[G.19] Cut species:** cut propagators carry quarks, antiquarks, gluons or ghosts
(and, in PDF graphs, the Wilson line). -/
def cutSpeciesOK (pdf : Bool) : FieldKind nf → Prop
  | .eikonal => pdf = true
  | _ => True

/-- Vertices of a given kind. -/
def verticesOfKind (k : VertexKind nf) : Finset (Fin Γ.g.nV) :=
  Finset.univ.filter fun v => Γ.g.kind v = k

/-- **[G.20c1] Vertices that a target-leg correction may contain:** QCD vertices, that is all kinds
other than the target, the photon vertices [G.9a] (current and `ctCurrent`), the operators and the
Wilson-line vertices `eikonalG` (Q-TLEG). -/
def LegVertexOK (v : Fin Γ.g.nV) : Prop :=
  Γ.g.kind v ≠ .target ∧ (Γ.g.kind v).photonFlavor = none ∧ (∀ a, Γ.g.kind v ≠ .pdfOp a) ∧
    Γ.g.kind v ≠ .eikonalG

/-- **[G.20c2] Correction on a single target leg** (Q-TLEG, project lead 2026-12-22): a set `X` of
QCD vertices [G.20c1], non-empty and connected (every vertex of `X` reaches a fixed vertex of `X`
inside `X`), with a line to the target and at most one line to a vertex outside `X ∪ {target}`
(two half-edges of `X` on such lines coincide). `X` may contain cut lines, and the one leaving line
may be cut. -/
structure IsTargetLegCorrection (X : Finset (Fin Γ.g.nV)) : Prop where
  vertex_ok : ∀ v ∈ X, Γ.LegVertexOK v
  connected : ∃ r ∈ X, ∀ v ∈ X, Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧
    ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v r
  target_line : ∃ h, Γ.g.vtx h ∈ X ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target
  one_line : ∀ h h', (Γ.g.vtx h ∈ X ∧ Γ.g.vtx (Γ.g.pair h) ∉ X ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) →
    (Γ.g.vtx h' ∈ X ∧ Γ.g.vtx (Γ.g.pair h') ∉ X ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h')) ≠ .target) → h = h'

/-- **[G.20c] No correction on a single target leg** (Q-TLEG, project lead 2026-12-22): no set of
vertices is a correction on a single target leg [G.20c2]. Such corrections (collinear insertions,
self-energies and `ctQuark` on a target leg, target self-interactions) belong to the target
amplitude `T.amp`, Collins's `B` with full propagators on its legs (Collins 2011, (8.67),
Fig. 8.10, Fig. 8.12). Kept: ladder rungs, vertex and interference graphs, K gluons, the
struck-line self-energy (`NOTES/design-target-legs.md` §2a). -/
def NoTargetLegCorrection : Prop := ∀ X, ¬ Γ.IsTargetLegCorrection X

/-- **[G.20c6]** One vertex [G.20c1] with a line to the target and at most one line `l` elsewhere
is a correction on a single target leg. -/
theorem isTargetLegCorrection_singleton {x : Fin Γ.g.nV} (hx : Γ.LegVertexOK x)
    {t : Fin Γ.g.nH} (l : Fin Γ.g.nH) (ht : Γ.g.vtx t = x)
    (ht' : Γ.g.kind (Γ.g.vtx (Γ.g.pair t)) = .target)
    (hl : ∀ h, Γ.g.vtx h = x → Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨ h = l) :
    Γ.IsTargetLegCorrection {x} where
  vertex_ok v hv := by rw [Finset.mem_singleton.mp hv]; exact hx
  connected := ⟨x, Finset.mem_singleton_self x, fun v hv => by
    rw [Finset.mem_singleton.mp hv]⟩
  target_line := ⟨t, Finset.mem_singleton.mpr ht, ht'⟩
  one_line h h' hh hh' :=
    ((hl h (Finset.mem_singleton.mp hh.1)).resolve_left hh.2.2).trans
      ((hl h' (Finset.mem_singleton.mp hh'.1)).resolve_left hh'.2.2).symm

/-- **[G.20c3]** A graph whose vertices are all excluded from [G.20c1] has no correction on a
target leg. -/
theorem noTargetLegCorrection_of_forall (h : ∀ v, ¬ Γ.LegVertexOK v) :
    Γ.NoTargetLegCorrection := fun _ hX => by
  obtain ⟨r, hr, -⟩ := hX.connected
  exact h r (hX.vertex_ok r hr)

/-- **[G.20c4]** Criterion for small graphs: from every vertex [G.20c1] two distinct lines `l v`,
`l' v` leave to vertices that are neither the target nor in [G.20c1]. (Then two lines leave every
`X`, whatever else it contains.) -/
theorem noTargetLegCorrection_of_two_lines
    (h : ∀ v, Γ.LegVertexOK v → ∃ l l', l ≠ l' ∧ Γ.g.vtx l = v ∧ Γ.g.vtx l' = v ∧
      (Γ.g.kind (Γ.g.vtx (Γ.g.pair l)) ≠ .target ∧ ¬ Γ.LegVertexOK (Γ.g.vtx (Γ.g.pair l))) ∧
      (Γ.g.kind (Γ.g.vtx (Γ.g.pair l')) ≠ .target ∧ ¬ Γ.LegVertexOK (Γ.g.vtx (Γ.g.pair l')))) :
    Γ.NoTargetLegCorrection := fun X hX => by
  obtain ⟨r, hr, -⟩ := hX.connected
  obtain ⟨l, l', hne, hl, hl', ⟨h1, h2⟩, h3, h4⟩ := h r (hX.vertex_ok r hr)
  exact hne (hX.one_line l l' ⟨hl ▸ hr, fun hm => h2 (hX.vertex_ok _ hm), h1⟩
    ⟨hl' ▸ hr, fun hm => h4 (hX.vertex_ok _ hm), h3⟩)

/-- **[G.20c5]** Criterion for graphs with two vertices `x`, `y` in [G.20c1]: a line `l` from `x` and
a line `l'` from `y` leave to vertices that are neither the target nor in [G.20c1], and a line `m`
joins `x` to `y`. (Then two lines leave each of `{x}`, `{y}`, `{x, y}`.) -/
theorem noTargetLegCorrection_of_rung {x y : Fin Γ.g.nV} (hxy : x ≠ y)
    (hv : ∀ v, Γ.LegVertexOK v → v = x ∨ v = y) (hx : Γ.g.kind x ≠ .target)
    (hy : Γ.g.kind y ≠ .target) {l l' m : Fin Γ.g.nH}
    (hl : Γ.g.vtx l = x) (hl' : Γ.g.vtx l' = y) (hm : Γ.g.vtx m = x)
    (hm' : Γ.g.vtx (Γ.g.pair m) = y) (hlm : l ≠ m) (hlm' : l' ≠ Γ.g.pair m)
    (h1 : Γ.g.kind (Γ.g.vtx (Γ.g.pair l)) ≠ .target ∧ ¬ Γ.LegVertexOK (Γ.g.vtx (Γ.g.pair l)))
    (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair l')) ≠ .target ∧
      ¬ Γ.LegVertexOK (Γ.g.vtx (Γ.g.pair l'))) :
    Γ.NoTargetLegCorrection := fun X hX => by
  have hlX : Γ.g.vtx (Γ.g.pair l) ∉ X := fun h => h1.2 (hX.vertex_ok _ h)
  have hlX' : Γ.g.vtx (Γ.g.pair l') ∉ X := fun h => h2.2 (hX.vertex_ok _ h)
  by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
  · have := hX.one_line l l' ⟨hl ▸ hxX, hlX, h1.1⟩ ⟨hl' ▸ hyX, hlX', h2.1⟩
    subst this
    exact hxy (hl.symm.trans hl')
  · exact hlm (hX.one_line l m ⟨hl ▸ hxX, hlX, h1.1⟩ ⟨hm ▸ hxX, hm' ▸ hyX, hm' ▸ hy⟩)
  · have hpm : Γ.g.pair (Γ.g.pair m) = m := Γ.g.pair_invol m
    exact hlm' (hX.one_line l' (Γ.g.pair m) ⟨hl' ▸ hyX, hlX', h2.1⟩
      ⟨hm' ▸ hyX, by rw [hpm, hm]; exact hxX, by rw [hpm, hm]; exact hx⟩)
  · obtain ⟨r, hr, -⟩ := hX.connected
    rcases hv r (hX.vertex_ok r hr) with rfl | rfl
    exacts [hxX hr, hyX hr]

/-- **[G.20d] The clauses of [G.20] before Q-TLEG.** The parent structure of `IsDIS`, split off so
that the proved evaluator lemmas for graphs with a correction on a target leg (e.g. the `ctQuark`
handbags [R.15a.3.c3], no longer DIS graphs) keep their hypotheses. Clause by clause the old
`IsDIS`; its docstring is at [G.20]. -/
structure IsDISBase : Prop where
  wf : Γ.g.WellFormed
  one_target : (Γ.verticesOfKind .target).card = 1
  currents : ∃ f f' : Fin nf, ∃ v w : Fin Γ.g.nV, v ≠ w ∧ (Γ.g.kind v).photonFlavor = some f ∧
    (Γ.g.kind w).photonFlavor = some f' ∧ Γ.side v = true ∧ Γ.side w = false ∧
    ∀ u f'', (Γ.g.kind u).photonFlavor = some f'' → u = v ∨ u = w
  no_eikonal : ∀ v, Γ.g.kind v ≠ .eikonalG
  no_pdfOp : ∀ v a, Γ.g.kind v ≠ .pdfOp a
  cut_ok : ∀ h, Γ.IsCut h → cutSpeciesOK false (Γ.g.field h)
  target_side : ∀ v, Γ.g.kind v = .target → Γ.side v = true
  target_cut : ∀ v, Γ.g.kind v = .target → ∀ s : Bool,
    ∃ h, Γ.g.vtx h = v ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = s
  photon_reach : ∀ v, Γ.g.kind v ≠ .target → ∃ w f, (Γ.g.kind w).photonFlavor = some f ∧
    Relation.ReflTransGen (fun a b => Γ.g.kind a ≠ .target ∧ Γ.g.kind b ≠ .target ∧
      ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v w

/-- **[G.20] DIS cut graph:** well-formed, one target blob, one photon vertex ([G.9a]: the current
or its counterterm, decision of the project lead, 2026-12-03, B16) on each side of the cut, no
Wilson-line or operator vertices, admissible cut species, and the target blob is assigned the left
side (`target_side`, decision Q-D1b, 2026-12-02: the target's side is free data that
would otherwise count every graph twice). The target blob is cut (`target_cut`, decision of the
project lead, 2026-12-07, B32 (d)): it has a leg on each side of the cut (a graph with all target
legs on one side has no target remnant in the final state and is not a DIS graph). Every other
vertex reaches a photon vertex without passing through the target blob (`photon_reach`, decision
of the project lead, 2026-12-07, B32 (e)): a QCD subgraph hanging on the target alone is a target
self-interaction, already part of the target blob's amplitude.

Old → new (Q-TLEG, project lead 2026-12-22): new clause `no_target_leg`, no correction on a single
target leg [G.20c]; the target amplitude contains the full propagators of its legs. The old clauses
are the parent structure [G.20d]. -/
structure IsDIS : Prop extends IsDISBase Γ where
  /-- **[G.20]** No correction on a single target leg (Q-TLEG, project lead 2026-12-22). -/
  no_target_leg : Γ.NoTargetLegCorrection

/-- **[G.21b]** One outward Wilson-line step: follow an uncut eikonal propagator to an
emission vertex, then leave by its other eikonal slot. -/
def WilsonStep (h k : Fin Γ.g.nH) : Prop :=
  Γ.g.field h = .eikonal ∧ ¬ Γ.IsCut h ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .eikonalG ∧
    Γ.g.vtx k = Γ.g.vtx (Γ.g.pair h) ∧ k ≠ Γ.g.pair h ∧ Γ.g.field k = .eikonal

/-- **[G.21c]** A Wilson-line half-edge is on an operator-to-cut path if its segment is
traversed, in either orientation, by outward steps from an operator to the cut (Q7). -/
def OnWilsonPath (a : Parton nf) (h : Fin Γ.g.nH) : Prop :=
  ∃ root near stop : Fin Γ.g.nH,
    Γ.g.kind (Γ.g.vtx root) = .pdfOp a ∧ Γ.g.field root = .eikonal ∧
    Relation.ReflTransGen Γ.WilsonStep root near ∧ (near = h ∨ near = Γ.g.pair h) ∧
    Relation.ReflTransGen Γ.WilsonStep near stop ∧ Γ.IsCutEikonal stop

/-- **[G.21] PDF cut graph for parton `a`:** well-formed, one target blob, one `pdfOp a` vertex
on each side, no photon vertices ([G.9a]: no current and no current counterterm), admissible cut
species, and the target blob is assigned the left side (`target_side`, decision Q-D1b,
2026-12-02). Removing the cut Wilson line leaves the graph connected: every vertex reaches the
target without a cut Wilson-line propagator [G.21a] (`wilson_reach`, decision B39 "both", project
lead 2026-12-07; it replaces B36's `target_cut`, "the target has a leg on each side of the cut").
A graph whose cut Wilson line is a bridge has value `0` once the Wilson line's plus constraint is
imposed ([GE.E33ab.v]). Orientation of the operators (decision B22 (a), project lead 2026-12-04,
`op_orient`): the parton half-edge of the left operator has species `a.dual`, that of the right one
`a`. For a quark the target's legs are then `[(.quark f, true), (.antiquark f, false)]` (Q-G29), for
an antiquark `[(.antiquark f, true), (.quark f, false)]` (Q-G8). (Old: no orientation condition;
with [G.16]'s single signature both operators emitted the parton.) Every eikonal half-edge
belongs to an operator-to-cut Wilson path (B46, project lead 2026-12-07).
Old → new (Q-TLEG, project lead 2026-12-22): new clause `no_target_leg`, no correction on a single
target leg [G.20c]. -/
structure IsPDF (a : Parton nf) : Prop where
  wf : Γ.g.WellFormed
  one_target : (Γ.verticesOfKind .target).card = 1
  ops : ∃ v w : Fin Γ.g.nV, v ≠ w ∧ Γ.g.kind v = .pdfOp a ∧ Γ.g.kind w = .pdfOp a ∧
    Γ.side v = true ∧ Γ.side w = false ∧
    ∀ u b, Γ.g.kind u = .pdfOp b → u = v ∨ u = w
  no_current : ∀ v, (Γ.g.kind v).photonFlavor = none
  op_orient : ∀ h, Γ.g.kind (Γ.g.vtx h) = .pdfOp a → Γ.g.field h ≠ .eikonal →
    Γ.g.field h = (if Γ.side (Γ.g.vtx h) then a.toField.dual else a.toField)
  cut_ok : ∀ h, Γ.IsCut h → cutSpeciesOK true (Γ.g.field h)
  target_side : ∀ v, Γ.g.kind v = .target → Γ.side v = true
  wilson_reach : ∀ v t, Γ.g.kind t = .target →
    Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
      Γ.g.vtx (Γ.g.pair h) = b ∧ ¬Γ.IsCutEikonal h) v t
  /-- **[G.21]** Coverage by the two operator-to-cut Wilson lines. -/
  wilson_paths : ∀ h, Γ.g.field h = .eikonal → Γ.OnWilsonPath a h
  /-- **[G.21]** No correction on a single target leg (Q-TLEG, project lead 2026-12-22). -/
  no_target_leg : Γ.NoTargetLegCorrection

/-- **[G.22]** The target vertex of a graph with exactly one target blob. -/
noncomputable def targetVertex (h : (Γ.verticesOfKind .target).card = 1) : Fin Γ.g.nV :=
  (Finset.card_eq_one.mp h).choose

end CutGraph

/-- **[G.22a]** Encoding of a vertex kind by a tag, its flavor, its parton and its counterterm
order (used to prove that vertex kinds of bounded `g_s` power are finitely many). -/
def VertexKind.encode {nf : ℕ} : VertexKind nf → ℕ × Option (Fin nf) × Option (Parton nf) × ℕ
  | .qqg f => (0, some f, none, 0)
  | .ggg => (1, none, none, 0)
  | .gggg => (2, none, none, 0)
  | .ghost => (3, none, none, 0)
  | .current f => (4, some f, none, 0)
  | .ctCurrent f j => (15, some f, none, j)
  | .ctQuark f j => (5, some f, none, j)
  | .ctGluon j => (6, none, none, j)
  | .ctGhost j => (7, none, none, j)
  | .ctQQG f j => (8, some f, none, j)
  | .ctGGG j => (9, none, none, j)
  | .ctGGGG j => (10, none, none, j)
  | .ctGhostG j => (11, none, none, j)
  | .eikonalG => (12, none, none, 0)
  | .pdfOp a => (13, none, some a, 0)
  | .target => (14, none, none, 0)

/-- **[G.22b]** The encoding of vertex kinds is injective. -/
theorem VertexKind.encode_injective {nf : ℕ} :
    Function.Injective (VertexKind.encode (nf := nf)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [VertexKind.encode]

/-- **[G.22c]** Finitely many vertex kinds carry at most `B` powers of `g_s`. -/
theorem VertexKind.finite_gPower_le (nf B : ℕ) : {k : VertexKind nf | k.gPower ≤ B}.Finite := by
  apply Set.Finite.of_finite_image _ VertexKind.encode_injective.injOn
  apply ((Set.finite_Iic 15).prod (Set.finite_univ.prod (Set.finite_univ.prod
    (Set.finite_Iic B)))).subset
  rintro _ ⟨k, hk, rfl⟩
  simp only [Set.mem_ofPred_eq] at hk
  cases k <;> simp_all [VertexKind.encode, VertexKind.gPower] <;> omega

namespace CutGraph

/-- **[G.22d]** Codomain of the encoding of a cut graph: sizes, then incidence, vertex kinds,
pairing, species and sides. -/
abbrev Code (nf : ℕ) : Type :=
  Σ p : ℕ × ℕ, (Fin p.2 → Fin p.1) × (Fin p.1 → VertexKind nf) × (Fin p.2 → Fin p.2) ×
    (Fin p.2 → FieldKind nf) × (Fin p.1 → Bool)

/-- **[G.22e]** Encoding of a cut graph by its data. -/
def encode {nf : ℕ} (Γ : CutGraph nf) : Code nf :=
  ⟨(Γ.g.nV, Γ.g.nH), Γ.g.vtx, Γ.g.kind, Γ.g.pair, Γ.g.field, Γ.side⟩

/-- **[G.22f]** A cut graph is determined by its data. -/
theorem encode_injective {nf : ℕ} : Function.Injective (encode (nf := nf)) := by
  rintro ⟨⟨nV, nH, vtx, kind, pair, inv, field⟩, side⟩
    ⟨⟨nV', nH', vtx', kind', pair', inv', field'⟩, side'⟩ h
  simp only [encode, Sigma.mk.inj_iff, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **[G.22g]** Finitely many cut graphs have at most `B` vertices, at most `B` half-edges and
vertices carrying at most `B` powers of `g_s` each. -/
theorem finite_bounded (nf B : ℕ) :
    {Γ : CutGraph nf | Γ.g.nV ≤ B ∧ Γ.g.nH ≤ B ∧ ∀ v, (Γ.g.kind v).gPower ≤ B}.Finite := by
  apply Set.Finite.of_finite_image _ encode_injective.injOn
  have hK := VertexKind.finite_gPower_le nf B
  let S : ℕ × ℕ → Set (Code nf) := fun p => Sigma.mk p ''
    (Set.univ ×ˢ (Set.univ.pi fun _ => {k : VertexKind nf | k.gPower ≤ B}) ×ˢ Set.univ ×ˢ
      Set.univ ×ˢ Set.univ)
  have hS : ∀ p, (S p).Finite := fun p =>
    (Set.finite_univ.prod ((Set.Finite.pi fun _ => hK).prod (Set.finite_univ.prod
      (Set.finite_univ.prod Set.finite_univ)))).image _
  apply (((Set.finite_Iic B).prod (Set.finite_Iic B)).biUnion fun p _ => hS p).subset
  rintro _ ⟨Γ, ⟨h1, h2, h3⟩, rfl⟩
  simp only [Set.mem_iUnion]
  refine ⟨(Γ.g.nV, Γ.g.nH), ⟨h1, h2⟩, ?_⟩
  exact ⟨_, ⟨Set.mem_univ _, fun v _ => h3 v, Set.mem_univ _, Set.mem_univ _, Set.mem_univ _⟩,
    rfl⟩

/-- **[G.22h]** A well-formed cut graph whose `g_s`-free vertices number at most `z` and whose total
`g_s` power is at most `B` lies in the bounded class of [G.22g] with bound `8 (z + B)`. -/
theorem mem_bounded_of {nf : ℕ} (Γ : CutGraph nf) (hwf : Γ.g.WellFormed) (z B : ℕ)
    (hz : (Finset.univ.filter fun v => (Γ.g.kind v).gPower = 0).card ≤ z)
    (hB : Γ.g.gPower ≤ B) :
    Γ.g.nV ≤ 8 * (z + B) ∧ Γ.g.nH ≤ 8 * (z + B) ∧
      ∀ v, (Γ.g.kind v).gPower ≤ 8 * (z + B) := by
  have hV := Γ.g.nV_le_card_zero_add_gPower
  have hH := hwf.nH_le
  refine ⟨by omega, by omega, fun v => ?_⟩
  have := Γ.g.gPower_kind_le v
  omega

end CutGraph

/-- **[G.23] Finitely many DIS cut graphs at each power of `g_s`.** The only vertices without a
power of `g_s` are the target blob and the two currents (a current counterterm carries
`g_s^{2j}`, `j ≥ 1`), so a DIS graph with `g_s^k` has at most
`k + 3` vertices, and at most eight half-edges per vertex ([G.16d]). Indexed by the power of
`g_s` (decision Q-D6, 2026-12-02). -/
theorem finite_disGraphs (nf k : ℕ) :
    {Γ : CutGraph nf | Γ.IsDIS ∧ Γ.g.gPower = k}.Finite := by
  classical
  apply (CutGraph.finite_bounded nf (8 * (3 + k))).subset
  rintro Γ ⟨hΓ, hk⟩
  apply Γ.mem_bounded_of hΓ.wf 3 k _ hk.le
  obtain ⟨f, f', v, w, -, hv, hw, -, -, huniq⟩ := hΓ.currents
  calc (Finset.univ.filter fun u => (Γ.g.kind u).gPower = 0).card
      ≤ (Γ.verticesOfKind .target ∪ {v, w}).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_union, CutGraph.verticesOfKind, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have hct := hΓ.wf.ct_pos u
        have heik := hΓ.no_eikonal u
        have hpdf := hΓ.no_pdfOp u
        cases hk : Γ.g.kind u <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
    _ ≤ (Γ.verticesOfKind .target).card + ({v, w} : Finset _).card := Finset.card_union_le _ _
    _ ≤ 1 + 2 := by rw [hΓ.one_target]; gcongr; exact Finset.card_le_two
    _ = 3 := rfl

/-- **[G.24] Finitely many PDF cut graphs at each power of `g_s`.** The only vertices without a
power of `g_s` are the target blob and the two operator vertices. Indexed by the power of `g_s`
(decision Q-D6, 2026-12-02). -/
theorem finite_pdfGraphs (nf : ℕ) (a : Parton nf) (k : ℕ) :
    {Γ : CutGraph nf | Γ.IsPDF a ∧ Γ.g.gPower = k}.Finite := by
  classical
  apply (CutGraph.finite_bounded nf (8 * (3 + k))).subset
  rintro Γ ⟨hΓ, hk⟩
  apply Γ.mem_bounded_of hΓ.wf 3 k _ hk.le
  obtain ⟨v, w, -, hv, hw, -, -, huniq⟩ := hΓ.ops
  calc (Finset.univ.filter fun u => (Γ.g.kind u).gPower = 0).card
      ≤ (Γ.verticesOfKind .target ∪ {v, w}).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_union, CutGraph.verticesOfKind, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        have hct := hΓ.wf.ct_pos u
        have hcur := hΓ.no_current u
        cases hk : Γ.g.kind u <;> simp_all [VertexKind.gPower, VertexKind.ctOrder]
    _ ≤ (Γ.verticesOfKind .target).card + ({v, w} : Finset _).card := Finset.card_union_le _ _
    _ ≤ 1 + 2 := by rw [hΓ.one_target]; gcongr; exact Finset.card_le_two
    _ = 3 := rfl

/-- **[G.25]** The finite set of DIS cut graphs with total `g_s` power `k` (decision Q-D6,
2026-12-02: graphs are indexed by powers of `g_s/(4π) = √a_s`; `k = 2j` is order `a_s^j`). -/
noncomputable def disGraphs (nf k : ℕ) : Finset (CutGraph nf) := (finite_disGraphs nf k).toFinset

/-- **[G.26]** The finite set of PDF cut graphs for parton `a` with total `g_s` power `k`
(decision Q-D6, 2026-12-02). -/
noncomputable def pdfGraphs (nf : ℕ) (a : Parton nf) (k : ℕ) : Finset (CutGraph nf) :=
  (finite_pdfGraphs nf a k).toFinset

end DISFact
