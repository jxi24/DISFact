import DISFact.Graphs.Graph

/-!
# Chapter 3 — Feynman graphs: cut graphs

A cut graph is a half-edge graph with an assignment of each vertex to the left (amplitude) or
right (conjugate amplitude) of the final-state cut. The target subgraph straddles the cut, so its
side is irrelevant. A propagator whose ends lie on opposite sides is *cut* (a final-state line).

Two classes of cut graphs are used:
* **DIS graphs** (forward virtual Compton amplitude, cut): exactly one target blob, one current
  vertex on each side of the cut, no Wilson-line or operator vertices;
* **PDF graphs** for parton `a`: exactly one target blob, one `pdfOp a` vertex on each side,
  no current vertices.

Graphs are labelled (vertices and half-edges are `Fin`-indexed); symmetry factors are part of
the graph's value. Each order has finitely many graphs ([G.20], [G.21]), so all sums are finite.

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

/-- **[G.19] Cut species:** cut propagators carry quarks, antiquarks, gluons or ghosts
(and, in PDF graphs, the Wilson line). -/
def cutSpeciesOK (pdf : Bool) : FieldKind nf → Prop
  | .eikonal => pdf = true
  | _ => True

/-- Vertices of a given kind. -/
def verticesOfKind (k : VertexKind nf) : Finset (Fin Γ.g.nV) :=
  Finset.univ.filter fun v => Γ.g.kind v = k

/-- **[G.20] DIS cut graph:** well-formed, one target blob, one current vertex on each side of the
cut, no Wilson-line or operator vertices, admissible cut species. -/
structure IsDIS : Prop where
  wf : Γ.g.WellFormed
  one_target : (Γ.verticesOfKind .target).card = 1
  currents : ∃ f f' : Fin nf, ∃ v w : Fin Γ.g.nV, v ≠ w ∧ Γ.g.kind v = .current f ∧
    Γ.g.kind w = .current f' ∧ Γ.side v = true ∧ Γ.side w = false ∧
    ∀ u f'', Γ.g.kind u = .current f'' → u = v ∨ u = w
  no_eikonal : ∀ v, Γ.g.kind v ≠ .eikonalG
  no_pdfOp : ∀ v a, Γ.g.kind v ≠ .pdfOp a
  cut_ok : ∀ h, Γ.IsCut h → cutSpeciesOK false (Γ.g.field h)

/-- **[G.21] PDF cut graph for parton `a`:** well-formed, one target blob, one `pdfOp a` vertex
on each side, no current vertices, admissible cut species. -/
structure IsPDF (a : Parton nf) : Prop where
  wf : Γ.g.WellFormed
  one_target : (Γ.verticesOfKind .target).card = 1
  ops : ∃ v w : Fin Γ.g.nV, v ≠ w ∧ Γ.g.kind v = .pdfOp a ∧ Γ.g.kind w = .pdfOp a ∧
    Γ.side v = true ∧ Γ.side w = false ∧
    ∀ u b, Γ.g.kind u = .pdfOp b → u = v ∨ u = w
  no_current : ∀ v f, Γ.g.kind v ≠ .current f
  cut_ok : ∀ h, Γ.IsCut h → cutSpeciesOK true (Γ.g.field h)

/-- **[G.22]** The target vertex of a graph with exactly one target blob. -/
noncomputable def targetVertex (h : (Γ.verticesOfKind .target).card = 1) : Fin Γ.g.nV :=
  (Finset.card_eq_one.mp h).choose

end CutGraph

/-- **[G.23] (TODO) Finitely many DIS cut graphs at each order.** -/
theorem finite_disGraphs (nf n : ℕ) :
    {Γ : CutGraph nf | Γ.IsDIS ∧ Γ.g.order = n}.Finite := by sorry

/-- **[G.24] (TODO) Finitely many PDF cut graphs at each order.** -/
theorem finite_pdfGraphs (nf : ℕ) (a : Parton nf) (n : ℕ) :
    {Γ : CutGraph nf | Γ.IsPDF a ∧ Γ.g.order = n}.Finite := by sorry

/-- **[G.25]** The finite set of order-`n` DIS cut graphs. -/
noncomputable def disGraphs (nf n : ℕ) : Finset (CutGraph nf) := (finite_disGraphs nf n).toFinset

/-- **[G.26]** The finite set of order-`n` PDF cut graphs for parton `a`. -/
noncomputable def pdfGraphs (nf : ℕ) (a : Parton nf) (n : ℕ) : Finset (CutGraph nf) :=
  (finite_pdfGraphs nf a n).toFinset

end DISFact
