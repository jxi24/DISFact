import Mathlib

/-!
# Chapter 3 — Feynman graphs: half-edge graphs

Mathlib's `SimpleGraph` has no multi-edges, external legs or self-loops, so graphs are given by
half-edges: each half-edge sits at a vertex, and an involution `pair` joins half-edges into
propagators. Each half-edge carries the field species seen *from its vertex*; paired half-edges
carry dual species (quark ↔ antiquark, ghost ↔ antighost, gluon ↔ gluon, eikonal ↔ eikonal).

Vertex kinds are those of QCD in covariant gauge with ghosts, the electromagnetic current, UV
counterterm insertions, Wilson-line (eikonal) vertices, the PDF operator vertex, and the
target-subgraph blob.
-/

namespace DISFact

/-- **[G.1] QCD with photon couplings.** `nf` massless quark flavors with electric charges
`charge f` (in units of `e`), covariant gauge parameter `gaugeParam` (Feynman gauge `= 1`). -/
structure QCDTheory where
  /-- number of (massless) quark flavors -/
  nf : ℕ
  /-- electric charges of the quark flavors -/
  charge : Fin nf → ℝ
  /-- covariant gauge parameter `ξ` -/
  gaugeParam : ℝ

/-- **[G.2] Parton species** `a`: quark and antiquark flavors and the gluon. -/
inductive Parton (nf : ℕ) where
  | quark (f : Fin nf)
  | antiquark (f : Fin nf)
  | gluon
  deriving DecidableEq, Fintype

/-- **[G.3] Structure-function label** `i ∈ {1, 2}`. -/
inductive StructFn where
  | F1
  | F2
  deriving DecidableEq

instance : Fintype StructFn := ⟨{.F1, .F2}, fun x => by cases x <;> simp⟩

/-- **[G.4] Field species at a half-edge**, seen from its vertex. `eikonal` is a Wilson-line
(eikonal) propagator segment. -/
inductive FieldKind (nf : ℕ) where
  | quark (f : Fin nf)
  | antiquark (f : Fin nf)
  | gluon
  | ghost
  | antighost
  | eikonal
  deriving DecidableEq, Fintype

/-- **[G.5]** Species at the other end of a propagator. -/
def FieldKind.dual {nf : ℕ} : FieldKind nf → FieldKind nf
  | .quark f => .antiquark f
  | .antiquark f => .quark f
  | .gluon => .gluon
  | .ghost => .antighost
  | .antighost => .ghost
  | .eikonal => .eikonal

/-- **[G.6] Vertex kinds.**
* `qqg f`, `ggg`, `gggg`, `ghost`: QCD vertices (quark–gluon, three- and four-gluon, ghost–gluon);
* `current f`: the electromagnetic current `j^μ` acting on flavor `f` (the virtual photon is
  external, carrying momentum `q`);
* `ctQuark f j`, `ctGluon j`, `ctGhost j`, `ctQQG f j`, `ctGGG j`, `ctGGGG j`, `ctGhostG j`:
  order-`α_s^j` UV counterterm insertions (`j ≥ 1`);
* `eikonalG`: Wilson-line–gluon vertex;
* `pdfOp a`: the light-cone PDF operator vertex for parton `a` (one on each side of the cut);
* `target`: the target subgraph `T` (arbitrary number of legs). -/
inductive VertexKind (nf : ℕ) where
  | qqg (f : Fin nf)
  | ggg
  | gggg
  | ghost
  | current (f : Fin nf)
  | ctQuark (f : Fin nf) (j : ℕ)
  | ctGluon (j : ℕ)
  | ctGhost (j : ℕ)
  | ctQQG (f : Fin nf) (j : ℕ)
  | ctGGG (j : ℕ)
  | ctGGGG (j : ℕ)
  | ctGhostG (j : ℕ)
  | eikonalG
  | pdfOp (a : Parton nf)
  | target
  deriving DecidableEq

namespace VertexKind

variable {nf : ℕ}

/-- **[G.7] Field signature** of a vertex kind: the multiset of species on its half-edges
(`none` for the target blob, which has any number of legs). For `pdfOp`, the operator
`ψ̄ γ⁺ W ψ` (or its gluon analogue) has one parton leg and one Wilson-line leg on each side. -/
def signature : VertexKind nf → Option (Multiset (FieldKind nf))
  | qqg f => some {.quark f, .antiquark f, .gluon}
  | ggg => some {.gluon, .gluon, .gluon}
  | gggg => some {.gluon, .gluon, .gluon, .gluon}
  | ghost => some {.ghost, .antighost, .gluon}
  | current f => some {.quark f, .antiquark f}
  | ctQuark f _ => some {.quark f, .antiquark f}
  | ctGluon _ => some {.gluon, .gluon}
  | ctGhost _ => some {.ghost, .antighost}
  | ctQQG f _ => some {.quark f, .antiquark f, .gluon}
  | ctGGG _ => some {.gluon, .gluon, .gluon}
  | ctGGGG _ => some {.gluon, .gluon, .gluon, .gluon}
  | ctGhostG _ => some {.ghost, .antighost, .gluon}
  | eikonalG => some {.eikonal, .eikonal, .gluon}
  | pdfOp (.quark f) => some {.quark f, .eikonal}
  | pdfOp (.antiquark f) => some {.antiquark f, .eikonal}
  | pdfOp .gluon => some {.gluon, .eikonal}
  | target => none

/-- **[G.8] Power of the strong coupling `g_s`** carried by a vertex (counterterms of order
`α_s^j` carry `g_s^{2j}`). -/
def gPower : VertexKind nf → ℕ
  | qqg _ => 1
  | ggg => 1
  | gggg => 2
  | ghost => 1
  | current _ => 0
  | ctQuark _ j => 2 * j
  | ctGluon j => 2 * j
  | ctGhost j => 2 * j
  | ctQQG _ j => 2 * j + 1
  | ctGGG j => 2 * j + 1
  | ctGGGG j => 2 * j + 2
  | ctGhostG j => 2 * j + 1
  | eikonalG => 1
  | pdfOp _ => 0
  | target => 0

/-- **[G.9]** Whether a vertex kind is a counterterm insertion; its order `j` must be `≥ 1`. -/
def ctOrder : VertexKind nf → Option ℕ
  | ctQuark _ j | ctGluon j | ctGhost j | ctQQG _ j | ctGGG j | ctGGGG j | ctGhostG j => some j
  | _ => none

end VertexKind

/-- **[G.10] Half-edge graph** with `nV` vertices and `nH` half-edges. -/
structure FGraph (nf : ℕ) where
  /-- number of vertices -/
  nV : ℕ
  /-- number of half-edges -/
  nH : ℕ
  /-- the vertex each half-edge sits at -/
  vtx : Fin nH → Fin nV
  /-- vertex kinds -/
  kind : Fin nV → VertexKind nf
  /-- the involution joining half-edges into propagators (fixed points = external legs) -/
  pair : Fin nH → Fin nH
  /-- `pair` is an involution -/
  pair_invol : ∀ h, pair (pair h) = h
  /-- species at each half-edge -/
  field : Fin nH → FieldKind nf

namespace FGraph

variable {nf : ℕ} (G : FGraph nf)

/-- **[G.11]** Half-edges at vertex `v`. -/
def halfEdgesAt (v : Fin G.nV) : Finset (Fin G.nH) := Finset.univ.filter fun h => G.vtx h = v

/-- **[G.12]** Total power of `g_s` carried by the vertices. -/
def gPower : ℕ := ∑ v, (G.kind v).gPower

/-- **[G.13] Order in `α_s`**: half the total power of `g_s` (outside the target subgraph). -/
def order : ℕ := G.gPower / 2

/-- **[G.14] Connectedness:** the vertex relation generated by propagators is total. -/
def Connected : Prop :=
  ∀ v w : Fin G.nV, Relation.ReflTransGen
    (fun a b => ∃ h, G.vtx h = a ∧ G.vtx (G.pair h) = b) v w

/-- **[G.15] Number of loops** `#propagators − #vertices + 1` (for a connected graph with no
external legs). -/
def loops : ℕ := G.nH / 2 + 1 - G.nV

/-- **[G.16] Local well-formedness:** no external legs; propagators join dual species and never
join the target to itself; each vertex has the half-edges its kind requires; counterterm orders
are `≥ 1`; `g_s` powers pair up into powers of `α_s`; the graph is connected. -/
structure WellFormed : Prop where
  no_external : ∀ h, G.pair h ≠ h
  dual : ∀ h, G.field (G.pair h) = (G.field h).dual
  no_target_selfloop : ∀ h, G.kind (G.vtx h) = .target → G.kind (G.vtx (G.pair h)) ≠ .target
  signature : ∀ v, ∀ sig, (G.kind v).signature = some sig →
    ((G.halfEdgesAt v).val.map G.field) = sig
  ct_pos : ∀ v j, (G.kind v).ctOrder = some j → 1 ≤ j
  even : Even G.gPower
  connected : G.Connected

end FGraph

end DISFact
