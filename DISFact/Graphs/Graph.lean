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

/-- **[G.2] Parton species** `a`: quark and antiquark flavors, the gluon and the photon (QED
extension, project lead 2026-12-06, Q-QED2/3; old: no photon). -/
inductive Parton (nf : ℕ) where
  | quark (f : Fin nf)
  | antiquark (f : Fin nf)
  | gluon
  | photon
  deriving DecidableEq, Fintype

/-- **[G.3] Structure-function label** `i ∈ {1, 2}`. -/
inductive StructFn where
  | F1
  | F2
  deriving DecidableEq

instance : Fintype StructFn := ⟨{.F1, .F2}, fun x => by cases x <;> simp⟩

/-- **[G.3a] Kinematic weight of a structure function in the factorization formula** (decision
of the project lead, 2026-12-04, B26): `F₁(x) = Σ_a C₁ₐ ⊗ fₐ` and `F₂(x) = x Σ_a C₂ₐ ⊗ fₐ`, with
`⊗` the convolution [R.8] `conv`. The `F2` slot is the physical `F₂`, which is `x Σ e² (f_q + f_q̄)`
at tree level, so the factorized sum carries a factor `x` for `F2` only. -/
def StructFn.weight : StructFn → ℝ → ℝ
  | .F1, _ => 1
  | .F2, x => x

/-- **[G.4] Field species at a half-edge**, seen from its vertex. `eikonal` is a Wilson-line
(eikonal) propagator segment; `photon` an internal photon (QED extension, Q-QED2; the external
photon of the currents is not a half-edge). -/
inductive FieldKind (nf : ℕ) where
  | quark (f : Fin nf)
  | antiquark (f : Fin nf)
  | gluon
  | ghost
  | antighost
  | eikonal
  | photon
  deriving DecidableEq, Fintype

/-- **[G.5]** Species at the other end of a propagator. -/
def FieldKind.dual {nf : ℕ} : FieldKind nf → FieldKind nf
  | .quark f => .antiquark f
  | .antiquark f => .quark f
  | .gluon => .gluon
  | .ghost => .antighost
  | .antighost => .ghost
  | .eikonal => .eikonal
  | .photon => .photon

/-- **[G.5a] The parton as a field species** (the species of the right operator's parton half-edge
of `pdfOp a`, decision B22 (a)). -/
def Parton.toField {nf : ℕ} : Parton nf → FieldKind nf
  | .quark f => .quark f
  | .antiquark f => .antiquark f
  | .gluon => .gluon
  | .photon => .photon

/-- **[G.6] Vertex kinds.**
* `qqg f`, `ggg`, `gggg`, `ghost`: QCD vertices (quark–gluon, three- and four-gluon, ghost–gluon);
* `current f`: the electromagnetic current `j^μ` acting on flavor `f` (the virtual photon is
  external, carrying momentum `q`);
* `ctCurrent f j`: order-`α_s^j` counterterm of the electromagnetic current on flavor `f`
  (`j ≥ 1`), `δ₁^γ ψ̄_f γ^μ ψ_f` with the virtual photon attached (decision of the project lead,
  2026-12-03, B16: the current counterterm is kept explicitly, in preparation for massive quarks
  and off-shell legs; for the conserved current the Ward identity gives `δ₁^γ = δ₂`);
* `ctQuark f j`, `ctGluon j`, `ctGhost j`, `ctQQG f j`, `ctGGG j`, `ctGGGG j`, `ctGhostG j`:
  order-`α_s^j` UV counterterm insertions (`j ≥ 1`);
* `eikonalG`: Wilson-line–gluon vertex;
* `pdfOp a`: the light-cone PDF operator vertex for parton `a` (one on each side of the cut);
* `target`: the target subgraph `T` (arbitrary number of legs);
* `qqa f`: the internal quark–photon vertex `+i e Q_f γ^μ` (Q4) of the QED extension (project lead,
  2026-12-06, Q-QED2). Its photon is an internal line carrying loop momentum, unlike the external
  probe photon of `current f`, which alone injects `q` ([GE.5]). -/
inductive VertexKind (nf : ℕ) where
  | qqg (f : Fin nf)
  | ggg
  | gggg
  | ghost
  | current (f : Fin nf)
  | ctCurrent (f : Fin nf) (j : ℕ)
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
  | qqa (f : Fin nf)
  deriving DecidableEq

namespace VertexKind

variable {nf : ℕ}

/-- **[G.7] Field signature** of a vertex kind: the multiset of species on its half-edges
(`none` for the target blob, which has any number of legs). For `pdfOp`, the operator
`ψ̄ γ⁺ W ψ` (or its gluon analogue) has one parton leg and one Wilson-line leg on each side; the
photon operator `F^{+μ} F^+{}_μ` has no Wilson line (abelian, Q-QED3), so `pdfOp .photon` has the
single leg `{photon}`. -/
def signature : VertexKind nf → Option (Multiset (FieldKind nf))
  | qqg f => some {.quark f, .antiquark f, .gluon}
  | ggg => some {.gluon, .gluon, .gluon}
  | gggg => some {.gluon, .gluon, .gluon, .gluon}
  | ghost => some {.ghost, .antighost, .gluon}
  | current f => some {.quark f, .antiquark f}
  | ctCurrent f _ => some {.quark f, .antiquark f}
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
  | pdfOp .photon => some {.photon}
  | target => none
  | qqa f => some {.quark f, .antiquark f, .photon}

/-- **[G.8] Power of the strong coupling `g_s`** carried by a vertex (counterterms of order
`α_s^j` carry `g_s^{2j}`). -/
def gPower : VertexKind nf → ℕ
  | qqg _ => 1
  | ggg => 1
  | gggg => 2
  | ghost => 1
  | current _ => 0
  | ctCurrent _ j => 2 * j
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
  | qqa _ => 0

/-- **[G.8a] Power of the electric coupling `e`** carried by a vertex (QED extension, project lead
2026-12-06, Q-QED1): `1` at the internal quark–photon vertex, `0` elsewhere. The external photon of
the currents is not counted. -/
def ePower : VertexKind nf → ℕ
  | qqa _ => 1
  | _ => 0

/-- **[G.9]** Whether a vertex kind is a counterterm insertion; its order `j` must be `≥ 1`. -/
def ctOrder : VertexKind nf → Option ℕ
  | ctCurrent _ j | ctQuark _ j | ctGluon j | ctGhost j | ctQQG _ j | ctGGG j | ctGGGG j
  | ctGhostG j => some j
  | _ => none

/-- **[G.9a] Photon vertices:** the flavor `f` of a vertex where the virtual photon attaches, i.e.
the current `current f` or its counterterm `ctCurrent f j` (decision of the project lead,
2026-12-03, B16), and `none` for every other kind. -/
def photonFlavor : VertexKind nf → Option (Fin nf)
  | current f | ctCurrent f _ => some f
  | _ => none

attribute [simp] photonFlavor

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

/-- **[G.12]** Total power of `g_s` carried by the vertices (outside the target subgraph). Graphs
are indexed by this power, i.e. by powers of the expansion parameter `g_s/(4π) = √a_s`
(decision Q-D6, 2026-12-02); it may be odd (targets with an odd number of extra gluon legs). -/
def gPower : ℕ := ∑ v, (G.kind v).gPower

/-- **[G.12a]** Total power of `e` carried by the vertices (QED extension, Q-QED1): graphs are
indexed by `(gPower, ePower)`. -/
def ePower : ℕ := ∑ v, (G.kind v).ePower

/-- **[G.14] Connectedness:** the vertex relation generated by propagators is total. -/
def Connected : Prop :=
  ∀ v w : Fin G.nV, Relation.ReflTransGen
    (fun a b => ∃ h, G.vtx h = a ∧ G.vtx (G.pair h) = b) v w

/-- **[G.15] Number of loops** `#propagators − #vertices + 1` (for a connected graph with no
external legs). -/
def loops : ℕ := G.nH / 2 + 1 - G.nV

/-- **[G.16] Local well-formedness:** no external legs; propagators join dual species and never
join the target to itself; each vertex has the half-edges its kind requires; counterterm orders
are `≥ 1`; the graph is connected. There is no parity condition on the power of `g_s` (decision
Q-D6, 2026-12-02: graphs are indexed by powers of `g_s`, and odd powers occur).
**PDF operator vertices** (decision B22 (a), project lead 2026-12-04): `pdfOp a` has the
signature `{a, eik}` [G.7] or its mirror `{a.dual, eik}`; [G.21] fixes which one sits on which
side of the cut (`a.dual` on the left, `a` on the right). (Old: only `{a, eik}`, so both operator
vertices emitted the parton and fermion flow broke on one side.) The photon operator has no mirror
form (its single leg `{photon}` is self-dual, Q-QED3). -/
structure WellFormed : Prop where
  no_external : ∀ h, G.pair h ≠ h
  dual : ∀ h, G.field (G.pair h) = (G.field h).dual
  no_target_selfloop : ∀ h, G.kind (G.vtx h) = .target → G.kind (G.vtx (G.pair h)) ≠ .target
  signature : ∀ v, ∀ sig, (G.kind v).signature = some sig →
    ((G.halfEdgesAt v).val.map G.field) = sig ∨
      ∃ a, G.kind v = .pdfOp a ∧ a ≠ .photon ∧
        ((G.halfEdgesAt v).val.map G.field) = {a.toField.dual, .eikonal}
  ct_pos : ∀ v j, (G.kind v).ctOrder = some j → 1 ≤ j
  connected : G.Connected

/-- **[G.16a]** A single vertex carries at most the total `g_s` power of the graph. -/
theorem gPower_kind_le (v : Fin G.nV) : (G.kind v).gPower ≤ G.gPower :=
  Finset.single_le_sum (f := fun v => (G.kind v).gPower) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ v)

/-- **[G.16b]** The number of vertices is at most the number of vertices carrying no power of
`g_s`, plus the total power of `g_s`. -/
theorem nV_le_card_zero_add_gPower :
    G.nV ≤ (Finset.univ.filter fun v => (G.kind v).gPower = 0).card + G.gPower := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin G.nV))) (fun v => (G.kind v).gPower = 0)
  have h2 : (Finset.univ.filter fun v => ¬ (G.kind v).gPower = 0).card ≤ G.gPower := by
    calc (Finset.univ.filter fun v => ¬ (G.kind v).gPower = 0).card
        = ∑ v ∈ Finset.univ.filter (fun v => ¬ (G.kind v).gPower = 0), 1 := by simp
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v => ¬ (G.kind v).gPower = 0), (G.kind v).gPower := by
          apply Finset.sum_le_sum
          intro v hv
          have := (Finset.mem_filter.mp hv).2
          omega
      _ ≤ G.gPower := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

end FGraph

/-- **[G.7a]** Every vertex kind other than the target blob has at most four legs. -/
theorem VertexKind.signature_card_le {nf : ℕ} (k : VertexKind nf) (hk : k ≠ .target) :
    ∃ sig, k.signature = some sig ∧ Multiset.card sig ≤ 4 := by
  cases k with
  | pdfOp a => cases a <;> simp [VertexKind.signature]
  | target => exact absurd rfl hk
  | _ => simp [VertexKind.signature]

namespace FGraph

variable {nf : ℕ} (G : FGraph nf)

/-- **[G.16c]** In a well-formed graph each non-target vertex has at most four half-edges. -/
theorem WellFormed.card_halfEdgesAt_le {G : FGraph nf} (hG : G.WellFormed) (v : Fin G.nV)
    (hv : G.kind v ≠ .target) : (G.halfEdgesAt v).card ≤ 4 := by
  obtain ⟨sig, hsig, hcard⟩ := (G.kind v).signature_card_le hv
  rcases hG.signature v sig hsig with h | ⟨a, -, -, h⟩
  · have := congrArg Multiset.card h
    simp only [Multiset.card_map] at this
    rw [Finset.card_def, this]
    exact hcard
  · have := congrArg Multiset.card h
    simp only [Multiset.card_map] at this
    rw [Finset.card_def, this]
    simp

/-- **[G.16d]** A well-formed graph has at most eight half-edges per vertex: non-target vertices
have at most four, and the target's half-edges are paired injectively with non-target ones. -/
theorem WellFormed.nH_le {G : FGraph nf} (hG : G.WellFormed) : G.nH ≤ 8 * G.nV := by
  classical
  set NT : Finset (Fin G.nH) := Finset.univ.filter fun h => G.kind (G.vtx h) ≠ .target
  set TT : Finset (Fin G.nH) := Finset.univ.filter fun h => ¬ G.kind (G.vtx h) ≠ .target
  have hsplit : NT.card + TT.card = G.nH := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin G.nH))) (fun h => G.kind (G.vtx h) ≠ .target)
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  -- non-target half-edges
  have hNT : NT.card ≤ 4 * G.nV := by
    rw [Finset.card_eq_sum_card_fiberwise (f := G.vtx) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    calc ∑ v, (NT.filter fun h => G.vtx h = v).card ≤ ∑ _v : Fin G.nV, 4 := by
          apply Finset.sum_le_sum
          intro v _
          by_cases hv : G.kind v = .target
          · have : NT.filter (fun h => G.vtx h = v) = ∅ := by
              ext h
              simp only [NT, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and]
              intro h1 h2
              exact absurd (h2 ▸ hv) h1
            rw [this]; simp
          · calc (NT.filter fun h => G.vtx h = v).card ≤ (G.halfEdgesAt v).card := by
                  apply Finset.card_le_card
                  intro h hh
                  simp only [NT, Finset.mem_filter, Finset.mem_univ, true_and] at hh
                  simp [halfEdgesAt, hh.2]
              _ ≤ 4 := hG.card_halfEdgesAt_le v hv
      _ = 4 * G.nV := by simp [mul_comm]
  -- target half-edges inject into non-target ones via `pair`
  have hTT : TT.card ≤ NT.card := by
    apply Finset.card_le_card_of_injOn G.pair
    · intro h hh
      simp only [TT, Finset.coe_filter, Finset.mem_univ, true_and, not_not,
        Set.mem_ofPred_eq] at hh
      simp only [NT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hG.no_target_selfloop h hh
    · intro a _ b _ hab
      have := congrArg G.pair hab
      rwa [G.pair_invol, G.pair_invol] at this
  omega

end FGraph

end DISFact
