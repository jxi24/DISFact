import DISFact.Graphs.FeynmanRules
import DISFact.Graphs.Model.Rules
import DISFact.Graphs.WilsonLine
import DISFact.DimReg.Endpoint
import DISFact.DimReg.LimitCont
import DISFact.Graphs.FeynmanHelpers
import DISFact.Graphs.Uncross
import DISFact.Graphs.CDREps
import DISFact.Graphs.OfMatrix
import DISFact.DimReg.UVSubtraction
import DISFact.Regions.RegionDec
import DISFact.Graphs.LightFrontMinus

/-!
# Chapter 3 — Structured graph expressions: `GraphExpr Γ`, `eval`, `evalD`, `MomentumRouting`

Decision of the project lead, 2026-12-03 (`NOTES/blockers.md` B18, option S1; Agent G owns this
API): graph values are built from **factorized** Feynman-rule terms, before index contraction and
before the `k⁻` integrals, so that the collinear approximator [RG.11] can act on them. The design
is in `NOTES/design-graph-values.md` §1; the interface requested by Agent I is
`NOTES/interface-graphexpr.md` (N1–N6).

* [GE.6] `MomentumRouting Γ`: every half-edge momentum is an integer combination of the loop
  momenta plus an integer multiple of `q`, antisymmetric under `pair`, conserved at every vertex
  (the photon vertices absorb `±q`), and every loop momentum is the momentum of some half-edge
  (a coordinate line). [GE.8] `lineMomentum` gives the line momenta (N6).
* [GE.12] `Term Γ`: the kinematic data, a routing, per-vertex and per-line momentum
  substitutions (componentwise-linear, so collinear projections [F1.14] are expressible:
  N4 (a)), a Dirac-operator insertion per half-edge (N4 (b)), a gluon-numerator choice per line
  (Feynman `−g` or the K-gluon `k^μ n^ν/(n·k)`: N4 (c)), and an optional MS-bar PDF-counterterm
  replacement of a collinear subgraph (N5).
* [GE.13] `GraphExpr Γ := Term Γ →₀ ℂ`, a free `ℂ`-module on terms (N1).
* [GE.16] `eval : GraphExpr Γ →ₗ[ℂ] Integrand Γ` and [GE.17] `evalD D : GraphExpr Γ →ₗ[ℂ] (ℂ → ℂ)`,
  the linear extensions of the per-term evaluations [GE.14], [GE.15] (N2).
* [GE.19] `disExpr`, [GE.20] `pdfExpr`: the expression of one cut graph (N3). The graph values
  are `disIntegrand = eval disExpr` [G.35], `disGraphValue = evalD D disExpr` [G.34] and
  `pdfGraphValue = evalD D pdfExpr` [G.36] (`DISFact/Graphs/GraphValues.lean`).
-/

namespace DISFact

namespace GE

open Finset Filter Topology

variable {nf : ℕ}

/-! ### Kinematics -/

/-- **[GE.1] Full loop momenta** `(k⁺, k⁻, k_T)` of a cut graph, one per loop, before the `k⁻`
integrals (the light-front variables of [G.31] plus the minus components). -/
abbrev FullLoop (Γ : CutGraph nf) : Type := Fin Γ.g.loops → LC

/-- **[GE.1a]** Assemble full loop momenta from light-front variables `(k⁺, k_T)` [G.31] and
chosen minus components. -/
def fullOf {Γ : CutGraph nf} (ℓ : LoopMomenta Γ) (m : Fin Γ.g.loops → ℝ) : FullLoop Γ :=
  fun j => ⟨(ℓ j).1, m j, (ℓ j).2⟩

/-- **[GE.2] Integer combination of light-cone vectors**, componentwise. -/
noncomputable def zlin {n : ℕ} (c : Fin n → ℤ) (v : Fin n → LC) : LC :=
  ⟨∑ j, (c j : ℝ) * (v j).plus, ∑ j, (c j : ℝ) * (v j).minus, ∑ j, (c j : ℝ) • (v j).perp⟩

/-- **[GE.2a] Sum of two light-cone vectors**, componentwise. -/
noncomputable def lcAdd (a b : LC) : LC := ⟨a.plus + b.plus, a.minus + b.minus, a.perp + b.perp⟩

/-- **[GE.2b] Integer multiple of a light-cone vector.** -/
noncomputable def lcZsmul (c : ℤ) (a : LC) : LC := ⟨c * a.plus, c * a.minus, (c : ℝ) • a.perp⟩

/-- **[GE.3] Nachtmann variable** `x_N = 2x/(1 + √(1 + 4x²m²/Q²))` (decision Q9). -/
noncomputable def xNachtmann (m x Q : ℝ) : ℝ := 2 * x / (1 + Real.sqrt (1 + 4 * x ^ 2 * m ^ 2 / Q ^ 2))

/-- **[GE.3a] Photon momentum in the DIS frame** (decision Q9): `q = (−x_N P⁺, Q²/(2x_N P⁺), 0_T)`,
so that `q² = −Q²`. -/
noncomputable def photonMom (Pplus m x Q : ℝ) : LC :=
  ⟨-(xNachtmann m x Q * Pplus), Q ^ 2 / (2 * xNachtmann m x Q * Pplus), 0⟩

/-- **[GE.3b]** `q² = −Q²` whenever `x_N P⁺ ≠ 0`. -/
theorem dot_photonMom_self (Pplus m x Q : ℝ) (h : xNachtmann m x Q * Pplus ≠ 0) :
    LC.dot (photonMom Pplus m x Q) (photonMom Pplus m x Q) = -Q ^ 2 := by
  obtain ⟨hx, hP⟩ := mul_ne_zero_iff.mp h
  simp only [LC.dot, photonMom, inner_zero_left, sub_zero]
  field_simp
  ring

/-! ### Momentum routing -/

/-- **[GE.5] `q` source of a vertex:** the multiple of the external photon momentum `q` injected
there, `+1` at a photon vertex (current or its counterterm, [G.9a]) left of the cut, `−1` at one
right of the cut, `0` elsewhere. It is a momentum source term for the routing [GE.6], not an
electric charge (electric charge is conserved vertex by vertex by the signatures [G.16]); the
condition `∑ v, qSource Γ v = 0` says that the `q` entering left of the cut leaves right of it.
(Old name: `photonCharge`; renamed by the project lead, 2026-12-06.) -/
def qSource (Γ : CutGraph nf) (v : Fin Γ.g.nV) : ℤ :=
  if (Γ.g.kind v).photonFlavor.isSome then (if Γ.side v then 1 else -1) else 0

/-- **[GE.6] Momentum routing** of a cut graph (`NOTES/agent-D.md` §4.1; B18 decision S1). The
momentum flowing out of `vtx h` along the line of `h` is `∑ⱼ loopCoeff h j · ℓⱼ + qCoeff h · q`.
It is antisymmetric under `pair`, conserved at every vertex (the outgoing momenta at a vertex add
up to `qSource v · q`; at the target this is H3 conservation), and each loop momentum is the
momentum of a coordinate half-edge `coord j`, up to a multiple of `q` (`ℓⱼ + qCoeff (coord j) · q`:
`q` may flow along a coordinate line, e.g. the cut quark, which keeps `q` out of the target and of
the collinear subgraphs, interface Q-I6). -/
structure MomentumRouting (Γ : CutGraph nf) where
  /-- loop-momentum coefficients of each half-edge momentum -/
  loopCoeff : Fin Γ.g.nH → Fin Γ.g.loops → ℤ
  /-- coefficient of `q` -/
  qCoeff : Fin Γ.g.nH → ℤ
  pair_loop : ∀ h, loopCoeff (Γ.g.pair h) = -loopCoeff h
  pair_q : ∀ h, qCoeff (Γ.g.pair h) = -qCoeff h
  cons_loop : ∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, loopCoeff h = 0
  cons_q : ∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, qCoeff h = qSource Γ v
  /-- the coordinate half-edge of each loop momentum -/
  coord : Fin Γ.g.loops → Fin Γ.g.nH
  coord_loop : ∀ j, loopCoeff (coord j) = Pi.single j 1

/-! ### Canonical routing (computable) -/

namespace Canon

variable (Γ : CutGraph nf)

/-- **[GE.7a] One breadth-first-search sweep:** every unvisited vertex reached from a visited one
along a half-edge records that half-edge (its "up" half-edge, whose pair sits at the parent).
`some none` marks the root. -/
def bfsStep (allowed : Fin Γ.g.nH → Bool) (vis : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) :
    Fin Γ.g.nV → Option (Option (Fin Γ.g.nH)) :=
  (List.finRange Γ.g.nH).foldl (fun vis h =>
    if allowed h then
      match vis (Γ.g.vtx h), vis (Γ.g.vtx (Γ.g.pair h)) with
      | none, some _ => Function.update vis (Γ.g.vtx h) (some (some h))
      | _, _ => vis
    else vis) vis

/-- **[GE.7a''] Cut half-edge** (computable form of [G.18] `CutGraph.IsCut`). -/
def isCut (h : Fin Γ.g.nH) : Bool :=
  Γ.g.kind (Γ.g.vtx h) != .target && Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) != .target &&
    Γ.side (Γ.g.vtx h) != Γ.side (Γ.g.vtx (Γ.g.pair h))

/-- **[GE.7a5]** A line with an end at the target. -/
def atTarget (h : Fin Γ.g.nH) : Bool :=
  Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target

/-- **[GE.7a9] A vertex with a line off the target:** some half-edge at `v` belongs to a line with no
end at the target ([GE.7a5]). It does not depend on the cut. -/
def hasOffTargetLine (v : Fin Γ.g.nV) : Bool :=
  (List.finRange Γ.g.nH).any fun h => Γ.g.vtx h == v && !atTarget Γ h

/-- **[GE.7a'] Root of the spanning tree:** the photon vertex of smallest index among those with a
line off the target [GE.7a9]; if there is none, the photon vertex of smallest index; if there is no
photon vertex (PDF graphs), vertex `0`. So `q` takes a shortest path between the photon vertices,
away from the target where possible (interface Q-I6). It does not depend on the cut (B25, project
lead 2026-12-04: one routing per forward graph).
Old → new (B127 (A), project lead 2026-12-23): the photon vertex of smallest index → the one of
smallest index among those with a line off the target. Reason: in the cat's-ears graphs with a vertex
correction at one photon vertex, the other photon vertex has both lines at the target. As the root it
made the tree enter the vertex correction through the target, and on 19/60 of the labellings
[GE.19a] then had no entry for it, so the UV subtraction was missing.
(Before 2026-12-04: the photon vertex left of the cut.) -/
def isRoot (v : Fin Γ.g.nV) : Bool :=
  match ((List.finRange Γ.g.nV).find? fun u =>
      (Γ.g.kind u).photonFlavor.isSome && hasOffTargetLine Γ u).or
    ((List.finRange Γ.g.nV).find? fun u => (Γ.g.kind u).photonFlavor.isSome) with
  | some r => v == r
  | none => v.val == 0

/-- **[GE.7b] Breadth-first search** from the root [GE.7a'] through the allowed half-edges,
`n` sweeps on top of `init`. -/
def bfsFrom (allowed : Fin Γ.g.nH → Bool) (init : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) :
    ℕ → Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))
  | 0 => init
  | n + 1 => bfsStep Γ allowed (bfsFrom allowed init n)

/-- **[GE.7b'] The root alone.** -/
def rootInit : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH)) :=
  fun v => if isRoot Γ v then some none else none

/-- **[GE.7a6]** Computable test for a cut Wilson-line half-edge [G.21a]. -/
def cutWilson (h : Fin Γ.g.nH) : Bool :=
  isCut Γ h && Γ.g.field h == .eikonal

/-- **[GE.7.w4]** The Wilson-line search predicate agrees with [G.21a]. -/
theorem cutWilson_iff (h : Fin Γ.g.nH) : cutWilson Γ h = true ↔ Γ.IsCutEikonal h := by
  simp [cutWilson, isCut, CutGraph.IsCutEikonal, CutGraph.IsCut, and_assoc]

/-- **[GE.7.w5]** Both ends have the same cut status by field duality. -/
theorem cutWilson_pair_of_dual (dual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual) (h : Fin Γ.g.nH) :
    cutWilson Γ (Γ.g.pair h) = cutWilson Γ h := by
  apply Bool.eq_iff_iff.mpr
  simp only [cutWilson_iff, CutGraph.IsCutEikonal, CutGraph.IsCut, Γ.g.pair_invol, dual]
  cases Γ.g.field h <;> simp [FieldKind.dual] <;> tauto

/-- **[GE.7.w5]** The two ends of a Wilson-line propagator agree on its cut status. -/
theorem cutWilson_pair (hwf : Γ.g.WellFormed) (h : Fin Γ.g.nH) :
    cutWilson Γ (Γ.g.pair h) = cutWilson Γ h :=
  cutWilson_pair_of_dual Γ hwf.dual h

/-- **[GE.7a7]** The graph has a cut Wilson line. -/
def hasCutWilson : Bool :=
  (List.finRange Γ.g.nH).any (cutWilson Γ)

/-- **[GE.7a8]** A quark or antiquark line. -/
def isQuarkLine (h : Fin Γ.g.nH) : Bool :=
  match Γ.g.field h with
  | .quark _ | .antiquark _ => true
  | _ => false

/-- **[GE.7b7] Quark-line pass:** the search from the root through the quark lines off the target
(B94 item 4 (A), project lead 2026-12-22). First follow only lines incident to a photon
vertex, then all off-target quark lines (g1, project lead 2026-12-31). On the fusion
ladder this leaves the line between the two quark-gluon vertices as a chord.
Neither pass depends on the cut. -/
def quarkSeed : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH)) :=
  bfsFrom Γ (fun h => isQuarkLine Γ h && !atTarget Γ h)
    (bfsFrom Γ (fun h => (isQuarkLine Γ h && !atTarget Γ h) &&
      ((Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome ||
       (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).photonFlavor.isSome)) (rootInit Γ) Γ.g.nV) Γ.g.nV

/-- **[GE.7b6]** Initial spanning-tree passes. Without a cut Wilson line (all DIS graphs): first the
quark lines off the target [GE.7b7], then all lines off the target. A gluon joining two vertices of
one quark line is then a chord, so with a cut gluon the target momentum passes the cut through the
cut quark ([GE.E14n] `hardCut`; B94 item 4 (A)). For a PDF cut Wilson line, both passes omit that
line, the first one prefers lines away from the target, and there is no quark pass: PDF terms have
no hard cut line, and B35/B39 stay as they are.
(Old: no quark pass, so the target momentum could be routed through the cut gluon.) -/
def bfsSeed : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH)) :=
  if hasCutWilson Γ then
    bfsFrom Γ (fun h => !cutWilson Γ h)
      (bfsFrom Γ (fun h => !atTarget Γ h && !cutWilson Γ h) (rootInit Γ) Γ.g.nV) Γ.g.nV
  else
    bfsFrom Γ (fun h => !atTarget Γ h) (quarkSeed Γ) Γ.g.nV

/-- **[GE.7b''] The spanning-tree search.** First prefer lines away from the target, and among
these the quark lines ([GE.7b6]; B94 item 4 (A)).
For PDF graphs, search without the cut Wilson line before admitting it (B35/B39).
For DIS, the final pass follows all lines, preserving one tree per forward graph (B25). -/
def bfs : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH)) :=
  bfsFrom Γ (fun _ => true) (bfsSeed Γ) Γ.g.nV

/-- **[GE.7c] Up half-edge** of a vertex in the spanning tree (`none` at the root). -/
def up (v : Fin Γ.g.nV) : Option (Fin Γ.g.nH) := (bfs Γ v).bind id

/-- **[GE.7c'] The `q` search tree:** the up half-edge of each vertex in a breadth-first search from
the root [GE.7a'] through the lines with no end in the avoided vertex set `S` (`S = ∅`: all lines;
Q-I6). `q` flows along this tree [GE.7m]. -/
def qUp (S : Finset (Fin Γ.g.nV)) (v : Fin Γ.g.nV) : Option (Fin Γ.g.nH) :=
  (bfsFrom Γ (fun h => decide (Γ.g.vtx h ∉ S) && decide (Γ.g.vtx (Γ.g.pair h) ∉ S)) (rootInit Γ)
    Γ.g.nV v).bind id

/-- **[GE.7c''] Parent in the `q` search tree** [GE.7c'] (`none` at the root and at the vertices the
search does not reach). -/
def qParent (S : Finset (Fin Γ.g.nV)) (v : Fin Γ.g.nV) : Option (Fin Γ.g.nV) :=
  (qUp Γ S v).map fun h => Γ.g.vtx (Γ.g.pair h)

/-- **[GE.7c'''] Path to the root in the `q` search tree** (with `n` steps of fuel). -/
def qTreePath (S : Finset (Fin Γ.g.nV)) : ℕ → Fin Γ.g.nV → List (Fin Γ.g.nV)
  | 0, u => [u]
  | n + 1, u => u :: match qParent Γ S u with
    | some p => qTreePath S n p
    | none => []

/-- **[GE.7c4]** `u` lies in the subtree of `v` in the `q` search tree. -/
def inQSubtree (S : Finset (Fin Γ.g.nV)) (v u : Fin Γ.g.nV) : Bool :=
  (qTreePath Γ S Γ.g.nV u).contains v

/-- **[GE.7c5] `q` leaving a subtree:** the total `q` source [GE.5] of the subtree of `v` in the
`q` search tree, i.e. the multiple of `q` that leaves it through the up half-edge of `v`. -/
def subQ (S : Finset (Fin Γ.g.nV)) (v : Fin Γ.g.nV) : ℤ :=
  ∑ u, if inQSubtree Γ S v u then qSource Γ u else 0

/-- **[GE.7d]** A half-edge lies on the spanning tree. -/
def isTree (h : Fin Γ.g.nH) : Bool :=
  up Γ (Γ.g.vtx h) == some h || up Γ (Γ.g.vtx (Γ.g.pair h)) == some (Γ.g.pair h)

/-- **[GE.7e] Chords:** one representative half-edge (the smaller index) of every line not on the
spanning tree. Their momenta are the loop momenta. -/
def chords : List (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).filter fun h => decide (h.val < (Γ.g.pair h).val) && !isTree Γ h

/-- **[GE.7f] Parent** of a vertex in the spanning tree. -/
def parent (v : Fin Γ.g.nV) : Option (Fin Γ.g.nV) := (up Γ v).map fun h => Γ.g.vtx (Γ.g.pair h)

/-- **[GE.7g] Path to the root** (with `n` steps of fuel). -/
def path : ℕ → Fin Γ.g.nV → List (Fin Γ.g.nV)
  | 0, u => [u]
  | n + 1, u => u :: match parent Γ u with
    | some p => path n p
    | none => []

/-- **[GE.7h]** `u` lies in the subtree of `v`. -/
def inSubtree (v u : Fin Γ.g.nV) : Bool := (path Γ Γ.g.nV u).contains v

variable {Γ}

/-- **[GE.7i] Chord coefficients:** a chord representative carries `+ℓⱼ`, its pair `−ℓⱼ`. -/
def chordCoeff (hlen : (chords Γ).length = Γ.g.loops) (h : Fin Γ.g.nH) : Fin Γ.g.loops → ℤ :=
  fun j =>
    if (chords Γ).get ⟨j, by rw [hlen]; exact j.isLt⟩ = h then 1
    else if (chords Γ).get ⟨j, by rw [hlen]; exact j.isLt⟩ = Γ.g.pair h then -1 else 0

/-- **[GE.7j] Subtree flows:** the momentum leaving the subtree of `v` through its up half-edge,
i.e. minus the sum over the subtree of the chord momenta leaving each vertex. -/
def subLoop (hlen : (chords Γ).length = Γ.g.loops) (v : Fin Γ.g.nV) : Fin Γ.g.loops → ℤ :=
  fun j => ∑ u, if inSubtree Γ v u then -∑ h ∈ Γ.g.halfEdgesAt u, chordCoeff hlen h j else 0

/-- **[GE.7l] Candidate loop coefficients** from the spanning tree and the chords. -/
def loopCoeff (hlen : (chords Γ).length = Γ.g.loops) (h : Fin Γ.g.nH) : Fin Γ.g.loops → ℤ :=
  if up Γ (Γ.g.vtx h) = some h then subLoop hlen (Γ.g.vtx h)
  else if up Γ (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h) then -subLoop hlen (Γ.g.vtx (Γ.g.pair h))
  else chordCoeff hlen h

/-- **[GE.7m] Candidate `q` coefficients** (tree flow, project lead 2026-12-06): `q` flows only along
the `q` search tree [GE.7c'] (lines with no end in `S`); the up half-edge of `v` carries the `q`
source [GE.5] of the subtree of `v` [GE.7c5], its pair the opposite, every other half-edge `0`.
This conserves `q` at every vertex for any number of photon vertices with total source `0`
(Kirchhoff's law on the tree), and for two photon vertices it is the shortest path between them.
Only the signs of the sources depend on the cut. (Old: `q` along the shortest path from the root to
one other photon vertex, times the root's source; that fails with more than two photon
vertices.) -/
def qCoeff (S : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) : ℤ :=
  if qUp Γ S (Γ.g.vtx h) = some h then subQ Γ S (Γ.g.vtx h)
  else if qUp Γ S (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h) then
    -subQ Γ S (Γ.g.vtx (Γ.g.pair h))
  else 0

/-- **[GE.7n] Candidate coordinates:** the chord representatives. -/
def coord (hlen : (chords Γ).length = Γ.g.loops) (j : Fin Γ.g.loops) : Fin Γ.g.nH :=
  (chords Γ).get ⟨j, by rw [hlen]; exact j.isLt⟩

/-- **[GE.7o] The routing conditions** for the candidate, as a decidable proposition. -/
def Checks (S : Finset (Fin Γ.g.nV)) (hlen : (chords Γ).length = Γ.g.loops) : Prop :=
  (∀ h, loopCoeff hlen (Γ.g.pair h) = -loopCoeff hlen h) ∧
  (∀ h, qCoeff S (Γ.g.pair h) = -qCoeff S h) ∧
  (∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, loopCoeff hlen h = 0) ∧
  (∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, qCoeff S h = qSource Γ v) ∧
  (∀ j, loopCoeff hlen (coord hlen j) = Pi.single j 1)

instance (S : Finset (Fin Γ.g.nV)) (hlen : (chords Γ).length = Γ.g.loops) :
    Decidable (Checks S hlen) := by
  unfold Checks; infer_instance

end Canon

/-- **[GE.7p'] Canonical routing avoiding `S`** (computable): the spanning-tree routing
[GE.7a]–[GE.7n], with `q`'s path searched through the lines with no end in `S` [GE.7c'], if it
passes the checks [GE.7o], else `none`. For concrete graphs it evaluates by `decide`. -/
def canonicalRoutingAvoiding (Γ : CutGraph nf) (S : Finset (Fin Γ.g.nV)) :
    Option (MomentumRouting Γ) :=
  if hlen : (Canon.chords Γ).length = Γ.g.loops then
    if hc : Canon.Checks S hlen then
      some ⟨Canon.loopCoeff hlen, Canon.qCoeff S, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
        Canon.coord hlen, hc.2.2.2.2⟩
    else none
  else none

/-- **[GE.7p] Canonical routing** (computable): [GE.7p'] with nothing avoided. -/
def canonicalRouting (Γ : CutGraph nf) : Option (MomentumRouting Γ) :=
  canonicalRoutingAvoiding Γ ∅

/-! ### Existence of the canonical routing [GE.7q]

The search [GE.7b], [GE.7c'] builds a spanning tree (an invariant gives every recorded vertex a
parent of smaller rank; connectedness makes `nV` sweeps reach every vertex). On any rooted tree,
the subtree-sum coefficients obey Kirchhoff's law ([GE.7q.h45]); this gives conservation of `q`
and of the loop momenta. The tree has `nV − 1` lines, so there are `loops` chords. -/

namespace Canon

variable {Γ : CutGraph nf}

/-- **[GE.7q.h0]** A search state [GE.7a]: per vertex, unvisited, the root, or its up half-edge. -/
abbrev VisMap (Γ : CutGraph nf) : Type := Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))

/-- **[GE.7q.h1]** One step of the breadth-first sweep [GE.7a] (the body of its fold). -/
def stepFn (Γ : CutGraph nf) (allowed : Fin Γ.g.nH → Bool)
    (vis : VisMap Γ) (h : Fin Γ.g.nH) :
    VisMap Γ :=
  if allowed h then
    match vis (Γ.g.vtx h), vis (Γ.g.vtx (Γ.g.pair h)) with
    | none, some _ => Function.update vis (Γ.g.vtx h) (some (some h))
    | _, _ => vis
  else vis

/-- **[GE.7q.h2]** A sweep is the fold of its steps. -/
theorem bfsStep_eq (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ) :
    bfsStep Γ allowed vis = (List.finRange Γ.g.nH).foldl (stepFn Γ allowed) vis := rfl

/-- **[GE.7q.h3]** A step either changes nothing or records an allowed half-edge at an unvisited
vertex whose other end is visited. -/
theorem stepFn_cases (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ)
    (h : Fin Γ.g.nH) :
    stepFn Γ allowed vis h = vis ∨ (allowed h = true ∧ vis (Γ.g.vtx h) = none ∧
      vis (Γ.g.vtx (Γ.g.pair h)) ≠ none ∧
      stepFn Γ allowed vis h = Function.update vis (Γ.g.vtx h) (some (some h))) := by
  unfold stepFn
  by_cases ha : allowed h = true
  · simp only [ha, ↓reduceIte]
    split
    next x h1 h2 => exact Or.inr ⟨trivial, h1, by simp [h2], rfl⟩
    next => exact Or.inl rfl
  · simp [ha]

/-- **[GE.7q.h4]** A step does not change a visited vertex. -/
theorem stepFn_mono (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ)
    (h : Fin Γ.g.nH) (v : Fin Γ.g.nV) (hv : vis v ≠ none) : stepFn Γ allowed vis h v = vis v := by
  rcases stepFn_cases allowed vis h with e | ⟨-, h1, -, e⟩
  · rw [e]
  · rw [e, Function.update_of_ne]
    rintro rfl; exact hv h1

/-- **[GE.7q.h5]** After the step of an allowed half-edge whose other end is visited, its vertex is
visited. -/
theorem stepFn_grow (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ)
    (h : Fin Γ.g.nH) (ha : allowed h = true) (hp : vis (Γ.g.vtx (Γ.g.pair h)) ≠ none) :
    stepFn Γ allowed vis h (Γ.g.vtx h) ≠ none := by
  by_cases h0 : vis (Γ.g.vtx h) = none
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hp
    simp [stepFn, ha, h0, hz]
  · rw [stepFn_mono allowed vis h _ h0]; exact h0

/-- **[GE.7q.h6]** The search invariant: only the root is marked as root, and every recorded up
half-edge sits at its vertex and leads to a visited vertex of smaller rank. -/
def BfsInv (Γ : CutGraph nf) (vis : VisMap Γ) : Prop :=
  (∀ v, vis v = some none ↔ isRoot Γ v = true) ∧
  ∃ rk : Fin Γ.g.nV → ℕ, ∀ v h, vis v = some (some h) →
    Γ.g.vtx h = v ∧ vis (Γ.g.vtx (Γ.g.pair h)) ≠ none ∧ rk (Γ.g.vtx (Γ.g.pair h)) < rk v

/-- **[GE.7q.h7]** A step preserves the search invariant. -/
theorem stepFn_inv (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ)
    (h : Fin Γ.g.nH) (hI : BfsInv Γ vis) : BfsInv Γ (stepFn Γ allowed vis h) := by
  rcases stepFn_cases allowed vis h with e | ⟨-, h1, h2, e⟩
  · rw [e]; exact hI
  obtain ⟨hr, rk, hrk⟩ := hI
  have hne : Γ.g.vtx (Γ.g.pair h) ≠ Γ.g.vtx h := fun hh => h2 (hh ▸ h1)
  rw [e]
  refine ⟨fun v => ?_, Function.update rk (Γ.g.vtx h) (rk (Γ.g.vtx (Γ.g.pair h)) + 1), fun v e' he => ?_⟩
  · by_cases hv : v = Γ.g.vtx h
    · subst hv
      rw [Function.update_self]
      constructor
      · intro hh; cases hh
      · intro hroot; have := (hr _).mpr hroot; rw [h1] at this; cases this
    · rw [Function.update_of_ne hv]; exact hr v
  · by_cases hv : v = Γ.g.vtx h
    · subst hv
      rw [Function.update_self] at he
      cases he
      refine ⟨rfl, ?_, ?_⟩
      · rw [Function.update_of_ne hne]; exact h2
      · rw [Function.update_of_ne hne, Function.update_self]; omega
    · rw [Function.update_of_ne hv] at he
      obtain ⟨a1, a2, a3⟩ := hrk v e' he
      have hpe : Γ.g.vtx (Γ.g.pair e') ≠ Γ.g.vtx h := fun hh => a2 (hh ▸ h1)
      refine ⟨a1, ?_, ?_⟩
      · rw [Function.update_of_ne hpe]; exact a2
      · rw [Function.update_of_ne hpe, Function.update_of_ne hv]; exact a3

/-- **[GE.7q.h8]** A sequence of steps does not change a visited vertex. -/
theorem foldl_mono (allowed : Fin Γ.g.nH → Bool) (l : List (Fin Γ.g.nH)) :
    ∀ (vis : VisMap Γ) v, vis v ≠ none →
      l.foldl (stepFn Γ allowed) vis v = vis v := by
  induction l with
  | nil => intro vis v _; rfl
  | cons e es ih =>
    intro vis v hv
    rw [List.foldl_cons, ih _ v (by rw [stepFn_mono allowed vis e v hv]; exact hv),
      stepFn_mono allowed vis e v hv]

/-- **[GE.7q.h9]** A sequence of steps preserves the search invariant. -/
theorem foldl_inv (allowed : Fin Γ.g.nH → Bool) (l : List (Fin Γ.g.nH)) :
    ∀ (vis : VisMap Γ), BfsInv Γ vis →
      BfsInv Γ (l.foldl (stepFn Γ allowed) vis) := by
  induction l with
  | nil => intro vis h; exact h
  | cons e es ih => intro vis h; exact ih _ (stepFn_inv allowed vis e h)

/-- **[GE.7q.h10]** After a sequence of steps containing an allowed half-edge whose other end is
visited, its vertex is visited. -/
theorem foldl_grow (allowed : Fin Γ.g.nH → Bool) (l : List (Fin Γ.g.nH)) :
    ∀ (vis : VisMap Γ) h, h ∈ l → allowed h = true →
      vis (Γ.g.vtx (Γ.g.pair h)) ≠ none → l.foldl (stepFn Γ allowed) vis (Γ.g.vtx h) ≠ none := by
  induction l with
  | nil => intro vis h hh; simp at hh
  | cons e es ih =>
    intro vis h hh ha hp
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hh with rfl | hh
    · have := stepFn_grow allowed vis h ha hp
      rw [foldl_mono allowed es _ _ this]; exact this
    · apply ih _ h hh ha
      by_cases hq : vis (Γ.g.vtx (Γ.g.pair h)) = none
      · exact absurd hq hp
      · rw [stepFn_mono allowed vis e _ hq]; exact hq

/-- **[GE.7q.h11]** A sweep does not change a visited vertex. -/
theorem bfsStep_mono (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ)
    (v : Fin Γ.g.nV) (hv : vis v ≠ none) : bfsStep Γ allowed vis v = vis v := by
  rw [bfsStep_eq]; exact foldl_mono allowed _ vis v hv

/-- **[GE.7q.h12]** A sweep preserves the search invariant. -/
theorem bfsStep_inv (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ)
    (hI : BfsInv Γ vis) : BfsInv Γ (bfsStep Γ allowed vis) := by
  rw [bfsStep_eq]; exact foldl_inv allowed _ vis hI

/-- **[GE.7q.h13]** After a sweep, every vertex with an allowed line to a visited vertex is
visited. -/
theorem bfsStep_grow (allowed : Fin Γ.g.nH → Bool) (vis : VisMap Γ)
    (h : Fin Γ.g.nH) (ha : allowed h = true) (hp : vis (Γ.g.vtx (Γ.g.pair h)) ≠ none) :
    bfsStep Γ allowed vis (Γ.g.vtx h) ≠ none := by
  rw [bfsStep_eq]; exact foldl_grow allowed _ vis h (List.mem_finRange h) ha hp

/-- **[GE.7q.h14]** The search does not change a vertex visited initially. -/
theorem bfsFrom_mono (allowed : Fin Γ.g.nH → Bool) (init : VisMap Γ)
    (n : ℕ) (v : Fin Γ.g.nV) (hv : init v ≠ none) : bfsFrom Γ allowed init n v = init v := by
  induction n with
  | zero => rfl
  | succ n ih => show bfsStep Γ allowed _ v = _; rw [bfsStep_mono allowed _ v (by rw [ih]; exact hv), ih]

/-- **[GE.7q.h15]** The search preserves the search invariant. -/
theorem bfsFrom_inv (allowed : Fin Γ.g.nH → Bool) (init : VisMap Γ)
    (hI : BfsInv Γ init) (n : ℕ) : BfsInv Γ (bfsFrom Γ allowed init n) := by
  induction n with
  | zero => exact hI
  | succ n ih => exact bfsStep_inv allowed _ ih

/-- **[GE.7q.h16]** In a connected graph, a partial visit with a visited and an unvisited vertex has
a line from an unvisited to a visited vertex. -/
theorem exists_frontier (hc : Γ.g.Connected) (vis : VisMap Γ)
    (a b : Fin Γ.g.nV) (ha : vis a ≠ none) (hb : vis b = none) :
    ∃ h, vis (Γ.g.vtx h) = none ∧ vis (Γ.g.vtx (Γ.g.pair h)) ≠ none := by
  have key : ∀ c, Relation.ReflTransGen (fun x y => ∃ h, Γ.g.vtx h = x ∧ Γ.g.vtx (Γ.g.pair h) = y) a c →
      vis c ≠ none ∨ ∃ h, vis (Γ.g.vtx h) = none ∧ vis (Γ.g.vtx (Γ.g.pair h)) ≠ none := by
    intro c hac
    induction hac with
    | refl => exact Or.inl ha
    | @tail x y _ hxy ih =>
      obtain ⟨e, he1, he2⟩ := hxy
      rcases ih with hx | hx
      · by_cases hy : vis y = none
        · refine Or.inr ⟨Γ.g.pair e, ?_, ?_⟩
          · rw [he2]; exact hy
          · rw [Γ.g.pair_invol, he1]; exact hx
        · exact Or.inl hy
      · exact Or.inr hx
  rcases key b (hc a b) with h | h
  · exact absurd hb h
  · exact h

/-- **[GE.7q.h17]** The visited vertices. -/
def visitedSet (vis : VisMap Γ) : Finset (Fin Γ.g.nV) :=
  univ.filter fun v => vis v ≠ none

/-- **[GE.7.w3]** Each sweep of a connected allowed subgraph reaches
a new vertex unless the search is already complete. -/
theorem bfsFrom_cover_of_frontier (allowed : Fin Γ.g.nH → Bool)
    (frontier : ∀ (vis : VisMap Γ) a b, vis a ≠ none → vis b = none →
      ∃ h, allowed h = true ∧ vis (Γ.g.vtx h) = none ∧ vis (Γ.g.vtx (Γ.g.pair h)) ≠ none)
    (init : VisMap Γ) (a : Fin Γ.g.nV)
    (ha : init a ≠ none) (n : ℕ) :
    (∀ v, bfsFrom Γ allowed init n v ≠ none) ∨ n + 1 ≤ (visitedSet (bfsFrom Γ allowed init n)).card := by
  induction n with
  | zero =>
    right
    simp only [zero_add, Nat.one_le_iff_ne_zero, ne_eq, Finset.card_eq_zero]
    intro h0
    have : a ∈ visitedSet (bfsFrom Γ allowed init 0) := by
      show a ∈ visitedSet init
      simp only [visitedSet, mem_filter, mem_univ, true_and]; exact ha
    rw [h0] at this; simp at this
  | succ n ih =>
    set F := bfsFrom Γ allowed init n
    have hFa : F a ≠ none := by
      show bfsFrom Γ allowed init n a ≠ none
      rw [bfsFrom_mono allowed init n a ha]; exact ha
    have hsub : visitedSet F ⊆ visitedSet (bfsStep Γ allowed F) := by
      intro v hv
      simp only [visitedSet, mem_filter, mem_univ, true_and] at hv ⊢
      rw [bfsStep_mono allowed F v hv]; exact hv
    by_cases hall' : ∀ v, bfsStep Γ allowed F v ≠ none
    · exact Or.inl hall'
    · right
      simp only [not_forall, not_not] at hall'
      obtain ⟨b, hb⟩ := hall'
      have hbF : F b = none := by
        by_contra hh; rw [bfsStep_mono allowed F b hh] at hb; exact hh hb
      rcases ih with ih | ih
      · exact absurd hbF (ih b)
      obtain ⟨h, hallowed, h1, h2⟩ := frontier F a b hFa hbF
      have hnew := bfsStep_grow allowed F h hallowed h2
      have hss : visitedSet F ⊂ visitedSet (bfsStep Γ allowed F) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
        have : Γ.g.vtx h ∈ visitedSet (bfsStep Γ allowed F) := by simp [visitedSet, hnew]
        rw [← heq] at this; simp [visitedSet, h1] at this
      have := Finset.card_lt_card hss
      show n + 1 + 1 ≤ (visitedSet (bfsStep Γ allowed F)).card
      omega

/-- **[GE.7q.h18]** After `n` sweeps through all lines from a nonempty start, every vertex is
visited or at least `n + 1` are. -/
theorem bfsFrom_cover (allowed : Fin Γ.g.nH → Bool) (hall : ∀ h, allowed h = true)
    (hc : Γ.g.Connected) (init : VisMap Γ) (a : Fin Γ.g.nV)
    (ha : init a ≠ none) (n : ℕ) :
    (∀ v, bfsFrom Γ allowed init n v ≠ none) ∨ n + 1 ≤ (visitedSet (bfsFrom Γ allowed init n)).card := by
  exact bfsFrom_cover_of_frontier allowed (fun vis a b ha hb => by
    obtain ⟨h, h1, h2⟩ := exists_frontier hc vis a b ha hb
    exact ⟨h, hall h, h1, h2⟩) init a ha n

/-- **[GE.7q.h19]** In a connected graph, `nV` sweeps through all lines from a nonempty start visit
every vertex. -/
theorem bfsFrom_all (allowed : Fin Γ.g.nH → Bool) (hall : ∀ h, allowed h = true)
    (hc : Γ.g.Connected) (init : VisMap Γ) (a : Fin Γ.g.nV)
    (ha : init a ≠ none) : ∀ v, bfsFrom Γ allowed init Γ.g.nV v ≠ none := by
  rcases bfsFrom_cover allowed hall hc init a ha Γ.g.nV with h | h
  · exact h
  · have : (visitedSet (bfsFrom Γ allowed init Γ.g.nV)).card ≤ Γ.g.nV := by
      simpa using Finset.card_le_univ (visitedSet (bfsFrom Γ allowed init Γ.g.nV))
    omega

/-- **[GE.7q.h20]** A graph with a vertex has exactly one root [GE.7a']. -/
theorem root_exists (hV : 0 < Γ.g.nV) : ∃ r, ∀ v, isRoot Γ v = true ↔ v = r := by
  unfold isRoot
  split
  · next r _ => exact ⟨r, fun v => by simp⟩
  · exact ⟨⟨0, hV⟩, fun v => by simp [Fin.ext_iff]⟩

/-- **[GE.7q.h21]** The start of the search satisfies the search invariant. -/
theorem rootInit_inv : BfsInv Γ (rootInit Γ) := by
  refine ⟨fun v => ?_, fun _ => 0, fun v h hv => ?_⟩
  · unfold rootInit; split <;> simp_all
  · unfold rootInit at hv; split at hv <;> simp at hv


/-! ### Generic trees -/

section Tree
attribute [local instance 10] Classical.propDecidable
variable (Γ)

/-- **[GE.7q.h22]** The parent map of an up-half-edge function. -/
def treePar (up : Fin Γ.g.nV → Option (Fin Γ.g.nH)) (v : Fin Γ.g.nV) : Option (Fin Γ.g.nV) :=
  (up v).map fun h => Γ.g.vtx (Γ.g.pair h)

/-- **[GE.7q.h23]** The path to the root along a parent map (with `n` steps of fuel); `path` [GE.7g]
and `qTreePath` [GE.7c'''] are instances. -/
def treePath (par : Fin Γ.g.nV → Option (Fin Γ.g.nV)) : ℕ → Fin Γ.g.nV → List (Fin Γ.g.nV)
  | 0, u => [u]
  | n + 1, u => u :: match par u with
    | some p => treePath par n p
    | none => []

/-- **[GE.7q.h24]** The `k`-th ancestor along a parent map. -/
def iterPar (par : Fin Γ.g.nV → Option (Fin Γ.g.nV)) : ℕ → Fin Γ.g.nV → Option (Fin Γ.g.nV)
  | 0, u => some u
  | k + 1, u => (par u).bind (iterPar par k)

/-- **[GE.7q.h25]** A rooted spanning tree given by up half-edges: each sits at its vertex, only the
root has none, and parents have smaller rank. -/
structure IsTree (up : Fin Γ.g.nV → Option (Fin Γ.g.nH)) (r : Fin Γ.g.nV) : Prop where
  vtx_up : ∀ v h, up v = some h → Γ.g.vtx h = v
  none_iff : ∀ v, up v = none ↔ v = r
  rank : ∃ rk : Fin Γ.g.nV → ℕ, ∀ v h, up v = some h → rk (Γ.g.vtx (Γ.g.pair h)) < rk v

/-- **[GE.7q.h26]** Subtree sums of a vertex weight; `subQ` [GE.7c5] and `subLoop` [GE.7j] are
instances. -/
def treeSub (up : Fin Γ.g.nV → Option (Fin Γ.g.nH)) (w : Fin Γ.g.nV → ℤ) (v : Fin Γ.g.nV) : ℤ :=
  ∑ u, if (treePath Γ (treePar Γ up) Γ.g.nV u).contains v then w u else 0

/-- **[GE.7q.h27]** Tree-flow coefficients of a vertex weight; `qCoeff` [GE.7m] and the tree part of
`loopCoeff` [GE.7l] are instances. -/
def treeCoeff (up : Fin Γ.g.nV → Option (Fin Γ.g.nH)) (w : Fin Γ.g.nV → ℤ) (h : Fin Γ.g.nH) : ℤ :=
  if up (Γ.g.vtx h) = some h then treeSub Γ up w (Γ.g.vtx h)
  else if up (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h) then -treeSub Γ up w (Γ.g.vtx (Γ.g.pair h))
  else 0

variable {Γ}
variable {up : Fin Γ.g.nV → Option (Fin Γ.g.nH)} {r : Fin Γ.g.nV}

/-- **[GE.7q.h28]** A line is the up half-edge of at most one of its ends. -/
theorem IsTree.nocycle (hT : IsTree Γ up r) (v : Fin Γ.g.nV) (h : Fin Γ.g.nH) (hv : up v = some h) :
    up (Γ.g.vtx (Γ.g.pair h)) ≠ some (Γ.g.pair h) := by
  intro h2
  obtain ⟨rk, hrk⟩ := hT.rank
  have a := hrk v h hv
  have b := hrk _ _ h2
  rw [Γ.g.pair_invol, hT.vtx_up v h hv] at b
  omega

/-- **[GE.7q.h29]** Ancestors compose. -/
theorem iterPar_add (par : Fin Γ.g.nV → Option (Fin Γ.g.nV)) (i m : ℕ) (u : Fin Γ.g.nV) :
    iterPar Γ par (i + m) u = (iterPar Γ par i u).bind (iterPar Γ par m) := by
  induction i generalizing u with
  | zero => simp [iterPar]
  | succ i ih =>
    rw [show i + 1 + m = (i + m) + 1 by omega]
    simp only [iterPar]
    rw [Option.bind_assoc]
    congr 1; funext p; exact ih p

/-- **[GE.7q.h30]** The `(k+1)`-th ancestor is the parent of the `k`-th. -/
theorem iterPar_succ' (par : Fin Γ.g.nV → Option (Fin Γ.g.nV)) (k : ℕ) (u : Fin Γ.g.nV) :
    iterPar Γ par (k + 1) u = (iterPar Γ par k u).bind par := by
  rw [iterPar_add]; congr 1; funext p; simp [iterPar]

/-- **[GE.7q.h31]** The rank drops by at least `k` from a vertex to its `k`-th ancestor. -/
theorem IsTree.iter_rank (hT : IsTree Γ up r) :
    ∃ rk : Fin Γ.g.nV → ℕ, ∀ k u x, iterPar Γ (treePar Γ up) k u = some x → rk x + k ≤ rk u := by
  obtain ⟨rk, hrk⟩ := hT.rank
  refine ⟨rk, fun k => ?_⟩
  induction k with
  | zero => intro u x hx; simp [iterPar] at hx; subst hx; simp
  | succ k ih =>
    intro u x hx
    simp only [iterPar] at hx
    obtain ⟨p, hp, hx⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp hp
    have := ih _ _ hx
    have := hrk u h hh
    omega

/-- **[GE.7q.h32]** A vertex is the ancestor of `u` at only one generation. -/
theorem IsTree.iter_inj (hT : IsTree Γ up r) (u x : Fin Γ.g.nV) (i j : ℕ)
    (hi : iterPar Γ (treePar Γ up) i u = some x) (hj : iterPar Γ (treePar Γ up) j u = some x) : i = j := by
  obtain ⟨rk, hrk⟩ := hT.iter_rank
  wlog hij : i ≤ j generalizing i j
  · exact (this j i hj hi (by omega)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [iterPar_add, hi, Option.bind_some] at hj
  have := hrk m x x hj
  omega

/-- **[GE.7q.h33]** If the `k`-th ancestor exists, so do the earlier ones. -/
theorem iterPar_prefix (par : Fin Γ.g.nV → Option (Fin Γ.g.nV)) (u : Fin Γ.g.nV) (i k : ℕ) (hik : i ≤ k)
    (hk : iterPar Γ par k u ≠ none) : iterPar Γ par i u ≠ none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [iterPar_add] at hk
  intro h; rw [h] at hk; exact hk rfl

/-- **[GE.7q.h34]** Ancestors exist only for generations below `nV`. -/
theorem IsTree.iter_lt (hT : IsTree Γ up r) (u x : Fin Γ.g.nV) (k : ℕ)
    (hk : iterPar Γ (treePar Γ up) k u = some x) : k < Γ.g.nV := by
  let f : Fin (k + 1) → Fin Γ.g.nV := fun i => (iterPar Γ (treePar Γ up) i u).getD u
  have hf : ∀ i : Fin (k + 1), iterPar Γ (treePar Γ up) i u = some (f i) := by
    intro i
    have := iterPar_prefix (treePar Γ up) u i k (by omega) (by rw [hk]; simp)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp this
    simp [f, hy]
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hT.iter_inj u (f i) i j (hf i) (hij ▸ hf j))
  have := Fintype.card_le_of_injective f hinj
  simp at this
  omega

/-- **[GE.7q.h35]** The path with `n` steps of fuel holds exactly the ancestors up to generation
`n`. -/
theorem mem_treePath_iff (par : Fin Γ.g.nV → Option (Fin Γ.g.nV)) (n : ℕ) (u v : Fin Γ.g.nV) :
    v ∈ treePath Γ par n u ↔ ∃ k ≤ n, iterPar Γ par k u = some v := by
  induction n generalizing u with
  | zero =>
    simp only [treePath, List.mem_singleton, Nat.le_zero, exists_eq_left, iterPar]
    constructor
    · rintro rfl; rfl
    · intro h; cases h; rfl
  | succ n ih =>
    simp only [treePath, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, by omega, rfl⟩
      · split at h
        · next p hp =>
          obtain ⟨k, hk, hk'⟩ := (ih p).mp h
          exact ⟨k + 1, by omega, by simp [iterPar, hp, hk']⟩
        · simp at h
    · rintro ⟨k, hk, hk'⟩
      cases k with
      | zero => left; simp [iterPar] at hk'; exact hk'.symm
      | succ k =>
        right
        simp only [iterPar] at hk'
        obtain ⟨p, hp, hk'⟩ := Option.bind_eq_some_iff.mp hk'
        rw [hp]
        exact (ih p).mpr ⟨k, by omega, hk'⟩

/-- **[GE.7q.h36]** The ancestor relation of a tree. -/
def TreeAnc (up : Fin Γ.g.nV → Option (Fin Γ.g.nH)) (u v : Fin Γ.g.nV) : Prop :=
  ∃ k, iterPar Γ (treePar Γ up) k u = some v

/-- **[GE.7q.h37]** The path with `nV` steps of fuel holds exactly the ancestors. -/
theorem IsTree.contains_iff (hT : IsTree Γ up r) (u v : Fin Γ.g.nV) :
    (treePath Γ (treePar Γ up) Γ.g.nV u).contains v = true ↔ TreeAnc up u v := by
  rw [List.contains_iff_mem, mem_treePath_iff]
  constructor
  · rintro ⟨k, -, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, (hT.iter_lt u v k hk).le, hk⟩

/-- **[GE.7q.h38]** The root is an ancestor of every vertex. -/
theorem IsTree.anc_root (hT : IsTree Γ up r) (u : Fin Γ.g.nV) : TreeAnc up u r := by
  obtain ⟨rk, hrk⟩ := hT.rank
  induction hn : rk u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hu : u = r
    · exact ⟨0, by simp [iterPar, hu]⟩
    · obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.mp (fun e => hu ((hT.none_iff u).mp e))
      obtain ⟨k, hk⟩ := ih _ (hn ▸ hrk u h hh) _ rfl
      exact ⟨k + 1, by simp [iterPar, treePar, hh, hk]⟩

/-- **[GE.7q.h39]** `v` is an ancestor of `u` iff it is `u` or the parent of an ancestor of `u`. -/
theorem anc_step (u v : Fin Γ.g.nV) :
    TreeAnc up u v ↔ u = v ∨ ∃ c, treePar Γ up c = some v ∧ TreeAnc up u c := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero => left; simpa [iterPar] using hk
    | succ k =>
      right
      rw [iterPar_succ'] at hk
      obtain ⟨c, hc, hk⟩ := Option.bind_eq_some_iff.mp hk
      exact ⟨c, hk, k, hc⟩
  · rintro (rfl | ⟨c, hc, k, hk⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨k + 1, by rw [iterPar_succ', hk]; exact hc⟩

/-- **[GE.7q.h40]** At most one child of `v` is an ancestor of `u`. -/
theorem IsTree.child_unique (hT : IsTree Γ up r) (u v c c' : Fin Γ.g.nV)
    (hc : treePar Γ up c = some v) (hc' : treePar Γ up c' = some v) (hu : TreeAnc up u c) (hu' : TreeAnc up u c') :
    c = c' := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hu'
  have h1 : iterPar Γ (treePar Γ up) (i + 1) u = some v := by rw [iterPar_succ', hi]; exact hc
  have h2 : iterPar Γ (treePar Γ up) (j + 1) u = some v := by rw [iterPar_succ', hj]; exact hc'
  have := hT.iter_inj u v _ _ h1 h2
  have hij : i = j := by omega
  subst hij
  rw [hi] at hj; exact Option.some_injective _ hj

/-- **[GE.7q.h41]** No child of `v` is an ancestor of `v`. -/
theorem IsTree.child_ne (hT : IsTree Γ up r) (v c : Fin Γ.g.nV)
    (hc : treePar Γ up c = some v) (hu : TreeAnc up v c) : False := by
  obtain ⟨i, hi⟩ := hu
  have h1 : iterPar Γ (treePar Γ up) (i + 1) v = some v := by rw [iterPar_succ', hi]; exact hc
  have := hT.iter_inj v v (i + 1) 0 h1 rfl
  omega

/-- **[GE.7q.h42]** The number of children of `v` that are ancestors of `u`. -/
theorem IsTree.count_children (hT : IsTree Γ up r) (u v : Fin Γ.g.nV) :
    (∑ c ∈ univ.filter (fun c => treePar Γ up c = some v), if TreeAnc up u c then (1 : ℤ) else 0) =
      (if TreeAnc up u v then 1 else 0) - (if u = v then 1 else 0) := by
  classical
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left (show TreeAnc up u u from ⟨0, rfl⟩), ite_eq_left rfl, sub_self]
    apply Finset.sum_eq_zero
    intro c hc
    rw [ite_eq_right]
    intro ha
    exact hT.child_ne u c (mem_filter.mp hc).2 ha
  · rw [ite_eq_right huv, sub_zero]
    by_cases ha : TreeAnc up u v
    · rw [ite_eq_left ha]
      rcases (anc_step u v).mp ha with h | ⟨c, hc, hac⟩
      · exact absurd h huv
      rw [Finset.sum_eq_single c]
      · rw [ite_eq_left hac]
      · intro c' hc' hne
        rw [ite_eq_right]
        intro hac'
        exact hne (hT.child_unique u v c' c (mem_filter.mp hc').2 hc hac' hac)
      · intro hn; exact absurd (mem_filter.mpr ⟨mem_univ c, hc⟩) hn
    · rw [ite_eq_right ha]
      apply Finset.sum_eq_zero
      intro c hc
      rw [ite_eq_right]
      intro hac
      exact ha ((anc_step u v).mpr (Or.inr ⟨c, (mem_filter.mp hc).2, hac⟩))

/-- **[GE.7q.h43]** Subtree sums as sums over descendants. -/
theorem IsTree.tsub_eq (hT : IsTree Γ up r) (w : Fin Γ.g.nV → ℤ) (v : Fin Γ.g.nV) :
    treeSub Γ up w v = ∑ u, if TreeAnc up u v then w u else 0 := by
  classical
  unfold treeSub
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : TreeAnc up u v
  · rw [ite_eq_left ((hT.contains_iff u v).mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((hT.contains_iff u v).mp h')), ite_eq_right h]

/-- **[GE.7q.h44]** Tree-flow coefficients are antisymmetric under `pair`. -/
theorem IsTree.tc_pair (hT : IsTree Γ up r) (w : Fin Γ.g.nV → ℤ) (h : Fin Γ.g.nH) :
    treeCoeff Γ up w (Γ.g.pair h) = -treeCoeff Γ up w h := by
  unfold treeCoeff
  rw [Γ.g.pair_invol]
  by_cases h1 : up (Γ.g.vtx h) = some h
  · have h2 := hT.nocycle _ h h1
    simp only [h1, h2, ↓reduceIte]
  · by_cases h2 : up (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h)
    · simp only [h1, h2, ↓reduceIte, neg_neg]
    · simp only [h1, h2, ↓reduceIte, neg_zero]

/-- **[GE.7q.h45]** Kirchhoff's law on a tree: the tree flow out of `v` is its weight, at the root
minus the total weight. -/
theorem IsTree.tc_sum (hT : IsTree Γ up r) (w : Fin Γ.g.nV → ℤ) (v : Fin Γ.g.nV) :
    ∑ h ∈ Γ.g.halfEdgesAt v, treeCoeff Γ up w h = w v - if v = r then ∑ u, w u else 0 := by
  classical
  -- split the coefficients
  have hsplit : ∀ h ∈ Γ.g.halfEdgesAt v, treeCoeff Γ up w h =
      (if up v = some h then treeSub Γ up w v else 0) -
        (if up (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h) then
          treeSub Γ up w (Γ.g.vtx (Γ.g.pair h)) else 0) := by
    intro h hh
    have hv : Γ.g.vtx h = v := (mem_filter.mp hh).2
    unfold treeCoeff
    rw [hv]
    by_cases h1 : up v = some h
    · have h2 := hT.nocycle _ h h1
      rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, sub_zero]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_sub]
      by_cases h2 : up (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h)
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2, neg_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  -- the up half-edge
  have hA : (∑ h ∈ Γ.g.halfEdgesAt v, if up v = some h then treeSub Γ up w v else 0) =
      if v = r then 0 else treeSub Γ up w v := by
    by_cases hvr : v = r
    · rw [ite_eq_left hvr]
      apply Finset.sum_eq_zero
      intro h _
      rw [ite_eq_right]
      rw [(hT.none_iff v).mpr hvr]; simp
    · rw [ite_eq_right hvr]
      obtain ⟨h0, hh0⟩ := Option.ne_none_iff_exists'.mp (fun e => hvr ((hT.none_iff v).mp e))
      rw [Finset.sum_eq_single h0]
      · rw [ite_eq_left hh0]
      · intro b _ hb; rw [ite_eq_right]; rw [hh0]; intro e; exact hb (Option.some_injective _ e).symm
      · intro hn
        exact absurd (mem_filter.mpr ⟨mem_univ h0, hT.vtx_up v h0 hh0⟩) hn
  -- the children
  have hB : (∑ h ∈ Γ.g.halfEdgesAt v, if up (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h) then
      treeSub Γ up w (Γ.g.vtx (Γ.g.pair h)) else 0) =
      ∑ c ∈ univ.filter (fun c => treePar Γ up c = some v), treeSub Γ up w c := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun h _ => Γ.g.vtx (Γ.g.pair h))
    · intro h hh
      simp only [mem_filter, FGraph.halfEdgesAt, mem_univ, true_and] at hh
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simp [treePar, hh.2, Γ.g.pair_invol, hh.1]
    · intro a ha b hb hab
      simp only [mem_filter, FGraph.halfEdgesAt, mem_univ, true_and] at ha hb
      have := ha.2; rw [hab, hb.2] at this
      have := Option.some_injective _ this
      rw [← Γ.g.pair_invol a, ← Γ.g.pair_invol b, this]
    · intro c hc
      have hc' := (mem_filter.mp hc).2
      unfold treePar at hc'
      obtain ⟨e, he, hev⟩ := Option.map_eq_some_iff.mp hc'
      refine ⟨Γ.g.pair e, ?_, ?_⟩
      · simp only [mem_filter, FGraph.halfEdgesAt, mem_univ, true_and, Γ.g.pair_invol]
        refine ⟨hev, ?_⟩
        rw [hT.vtx_up c e he]; exact he
      · rw [Γ.g.pair_invol, hT.vtx_up c e he]
    · intro h _; rfl
  rw [hA, hB]
  -- children sums
  have hC : (∑ c ∈ univ.filter (fun c => treePar Γ up c = some v), treeSub Γ up w c) =
      treeSub Γ up w v - w v := by
    simp_rw [hT.tsub_eq]
    rw [Finset.sum_comm]
    have : ∀ u, (∑ c ∈ univ.filter (fun c => treePar Γ up c = some v), if TreeAnc up u c then w u else 0) =
        w u * ((if TreeAnc up u v then 1 else 0) - (if u = v then 1 else 0)) := by
      intro u
      rw [← hT.count_children u v, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; split_ifs <;> simp
    simp_rw [this, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro u _; split_ifs <;> simp
    · simp
  rw [hC]
  by_cases hvr : v = r
  · rw [ite_eq_left hvr, ite_eq_left hvr, hT.tsub_eq, hvr]
    simp only [hT.anc_root, ite_true]
    ring
  · rw [ite_eq_right hvr, ite_eq_right hvr]; ring

end Tree


/-! ### The canonical trees -/

/-- **[GE.7q.h46]** A complete search satisfying the invariant is a spanning tree. -/
theorem isTree_of_inv (F : VisMap Γ) (hI : BfsInv Γ F)
    (hall : ∀ v, F v ≠ none) (r : Fin Γ.g.nV) (hr : ∀ v, isRoot Γ v = true ↔ v = r) :
    IsTree Γ (fun v => (F v).bind id) r := by
  obtain ⟨hroot, rk, hrk⟩ := hI
  have hsome : ∀ v h, (F v).bind id = some h ↔ F v = some (some h) := by
    intro v h
    constructor
    · intro e
      obtain ⟨x, hx, hxh⟩ := Option.bind_eq_some_iff.mp e
      simp only [id] at hxh; rw [hx, hxh]
    · intro e; rw [e]; rfl
  refine ⟨fun v h hv => (hrk v h ((hsome v h).mp hv)).1, fun v => ?_, rk, fun v h hv =>
    (hrk v h ((hsome v h).mp hv)).2.2⟩
  rw [← hr v, ← hroot v]
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp (hall v)
  rw [hx]
  cases x <;> simp

/-- **[GE.7q.h47]** Connectivity suffices for the spanning-tree search. -/
theorem up_isTree_of_connected (connected : Γ.g.Connected) (r : Fin Γ.g.nV) (hr : ∀ v, isRoot Γ v = true ↔ v = r) :
    IsTree Γ (up Γ) r := by
  have h1 : BfsInv Γ (bfsSeed Γ) := by
    unfold bfsSeed quarkSeed
    split <;> repeat' apply bfsFrom_inv
    all_goals exact rootInit_inv
  have hr1 : bfsSeed Γ r ≠ none := by
    have hroot : rootInit Γ r ≠ none := by simp [rootInit, (hr r).mpr rfl]
    unfold bfsSeed
    split
    · rw [bfsFrom_mono _ _ _ r (by rw [bfsFrom_mono _ _ _ r hroot]; exact hroot),
        bfsFrom_mono _ _ _ r hroot]
      exact hroot
    · have hq : quarkSeed Γ r ≠ none := by
        unfold quarkSeed
        rw [bfsFrom_mono _ _ _ r (by rw [bfsFrom_mono _ _ _ r hroot]; exact hroot),
          bfsFrom_mono _ _ _ r hroot]
        exact hroot
      rwa [bfsFrom_mono _ _ _ r hq]
  exact isTree_of_inv _ (bfsFrom_inv _ _ h1 Γ.g.nV)
    (bfsFrom_all _ (fun _ => rfl) connected _ r hr1) r hr

/-- **[GE.7q.h47]** The spanning-tree search [GE.7b''] gives a spanning tree. -/
theorem up_isTree (hwf : Γ.g.WellFormed) (r : Fin Γ.g.nV) (hr : ∀ v, isRoot Γ v = true ↔ v = r) :
    IsTree Γ (up Γ) r :=
  up_isTree_of_connected (Γ := Γ) hwf.connected r hr

/-- **[GE.7q.h48]** Connectivity suffices for the unrestricted source search. -/
theorem qUp_isTree_of_connected (connected : Γ.g.Connected) (r : Fin Γ.g.nV) (hr : ∀ v, isRoot Γ v = true ↔ v = r) :
    IsTree Γ (qUp Γ ∅) r := by
  have hr1 : rootInit Γ r ≠ none := by simp [rootInit, (hr r).mpr rfl]
  exact isTree_of_inv _ (bfsFrom_inv _ _ rootInit_inv Γ.g.nV)
    (bfsFrom_all _ (fun _ => by simp) connected _ r hr1) r hr

/-- **[GE.7q.h48]** With nothing avoided, the `q` search [GE.7c'] gives a spanning tree. -/
theorem qUp_isTree (hwf : Γ.g.WellFormed) (r : Fin Γ.g.nV) (hr : ∀ v, isRoot Γ v = true ↔ v = r) :
    IsTree Γ (qUp Γ ∅) r :=
  qUp_isTree_of_connected (Γ := Γ) hwf.connected r hr

/-- **[GE.7q.h49]** `qTreePath` [GE.7c'''] is the generic tree path of the `q` search. -/
theorem qTreePath_eq (S : Finset (Fin Γ.g.nV)) (n : ℕ) (u : Fin Γ.g.nV) :
    qTreePath Γ S n u = treePath Γ (treePar Γ (qUp Γ S)) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [qTreePath, treePath]
    congr 1
    show (match qParent Γ S u with | some p => qTreePath Γ S n p | none => []) =
      (match treePar Γ (qUp Γ S) u with | some p => treePath Γ (treePar Γ (qUp Γ S)) n p | none => [])
    rw [show qParent Γ S u = treePar Γ (qUp Γ S) u from rfl]
    split <;> simp [ih]

/-- **[GE.7q.h50]** `path` [GE.7g] is the generic tree path of the spanning-tree search. -/
theorem path_eq (n : ℕ) (u : Fin Γ.g.nV) : path Γ n u = treePath Γ (treePar Γ (up Γ)) n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [path, treePath]
    congr 1
    show (match parent Γ u with | some p => path Γ n p | none => []) =
      (match treePar Γ (up Γ) u with | some p => treePath Γ (treePar Γ (up Γ)) n p | none => [])
    rw [show parent Γ u = treePar Γ (up Γ) u from rfl]
    split <;> simp [ih]

/-- **[GE.7q.h51]** `qCoeff` [GE.7m] is the tree flow of the `q` sources. -/
theorem qCoeff_eq (S : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) :
    qCoeff S h = treeCoeff Γ (qUp Γ S) (qSource Γ) h := by
  have : ∀ v, subQ Γ S v = treeSub Γ (qUp Γ S) (qSource Γ) v := by
    intro v; simp only [subQ, treeSub, inQSubtree, qTreePath_eq]
  simp only [qCoeff, treeCoeff, this]

/-- **[GE.7q.h52]** The weight whose tree flow gives the tree part of the loop coefficients: minus
the chord momenta leaving a vertex. -/
def chordSrc (hlen : (chords Γ).length = Γ.g.loops) (j : Fin Γ.g.loops) (u : Fin Γ.g.nV) : ℤ :=
  -∑ h ∈ Γ.g.halfEdgesAt u, chordCoeff hlen h j

/-- **[GE.7q.h53]** Lying on the tree is a property of the line. -/
theorem isTree_pair (h : Fin Γ.g.nH) : isTree Γ (Γ.g.pair h) = isTree Γ h := by
  simp only [isTree, Γ.g.pair_invol, Bool.or_comm]

/-- **[GE.7q.h54]** A chord is the smaller half-edge of a line off the tree. -/
theorem chords_spec (h : Fin Γ.g.nH) (hh : h ∈ chords Γ) :
    h < Γ.g.pair h ∧ isTree Γ h = false := by
  simp only [chords, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hh
  exact ⟨hh.2.1, hh.2.2⟩

/-- **[GE.7q.h55]** Chord coefficients vanish on the tree. -/
theorem chordCoeff_tree (hlen : (chords Γ).length = Γ.g.loops) (h : Fin Γ.g.nH)
    (ht : isTree Γ h = true) (j : Fin Γ.g.loops) : chordCoeff hlen h j = 0 := by
  unfold chordCoeff
  have hm := List.get_mem (chords Γ) ⟨j, by rw [hlen]; exact j.isLt⟩
  rw [ite_eq_right, ite_eq_right]
  · intro e; rw [e] at hm; have := (chords_spec _ hm).2; rw [isTree_pair, ht] at this; cases this
  · intro e; rw [e] at hm; have := (chords_spec _ hm).2; rw [ht] at this; cases this

/-- **[GE.7q.h56]** Chord antisymmetry only needs distinct ends. -/
theorem chordCoeff_pair_of_pair (noExt : ∀ h, Γ.g.pair h ≠ h) (hlen : (chords Γ).length = Γ.g.loops)
    (h : Fin Γ.g.nH) (j : Fin Γ.g.loops) : chordCoeff hlen (Γ.g.pair h) j = -chordCoeff hlen h j := by
  unfold chordCoeff
  rw [Γ.g.pair_invol]
  have hne := noExt h
  generalize (chords Γ).get ⟨j, by rw [hlen]; exact j.isLt⟩ = c
  by_cases h1 : c = h
  · subst h1
    have : c ≠ Γ.g.pair c := fun e => hne e.symm
    simp [this]
  · by_cases h2 : c = Γ.g.pair h
    · simp [h2, hne]
    · simp [h1, h2]

/-- **[GE.7q.h56]** Chord coefficients are antisymmetric under `pair`. -/
theorem chordCoeff_pair (hwf : Γ.g.WellFormed) (hlen : (chords Γ).length = Γ.g.loops)
    (h : Fin Γ.g.nH) (j : Fin Γ.g.loops) : chordCoeff hlen (Γ.g.pair h) j = -chordCoeff hlen h j :=
  chordCoeff_pair_of_pair (Γ := Γ) hwf.no_external hlen h j

/-- **[GE.7q.h57]** The loop coefficients are the tree flow of the chord sources plus the chord
coefficients. -/
theorem loopCoeff_eq (hlen : (chords Γ).length = Γ.g.loops) (h : Fin Γ.g.nH) (j : Fin Γ.g.loops) :
    loopCoeff hlen h j = treeCoeff Γ (up Γ) (chordSrc hlen j) h + chordCoeff hlen h j := by
  have hsub : ∀ v, subLoop hlen v j = treeSub Γ (up Γ) (chordSrc hlen j) v := by
    intro v; simp only [subLoop, treeSub, inSubtree, path_eq, chordSrc]
  unfold loopCoeff treeCoeff
  by_cases h1 : up Γ (Γ.g.vtx h) = some h
  · have ht : isTree Γ h = true := by simp [isTree, h1]
    simp only [h1, ↓reduceIte, hsub, chordCoeff_tree hlen h ht j, add_zero]
  · by_cases h2 : up Γ (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h)
    · have ht : isTree Γ h = true := by simp [isTree, h2]
      simp only [h1, h2, ↓reduceIte, hsub, chordCoeff_tree hlen h ht j, add_zero, Pi.neg_apply]
    · simp only [h1, h2, ↓reduceIte, zero_add]

/-- **[GE.7q.h58]** A function antisymmetric under `pair` sums to `0`. -/
theorem sum_pair_antisymm (f : Fin Γ.g.nH → ℤ) (hf : ∀ h, f (Γ.g.pair h) = -f h) :
    ∑ h, f h = 0 := by
  have hinv : Function.Involutive Γ.g.pair := Γ.g.pair_invol
  have := Equiv.sum_comp (Function.Involutive.toPerm _ hinv) f
  simp only [Function.Involutive.coe_toPerm, hf, Finset.sum_neg_distrib] at this
  omega

/-- **[GE.7q.h59]** Summing over the half-edges at every vertex sums over all half-edges. -/
theorem sum_halfEdgesAt (f : Fin Γ.g.nH → ℤ) : ∑ u, ∑ h ∈ Γ.g.halfEdgesAt u, f h = ∑ h, f h :=
  sum_fiberwise univ Γ.g.vtx f


/-! ### Counting the chords -/

/-- **[GE.7q.h60]** Count representatives when pairing has no fixed points. -/
theorem card_lt_pair_of_pair (noExt : ∀ h, Γ.g.pair h ≠ h) :
    (univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h).card * 2 = Γ.g.nH := by
  set A := univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h
  set B := univ.filter fun h : Fin Γ.g.nH => Γ.g.pair h < h
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun h _ => Γ.g.pair h)
    · intro h hh
      simp only [A, B, mem_filter, mem_univ, true_and] at hh ⊢
      rwa [Γ.g.pair_invol]
    · intro a _ b _ e
      rw [← Γ.g.pair_invol a, e, Γ.g.pair_invol]
    · intro b hb
      refine ⟨Γ.g.pair b, ?_, Γ.g.pair_invol b⟩
      simp only [A, B, mem_filter, mem_univ, true_and] at hb ⊢
      rwa [Γ.g.pair_invol]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro h _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hunion : A ∪ B = univ := by
    ext h
    simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (fun e => noExt h e.symm)
  have := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_univ, Fintype.card_fin] at this
  omega

/-- **[GE.7q.h60]** Each line has exactly one smaller half-edge, so there are `nH/2` of them. -/
theorem card_lt_pair (hwf : Γ.g.WellFormed) :
    (univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h).card * 2 = Γ.g.nH :=
  card_lt_pair_of_pair (Γ := Γ) hwf.no_external

/-- **[GE.7q.h61]** Count tree edges with distinct ends. -/
theorem card_tree_of_pair (noExt : ∀ h, Γ.g.pair h ≠ h) (r : Fin Γ.g.nV) (hT : IsTree Γ (up Γ) r) :
    (univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ isTree Γ h = true).card = Γ.g.nV - 1 := by
  have hnr : (univ.filter fun v : Fin Γ.g.nV => v ≠ r).card = Γ.g.nV - 1 := by
    rw [Finset.filter_ne' univ r, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [← hnr]
  have htree : ∀ h, isTree Γ h = true ↔
      (up Γ (Γ.g.vtx h) = some h ∨ up Γ (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h)) := by
    intro h; simp [isTree]
  apply Finset.card_bij (fun h _ =>
    if up Γ (Γ.g.vtx h) = some h then Γ.g.vtx h else Γ.g.vtx (Γ.g.pair h))
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    obtain ⟨-, ht⟩ := hh
    rw [htree] at ht
    split_ifs with h1
    · intro e; have := (hT.none_iff _).mpr e; rw [h1] at this; cases this
    · rcases ht with ht | ht
      · exact absurd ht h1
      · intro e; have := (hT.none_iff _).mpr e; rw [ht] at this; cases this
  · intro a ha b hb e
    simp only [mem_filter, mem_univ, true_and, htree] at ha hb
    by_cases ua : up Γ (Γ.g.vtx a) = some a <;> by_cases ub : up Γ (Γ.g.vtx b) = some b <;>
      simp only [ua, ub, ↓reduceIte] at e
    · rw [e, ub] at ua; exact (Option.some_injective _ ua).symm
    · have hb2 := hb.2.resolve_left ub
      rw [e, hb2] at ua
      have hab : Γ.g.pair b = a := Option.some_injective _ ua
      have := ha.1; have := hb.1
      rw [← hab, Γ.g.pair_invol] at *
      omega
    · have ha2 := ha.2.resolve_left ua
      rw [← e, ha2] at ub
      have hab : Γ.g.pair a = b := Option.some_injective _ ub
      have := ha.1; have := hb.1
      rw [← hab, Γ.g.pair_invol] at *
      omega
    · have ha2 := ha.2.resolve_left ua
      have hb2 := hb.2.resolve_left ub
      rw [e, hb2] at ha2
      have := Option.some_injective _ ha2
      rw [← Γ.g.pair_invol a, ← this, Γ.g.pair_invol]
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (fun x => hv ((hT.none_iff v).mp x))
    have hve := hT.vtx_up v e he
    rcases lt_or_gt_of_ne (fun x => noExt e x.symm) with hlt | hlt
    · refine ⟨e, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, htree]
        exact ⟨hlt, Or.inl (by rw [hve]; exact he)⟩
      · simp only [hve, he, ↓reduceIte]
    · refine ⟨Γ.g.pair e, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, htree, Γ.g.pair_invol]
        exact ⟨hlt, Or.inr (by rw [hve]; exact he)⟩
      · have := hT.nocycle v e he
        simp only [this, ↓reduceIte, Γ.g.pair_invol, hve]

/-- **[GE.7q.h61]** The tree has `nV − 1` lines. -/
theorem card_tree (hwf : Γ.g.WellFormed) (r : Fin Γ.g.nV) (hT : IsTree Γ (up Γ) r) :
    (univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ isTree Γ h = true).card = Γ.g.nV - 1 :=
  card_tree_of_pair (Γ := Γ) hwf.no_external r hT

/-- **[GE.7q.h62]** Count chords without a vertex signature assumption. -/
theorem chords_length_of_pair (noExt : ∀ h, Γ.g.pair h ≠ h) (hV : 0 < Γ.g.nV) (r : Fin Γ.g.nV)
    (hT : IsTree Γ (up Γ) r) : (chords Γ).length = Γ.g.loops := by
  have hc : (chords Γ).length =
      (univ.filter fun h : Fin Γ.g.nH => (decide (h < Γ.g.pair h) && !isTree Γ h) = true).card := by
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h) (fun h => isTree Γ h = true)
  rw [Finset.filter_filter, Finset.filter_filter, card_tree_of_pair (Γ := Γ) noExt r hT] at hsplit
  have h2 := card_lt_pair_of_pair (Γ := Γ) noExt
  have heq : (univ.filter fun h : Fin Γ.g.nH => (decide (h < Γ.g.pair h) && !isTree Γ h) = true) =
      univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ ¬isTree Γ h = true := by
    apply Finset.filter_congr; intro h _; simp
  rw [hc, heq]
  unfold FGraph.loops
  omega

/-- **[GE.7q.h62]** There are `nH/2 + 1 − nV = loops` chords. -/
theorem chords_length (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (r : Fin Γ.g.nV)
    (hT : IsTree Γ (up Γ) r) : (chords Γ).length = Γ.g.loops :=
  chords_length_of_pair (Γ := Γ) hwf.no_external hV r hT

/-! ### The checks -/

/-- **[GE.7q.h63]** Connectivity and distinct line ends suffice for the routing checks. -/
theorem checks_empty_of_incidence (connected : Γ.g.Connected)
    (noExt : ∀ h, Γ.g.pair h ≠ h) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hlen : (chords Γ).length = Γ.g.loops) : Checks ∅ hlen := by
  obtain ⟨r, hr⟩ := root_exists (Γ := Γ) hV
  have hT := up_isTree_of_connected (Γ := Γ) connected r hr
  have hQ := qUp_isTree_of_connected (Γ := Γ) connected r hr
  have hsrc : ∀ j, ∑ u, chordSrc hlen j u = 0 := by
    intro j
    simp only [chordSrc, Finset.sum_neg_distrib, sum_halfEdgesAt, neg_eq_zero]
    exact sum_pair_antisymm _ (fun h => chordCoeff_pair_of_pair (Γ := Γ) noExt hlen h j)
  refine ⟨fun h => ?_, fun h => ?_, fun v => ?_, fun v => ?_, fun j => ?_⟩
  · funext j
    rw [Pi.neg_apply, loopCoeff_eq, loopCoeff_eq, hT.tc_pair, chordCoeff_pair_of_pair (Γ := Γ) noExt]
    ring
  · rw [qCoeff_eq, qCoeff_eq, hQ.tc_pair]
  · funext j
    rw [Finset.sum_apply]
    simp only [loopCoeff_eq]
    rw [Finset.sum_add_distrib, hT.tc_sum, hsrc j, Pi.zero_apply]
    simp only [chordSrc, ite_self, sub_zero]
    ring
  · simp only [qCoeff_eq]
    rw [hQ.tc_sum, hq]
    simp
  · funext k
    rw [loopCoeff_eq]
    have hm := List.get_mem (chords Γ) ⟨j, by rw [hlen]; exact j.isLt⟩
    have hspec := chords_spec _ hm
    have htc : treeCoeff Γ (up Γ) (chordSrc hlen k) (coord hlen j) = 0 := by
      unfold treeCoeff coord
      have ht := hspec.2
      simp only [isTree, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at ht
      rw [ite_eq_right ht.1, ite_eq_right ht.2]
    rw [htc, zero_add]
    unfold chordCoeff coord
    have hnd : (chords Γ).Nodup := (List.nodup_finRange _).filter _
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [ite_eq_right, ite_eq_right, Pi.single_apply, ite_eq_right hkj]
      · intro e
        have hm' := List.get_mem (chords Γ) ⟨k, by rw [hlen]; exact k.isLt⟩
        rw [e] at hm'
        have := (chords_spec _ hm').1
        rw [Γ.g.pair_invol] at this
        have := hspec.1
        exact absurd (lt_trans this ‹_›) (lt_irrefl _)
      · intro e
        exact hkj (Fin.ext (by simpa using (hnd.get_inj_iff).mp e))

/-- **[GE.7q.h63]** The canonical candidate passes its checks [GE.7o] with nothing avoided. -/
theorem checks_empty (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV) (hq : ∑ v, qSource Γ v = 0)
    (hlen : (chords Γ).length = Γ.g.loops) : Checks ∅ hlen :=
  checks_empty_of_incidence (Γ := Γ) hwf.connected hwf.no_external hV hq hlen

end Canon

/-- **[GE.7q] Existence of the canonical routing.** For a well-formed cut graph with at least one
vertex and total `q` source [GE.5] `0` (every DIS and PDF cut graph), the spanning-tree routing
passes its checks: the search with `nV` sweeps reaches every vertex (connectedness); the chords
number `nH/2 − (nV − 1) = loops`; conservation at a non-root vertex holds because the up flow is
the subtree sum, and at the root because the total source is `0`. -/
theorem canonicalRouting_isSome (Γ : CutGraph nf) (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV)
    (hq : ∑ v, qSource Γ v = 0) : (canonicalRouting Γ).isSome = true := by
  obtain ⟨r, hr⟩ := Canon.root_exists (Γ := Γ) hV
  have hlen := Canon.chords_length hwf hV r (Canon.up_isTree hwf r hr)
  unfold canonicalRouting canonicalRoutingAvoiding
  rw [dite_eq_left hlen, dite_eq_left (Canon.checks_empty hwf hV hq hlen)]
  rfl

/-- **[GE.7r] `q` avoids a vertex set:** no half-edge at a vertex of `S` carries a multiple of
`q`. For `S` a collinear subgraph `A(R)` this makes every `A → H` inflow a combination of loop
variables only, so the approximator's collinear substitution in `H` projects the whole inflow
(Agent I, Q-I6). For concrete graphs it is decidable ([GE.23]). -/
def MomentumRouting.QAvoids {Γ : CutGraph nf} (R : MomentumRouting Γ) (S : Finset (Fin Γ.g.nV)) :
    Prop :=
  ∀ h, Γ.g.vtx h ∈ S → R.qCoeff h = 0

instance {Γ : CutGraph nf} (R : MomentumRouting Γ) (S : Finset (Fin Γ.g.nV)) :
    Decidable (R.QAvoids S) := by
  unfold MomentumRouting.QAvoids; infer_instance

namespace Canon

variable {Γ : CutGraph nf}

/-- **[GE.7r]** A search sweep only records allowed half-edges, at their own vertex. -/
theorem bfsStep_spec (allowed : Fin Γ.g.nH → Bool) (vis : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH)))
    (v : Fin Γ.g.nV) (h : Fin Γ.g.nH) (hv : bfsStep Γ allowed vis v = some (some h)) :
    vis v = some (some h) ∨ (allowed h = true ∧ Γ.g.vtx h = v) := by
  unfold bfsStep at hv
  suffices H : ∀ (l : List (Fin Γ.g.nH)) (vis : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))),
      (l.foldl (fun vis h =>
        if allowed h then
          match vis (Γ.g.vtx h), vis (Γ.g.vtx (Γ.g.pair h)) with
          | none, some _ => Function.update vis (Γ.g.vtx h) (some (some h))
          | _, _ => vis
        else vis) vis) v = some (some h) →
      vis v = some (some h) ∨ (allowed h = true ∧ Γ.g.vtx h = v) from H _ vis hv
  intro l
  induction l with
  | nil => intro vis hv; exact Or.inl hv
  | cons e es ih =>
    intro vis hv
    rw [List.foldl_cons] at hv
    rcases ih _ hv with h1 | h1
    · by_cases ha : allowed e = true
      · simp only [ha, if_true] at h1
        split at h1
        · by_cases hve : Γ.g.vtx e = v
          · subst hve
            rw [Function.update_self] at h1
            right; cases h1; exact ⟨ha, rfl⟩
          · rw [Function.update_of_ne (Ne.symm hve)] at h1; exact Or.inl h1
        · exact Or.inl h1
      · simp only [ha, Bool.false_eq_true, if_false] at h1; exact Or.inl h1
    · exact Or.inr h1

/-- **[GE.7r']** The same for `n` sweeps. -/
theorem bfsFrom_spec (allowed : Fin Γ.g.nH → Bool)
    (init : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH))) (n : ℕ) (v : Fin Γ.g.nV) (h : Fin Γ.g.nH)
    (hv : bfsFrom Γ allowed init n v = some (some h)) :
    init v = some (some h) ∨ (allowed h = true ∧ Γ.g.vtx h = v) := by
  induction n generalizing v with
  | zero => exact Or.inl hv
  | succ n ih =>
    rcases bfsStep_spec allowed _ v h hv with h1 | h1
    · exact ih v h1
    · exact Or.inr h1

/-- **[GE.7r'']** Every up half-edge of the `q` search tree has no end in `S`. -/
theorem qUp_avoids (S : Finset (Fin Γ.g.nV)) (v : Fin Γ.g.nV) (h : Fin Γ.g.nH)
    (hv : qUp Γ S v = some h) : Γ.g.vtx h ∉ S ∧ Γ.g.vtx (Γ.g.pair h) ∉ S := by
  unfold qUp at hv
  obtain ⟨x, hx, hxh⟩ := Option.bind_eq_some_iff.mp hv
  simp only [id] at hxh
  subst hxh
  rcases bfsFrom_spec _ _ _ v _ hx with h1 | h1
  · unfold rootInit at h1; split at h1 <;> simp at h1
  · simpa using h1.1

end Canon

/-- **[GE.7s] The routing avoiding `S` keeps `q` off `S`** (interface Q-I6): whenever
[GE.7p'] exists, it carries no `q` on any half-edge at a vertex of `S`. With `S = A(R)` this is
the hypothesis `QAvoids (A R)` of Agent I's [RG.11.7]. -/
theorem canonicalRoutingAvoiding_qAvoids (Γ : CutGraph nf) (S : Finset (Fin Γ.g.nV)) :
    ∀ R ∈ canonicalRoutingAvoiding Γ S, R.QAvoids S := by
  intro R hR h hS
  unfold canonicalRoutingAvoiding at hR
  split at hR
  · split at hR
    · simp only [Option.mem_def, Option.some.injEq] at hR
      subst hR
      show Canon.qCoeff S h = 0
      unfold Canon.qCoeff
      split
      · rename_i hc
        exact absurd hS (Canon.qUp_avoids S _ h hc).1
      · split
        · rename_i _ hc
          have := (Canon.qUp_avoids S _ _ hc).2
          rw [Γ.g.pair_invol] at this
          exact absurd hS this
        · rfl
    · simp at hR
  · simp at hR

/-- **[GE.7r4] `QAvoids` is antitone in the avoided set.** -/
theorem MomentumRouting.QAvoids.mono {Γ : CutGraph nf} {R : MomentumRouting Γ}
    {S S' : Finset (Fin Γ.g.nV)} (h : R.QAvoids S) (hS : S' ⊆ S) : R.QAvoids S' :=
  fun e he => h e (hS he)

/-- **[GE.7t] Rerouting `q` off the collinear subgraphs** (interface Q-I6). For a DIS cut graph
with `gPower ≤ 2`, any routing `R₀` gives one whose `q` avoids `⋃_R A(R)` [RG.D8]: keep the loop
coefficients and coordinates of `R₀`, and let `q` flow along the photon–photon path of [RG.D14]
(the unit flow of [RG.D15], from the photon vertex left of the cut to the one right of it). -/
theorem MomentumRouting.exists_qAvoids_regionUnion {Γ : CutGraph nf} (hD : Γ.IsDISBase)
    (hk : Γ.g.gPower ≤ 2) (R₀ : MomentumRouting Γ) :
    ∃ R : MomentumRouting Γ, R.QAvoids Γ.regionUnion := by
  obtain ⟨g₁, g₂, v₀, w₀, hvw₀, hv₀, hw₀, hsv, hsw, huniq⟩ := hD.currents
  obtain ⟨f, hf1, hf2, hf3⟩ := CutGraph.exists_walk_flow (hD.photon_path_avoids hk hv₀ hw₀)
  have hcons : ∀ x, ∑ e ∈ Γ.g.halfEdgesAt x, f e = qSource Γ x := by
    intro x
    rw [hf2 x]
    unfold qSource
    by_cases hx : x = v₀
    · subst hx; rw [hv₀]; simp [hsv, hvw₀]
    · by_cases hx' : x = w₀
      · subst hx'; rw [hw₀]; simp [hsw, hx]
      · have hp : (Γ.g.kind x).photonFlavor = none := by
          cases hpx : (Γ.g.kind x).photonFlavor with
          | none => rfl
          | some g => rcases huniq x g hpx with h | h <;> contradiction
        rw [hp]; simp [hx, hx']
  refine ⟨{ R₀ with qCoeff := f, pair_q := hf1, cons_q := hcons }, fun e he => ?_⟩
  by_contra hne
  have := hf3 e hne
  simp only [decide_eq_true_eq] at this
  exact this he

/-- **[GE.7.w1]** Orient a cut Wilson-line coordinate from left to right,
reversing its loop-coefficient column when necessary. -/
def MomentumRouting.orientWilson {Γ : CutGraph nf} (R : MomentumRouting Γ) : MomentumRouting Γ := by
  let reverse := fun j => Canon.cutWilson Γ (R.coord j) && !Γ.side (Γ.g.vtx (R.coord j))
  let sign : Fin Γ.g.loops → ℤ := fun j => if reverse j then -1 else 1
  refine { R with
    loopCoeff := fun h j => R.loopCoeff h j * sign j
    coord := fun j => if reverse j then Γ.g.pair (R.coord j) else R.coord j
    pair_loop := ?_, cons_loop := ?_, coord_loop := ?_ }
  · intro h
    funext j
    rw [R.pair_loop]
    simp
  · intro v
    funext j
    simp only [Finset.sum_apply, Pi.zero_apply, ← Finset.sum_mul]
    have hv := congrFun (R.cons_loop v) j
    simp only [Finset.sum_apply, Pi.zero_apply] at hv
    rw [hv, zero_mul]
  · intro j
    funext k
    change R.loopCoeff (if reverse j then Γ.g.pair (R.coord j) else R.coord j) k * sign k =
      (Pi.single j (1 : ℤ) : Fin Γ.g.loops → ℤ) k
    by_cases h : reverse j = true <;> by_cases e : k = j <;>
      simp [h, R.pair_loop, R.coord_loop, sign, Pi.single_apply, e]

/-- **[GE.7.w2]** DIS has no cut Wilson line by the cut-species condition. -/
theorem Canon.hasCutWilson_eq_false_of_isDIS {Γ : CutGraph nf} (hD : Γ.IsDISBase) :
    Canon.hasCutWilson Γ = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨e, -, he⟩ := List.any_eq_true.mp h
  obtain ⟨hcut, hfield⟩ := (Canon.cutWilson_iff Γ e).mp he
  simpa [hfield, CutGraph.cutSpeciesOK] using hD.cut_ok e hcut

/-- **[GE.7] The routing used by the graph values** (amended interface Q-I6, project lead
2026-12-04: `q`'s path avoids `⋃_R A(R)`, so `Γ` and every `C_RΓ` share one routing).
For a graph with a cut Wilson line, use the canonical routing with those coordinates oriented
left to right (B35/B39). Otherwise use the canonical routing with `q`'s path searched off `⋃_R A(R)` ([GE.7p'] with `S = regionUnion`
[RG.D8]) when it applies; else any routing whose `q` avoids `⋃_R A(R)` (classical choice); else
the canonical routing [GE.7p]; else any routing; else `none`. For DIS graphs with `gPower ≤ 2`
the third and fourth branches never occur ([GE.7u]). (That the canonical routing [GE.7p] passes
its checks is [GE.7q].) (Old: [GE.7p], else any routing, else `none`.) -/
noncomputable def routing (Γ : CutGraph nf) : Option (MomentumRouting Γ) :=
  if Canon.hasCutWilson Γ then
    (canonicalRouting Γ).map MomentumRouting.orientWilson
  else
    match canonicalRoutingAvoiding Γ Γ.regionUnion with
    | some R => some R
    | none =>
      open Classical in
      if h : ∃ R : MomentumRouting Γ, R.QAvoids Γ.regionUnion then some h.choose
      else match canonicalRouting Γ with
        | some R => some R
        | none => if h : Nonempty (MomentumRouting Γ) then some h.some else none

/-- **[GE.7u] Q-I6: `q` avoids every collinear subgraph.** For a DIS cut graph with `gPower ≤ 2`,
the routing [GE.7] carries no `q` on any half-edge at a vertex of `⋃_R A(R)` [RG.D8]. -/
theorem routing_qAvoids_regionUnion_base {Γ : CutGraph nf} (hD : Γ.IsDISBase) (hk : Γ.g.gPower ≤ 2) :
    ∀ Rt ∈ routing Γ, Rt.QAvoids Γ.regionUnion := by
  intro Rt hRt
  unfold routing at hRt
  rw [ite_eq_right (by simp [Canon.hasCutWilson_eq_false_of_isDIS hD])] at hRt
  split at hRt
  · rename_i R' hR
    cases hRt
    exact canonicalRoutingAvoiding_qAvoids Γ _ Rt hR
  · split at hRt
    · rename_i h
      cases hRt
      exact h.choose_spec
    · rename_i h
      exact (h (MomentumRouting.exists_qAvoids_regionUnion hD hk Rt)).elim

/-- **[GE.7u]** `routing_qAvoids_regionUnion_base` for a DIS cut graph [G.20]. -/
theorem routing_qAvoids_regionUnion {Γ : CutGraph nf} (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 2) :
    ∀ Rt ∈ routing Γ, Rt.QAvoids Γ.regionUnion :=
  routing_qAvoids_regionUnion_base hD.toIsDISBase hk

/-- **[GE.7v] Q-I6 for every region** (decision Q-I6, project lead 2026-12-04, amended): for every
graph in `disGraphs nf k` with `k ≤ 2` and every region `R`, the routing [GE.7] satisfies
`QAvoids (A R)`, the hypothesis of Agent I's [RG.11.7]. -/
theorem routing_qAvoids {nf k : ℕ} (hk : k ≤ 2) {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf k) :
    ∀ Rt ∈ routing Γ, ∀ R : Region Γ, Rt.QAvoids R.A := by
  rw [disGraphs, Set.Finite.mem_toFinset] at hΓ
  intro Rt hRt R
  exact (routing_qAvoids_regionUnion hΓ.1 (hΓ.2 ▸ hk) Rt hRt).mono
    (CutGraph.A_subset_regionUnion R)

/-- **[GE.8] Line momentum** (interface N6): the momentum flowing out of `vtx h` along the line of
`h`, as a function of the full loop momenta and `q`. On a cut line or a virtual line the minus
components of `ℓ` are those the evaluation fixes (cut `δ⁺` [LF.9], residue [LF.20]); with
[GE.1a] they can be supplied explicitly. -/
noncomputable def lineMomentum {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC)
    (h : Fin Γ.g.nH) (ℓ : FullLoop Γ) : LC :=
  lcAdd (zlin (R.loopCoeff h) ℓ) (lcZsmul (R.qCoeff h) q)

/-- **[GE.8a]** A coordinate half-edge carries its loop momentum plus its multiple of `q`. -/
theorem lineMomentum_coord {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (j : Fin Γ.g.loops)
    (ℓ : FullLoop Γ) :
    lineMomentum R q (R.coord j) ℓ = lcAdd (ℓ j) (lcZsmul (R.qCoeff (R.coord j)) q) := by
  simp only [lineMomentum, zlin, R.coord_loop]
  congr 1
  cases h : ℓ j with
  | mk p m t =>
    simp [Pi.single_apply, h]

/-! ### Terms -/

/-- **[GE.9] Componentwise-linear map** of a light-cone vector, `k ↦ (a k⁺, b k⁻, c k_T)`. The
identity is `(1, 1, 1)`, the collinear projection [F1.14] is `(1, 0, 0)`. -/
structure CompScale where
  /-- scale of `k⁺` -/
  plus : ℝ
  /-- scale of `k⁻` -/
  minus : ℝ
  /-- scale of `k_T` -/
  perp : ℝ

/-- **[GE.9a]** Action of a componentwise-linear map. -/
def CompScale.apply (s : CompScale) (k : LC) : LC := ⟨s.plus * k.plus, s.minus * k.minus, s.perp • k.perp⟩

/-- **[GE.9b]** The collinear projection `(1, 0, 0)`. -/
def CompScale.collinear : CompScale := ⟨1, 0, 0⟩

/-- **[GE.9c]** The componentwise collinear map is the collinear projection [F1.14]. -/
theorem CompScale.collinear_apply (k : LC) : CompScale.collinear.apply k = LC.collinearProj k := by
  cases k
  simp [CompScale.apply, CompScale.collinear, LC.collinearProj]

/-- **[GE.10] Momentum substitution** on the loop momenta: `ℓ'ⱼ = ∑ₖ σⱼₖ(ℓₖ)` with
componentwise-linear `σⱼₖ` [GE.9]. Used by the approximator to evaluate the factors of a hard
part at collinear-projected momenta (interface N4 (a)). -/
abbrev MomSub (Γ : CutGraph nf) : Type := Fin Γ.g.loops → Fin Γ.g.loops → CompScale

/-- **[GE.10a]** The identity substitution. -/
def MomSub.id (Γ : CutGraph nf) : MomSub Γ :=
  fun j k => if j = k then ⟨1, 1, 1⟩ else ⟨0, 0, 0⟩

/-- **[GE.10b]** Action of a substitution on full loop momenta. -/
noncomputable def MomSub.apply {Γ : CutGraph nf} (σ : MomSub Γ) (ℓ : FullLoop Γ) : FullLoop Γ :=
  fun j => ⟨∑ k, ((σ j k).apply (ℓ k)).plus, ∑ k, ((σ j k).apply (ℓ k)).minus,
    ∑ k, ((σ j k).apply (ℓ k)).perp⟩

/-- **[GE.10c]** The identity substitution acts as the identity. -/
theorem MomSub.id_apply {Γ : CutGraph nf} (ℓ : FullLoop Γ) : (MomSub.id Γ).apply ℓ = ℓ := by
  funext j
  simp only [MomSub.apply, MomSub.id]
  cases h : ℓ j with
  | mk p m t =>
  simp only [CompScale.apply, apply_ite]
  simp [ite_mul, ite_smul, h]

/-- **[GE.11] Gluon numerator** on a line: the Feynman-gauge `−g^{μν}` (times the gauge factor),
the K-gluon replacement `k^μ n^ν/(n·k)` of the collinear approximator (Q13, interface N4 (c)),
with `k^μ` at the vertex of the marked half-edge (the hard-part end) and `n = wilsonDir`, or the
transverse numerator `−g_T^{μν}` over the `d − 2` transverse dimensions (decision of the project
lead, 2026-12-03, Q-I5). -/
inductive GluonNum
  | feynman
  | kGluon
  /-- the transverse numerator `−g_T^{μν}` (`d − 2` transverse dimensions; decision Q-I5) -/
  | transverse

/-- **[GE.11a] Kinematic data of a graph value**: the theory's charges and gauge parameter, the
counterterm values, the target, the structure function, `x`, `Q`, the renormalization scale `μ`,
and, for a PDF graph, the parton and the momentum fraction `ξ` (`none` for a DIS graph). -/
structure Kin (nf : ℕ) where
  /-- quark charges -/
  charge : Fin nf → ℝ
  /-- gauge parameter -/
  gaugeParam : ℝ
  /-- counterterm values -/
  ct : CounterTerms nf
  /-- the target -/
  T : TargetSubgraph nf
  /-- the structure function (DIS graphs) -/
  i : StructFn
  /-- Bjorken `x` -/
  x : ℝ
  /-- `Q` -/
  Q : ℝ
  /-- renormalization scale -/
  μ : ℝ
  /-- PDF graphs: the parton and the momentum fraction `ξ` -/
  pdf : Option (Parton nf × ℝ)
  /-- Use the massless target frame when evaluating the hard factors (B68 (A)). -/
  leadingPower : Bool := false

/-- **[GE.11b]** The photon momentum of the kinematic data [GE.3a]. -/
noncomputable def Kin.q (k : Kin nf) : LC :=
  photonMom k.T.Pplus (if k.leadingPower then 0 else k.T.m) k.x k.Q

/-- **[GE.11b.h1]** Target vector in the structure-function projector (B68 (A)). -/
noncomputable def Kin.projectorP (k : Kin nf) : LC :=
  if k.leadingPower then ⟨k.T.Pplus, 0, 0⟩ else k.T.P

/-- **[GE.11c] MS-bar PDF-counterterm replacement** (Collins §10.1.4; interface N5): the
collinear subgraph on the vertex set `A` is replaced by the kernel `kernel ε`, read literally (no
extra sign: the renormalized collinear factor is `A + kernel ⊗ A⁰_b`; e.g.
`couplingPow · Z⁽¹⁾_{ab}(ε)`, a `CoeffFn` with `δ(1 − z)` and plus-distribution parts, Q15) convolved with the
tree-level `A` for parton `b` (Agent I's request on PR #14: `b ≠ a` occurs, e.g. `Z_{qg}`). -/
structure PdfCt (Γ : CutGraph nf) where
  /-- the vertices of the replaced collinear subgraph -/
  A : Finset (Fin Γ.g.nV)
  /-- the parton of the tree-level replacement of `A` -/
  b : Parton nf
  /-- the kernel, as a function of `ε` -/
  kernel : ℂ → CoeffFn

/-- **[GE.11d] Collinear pair projection** at the `A`/`H` interface (decisions of the project lead,
2026-12-03, Q-I4 and Q-I5), on the two attachments of the parton entering `H` (left and right of
the cut):
* `quark hL hR`: Collins's trace (Fierz) form `A ↦ (γ⁻/2) · tr(γ⁺ A/2)` on the pair of Dirac
  indices at `hL`, `hR` (Q13's `γ⁺γ⁻/4`);
* `gluon hL hR`: the physical-gluon form `A^{μν} ↦ g_T^{μν} · (−g_{T,αβ} A^{αβ})/(d − 2)` on the
  pair of Lorentz indices at `hL`, `hR`. -/
inductive PairProj (Γ : CutGraph nf)
  | quark (hL hR : Fin Γ.g.nH)
  | gluon (hL hR : Fin Γ.g.nH)

/-- **[GE.11e] Kind of a one-loop UV-divergent subgraph** with an option (iii) subtraction (B12,
G.35 docstring; Agent M's spec on PR #14).

**All-orders:** only the one-loop vertex and quark self-energy; no gluon/ghost self-energies, no
nested or overlapping subgraphs (#49). -/
inductive UVKind
  | vertex
  | selfEnergy
  deriving DecidableEq

/-- **[GE.11f] An option (iii′) UV subtraction** on loop `loop` (decision of the project lead,
2026-12-04): the subgraph's large-`|v|` asymptote at fixed `l⁺` up to order `|v|⁻²`, with the
`|v|⁻²` term IR-regulated at `μ = kin.μ`, plus the compensator [G.35s.5]. No tuned mass is used.
The subtraction term `s_u` itself is Agent M's definition (PR #14, comment of 2026-12-04). -/
structure UVSub (Γ : CutGraph nf) where
  /-- the loop of the UV-divergent subgraph -/
  loop : Fin Γ.g.loops
  /-- its kind -/
  kind : UVKind

/-- **[GE.11g] Residue rule of a quark line** next to an on-shell insertion (B93 (A), B94-2, project
lead 2026-12-22; `NOTES/design-struck-line.md`). With `p` the on-shell momentum along the fermion
flow, `p̸ (i c p̸) (i p̸/p²) = −c p̸` and `p̸ (p̸ − l̸) p̸/p² = l̸ + p̸ ((p−l)² − l²)/p²`, the last bracket
giving scaleless tadpoles. So on the insertion's three quark lines the numerator over denominator
[GE.E22] is replaced by:
* `cut`: the sign `±1` of the cut numerator relative to the flow momentum (`+` if the flow crosses the
  cut from left to right, B49);
* `prop`: the `i` of the on-shell propagator, conjugated right of the cut;
* `num g`: the numerator is the slash of the momentum of half-edge `g` (the loop's gluon), over the
  line's own denominator. -/
inductive LineRes (Γ : CutGraph nf)
  | cut
  | prop
  | num (g : Fin Γ.g.nH)

/-- **[GE.12] A factorized term** of a graph expression (B18, S1): kinematic data, a routing, a
momentum substitution for each vertex factor (`vsub`) and for the propagator on the line of each
half-edge (`lsub`; the two half-edges of a line should agree), a Dirac operator inserted on each
quark half-edge between its vertex factor and its line (`ins`, `1` by default), the numerator of
each gluon line (`gnum`), an optional PDF-counterterm replacement, and a list of collinear pair
projections [GE.11d] (the quark and physical-gluon projections act on a pair of attachments; all are
applied). -/
structure Term (Γ : CutGraph nf) where
  /-- kinematic data -/
  kin : Kin nf
  /-- momentum routing -/
  route : MomentumRouting Γ
  /-- substitution used by each vertex factor -/
  vsub : Fin Γ.g.nV → MomSub Γ
  /-- substitution used by the propagator on the line of each half-edge -/
  lsub : Fin Γ.g.nH → MomSub Γ
  /-- Dirac operator inserted at each half-edge -/
  ins : Fin Γ.g.nH → Matrix (Fin 4) (Fin 4) ℂ
  /-- gluon numerator on the line of each half-edge -/
  gnum : Fin Γ.g.nH → GluonNum
  /-- optional PDF-counterterm replacement -/
  pdfCt : Option (PdfCt Γ)
  /-- collinear pair projections at `A`/`H` interfaces [GE.11d], all applied (they sit on disjoint
  half-edge pairs; nested approximators `T_R(C_{R'}Γ)` add one each, Agent I on PR #14) -/
  pairProj : List (PairProj Γ)
  /-- option (iii) UV subtractions [GE.11f] (Agent M) -/
  uvSub : List (UVSub Γ)
  /-- B19 (A) final-state mapping: the target leg (its half-edge at the target vertex) whose
  momentum in `T.amp`'s argument is mapped `k ↦ k̂` with `(k̂ + q)² = 0` [GE.E11d]. Only the
  blob's argument moves; hard factors stay at `k` (Agent M, PR #14), so the mapping commutes with
  the approximators. -/
  blobMap : Option (Fin Γ.g.nH)
  /-- B24 (a) on-shell hard kinematics (decision of the project lead, 2026-12-04; the region-terms
  agent's mapping (d), accepted on #11, comment 7430891784): the collinear loop `k` whose plus
  component the hard factors see as `k̂⁺`, fixed by putting the hard part's cut final state on
  shell [GE.E14m]. The blob sees `(k̂⁺, k⁻_exact, k_T)`. `none`: exact kinematics. -/
  hardPlus : Option (Fin Γ.g.loops) := none
  /-- B68 (A): use leading-power kinematics in the factors; the exact cut still uses [GE.11b]. -/
  leadingPower : Bool := false
  /-- B93 (A), B94-2: residue rules [GE.11g] of quark lines (by outgoing half-edge). `none` on every
  term of an expression; set only by the evaluators, [GE.E27r], [GE.E27s]. -/
  res : Fin Γ.g.nH → Option (LineRes Γ) := fun _ => none

/-- **[GE.12a] The unmodified term** of a cut graph: identity substitutions, no insertions,
Feynman-gauge gluon numerators, no PDF counterterm. -/
def Term.base {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ) : Term Γ where
  kin := k
  route := R
  vsub := fun _ => MomSub.id Γ
  lsub := fun _ => MomSub.id Γ
  ins := fun _ => 1
  gnum := fun _ => .feynman
  pdfCt := none
  pairProj := []
  uvSub := []
  blobMap := none
  hardPlus := none

/-- **[GE.12a]** A base term has no residue rules [GE.11g]. -/
@[simp] theorem Term.base_res {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (h : Fin Γ.g.nH) : (Term.base k R).res h = none := rfl

/-- **[GE.12r]** The term with the residue rules [GE.11g] `r` (B93 (A), B94-2). -/
def Term.withRes {Γ : CutGraph nf} (t : Term Γ) (r : Fin Γ.g.nH → Option (LineRes Γ)) : Term Γ :=
  { t with res := r }

/-- **[GE.12.h1]** The term used in the factors. The original term supplies the exact cut data. -/
def Term.factorTerm {Γ : CutGraph nf} (t : Term Γ) : Term Γ :=
  { t with kin := { t.kin with leadingPower := t.kin.leadingPower || t.leadingPower } }

/-- **[GE.12.h2]** A base term already has its factor kinematics. -/
@[simp] theorem Term.factorTerm_base {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ) :
    (Term.base k R).factorTerm = Term.base k R := by
  simp [Term.factorTerm, Term.base]

/-- **[GE.12.h3]** Reading the hard kinematics twice gives the same factor term. -/
@[simp] theorem Term.factorTerm_factorTerm {Γ : CutGraph nf} (t : Term Γ) :
    t.factorTerm.factorTerm = t.factorTerm := by
  simp [Term.factorTerm, Bool.or_assoc]

/-- **[GE.12b] Momentum seen by the vertex factor** at `vtx h` for its half-edge `h`. -/
noncomputable def Term.vertexMom {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH)
    (ℓ : FullLoop Γ) : LC :=
  lineMomentum t.route t.kin.q h ((t.vsub (Γ.g.vtx h)).apply ℓ)

/-- **[GE.12c] Momentum of the propagator** on the line of `h` (out of `vtx h`). -/
noncomputable def Term.propMom {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH)
    (ℓ : FullLoop Γ) : LC :=
  lineMomentum t.route t.kin.q h ((t.lsub h).apply ℓ)

/-- **[GE.12d]** The vertex at `vtx h` and the line of `h` see the same momentum when the vertex
substitution equals the line substitution (e.g. both projected by [RG.11.d5]). -/
theorem Term.vertexMom_eq_propMom {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH)
    (hv : t.vsub (Γ.g.vtx h) = t.lsub h) (ℓ : FullLoop Γ) : t.vertexMom h ℓ = t.propMom h ℓ := by
  simp only [Term.vertexMom, Term.propMom, hv]

/-- **[GE.12e]** On a base term [GE.12a] every vertex sees the momentum of its outgoing line
(identity substitutions). -/
@[simp] theorem Term.vertexMom_base {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (h : Fin Γ.g.nH) (ℓ : FullLoop Γ) :
    (Term.base k R).vertexMom h ℓ = (Term.base k R).propMom h ℓ :=
  rfl

/-- **[GE.13] Graph expressions:** the free `ℂ`-module on factorized terms (interface N1). -/
abbrev GraphExpr (Γ : CutGraph nf) : Type := Term Γ →₀ ℂ

/-! ### Evaluation -/

/-! ### Four-dimensional evaluation: index assignments and Feynman-rule factors -/

section Eval4

open Complex

variable {Γ : CutGraph nf}

/-- **[GE.E1]** Spin labels of a species are a finite type. -/
instance spinFintype (f : FieldKind nf) : Fintype f.spinIdx := by
  cases f <;> (unfold FieldKind.spinIdx; infer_instance)

/-- **[GE.E1a]** Spin labels have decidable equality. -/
instance spinDecEq (f : FieldKind nf) : DecidableEq f.spinIdx := by
  cases f <;> (unfold FieldKind.spinIdx; infer_instance)

/-- **[GE.E1b]** Colour labels of a species are a finite type. -/
instance colorFintype (f : FieldKind nf) : Fintype f.colorIdx := by
  cases f <;> (unfold FieldKind.colorIdx; infer_instance)

/-- **[GE.E1c]** Colour labels have decidable equality. -/
instance colorDecEq (f : FieldKind nf) : DecidableEq f.colorIdx := by
  cases f <;> (unfold FieldKind.colorIdx; infer_instance)

/-- **[GE.E1d] Colour label used by the evaluator:** the label of G.28 (`FieldKind.colorIdx`),
except that an eikonal (Wilson-line) half-edge carries a fundamental label `Fin 3`: the Wilson
line `W = P exp(+i g_s ∫ n·Aᵃ Tᵃ)` is a matrix in the fundamental (Q7). G.28 is about the target's
legs, which are never eikonal, so it is unchanged. -/
def evColor : FieldKind nf → Type
  | .eikonal => Fin 3
  | f => f.colorIdx

/-- **[GE.E1e]** Evaluator colour labels form a finite type for each field. -/
instance evColorFintype (f : FieldKind nf) : Fintype (evColor f) := by
  cases f <;> unfold evColor <;> infer_instance

/-- **[GE.E1f]** Equality of evaluator colour labels is decidable. -/
instance evColorDecEq (f : FieldKind nf) : DecidableEq (evColor f) := by
  cases f <;> unfold evColor <;> infer_instance

/-- **[GE.E1g]** From the evaluator's colour label to G.28's (eikonal labels are dropped). -/
def toColorIdx : (f : FieldKind nf) → evColor f → f.colorIdx
  | .quark _, i => i
  | .antiquark _, i => i
  | .gluon, i => i
  | .ghost, i => i
  | .antighost, i => i
  | .eikonal, _ => ()

/-- **[GE.E2] Label of a half-edge:** its spin (Dirac or Lorentz, `Fin 4`) and colour labels
(Q17; eikonal half-edges carry a fundamental colour label, [GE.E1d]). -/
abbrev HIdx (Γ : CutGraph nf) (h : Fin Γ.g.nH) : Type :=
  (Γ.g.field h).spinIdx × evColor (Γ.g.field h)

/-- **[GE.E2a] Index assignment:** a label at every half-edge. The four-dimensional evaluation is
the sum over all assignments of the product of the factors (Agent D §4.2: explicit finite sums
over `Fin 4` Dirac/Lorentz and `Fin 3`/`Fin 8` colour labels). -/
abbrev Assign (Γ : CutGraph nf) : Type := (h : Fin Γ.g.nH) → HIdx Γ h

/-- **[GE.E3]** The `Fin 4` spin label (`0` for species without one). -/
def spin4 : (f : FieldKind nf) → f.spinIdx → Fin 4
  | .quark _, i => i
  | .antiquark _, i => i
  | .gluon, i => i
  | .ghost, _ => 0
  | .antighost, _ => 0
  | .eikonal, _ => 0

/-- **[GE.E3a]** The fundamental colour label (`0` for species without one). -/
def col3 : (f : FieldKind nf) → evColor f → Fin 3
  | .quark _, i => i
  | .antiquark _, i => i
  | .eikonal, i => i
  | _, _ => 0

/-- **[GE.E3b]** The adjoint colour label (`0` for species without one). -/
def adjOf : (f : FieldKind nf) → evColor f → Model.SM.Adj
  | .gluon, i => Fin.cast (by norm_num) i
  | .ghost, i => Fin.cast (by norm_num) i
  | .antighost, i => Fin.cast (by norm_num) i
  | _, _ => 0

/-- **[GE.E4] Covariant Minkowski components** `k_μ = η_{μν} k^ν` of a light-cone vector,
complexified (the slot vectors of the model layer). Covariant because [F1.D5.aux] `slashM v` is
`v_μ γ^μ` and the basis slots stand for `γ^μ`, so `γ(cvec k) = k̸` (decision B31 (a), project lead
2026-12-07). (Old: the contravariant components `k^μ`.) -/
noncomputable def cvec (k : LC) : Fin 4 → ℂ := fun μ => DiracModel4.η μ * ((LC.toMink k) μ : ℂ)

/-- **[GE.E4a] Negation** of a light-cone vector. -/
noncomputable def lcNeg (k : LC) : LC := ⟨-k.plus, -k.minus, -k.perp⟩

/-- **[GE.E5] The four-dimensional Dirac model** (`DiracModelD.rules 4`). -/
noncomputable abbrev D4 : DiracTraceRules 4 (Fin 4 → ℂ) (Matrix (Fin 4) (Fin 4) ℂ) :=
  DiracModelD.rules 4

/-- **[GE.E5a]** The model's metric on slot vectors is the light-cone product. -/
theorem g_cvec (a b : LC) : DiracModel4.g (cvec a) (cvec b) = (LC.dot a b : ℂ) := by
  have h := LC.dot_ofMink (LC.toMink a) (LC.toMink b)
  rw [LC.ofMink_toMink, LC.ofMink_toMink] at h
  rw [h]
  simp [DiracModel4.g, DiracModel4.η, cvec, Mink.dot]

/-- **[GE.E6] Half-edges at a vertex** as a list in index order. -/
def hList (Γ : CutGraph nf) (v : Fin Γ.g.nV) : List (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).filter fun h => Γ.g.vtx h = v

/-- **[GE.E6a]** The `n`-th half-edge at `v` with species `f`. -/
def findField (Γ : CutGraph nf) (v : Fin Γ.g.nV) (f : FieldKind nf) (n : ℕ) :
    Option (Fin Γ.g.nH) :=
  ((hList Γ v).filter fun h => Γ.g.field h = f)[n]?

/-- **[GE.E6b] Slot matching by equal species** (decision Q-UFO, project lead 2026-12-03,
verified): UFO vertices are all-outgoing for particles and momenta, and so is the half-edge
convention (`Γ.g.field h` is the species leaving `vtx h`, `vertexMom h` flows out of `vtx h`). -/
def slotField : FieldKind nf → FieldKind nf := id

/-- **[GE.E6c]** The half-edge of slot `i` of a rule with slot species `l` at vertex `v`: the
`n`-th half-edge of the matching species, `n` the number of earlier slots of the same species. -/
def slotHE (Γ : CutGraph nf) (v : Fin Γ.g.nV) (l : List (FieldKind nf)) (i : ℕ) :
    Option (Fin Γ.g.nH) :=
  match l[i]? with
  | some f => findField Γ v (slotField f) ((l.take i).count f)
  | none => none

/-- **[GE.E7] Photon weight** `w ρ ρ'` of the structure-function projector (decision Q9), in four
dimensions: `F_i = ∑_{ρρ'} w_i(ρ, ρ') J_ρ J'_{ρ'}` with `J`, `J'` the left and right currents
contracted with basis slots. With `A = −g_{μν}W^{μν}`, `B = P_μP_νW^{μν}`, `P̃² = P² + (P·q)²/Q²`:
`F₁ = (A + B/P̃²)/(d − 2)`, `F₂ = (P·q)(A + (d − 1)B/P̃²)/((d − 2)P̃²)` (inverse of the
decomposition of Q9). Here `d = 4`. -/
noncomputable def photonWeight (d : ℂ) (P q : LC) (Q : ℝ) (i : StructFn) (ρ ρ' : Fin 4) : ℂ :=
  let Pq : ℂ := (LC.dot P q : ℂ)
  let Pt2 : ℂ := (LC.dot P P : ℂ) + Pq ^ 2 / (Q : ℂ) ^ 2
  let A : ℂ := if ρ = ρ' then -DiracModel4.η ρ else 0
  let B : ℂ := cvec P ρ * cvec P ρ'
  match i with
  | .F1 => (A + B / Pt2) / (d - 2)
  | .F2 => Pq * (A + (d - 1) * B / Pt2) / ((d - 2) * Pt2)


/-- **[GE.E8c] Eikonal-cut loop** of a routing: its coordinate line is the cut eikonal line of a
PDF graph. That line carries `δ(p⁺ − ξP⁺)` (the `∫ dw⁻/(2π)` of Q7: no `2π`, no `1/(2p⁺)`, no mass
shell), so the loop's plus component is fixed ([GE.E31]) and its minus component is integrated by
Lebesgue measure, as for a target-leg loop. -/
def eikCoord {Γ : CutGraph nf} (R : MomentumRouting Γ) (j : Fin Γ.g.loops) : Bool :=
  Canon.isCut Γ (R.coord j) && Γ.g.field (R.coord j) == .eikonal

/-- **[GE.E21a] Coefficient of the regulated transverse momentum** in the propagator momentum of
the line of `h`, for the regulated direction `dir` [GE.E21]. The momentum substitutions are
componentwise linear [GE.9], so it is the first transverse component of the momentum when loop `k`
has transverse momentum `dir k` times the first unit vector, minus its value at zero loop momenta.
For an unsubstituted line it is `∑ₖ loopCoeff h k · dir k` [GE.E21d]. -/
noncomputable def ltCoeff (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) : ℂ :=
  let e : FullLoop Γ := fun k => ⟨0, 0, ((dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩
  let z : FullLoop Γ := fun _ => ⟨0, 0, 0⟩
  (((t.propMom h e).perp 0 - (t.propMom h z).perp 0 : ℝ) : ℂ)

/-- **[GE.E29a] Plus coefficient** of loop `j` in the propagator momentum of the line of `h`. -/
noncomputable def plusCoeff (t : Term Γ) (j : Fin Γ.g.loops) (h : Fin Γ.g.nH) :
    ℝ :=
  let e : FullLoop Γ := fun k => if k = j then ⟨1, 0, 0⟩ else ⟨0, 0, 0⟩
  let z : FullLoop Γ := fun _ => ⟨0, 0, 0⟩
  (t.propMom h e).plus - (t.propMom h z).plus

/-- **[GE.E14f] Cut lines** of a term: the half-edge left of the cut of every cut line other
than the cut eikonal line of a PDF graph (whose `δ(p⁺ − ξP⁺)` is in the measure, [GE.E31]), in
index order. Its momentum flows from the left of the cut to the right. -/
def cutReps : List (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).filter fun h =>
    Canon.isCut Γ h && Γ.side (Γ.g.vtx h) && Γ.g.field h != .eikonal

/-- **[GE.E14g'] Coordinate loop of a cut line:** the loop whose coordinate half-edge is on the
line of `h` (either half), if it has a nonzero coefficient on the line and is not the eikonal-cut
loop. -/
def coordLoop (t : Term Γ) (h : Fin Γ.g.nH) : Option (Fin Γ.g.loops) :=
  (List.finRange Γ.g.loops).find? fun j =>
    t.route.loopCoeff h j != 0 && !eikCoord t.route j &&
      (t.route.coord j == h || t.route.coord j == Γ.g.pair h)

/-- **[GE.E14g''] One step of the solve-loop assignment** [GE.E14g] for the cut line `h`, with the
loops `taken` reserved as coordinate loops of the cut lines. -/
def solveStep (t : Term Γ) (taken : List (Fin Γ.g.loops)) (acc : List (Fin Γ.g.loops))
    (h : Fin Γ.g.nH) : List (Fin Γ.g.loops) :=
  match coordLoop t h with
  | some j => if acc.contains j then acc else acc ++ [j]
  | none =>
    match (List.finRange Γ.g.loops).find? (fun j =>
        t.route.loopCoeff h j != 0 && !acc.contains j && !taken.contains j &&
          !eikCoord t.route j) with
    | some j => acc ++ [j]
    | none => acc

/-- **[GE.E14g5] Greedy solve loops** (B25, project lead 2026-12-04: one routing per forward graph, so a
cut line need not be a loop coordinate): for each cut line in turn, the loop whose minus component
its `δ⁺` fixes. It is the line's coordinate loop [GE.E14g'] if there is one (so that the old rule,
cut lines as coordinates, is kept where it applies), else the first loop with a nonzero coefficient
on the line that is not taken yet, is no cut line's coordinate loop, and is not the eikonal-cut
loop. A cut line with no such loop adds nothing. This was [GE.E14g] before B106 (A); it can fail although
the cut lines are independent, because an earlier line can take the only loop left for a later one. (Old: one pass, so a cut line that is not a coordinate could take a later cut line's
coordinate loop, leaving that line without a solve loop and the cut matrix singular.) -/
def solveLoopsGreedy (t : Term Γ) : List (Fin Γ.g.loops) :=
  (cutReps (Γ := Γ)).foldl (solveStep t ((cutReps (Γ := Γ)).filterMap (coordLoop t))) []

/-- **[GE.E14g3]** A solve step appends at most one loop, not yet in the list. -/
theorem solveStep_cases (t : Term Γ) (taken acc : List (Fin Γ.g.loops)) (h : Fin Γ.g.nH) :
    solveStep t taken acc h = acc ∨ ∃ j, j ∉ acc ∧ solveStep t taken acc h = acc ++ [j] := by
  unfold solveStep
  split
  · split
    · exact Or.inl rfl
    · rename_i j _ hj
      exact Or.inr ⟨j, by simpa using hj, rfl⟩
  · split
    · rename_i j hj
      refine Or.inr ⟨j, ?_, rfl⟩
      have := List.find?_some hj
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.contains_eq_mem, decide_eq_false_iff_not] at this
      exact this.1.1.2
    · exact Or.inl rfl

/-- **[GE.E14g4a]** The greedy solve loops are distinct, at most one per cut line. -/
theorem solveLoopsGreedy_nodup_length (t : Term Γ) :
    (solveLoopsGreedy t).Nodup ∧ (solveLoopsGreedy t).length ≤ (cutReps (Γ := Γ)).length := by
  unfold solveLoopsGreedy
  suffices H : ∀ (l : List (Fin Γ.g.nH)) (acc : List (Fin Γ.g.loops)), acc.Nodup →
      (l.foldl (solveStep t ((cutReps (Γ := Γ)).filterMap (coordLoop t))) acc).Nodup ∧
        (l.foldl (solveStep t ((cutReps (Γ := Γ)).filterMap (coordLoop t))) acc).length ≤
          acc.length + l.length by
    simpa using H _ [] List.nodup_nil
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons e es ih =>
    intro acc hacc
    rw [List.foldl_cons]
    rcases solveStep_cases t ((cutReps (Γ := Γ)).filterMap (coordLoop t)) acc e with h | ⟨j, hj, h⟩
    · rw [h]
      have := ih acc hacc
      exact ⟨this.1, by simp only [List.length_cons]; omega⟩
    · rw [h]
      have hnd : (acc ++ [j]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hacc, List.nodup_singleton j, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        rintro rfl
        exact hj ha
      have := ih _ hnd
      refine ⟨this.1, ?_⟩
      have h2 := this.2
      simp only [List.length_cons, List.length_append, List.length_nil] at h2 ⊢
      omega

/-- **[GE.E14g6] Cut matrix of a list of loops:** the integer coefficient of the `i'`-th loop of `l`
in the `i`-th cut line [GE.E14f]; a missing loop gives a zero column. For `l = solveLoops t` it is the
cut matrix [GE.E14h] over the integers. -/
def solveMat (t : Term Γ) (l : List (Fin Γ.g.loops)) :
    Matrix (Fin (cutReps (Γ := Γ)).length) (Fin (cutReps (Γ := Γ)).length) ℤ :=
  fun i i' => match l[(i' : ℕ)]? with
    | some j => t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j
    | none => 0

/-- **[GE.E14g7] Candidate solve loops:** the lists of as many loops as there are cut lines, in
increasing order, without the eikonal-cut loop, in the fixed order of `List.sublistsLen`. A
coordinate loop of a cut line is in every candidate with an invertible matrix [GE.E14g6] as soon as
the line depends on no other loop. -/
def solveCands (t : Term Γ) : List (List (Fin Γ.g.loops)) :=
  ((List.finRange Γ.g.loops).filter fun j => !eikCoord t.route j).sublistsLen
    (cutReps (Γ := Γ)).length

/-- **[GE.E14g14] Choice of the solve loops** from the matrices `M`, the candidates and the greedy list
`g`: `g` if `M g` is invertible, else the first candidate with an invertible matrix, else `g`. -/
def pickLoops {n L : ℕ} (M : List (Fin L) → Matrix (Fin n) (Fin n) ℤ) (cands : List (List (Fin L)))
    (g : List (Fin L)) : List (Fin L) :=
  if (M g).det ≠ 0 then g else (cands.find? fun l => decide ((M l).det ≠ 0)).getD g

/-- **[GE.E14g] Solve loops:** the loops whose minus components the cut `δ⁺` fix. The greedy list
[GE.E14g5] if its cut matrix [GE.E14g6] is invertible; else the first candidate [GE.E14g7] with an
invertible cut matrix; else the greedy list (the cut lines are then dependent, the cut matrix is
singular and the value `0`).
Old → new (B106 (A), project lead 2026-12-23): the greedy list → this. Which loop component solves
for a cut line is a choice of variables; the greedy choice failed for some labellings of `k = 2`
graphs. Nothing changes where the greedy list works ([GE.E14g8]), in particular with at most one cut
line ([GE.E14g9]). -/
def solveLoops (t : Term Γ) : List (Fin Γ.g.loops) :=
  pickLoops (solveMat t) (solveCands t) (solveLoopsGreedy t)

/-- **[GE.E14g8]** The solve loops are the greedy list wherever it gives an invertible cut matrix. -/
theorem solveLoops_eq_greedy (t : Term Γ) (h : (solveMat t (solveLoopsGreedy t)).det ≠ 0) :
    solveLoops t = solveLoopsGreedy t := by
  unfold solveLoops pickLoops
  exact if_pos h

/-- **[GE.E14g4b]** The solve loops are the greedy list or a candidate [GE.E14g7]. -/
theorem solveLoops_cases (t : Term Γ) :
    solveLoops t = solveLoopsGreedy t ∨ solveLoops t ∈ solveCands t := by
  unfold solveLoops pickLoops
  split
  · exact Or.inl rfl
  · cases h : (solveCands t).find? fun l => decide ((solveMat t l).det ≠ 0) with
    | none => exact Or.inl rfl
    | some l => exact Or.inr (List.mem_of_find?_eq_some h)

/-- **[GE.E14g4] The solve loops are distinct, at most one per cut line.** -/
theorem solveLoops_nodup_length (t : Term Γ) :
    (solveLoops t).Nodup ∧ (solveLoops t).length ≤ (cutReps (Γ := Γ)).length := by
  rcases solveLoops_cases t with h | h
  · rw [h]; exact solveLoopsGreedy_nodup_length t
  · obtain ⟨h1, h2⟩ := List.mem_sublistsLen.1 h
    exact ⟨h1.nodup ((List.nodup_finRange _).filter _), h2.le⟩

/-- **[GE.E14g9a]** Without cut lines there are no solve loops. -/
theorem solveLoops_of_noCut (t : Term Γ) (hc : cutReps (Γ := Γ) = []) : solveLoops t = [] :=
  List.length_eq_zero_iff.1 (by have := (solveLoops_nodup_length t).2; rw [hc] at this; simpa using this)

/-- **[GE.E14g9]** With one cut line the solve loops are the greedy list: if the greedy step finds no
loop, there is no loop to find. -/
theorem solveLoops_of_oneCut (t : Term Γ) {c : Fin Γ.g.nH} (hc : cutReps (Γ := Γ) = [c]) :
    solveLoops t = solveStep t ([c].filterMap (coordLoop t)) [] c := by
  have hg : solveLoopsGreedy t = solveStep t ([c].filterMap (coordLoop t)) [] c := by
    simp only [solveLoopsGreedy, hc, List.foldl_cons, List.foldl_nil]
  have hlen : (cutReps (Γ := Γ)).length = 1 := by rw [hc]; rfl
  have hget : ∀ i : Fin (cutReps (Γ := Γ)).length, (cutReps (Γ := Γ)).get i = c := fun i =>
    List.mem_singleton.1 (hc ▸ List.get_mem _ i)
  have hdet : ∀ j, (solveMat t [j]).det = t.route.loopCoeff c j := by
    intro j
    rw [Matrix.det_eq_elem_of_card_eq_one (by simp [hlen]) ⟨0, by omega⟩]
    simp only [solveMat, hget]
    rfl
  rw [← hg]
  by_cases hd : (solveMat t (solveLoopsGreedy t)).det ≠ 0
  · exact solveLoops_eq_greedy t hd
  have hnone : (solveCands t).find? (fun l => decide ((solveMat t l).det ≠ 0)) = none := by
    rw [List.find?_eq_none]
    intro l hl
    obtain ⟨h1, h2⟩ := List.mem_sublistsLen.1 hl
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 (h2.trans hlen)
    have hj := List.mem_filter.1 (h1.subset (List.mem_singleton_self j))
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_not]
    rw [hdet]
    by_contra hcj
    apply hd
    rw [hg]
    unfold solveStep
    cases hco : coordLoop t c with
    | some i =>
      have h := List.find?_some hco
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      simpa [hdet] using h.1.1
    | none =>
      simp only [List.filterMap_cons, hco, List.filterMap_nil]
      split
      · rename_i i hi
        have h := List.find?_some hi
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        simpa [hdet] using h.1.1.1
      · rename_i hn
        have h := List.find?_eq_none.1 hn j (List.mem_finRange j)
        have := hj.2
        simp_all
  unfold solveLoops pickLoops
  rw [if_neg hd, hnone]
  rfl

-- Definitional unfolding must not evaluate the determinants when two terms are compared.
attribute [irreducible] pickLoops

/-- **[GE.E8] Loop classes:** a loop whose minus component a cut `δ⁺` fixes [GE.E14g] ([LF.9]); a
target-leg loop, one that runs through the target (a target half-edge depends on it; Lebesgue
`k⁻`, Q-G3); the eikonal-cut loop of a PDF graph (Lebesgue `k⁻`, [GE.E8c]); the others are virtual
loops (`l⁻` by residues, [LF.20]). (Old: the loop of a cut coordinate line, and target-leg loops
by their coordinate line; B25 makes the routing independent of the cut.) -/
def cutLoop (t : Term Γ) (j : Fin Γ.g.loops) : Bool := (solveLoops t).contains j

/-- **[GE.E8a]** Target-leg loop: a half-edge at the target depends on it. -/
def tgtLoop (t : Term Γ) (j : Fin Γ.g.loops) : Bool :=
  (List.finRange Γ.g.nH).any fun h =>
    Γ.g.kind (Γ.g.vtx h) == .target && t.route.loopCoeff h j != 0

/-- **[GE.E8b]** A half-edge depends on a virtual loop variable. Eikonal-cut loops [GE.E8c] are
not virtual. Its quark numerator is the full off-shell `p̸` (on-shell part plus the instantaneous
`γ⁺` part), so that after the `l⁻` residue the evaluator reproduces the covariant Feynman integral
(B40, project lead 2026-12-07; old: the on-shell numerator, instantaneous term dropped, Q-G2). -/
def onVirtualLoop (t : Term Γ) (h : Fin Γ.g.nH) : Bool :=
  (List.finRange Γ.g.loops).any fun j =>
    !cutLoop t j && !tgtLoop t j && !eikCoord t.route j && t.route.loopCoeff h j != 0

/-- **[GE.E9b]** A PDF operator vertex. -/
def isPdfOp (v : Fin Γ.g.nV) : Bool :=
  match Γ.g.kind v with
  | .pdfOp _ => true
  | _ => false

/-- **[GE.E9c] Next half-edge of a Wilson line** towards `∞`: from the operator-side half-edge `e`
of an eikonal line, the other eikonal half-edge at the vertex its line reaches (`none` at an
operator vertex). -/
def eikNext (e : Fin Γ.g.nH) : Option (Fin Γ.g.nH) :=
  let w := Γ.g.vtx (Γ.g.pair e)
  if Γ.g.kind w = .eikonalG then
    match findField Γ w .eikonal 0, findField Γ w .eikonal 1 with
    | some a, some b => if a = Γ.g.pair e then some b else some a
    | _, _ => none
  else none

/-- **[GE.E9d]** Up to `n` Wilson-line steps from the operator, ending at the cut (Q7, B45). -/
def eikChain : ℕ → Fin Γ.g.nH → List (Fin Γ.g.nH)
  | 0, _ => []
  | n + 1, e => e :: if Canon.isCut Γ e then [] else match eikNext e with
    | some e' => eikChain n e'
    | none => []

/-- **[GE.E9a] Operator-side half-edges** of the Wilson lines: an eikonal half-edge is "near" if it
is the end of its line closer to the operator vertex (the line's momentum flows from it towards
`∞`, Q7). -/
def eikNear (h : Fin Γ.g.nH) : Bool :=
  (List.finRange Γ.g.nV).any fun v => isPdfOp v &&
    match findField Γ v .eikonal 0 with
    | some e0 => (eikChain Γ.g.nH e0).contains h
    | none => false

/-- **[GE.E9e] Wilson generator slots** in Q-FLOW matrix order (row, column).
The Wilson line carries the quark towards the operator whose parton slot
emits a quark, and away from the other operator. This exchanges which side
uses the operator-side row when the operator parton is charge conjugated. -/
def eikonalColorSlots (e₁ e₂ : Fin Γ.g.nH) : Fin Γ.g.nH × Fin Γ.g.nH :=
  let (eInf, eOp) := if eikNear e₁ then (e₁, e₂) else (e₂, e₁)
  let towardsOp := (List.finRange Γ.g.nV).any fun v =>
    match Γ.g.kind v with
    | .pdfOp (.quark _) | .pdfOp (.antiquark _) =>
      (hList Γ v).any (fun h => match Γ.g.field h with | .quark _ => true | _ => false) &&
        (findField Γ v .eikonal 0).any fun e => (eikChain Γ.g.nH e).contains eInf
    | _ => false
  if towardsOp then (eOp, eInf) else (eInf, eOp)

/-- **[GE.E9e]** Wilson colour-flow orientation selects one of the two slot orders. -/
theorem eikonalColorSlots_eq (e₁ e₂ : Fin Γ.g.nH) :
    eikonalColorSlots e₁ e₂ = (e₁, e₂) ∨ eikonalColorSlots e₁ e₂ = (e₂, e₁) := by
  unfold eikonalColorSlots
  cases he : eikNear e₁ <;>
    simp only [he, Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> simp

/-- **[GE.E9e]** Wilson generator in fermion-flow slots. Q7 uses the dual
representation on an antiquark Wilson line: its generator in antiquark-flow
slots is `−(Tᵃ)ᵀ`, hence `−Tᵃ` when the indices are read in quark flow. -/
noncomputable def eikonalVertexColor (σ : Assign Γ) (e₁ e₂ hg : Fin Γ.g.nH) : ℂ :=
  let eInf := if eikNear e₁ then e₁ else e₂
  let anti := (List.finRange Γ.g.nV).any fun v =>
    match Γ.g.kind v with
    | .pdfOp (.antiquark _) =>
      (findField Γ v .eikonal 0).any fun e => (eikChain Γ.g.nH e).contains eInf
    | _ => false
  let (eOut, eIn) := eikonalColorSlots e₁ e₂
  (if anti then -1 else 1) * Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2)
    (col3 (Γ.g.field eOut) (σ eOut).2) (col3 (Γ.g.field eIn) (σ eIn).2)

/-- **[GE.E9] Vertex factor** at index assignment `σ`, full loop momenta `ℓ`, photon slots `ρL`
(left) and `ρR` (right): the model layer's rule (`Model.SM.lineRule` for fermion lines, as a
`Fin 4 × Fin 4` Dirac component times a colour component, rows = outgoing quark; `bosonRule`
for gluon and ghost vertices), with `g_s = 4π` (so that the value is the coefficient of
`(g_s/4π)^{gPower}`, Q-D6), `e = 1` (charges kept, Q-G5), counterterm coefficient `0` (counterterm
graphs give `0` in `termEval`), outgoing momenta `vertexMom` (Q-UFO). The target vertex gives
`1` (its amplitude is [GE.E11]). Eikonal vertices (Q7): `±i g_s Tᵃ n^μ` ([N.W1]), with `Tᵃ` from the
end of the quark colour flow (row) to its start (column) [GE.E9e]. A PDF operator vertex
gives the colour `δ` between its parton and its Wilson line; its Dirac factor `γ⁺/2` is the joint
factor [GE.E13a]. Other vertex kinds without a rule give `0`. -/
noncomputable def vertexFactor (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    (v : Fin Γ.g.nV) : ℂ :=
  if Γ.g.kind v = .target then 1 else
  if isPdfOp v then
    match findField Γ v .eikonal 0,
      ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]? with
    | some e, some hp =>
      if col3 (Γ.g.field e) (σ e).2 = col3 (Γ.g.field hp) (σ hp).2 then 1 else 0
    | _, _ => 0
  else if Γ.g.kind v = .eikonalG then
    match findField Γ v .eikonal 0, findField Γ v .eikonal 1, findField Γ v .gluon 0 with
    | some e1, some e2, some hg =>
      Model.SM.eikonalVertex DiracModel4.g (Γ.side v) (4 * Real.pi) (cvec wilsonDir)
          (Chain.basisSlot (spin4 (Γ.g.field hg) (σ hg).1)) *
        eikonalVertexColor σ e1 e2 hg
    | _, _, _ => 0
  else
  match Model.SM.slotKinds (Γ.g.kind v) with
  | none => 0
  | some l =>
    let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v l
    let x : ℕ → (Fin 4 → ℂ) := fun i => match he i with
      | some h => Chain.basisSlot (spin4 (Γ.g.field h) (σ h).1)
      | none => 0
    let p : ℕ → (Fin 4 → ℂ) := fun i => match he i with
      | some h => cvec (t.vertexMom h ℓ)
      | none => 0
    let a : ℕ → Model.SM.Adj := fun i => match he i with
      | some h => adjOf (Γ.g.field h) (σ h).2
      | none => 0
    let xγ : Fin 4 → ℂ := Chain.basisSlot (if Γ.side v then ρL else ρR)
    let th : QCDTheory := ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
    match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v) x p xγ with
    | some (e, colF) =>
      -- slot `0` is `q~` (the antiquark leaves: the quark enters), slot `1` is `q` (the quark
      -- leaves); `FFV1 = Γ(μ, 2, 1)` and `T(a, 2, 1)` put the outgoing quark on the row
      match he 1, he 0 with
      | some hOut, some hIn =>
        (e.toWord.eval D4) (spin4 (Γ.g.field hOut) (σ hOut).1) (spin4 (Γ.g.field hIn) (σ hIn).1) *
          colF a (col3 (Γ.g.field hOut) (σ hOut).2) (col3 (Γ.g.field hIn) (σ hIn).2)
      | _, _ => 0
    | none =>
      (Model.SM.bosonRule DiracModel4.g (4 * Real.pi) 1 (Γ.side v) (Γ.g.kind v) a x p).getD 0

/-- **[GE.E10a] Dirac matrix of a quark line** whose outgoing half-edge (field `quark`) is `ho`:
`ins(pair ho) · N · ins(ho)`, rows at the incoming end `pair ho` (see [GE.E10]).
Cut numerator, old → new (B49 extension to [GE.E10a], project lead 2026-12-13): the slash of the
outgoing-quark momentum `propMom ho` → the slash of the positive-energy momentum of the left
half-edge [GE.E14f], whatever the fermion-flow orientation, as in [GE.E22].
Old → new (B93 (A), B94-2, project lead 2026-12-22): a line with a residue rule `t.res ho` [GE.11g]
takes that rule; unchanged without one. -/
noncomputable def quarkLineMat (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ) (ho : Fin Γ.g.nH) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let hi := Γ.g.pair ho
  let tgt : Bool := Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx hi) == .target
  let cut : Bool := Canon.isCut Γ ho
  let left : Bool := Γ.side (Γ.g.vtx ho)
  let hc := if left then ho else hi
  let pp : LC := t.propMom ho ℓ
  let N : Matrix (Fin 4) (Fin 4) ℂ :=
    if tgt then 1
    else if cut then
      match t.res ho with
      | some .cut => (if left then (1 : ℂ) else -1) • 1
      | _ => D4.γ (cvec (t.propMom hc ℓ))
    else
      match t.res ho with
      | some .prop => Chain.sideConj left Complex.I • 1
      | some (.num g) => (Chain.sideConj left Complex.I /
          Model.SM.feynmanDenom left (LC.dot pp pp : ℂ) η) • D4.γ (cvec (t.propMom g ℓ))
      | _ => (Chain.sideConj left Complex.I /
          Model.SM.feynmanDenom left (LC.dot pp pp : ℂ) η) • D4.γ (cvec pp)
  t.ins hi * N * t.ins ho

/-- **[GE.E10b] Numerator-over-denominator of a gluon line** of half-edge `h`, with Lorentz label
`μ` at `vtx h` and `ν` at `vtx (pair h)` (see [GE.E10]; colour not included). K-gluon (decision
B23, project lead 2026-12-04, Collins (11.5)–(11.6), Q13): `g^{μν} → +k^μ n^ν/(n·k)` in the
Feynman propagator `−i g^{μν}/(k² + iη)`, `k^μ` at the marked (hard) end. (Old: `−k^μ n^ν/(n·k)`.)
On a cut gluon line (an `A`–`H` gluon across the cut, B29 (a), project lead 2026-12-06 on #11) the
same replacement acts on the cut numerator: `−g^{μν} → −k^μ n^ν/(n·k)`; the `2π δ⁺(k²)` is in the
cut Jacobian [GE.E14a]. (Old: the cut numerator was `−g^{μν}` whatever `gnum`.)
Unmarked virtual line: the covariant propagator `−i (g − (1 − ξ) k_μ k_ν/(k² + iη))/(k² + iη)`.
Old → new (B89 option (A), project lead 2026-12-22):
`gluonPropNum g left ξ (cvec k) (basisSlot μ) (basisSlot ν) / den` (gauge term `k^μ k^ν/k²`, no iη) →
`sideConj left (−i) * (g (basisSlot μ) (basisSlot ν) − (1 − ξ) * (cvec k μ * cvec k ν) / den) / den`
(covariant components, B31 (a); iη in the gauge term, B86). Unchanged at `ξ = 1`.
Old → new (B133 (A), project lead 2026-12-26): on a line with a K-gluon mark at the half-edge `hH`, the
momentum in `k^μ n^ν/(n·k)` is `t.vertexMom hH ℓ` [GE.12b], the momentum the hard vertex sees, as in
[GE.E24m]; old: `t.propMom` of the line (`−k` with `k = t.propMom h ℓ` for a mark at `pair h`). The
propagator denominator stays on `t.propMom`. Equal where both see the same momentum [GE.E10b.h1]. -/
noncomputable def gluonLineNum (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ) (h : Fin Γ.g.nH)
    (μ ν : Fin 4) : ℂ :=
  let h' := Γ.g.pair h
  let tgt : Bool := Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx h') == .target
  let cut : Bool := Canon.isCut Γ h
  let left : Bool := Γ.side (Γ.g.vtx h)
  let k : LC := t.propMom h ℓ
  let kH : LC := t.vertexMom h ℓ
  let kH' : LC := t.vertexMom h' ℓ
  if tgt then (if μ = ν then 1 else 0)
  else if cut then
    match t.gnum h, t.gnum h' with
    | .kGluon, _ => -((cvec kH μ * cvec wilsonDir ν) / (LC.dot wilsonDir kH : ℂ))
    | _, .kGluon =>
      -((cvec wilsonDir μ * cvec kH' ν) / (LC.dot wilsonDir kH' : ℂ))
    | _, _ => if μ = ν then -DiracModel4.η μ else 0
  else
    let den := Model.SM.feynmanDenom left (LC.dot k k : ℂ) η
    let n : LC := wilsonDir
    match t.gnum h, t.gnum h' with
    | .kGluon, _ =>
      Chain.sideConj left (-Complex.I) * ((cvec kH μ * cvec n ν) / (LC.dot n kH : ℂ)) / den
    | _, .kGluon =>
      Chain.sideConj left (-Complex.I) * ((cvec n μ * cvec kH' ν) / (LC.dot n kH' : ℂ)) / den
    | .transverse, _ | _, .transverse =>
      Chain.sideConj left (-Complex.I) * (if μ = ν ∧ (μ = 1 ∨ μ = 2) then -1 else 0) / den
    | _, _ =>
      Chain.sideConj left (-Complex.I) *
        (DiracModel4.g (Chain.basisSlot μ) (Chain.basisSlot ν) -
          (1 - (t.kin.gaugeParam : ℂ)) * (cvec k μ * cvec k ν) / den) / den

/-- **[GE.E10b.h0]** The momentum of the reversed half-edge is the negative one. -/
theorem lineMomentum_rev (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) (ℓ : FullLoop Γ) :
    lineMomentum R q (Γ.g.pair h) ℓ = lcNeg (lineMomentum R q h ℓ) := by
  simp only [lineMomentum, lcAdd, zlin, lcZsmul, lcNeg, R.pair_loop, R.pair_q, Pi.neg_apply,
    Int.cast_neg, neg_mul, neg_smul, Finset.sum_neg_distrib, neg_add]

/-- **[GE.E10b.h0]** The hard end at `pair h` sees minus the propagator momentum of `h` where the
substitutions of the vertex and of the line agree. -/
theorem Term.vertexMom_rev_eq (t : Term Γ) (h : Fin Γ.g.nH)
    (hv : t.vsub (Γ.g.vtx (Γ.g.pair h)) = t.lsub h) (ℓ : FullLoop Γ) :
    t.vertexMom (Γ.g.pair h) ℓ = lcNeg (t.propMom h ℓ) := by
  simp only [Term.vertexMom, Term.propMom, hv, lineMomentum_rev]

/-- **[GE.E10b.h1]** Where each K-marked end sees the momentum of the line, the gluon numerator
[GE.E10b] is the one before B133 (A), with `t.propMom` in all places. -/
theorem gluonLineNum_eq_propMom (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ) (h : Fin Γ.g.nH)
    (hv : t.gnum h = .kGluon → t.vsub (Γ.g.vtx h) = t.lsub h)
    (hv' : t.gnum (Γ.g.pair h) = .kGluon → t.vsub (Γ.g.vtx (Γ.g.pair h)) = t.lsub h)
    (μ ν : Fin 4) :
    gluonLineNum t ℓ η h μ ν =
      let k : LC := t.propMom h ℓ
      let left : Bool := Γ.side (Γ.g.vtx h)
      let s : ℂ := Chain.sideConj left (-Complex.I)
      let den := Model.SM.feynmanDenom left (LC.dot k k : ℂ) η
      if Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target then
        (if μ = ν then 1 else 0)
      else if Canon.isCut Γ h then
        match t.gnum h, t.gnum (Γ.g.pair h) with
        | .kGluon, _ => -((cvec k μ * cvec wilsonDir ν) / (LC.dot wilsonDir k : ℂ))
        | _, .kGluon =>
          -((cvec wilsonDir μ * cvec (lcNeg k) ν) / (LC.dot wilsonDir (lcNeg k) : ℂ))
        | _, _ => if μ = ν then -DiracModel4.η μ else 0
      else
        match t.gnum h, t.gnum (Γ.g.pair h) with
        | .kGluon, _ => s * ((cvec k μ * cvec wilsonDir ν) / (LC.dot wilsonDir k : ℂ)) / den
        | _, .kGluon =>
          s * ((cvec wilsonDir μ * cvec (lcNeg k) ν) / (LC.dot wilsonDir (lcNeg k) : ℂ)) / den
        | .transverse, _ | _, .transverse =>
          s * (if μ = ν ∧ (μ = 1 ∨ μ = 2) then -1 else 0) / den
        | _, _ => s * (DiracModel4.g (Chain.basisSlot μ) (Chain.basisSlot ν) -
            (1 - (t.kin.gaugeParam : ℂ)) * (cvec k μ * cvec k ν) / den) / den := by
  have e := fun hg => t.vertexMom_eq_propMom h (hv hg) ℓ
  have e' := fun hg => t.vertexMom_rev_eq h (hv' hg) ℓ
  unfold gluonLineNum
  rcases h1 : t.gnum h <;> rcases h2 : t.gnum (Γ.g.pair h) <;>
    simp only [h1, h2, reduceCtorEq, false_implies, true_implies] at e e' <;>
    simp only [h1, h2, e, e']

/-- **[GE.E32d]** The operator-side half-edge of a Wilson-line segment. -/
def eikNearEnd (h : Fin Γ.g.nH) : Fin Γ.g.nH := if eikNear h then h else Γ.g.pair h

/-- **[GE.E32d]** The emissions seen by a Wilson-line segment: the gluon half-edges at the `eikonalG`
vertices from this segment outwards to the cut, on the segment's side (the cut segment ends the
walk and adds nothing). -/
def eikOuterGluons (h : Fin Γ.g.nH) : List (Fin Γ.g.nH) :=
  (eikChain Γ.g.nH (eikNearEnd h)).filterMap fun e =>
    let v := Γ.g.vtx (Γ.g.pair e)
    if Canon.isCut Γ e then none
    else if Γ.g.kind v == .eikonalG then findField Γ v .gluon 0 else none

/-- **[GE.E32d]** The half-edges whose plus momenta add up to the uncut Wilson propagator's: one for every
gluon seen by the segment [GE.E32d] `eikOuterGluons`, whatever its other end. On the left it is the
half-edge at the Wilson line (minus the plus momentum flowing into the line), on the right the one at
the gluon's other end, the Fourier sign of the Wilson integral (B76 (A), Q7). For `g` out of the target
this is `−g⁺` on the left and `g⁺` on the right. A gluon with both ends on the Wilson line has value `0`
by `n² = 0` [GE.E32b].

Old → new (B94, project lead 2026-12-22): only if every gluon comes from a target [GE.E32]
`pdfGluonLegTarget`, else empty → every gluon, also from the quark chain (Collins (9.11), (9.14)).
Before that (B94 item 1 (A)): `eikPropagatorEnd`, the single gluon of a three-leg target. -/
def eikEmissions (h : Fin Γ.g.nH) : List (Fin Γ.g.nH) :=
  (eikOuterGluons h).map fun hg => if Γ.side (Γ.g.vtx hg) then hg else Γ.g.pair hg

/-- **[GE.E32d]** The plus component in the Q7 Wilson denominator at the loop momenta `ℓ`: the sum over
the gluons absorbed between this segment and the cut [GE.E32d] `eikEmissions`, as in Collins
(7.49)–(7.51) (the segment next to the operator carries all of them); without gluons the routed plus
momentum at the near end.

Old → new (B94, project lead 2026-12-22): part of `eikPropagatorPlus` → its own definition, shared with
the four-dimensional line factor [GE.E10]. -/
noncomputable def eikPlusAt (t : Term Γ) (ℓ : FullLoop Γ) (h : Fin Γ.g.nH) : ℝ :=
  if (eikEmissions h).isEmpty then (t.propMom (eikNearEnd h) ℓ).plus
  else ((eikEmissions h).map fun k => (t.propMom k ℓ).plus).sum

/-- **[GE.E10] Line factor** of the line of half-edge `h` (used for the representative
`h < pair h`), at `i0 = η`:
* target-leg lines carry no propagator (proposal Q-G4: `T.amp` is unamputated): identity in the
  labels, with the Dirac insertions;
* quark lines: `ins · N · ins` with `N = i p̸/(p² + iη)` (conjugated right of the cut), the on-shell
  numerator `p̸_on` on virtual-loop lines (Q-G2), or `p̸` on a cut line (its `2π δ⁺` is in the
  minus integration); rows at the incoming end of the next vertex;
* gluon lines [GE.E10b]: Feynman/covariant `g − (1 − ξ) k_μ k_ν/(k² + iη)` (B89), the K-gluon
  `+k^μ n^ν/(n·k)` (B23; `k^μ` at the
  marked half-edge) or the transverse `g_T^{μν}`, each times `−i/(k² + iη)` (conjugated right),
  or `−g^{μν}` on a cut line;
* ghost lines: `i/(k² + iη)`, or `1` on a cut line (ghost cuts kept, Q6; sign convention to be
  checked); colour `δ` throughout;
* eikonal lines (PDF graphs only): `δ` in colour if cut, else also `±i/(p⁺ ± iη)`. Old → new (B94, project
  lead 2026-12-22): `p⁺` = routed plus momentum at the near end → [GE.E32d] `eikPlusAt`, gluon momenta. -/
noncomputable def lineFactor (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (h : Fin Γ.g.nH) : ℂ :=
  let h' := Γ.g.pair h
  let cut : Bool := Canon.isCut Γ h
  let left : Bool := Γ.side (Γ.g.vtx h)
  let sp : Fin Γ.g.nH → Fin 4 := fun k => spin4 (Γ.g.field k) (σ k).1
  match Γ.g.field h with
  | .quark _ | .antiquark _ =>
    let ho : Fin Γ.g.nH := if (match Γ.g.field h with | .quark _ => true | _ => false) then h else h'
    let hi : Fin Γ.g.nH := Γ.g.pair ho
    quarkLineMat t ℓ η ho (sp hi) (sp ho) *
      (if col3 (Γ.g.field hi) (σ hi).2 = col3 (Γ.g.field ho) (σ ho).2 then 1 else 0)
  | .gluon =>
    gluonLineNum t ℓ η h (sp h) (sp h') *
      (if adjOf (Γ.g.field h) (σ h).2 = adjOf (Γ.g.field h') (σ h').2 then 1 else 0)
  | .ghost | .antighost =>
    let k : LC := t.propMom h ℓ
    let col : ℂ := if adjOf (Γ.g.field h) (σ h).2 = adjOf (Γ.g.field h') (σ h').2 then 1 else 0
    (if cut then 1 else Model.SM.ghostPropNum left / Model.SM.feynmanDenom left (LC.dot k k : ℂ) η) * col
  | .eikonal =>
    let col : ℂ := if col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field h') (σ h').2 then 1 else 0
    -- the cut eikonal line carries `δ(k⁺ − ξP⁺)` (the `∫dw⁻/(2π)` of Q7, no `2π`, no `1/(2k⁺)`),
    -- imposed by the integration stage; an uncut line is `±i/(n·p ± i0)`, `p` towards `∞` (Q7)
    if cut then col
    else Model.SM.eikonalProp left (eikPlusAt t ℓ h) η * col

/-- **[GE.E10c.h1] Fermion-flow orientation of a pair projection** (Q-B61-antiq (a), project lead
2026-12-11): a quark projection `.quark hL hR` whose left `A` end `hL` is an antiquark half-edge
(the quark enters `A` at `hL`: antiquark targets, Q-G8) becomes `.quark hR hL`, so that the first
half-edge is always the `A` end where the quark leaves `A` and the second the `A` end where it
enters `A`, whichever side of the cut. Every other projection is unchanged. -/
def pairFlow : PairProj Γ → PairProj Γ
  | .quark hL hR =>
    match Γ.g.field hL with
    | .antiquark _ => .quark hR hL
    | _ => .quark hL hR
  | .gluon hL hR => .gluon hL hR

/-- **[GE.E10c.h2] Quark pair-projection factor along the quark flow** (the old [GE.E10c] quark
body): with `hO` the `A` end where the quark leaves `A` and `hI` the `A` end where it enters `A`,
`(γ⁻/2)[pair hO, pair hI] · (L_I · γ⁺/2 · L_O)[hI, hO]`, `L_O = L(hO)`, `L_I = L(pair hI)` the line
matrices [GE.E10a] (both of outgoing quark half-edges), times the colour `δ`s of both lines. -/
noncomputable def quarkPairFactor (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (hO hI : Fin Γ.g.nH) : ℂ :=
  let sp : Fin Γ.g.nH → Fin 4 := fun k => spin4 (Γ.g.field k) (σ k).1
  let cl : Fin Γ.g.nH → Fin 3 := fun k => col3 (Γ.g.field k) (σ k).2
  -- `v̸ = γ⁺v⁻ + γ⁻v⁺ − γ_T·v_T`: `γ⁻ = n̸̄` with `n̄ = (1, 0, 0_T)`, `γ⁺ = n̸` with `n = (0, 1, 0_T)`
  let gm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
  let gp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)
  gm (sp (Γ.g.pair hO)) (sp (Γ.g.pair hI)) *
    (quarkLineMat t ℓ η (Γ.g.pair hI) * gp * quarkLineMat t ℓ η hO) (sp hI) (sp hO) *
    (if cl (Γ.g.pair hO) = cl hO then 1 else 0) * (if cl (Γ.g.pair hI) = cl hI then 1 else 0)

/-- **[GE.E10c] Collinear pair projection factor** [GE.11d] replacing the two lines of the
attachments `hL` (left of the cut) and `hR` (right of the cut), with `hL`, `hR` the half-edges at
the `A` ends (the hard ends are `pair hL`, `pair hR`):
* quark (Collins's trace form, decision Q-I4), along the quark flow (Q-B61-antiq (a), project lead
  2026-12-11): [GE.E10c.h2] `(γ⁻/2)[pair hO, pair hI] · (L_I · γ⁺/2 · L_O)[hI, hO]` with `hO` the
  `A` end where the quark leaves `A` and `hI` the one where it enters `A` ([GE.E10c.h1]:
  `(hO, hI) = (hL, hR)` for a quark target, `(hR, hL)` for an antiquark target, `hL` an antiquark
  half-edge), times the colour `δ`s of both lines;
* gluon (physical gluon, decision Q-I5): `g_T^{μν}/(d − 2)` on the hard labels times
  `∑_{α ∈ T} L_L(α) L_R(α)` (the `−g_{T,αβ}` contraction on the `A` side), `d = 4`, with the
  colour `δ`s. Other species give `0`.

Old → new (Q-B61-antiq (a), project lead 2026-12-11): old quark body `(γ⁻/2)[pair hL, pair hR] ·
(L(pair hR) · γ⁺/2 · L(hL))[hR, hL]` for both targets (for an antiquark target this called
[GE.E10a] on the incoming half-edge `hL` and contracted the trace form transposed) → the same with
`(hL, hR)` replaced by the fermion-flow pair `(hO, hI)`. Unchanged when `hL` is not an antiquark
half-edge (quark targets), [GE.15.pf1]. -/
noncomputable def pairFactor (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) :
    PairProj Γ → ℂ
  | .quark hL hR =>
    match Γ.g.field hL with
    | .antiquark _ => quarkPairFactor t σ ℓ η hR hL
    | _ => quarkPairFactor t σ ℓ η hL hR
  | .gluon hL hR =>
    let sp : Fin Γ.g.nH → Fin 4 := fun k => spin4 (Γ.g.field k) (σ k).1
    let ad : Fin Γ.g.nH → Model.SM.Adj := fun k => adjOf (Γ.g.field k) (σ k).2
    let μ := sp (Γ.g.pair hL)
    let ν := sp (Γ.g.pair hR)
    (if μ = ν ∧ (μ = 1 ∨ μ = 2) then -1 else 0) / 2 *
      (∑ α : Fin 4, if α = 1 ∨ α = 2 then
        gluonLineNum t ℓ η hL (sp hL) α * gluonLineNum t ℓ η hR (sp hR) α else 0) *
      (if ad (Γ.g.pair hL) = ad hL then 1 else 0) * (if ad (Γ.g.pair hR) = ad hR then 1 else 0)

/-- **[GE.E10d]** The half-edges whose lines are replaced by pair projections. -/
def pairEdges (t : Term Γ) : List (Fin Γ.g.nH) :=
  t.pairProj.flatMap fun
    | .quark hL hR => [hL, Γ.g.pair hL, hR, Γ.g.pair hR]
    | .gluon hL hR => [hL, Γ.g.pair hL, hR, Γ.g.pair hR]

/-- **[GE.E11a] Target legs:** the target's half-edges with their species and the side of the
cut of their other end. -/
def tLegs (vT : Fin Γ.g.nV) : List (FieldKind nf × Bool) :=
  (hList Γ vT).map fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))

/-- **[GE.E11b]** The target leg list has one entry per incident half-edge. -/
theorem tLegs_length (vT : Fin Γ.g.nV) : (tLegs vT).length = (hList Γ vT).length :=
  List.length_map _

/-- **[GE.E11c]** Each target leg carries the field of the corresponding half-edge. -/
theorem tLegs_get (vT : Fin Γ.g.nV) (j : Fin (tLegs vT).length) :
    ((tLegs vT).get j).1 = Γ.g.field ((hList Γ vT).get (Fin.cast (tLegs_length vT) j)) := by
  obtain ⟨j, hj⟩ := j
  simp [tLegs, List.get_eq_getElem]
  rfl

/-- **[GE.E11d] B19 (A) final-state mapping** of a target-leg momentum: `k̂` has the minus and
transverse components of `k` and the plus component fixed by `(k̂ + q)² = 0`,
`k̂⁺ = k_T²/(2(k⁻ + q⁻)) − q⁺` (for `k⁻ + q⁻ ≠ 0`). -/
noncomputable def blobMapMom (q k : LC) : LC :=
  ⟨‖k.perp‖ ^ 2 / (2 * (k.minus + q.minus)) - q.plus, k.minus, k.perp⟩

/-- **[GE.E11e]** `(k̂ + q)² = 0` when `k⁻ + q⁻ ≠ 0` and `q_T = 0`. -/
theorem blobMapMom_onShell (q k : LC) (hq : q.perp = 0) (h : k.minus + q.minus ≠ 0) :
    LC.dot (lcAdd (blobMapMom q k) q) (lcAdd (blobMapMom q k) q) = 0 := by
  simp only [LC.dot, lcAdd, blobMapMom, hq, add_zero, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- **[GE.E11]** The target ordering key (B81 (A)): cut side, then
species, then flavour within each quark species. -/
def targetLegOrderKey (h : Fin Γ.g.nH) : ℕ :=
  let sideRank := if Γ.side (Γ.g.vtx (Γ.g.pair h)) then 0 else 2 * nf + 4
  let speciesRank := match Γ.g.field h with
    | .quark f => f.val
    | .antiquark f => nf + f.val
    | .gluon => 2 * nf
    | .ghost => 2 * nf + 1
    | .antighost => 2 * nf + 2
    | .eikonal => 2 * nf + 3
  sideRank + speciesRank

/-- **[GE.E11] Half-edge order for the target factor.** DIS and PDF order the left side
first, then species and flavour within each side. Lists with fewer than
two legs have only one possible order.
Old → new (B184 A, project lead 2026-12-31): sort at length ≥ 3 (B88 A′)
→ sort at length ≥ 2. Opposite-side pairs keep the B66 left-first order. -/
def targetFactorEdges (t : Term Γ) (vT : Fin Γ.g.nV) : List (Fin Γ.g.nH) :=
  let hs := hList Γ vT
  let left := fun h => Γ.side (Γ.g.vtx (Γ.g.pair h))
  if 2 ≤ hs.length then
    hs.mergeSort fun a b => decide (targetLegOrderKey (Γ := Γ) a ≤ targetLegOrderKey b)
  else if t.kin.pdf.isSome || hs.length == 2 then
    hs.filter left ++ hs.filter (!left ·)
  else hs

/-- **[GE.E11]** B184. The short-list fallback agrees with sorting
because a list of length zero or one has only one possible order. -/
theorem targetFactorEdges_sort (t : Term Γ) (vT : Fin Γ.g.nV) :
    targetFactorEdges t vT = (hList Γ vT).mergeSort fun a b =>
      decide (targetLegOrderKey (Γ := Γ) a ≤ targetLegOrderKey b) := by
  unfold targetFactorEdges
  generalize hList Γ vT = xs
  cases xs with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => cases ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) <;> simp [ha]
    | cons b ys => simp

/-- **[GE.E11]** Every left leg precedes every right leg, regardless of flavour. -/
theorem targetLegOrderKey_left_lt_right {a b : Fin Γ.g.nH}
    (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false) :
    targetLegOrderKey (Γ := Γ) a < targetLegOrderKey b := by
  unfold targetLegOrderKey
  rw [ha,hb]
  cases Γ.g.field a <;> cases Γ.g.field b <;> simp only [↓reduceIte,Bool.false_eq_true] <;> omega

/-- **[GE.E11]** B184 preserves the established left-first order of a
target pair with a leg on each side of the cut. -/
theorem targetFactorEdges_opposite {t : Term Γ} {vT : Fin Γ.g.nV} {a b : Fin Γ.g.nH}
    (hp : (hList Γ vT).Perm [a,b]) (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false) :
    targetFactorEdges t vT = [a,b] := by
  have lt := targetLegOrderKey_left_lt_right (Γ := Γ) ha hb
  rw [targetFactorEdges_sort]
  rcases List.perm_pair.mp hp with h|h <;> rw [h] <;> simp [lt.le,not_le.mpr lt]

/-- **[GE.E11]** Ordering the target slots preserves their underlying half-edges. -/
theorem mem_targetFactorEdges (t : Term Γ) (vT : Fin Γ.g.nV) (h : Fin Γ.g.nH) :
    h ∈ targetFactorEdges t vT ↔ h ∈ hList Γ vT := by
  dsimp only [targetFactorEdges]
  split
  · exact List.mem_mergeSort
  · split
    · by_cases hl : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp [hl]
    · rfl

/-- **[GE.E11] Target amplitude on an ordered list of half-edges**, with the leg
momenta flowing out of `T` on the left of the cut and into `T` on the right (G.29), the leg
marked by `blobMap` at its mapped momentum [GE.E11d] (B19 (A)), and the labels of the target's
half-edges. -/
noncomputable def targetFactorOn (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (hs : List (Fin Γ.g.nH)) : ℂ :=
  let legs := hs.map fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))
  let edge := fun (j : Fin legs.length) => hs.get (Fin.cast (List.length_map _) j)
  have species (j : Fin legs.length) : (legs.get j).1 = Γ.g.field (edge j) := by
    simp [legs, edge, List.get_eq_getElem]
  t.kin.T.amp legs
    (fun j =>
      let h := edge j
      let k := if Γ.side (Γ.g.vtx (Γ.g.pair h)) then t.vertexMom h ℓ else lcNeg (t.vertexMom h ℓ)
      if t.blobMap = some h then blobMapMom t.kin.q k else k)
    (fun j => cast (congrArg FieldKind.spinIdx (species j).symm) (σ (edge j)).1)
    (fun j => cast (congrArg FieldKind.colorIdx (species j).symm)
      (toColorIdx _ (σ (edge j)).2))

/-- **[GE.E11f] One step of an open quark chain, for the ordering sign** (Q-IDFERM (a), project lead
2026-12-25): `h'` is an outgoing quark half-edge of the flavour of the outgoing quark half-edge
`h`, at the
far vertex of `h`; if the far vertex is a PDF operator, at another operator vertex (the chain
continues through the operator pair). No step starts at a line that ends at a target. -/
def signStep (h h' : Fin Γ.g.nH) : Bool :=
  let w := Γ.g.vtx (Γ.g.pair h)
  Γ.g.kind w != .target &&
  (match Γ.g.field h with | .quark _ => true | _ => false) &&
  (if isPdfOp w then isPdfOp (Γ.g.vtx h') && Γ.g.vtx h' != w else Γ.g.vtx h' == w) &&
  decide (Γ.g.field h' = Γ.g.field h)

/-- **[GE.E11g]** The element of a one-element list, `none` for every other list. -/
def uniqElem {α : Type*} : List α → Option α
  | [x] => some x
  | _ => none

/-- **[GE.E11h] Next quark half-edge for the ordering sign:** the half-edge reached by a step
[GE.E11f], if it is unique. Off the PDF operators this is `nextQuark` [GE.E12] on every graph with
at
most one outgoing quark half-edge of a flavour per vertex, so on all well-formed graphs
([GE.E11h1]);
it is chosen by uniqueness, not by the least label, so that it does not depend on the labels on any
graph. -/
def signNext (h : Fin Γ.g.nH) : Option (Fin Γ.g.nH) :=
  uniqElem ((List.finRange Γ.g.nH).filter (signStep h))

/-- **[GE.E11i]** Last quark half-edge of the chain through `h`, after at most `n` steps. -/
def signEnd : ℕ → Fin Γ.g.nH → Fin Γ.g.nH
  | 0, h => h
  | n + 1, h => match signNext h with
    | some h' => signEnd n h'
    | none => h

/-- **[GE.E11j] Open quark chains of the target** `vT`: for each target half-edge where a quark
leaves the
target, the pair of it and the target half-edge where its flow returns. Chains that do not return
to `vT` are left out. -/
def legChains (vT : Fin Γ.g.nV) : List (Fin Γ.g.nH × Fin Γ.g.nH) :=
  (((hList Γ vT).filter fun h => match Γ.g.field h with | .quark _ => true | _ => false).map
    fun h => (h, Γ.g.pair (signEnd Γ.g.nH h))).filter fun c => Γ.g.vtx c.2 = vT

/-- **[GE.E11k]** The slot intervals of the chains `c`, `c'` in the slot order `hs` interleave, `c`
first. -/
def chainsCross {α : Type*} [DecidableEq α] (hs : List α) (c c' : α × α) : Bool :=
  decide (min (hs.idxOf c.1) (hs.idxOf c.2) < min (hs.idxOf c'.1) (hs.idxOf c'.2) ∧
    min (hs.idxOf c'.1) (hs.idxOf c'.2) < max (hs.idxOf c.1) (hs.idxOf c.2) ∧
    max (hs.idxOf c.1) (hs.idxOf c.2) < max (hs.idxOf c'.1) (hs.idxOf c'.2))

/-- **[GE.E11l] Number of crossings** of the chains `cs` in the slot order `hs`. Each unordered
pair counts
once, since [GE.E11k] holds in at most one of its two orders. -/
def chainCrossings {α : Type*} [DecidableEq α] (hs : List α) (cs : List (α × α)) : ℕ :=
  ((cs.product cs).filter fun x => chainsCross hs x.1 x.2).length

/-- **[GE.E11m] Fermion-ordering sign** of the target factor (Q-IDFERM (a), project lead
2026-12-25): `(−1)^c`, with
`c` the number of crossings [GE.E11l] of the open quark chains [GE.E11j] in the slot order
[GE.E11]. -/
noncomputable def fermionOrderSign (t : Term Γ) (vT : Fin Γ.g.nV) : ℂ :=
  (-1) ^ chainCrossings (targetFactorEdges t vT) (legChains vT)

/-- **[GE.E11] Target factor:** the target amplitude evaluated in the order of
`targetFactorEdges`, times the fermion-ordering sign [GE.E11m] of the open quark chains.
Old → new (Q-IDFERM (a), project lead 2026-12-25): `targetFactorOn …` → `fermionOrderSign t vT *
targetFactorOn …`. The sign is `+1` for a single chain, so for every target with two or three legs
([GE.E11n5], [GE.E11n7]). With it the exchange of the labels of two identical legs, which changes the
sign of `T.amp` ([G.29g]), leaves the value unchanged ([GE.E11u]). -/
noncomputable def targetFactor (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (vT : Fin Γ.g.nV) :
    ℂ :=
  fermionOrderSign t vT * targetFactorOn t σ ℓ (targetFactorEdges t vT)

/-- **[GE.E11n]** The ordering sign depends on the term only through the slot order. -/
theorem fermionOrderSign_congr {t t' : Term Γ} {vT : Fin Γ.g.nV}
    (h : targetFactorEdges t vT = targetFactorEdges t' vT) :
    fermionOrderSign t vT = fermionOrderSign t' vT := by
  rw [fermionOrderSign, h, fermionOrderSign]

/-- **[GE.E11n1]** The ordering sign has norm one. -/
theorem norm_fermionOrderSign (t : Term Γ) (vT : Fin Γ.g.nV) : ‖fermionOrderSign t vT‖ = 1 := by
  simp [fermionOrderSign]

/-- **[GE.E11n2]** The ordering sign is not zero. -/
theorem fermionOrderSign_ne_zero (t : Term Γ) (vT : Fin Γ.g.nV) : fermionOrderSign t vT ≠ 0 := by
  simp [fermionOrderSign]

/-- **[GE.E11n3]** The square of the ordering sign is one. -/
theorem fermionOrderSign_sq (t : Term Γ) (vT : Fin Γ.g.nV) : fermionOrderSign t vT ^ 2 = 1 := by
  rw [fermionOrderSign, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- **[GE.E11n4]** A single chain crosses nothing. -/
theorem chainCrossings_of_length_le_one {α : Type*} [DecidableEq α] (hs : List α)
    (cs : List (α × α)) (h : cs.length ≤ 1) : chainCrossings hs cs = 0 := by
  match cs, h with
  | [], _ => rfl
  | [c], _ => simp [chainCrossings, chainsCross, List.product]

/-- **[GE.E11n5]** The ordering sign is `+1` if at most one target half-edge emits a quark. -/
theorem fermionOrderSign_eq_one (t : Term Γ) (vT : Fin Γ.g.nV)
    (h : ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ => true | _ => false).length ≤ 1) :
    fermionOrderSign t vT = 1 := by
  rw [fermionOrderSign, chainCrossings_of_length_le_one, pow_zero]
  exact (List.length_filter_le _ _).trans ((List.length_map _).trans_le h)

/-- **[GE.E11n6]** The ends of the chains [GE.E11j] are target half-edges. -/
theorem mem_hList_of_mem_legChains {vT : Fin Γ.g.nV} {c : Fin Γ.g.nH × Fin Γ.g.nH}
    (h : c ∈ legChains vT) : c.1 ∈ hList Γ vT ∧ c.2 ∈ hList Γ vT := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
  exact ⟨(List.mem_filter.mp ha).1, by simpa [hList] using h2⟩

/-- **[GE.E11n7]** The ordering sign is `+1` for at most three target slots: two crossing chains need
four. -/
theorem fermionOrderSign_eq_one_of_edges (t : Term Γ) (vT : Fin Γ.g.nV)
    (hl : (targetFactorEdges t vT).length ≤ 3) : fermionOrderSign t vT = 1 := by
  have h0 : chainCrossings (targetFactorEdges t vT) (legChains vT) = 0 := by
    refine List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun x hx => ?_)
    obtain ⟨c, c'⟩ := x
    obtain ⟨hc, hc'⟩ := List.pair_mem_product.mp hx
    have lt : ∀ y ∈ hList Γ vT, (targetFactorEdges t vT).idxOf y < 3 := fun y hy =>
      (List.idxOf_lt_length_iff.mpr ((mem_targetFactorEdges t vT y).mpr hy)).trans_le hl
    have a1 := lt _ (mem_hList_of_mem_legChains hc).1
    have a2 := lt _ (mem_hList_of_mem_legChains hc).2
    have b1 := lt _ (mem_hList_of_mem_legChains hc').1
    have b2 := lt _ (mem_hList_of_mem_legChains hc').2
    simp only [chainsCross, decide_eq_true_eq]
    omega
  rw [fermionOrderSign, h0, pow_zero]

/-- **[GE.E11n7a]** The ordering sign is `+1` for a target with at most three legs. -/
theorem fermionOrderSign_eq_one_of_length (t : Term Γ) (vT : Fin Γ.g.nV)
    (h : (hList Γ vT).length ≤ 3) : fermionOrderSign t vT = 1 := by
  have hl : (targetFactorEdges t vT).length ≤ 3 := by
    refine (List.Subperm.length_le ?_).trans h
    refine List.subperm_of_subset ?_ fun x hx => (mem_targetFactorEdges t vT x).mp hx
    have hn : (hList Γ vT).Nodup := (List.nodup_finRange _).filter _
    dsimp only [targetFactorEdges]
    split
    · exact (List.mergeSort_perm _ _).nodup_iff.mpr hn
    · split
      · refine (hn.filter _).append (hn.filter _) fun x hx hy => ?_
        have h1 := (List.mem_filter.mp hx).2
        have h2 := (List.mem_filter.mp hy).2
        simp_all
      · exact hn
  exact fermionOrderSign_eq_one_of_edges t vT hl

/-- **[GE.E11n8]** The target factor without its sign, for at most one quark-emitting leg. -/
theorem targetFactor_eq_on (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (vT : Fin Γ.g.nV)
    (h : ((hList Γ vT).filter fun h =>
      match Γ.g.field h with | .quark _ => true | _ => false).length ≤ 1) :
    targetFactor t σ ℓ vT = targetFactorOn t σ ℓ (targetFactorEdges t vT) := by
  rw [targetFactor, fermionOrderSign_eq_one t vT h, one_mul]

/-- **[GE.E11n9]** The target factor without its sign, for at most three target legs. -/
theorem targetFactor_eq_on_of_length (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ)
    (vT : Fin Γ.g.nV) (h : (hList Γ vT).length ≤ 3) :
    targetFactor t σ ℓ vT = targetFactorOn t σ ℓ (targetFactorEdges t vT) := by
  rw [targetFactor, fermionOrderSign_eq_one_of_length t vT h, one_mul]

/-- **[GE.E11n10]** The target factor on a known slot list with at most three slots. -/
theorem targetFactor_eq_on_of_edges {t : Term Γ} {vT : Fin Γ.g.nV} {hs : List (Fin Γ.g.nH)}
    (he : targetFactorEdges t vT = hs) (hl : hs.length ≤ 3) (σ : Assign Γ) (ℓ : FullLoop Γ) :
    targetFactor t σ ℓ vT = targetFactorOn t σ ℓ hs := by
  rw [targetFactor, fermionOrderSign_eq_one_of_edges t vT (he ▸ hl), one_mul, he]

/-- **[GE.E12] Next quark line** along the fermion flow: from the outgoing half-edge `ho` (field
`quark`), the outgoing quark half-edge at the next vertex (`none` at the target or if none). -/
def nextQuark (ho : Fin Γ.g.nH) : Option (Fin Γ.g.nH) :=
  let w := Γ.g.vtx (Γ.g.pair ho)
  if Γ.g.kind w = .target then none else
  match Γ.g.field ho with
  | .quark f => findField Γ w (.quark f) 0
  | _ => none

/-- **[GE.E12a]** Walk `n` steps along the fermion flow. -/
def walkQuark : ℕ → Fin Γ.g.nH → List (Fin Γ.g.nH)
  | 0, _ => []
  | n + 1, h => match nextQuark h with
    | some h' => h' :: walkQuark n h'
    | none => []

/-- **[GE.E12b1] Number of uncut closed fermion loops:** closed cycles with no `Canon.isCut` line,
counted by their least outgoing quark half-edge (B49 review decision, 2026-12-08). This is
`closedFermionLoops` [GE.E12b] before Q-CUTSIGN (a). -/
def uncutFermionLoops : ℕ :=
  ((List.finRange Γ.g.nH).filter fun h =>
    (match Γ.g.field h with | .quark _ => true | _ => false) &&
    Γ.g.kind (Γ.g.vtx h) != .target &&
    (let w := walkQuark Γ.g.nH h
     w.contains h && w.all fun h' => decide (h ≤ h') && !Canon.isCut Γ h')).length

/-- **[GE.E12b4]** The quark half-edges passed from `h` on, `h` first, at most `n` of them, by the
steps [GE.E11h] of the ordering sign (which pass from one PDF operator vertex to the other). -/
def signWalk : ℕ → Fin Γ.g.nH → List (Fin Γ.g.nH)
  | 0, _ => []
  | n + 1, h => h :: match signNext h with
    | some h' => signWalk n h'
    | none => []

/-- **[GE.E12b5] Side changes at the half-edge `h`** from the side `a` to the side `!a` (`true` is
left of the cut), along the flow: on the line of `h`, if neither end is a target, and in the passage
from its far vertex to the vertex of the next half-edge, which is another vertex only at a PDF
operator. -/
def sideSteps (a : Bool) (h : Fin Γ.g.nH) : ℕ :=
  let v := Γ.g.vtx h
  let w := Γ.g.vtx (Γ.g.pair h)
  (if Γ.g.kind v != .target && Γ.g.kind w != .target && Γ.side v == a && Γ.side w == !a
    then 1 else 0) +
  match signNext h with
  | some h' => if Γ.side w == a && Γ.side (Γ.g.vtx h') == !a then 1 else 0
  | none => 0

/-- **[GE.E12b2] Returns of the open quark chains** (Q-CUTSIGN (a), project lead 2026-12-25): for
each quark half-edge at a target, the smaller one of the numbers of left-to-right and of
right-to-left steps between the vertices visited strictly between the target ends. -/
def openReturns : ℕ :=
  (((List.finRange Γ.g.nH).filter fun h =>
    (match Γ.g.field h with | .quark _ => true | _ => false) &&
    Γ.g.kind (Γ.g.vtx h) == .target).map fun h =>
      min ((signWalk Γ.g.nH h).map (sideSteps true)).sum
        ((signWalk Γ.g.nH h).map (sideSteps false)).sum).sum

/-- **[GE.E12b6a]** The steps [GE.E11h] from `h` return to `h`. -/
def onClosedLine (h : Fin Γ.g.nH) : Bool :=
  (signNext h).any fun h' => (signWalk Γ.g.nH h').contains h

/-- **[GE.E12b6] Closed quark lines** under the steps [GE.E11h], each as the set of its quark
half-edges. No step starts at a line that ends at a target, so they do not pass through one. -/
def closedLines : Finset (Finset (Fin Γ.g.nH)) :=
  (Finset.univ.filter fun h => onClosedLine h = true).image fun h => (signWalk Γ.g.nH h).toFinset

/-- **[GE.E12b6b]** Membership in the closed lines. -/
theorem mem_closedLines {s : Finset (Fin Γ.g.nH)} :
    s ∈ closedLines (Γ := Γ) ↔
      ∃ h, onClosedLine h = true ∧ (signWalk Γ.g.nH h).toFinset = s := by
  simp [closedLines]

/-- **[GE.E12b3] Returns of the closed quark lines** (Q-CUTSIGN (a), project lead 2026-12-25): the
number of right-to-left steps minus one, `0` for an uncut line. -/
def loopReturns : ℕ :=
  ∑ s ∈ closedLines (Γ := Γ), (∑ h ∈ s, sideSteps false h - 1)

/-- **[GE.E12b] Exponent of the quark-line sign** in every evaluator: the number of uncut closed
fermion loops [GE.E12b1] plus the number of returns of the open chains [GE.E12b2] and of the closed
lines [GE.E12b3] across the cut.
Old → new (B49 review decision, 2026-12-08): all closed cycles → cycles with no `Canon.isCut` line.
Old → new (Q-CUTSIGN (a), project lead 2026-12-25): `uncutFermionLoops` → `uncutFermionLoops +
openReturns + loopReturns`. The cut numerators use the positive-energy momentum ([GE.E10a]), so each
right-to-left cut line of the flow lacks a `−1`. One per line is absorbed by convention (the
antiquark correlator, the missing loop sign of a cut loop); the returns are the others. -/
def closedFermionLoops : ℕ :=
  uncutFermionLoops (Γ := Γ) + openReturns (Γ := Γ) + loopReturns (Γ := Γ)

/-- **[GE.E12b7] No step of a quark line from the side `a` to the side `!a`:** no quark line between
non-target vertices goes that way, and quark lines reach PDF operators on the side `!a` only. -/
def noSideStep (Γ : CutGraph nf) (a : Bool) : Bool :=
  (List.finRange Γ.g.nH).all fun h =>
    match Γ.g.field h with
    | .quark _ =>
      !(Γ.g.kind (Γ.g.vtx h) != .target && Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) != .target &&
        Γ.side (Γ.g.vtx h) == a && Γ.side (Γ.g.vtx (Γ.g.pair h)) == !a) &&
      (!isPdfOp (Γ.g.vtx (Γ.g.pair h)) || Γ.side (Γ.g.vtx (Γ.g.pair h)) == !a)
    | _ => true

/-- **[GE.E12b8]** A next half-edge [GE.E11h] is reached by a step [GE.E11f]. -/
theorem signStep_of_signNext {h h' : Fin Γ.g.nH} (e : signNext h = some h') :
    signStep h h' = true := by
  unfold signNext at e
  generalize hl : (List.finRange Γ.g.nH).filter (signStep h) = l at e
  match l, e with
  | [y], e =>
    have hy : y = h' := by simpa [uniqElem] using e
    have := hl ▸ List.mem_singleton_self y
    exact hy ▸ (List.mem_filter.mp this).2

/-- **[GE.E12b8]** The passage to the next half-edge: from a quark half-edge, along a line that does
not end at a target, to a quark half-edge at the same vertex or from a PDF operator to another. -/
theorem signNext_facts {h h' : Fin Γ.g.nH} (e : signNext h = some h') :
    (∃ f, Γ.g.field h = .quark f ∧ Γ.g.field h' = .quark f) ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target ∧ Γ.g.kind (Γ.g.vtx h') ≠ .target ∧
    (Γ.g.vtx h' = Γ.g.vtx (Γ.g.pair h) ∨ isPdfOp (Γ.g.vtx (Γ.g.pair h)) = true) := by
  have hs := signStep_of_signNext e
  simp only [signStep, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
  have hq : ∃ f, Γ.g.field h = .quark f := by
    cases hf : Γ.g.field h <;> simp_all
  obtain ⟨f, hf⟩ := hq
  refine ⟨⟨f, hf, h4.trans hf⟩, h1, ?_⟩
  split at h3
  · rename_i hop
    rw [Bool.and_eq_true] at h3
    refine ⟨fun hk => ?_, .inr hop⟩
    have := h3.1
    simp [isPdfOp, hk] at this
  · have hv := beq_iff_eq.mp h3
    exact ⟨hv ▸ h1, .inl hv⟩

/-- **[GE.E12b9]** Without steps from the side `a`, the count [GE.E12b5] vanishes on quark
half-edges. -/
theorem sideSteps_eq_zero {a : Bool} (hc : noSideStep Γ a = true) {h : Fin Γ.g.nH} {f : Fin nf}
    (hf : Γ.g.field h = .quark f) : sideSteps a h = 0 := by
  have h0 := List.all_eq_true.mp hc h (List.mem_finRange _)
  simp only [hf, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h0
  obtain ⟨h1, h2⟩ := h0
  unfold sideSteps
  simp only
  rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true), zero_add]
  cases e : signNext h with
  | none => rfl
  | some h' =>
    refine ite_eq_right fun hx => ?_
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hx
    rcases (signNext_facts e).2.2.2 with hv | hop
    · rw [hv, hx.1] at hx; cases a <;> simp at hx
    · rcases h2 with h2 | h2
      · rw [hop] at h2; cases h2
      · rw [hx.1] at h2; cases a <;> simp at h2

/-- **[GE.E12b10]** A half-edge on a walk [GE.E12b4] is reached by steps, and is a quark half-edge
if the first one is. -/
theorem mem_signWalk {n : ℕ} {h k : Fin Γ.g.nH} (hk : k ∈ signWalk n h) :
    Relation.ReflTransGen (fun x y => signNext x = some y) h k ∧
      ∀ f, Γ.g.field h = .quark f → Γ.g.field k = .quark f := by
  induction n generalizing h with
  | zero => simp [signWalk] at hk
  | succ n ih =>
    unfold signWalk at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨.refl, fun _ e => e⟩
    · cases e : signNext h with
      | none => simp [e] at hk
      | some h' =>
        rw [e] at hk
        obtain ⟨i1, i2⟩ := ih hk
        refine ⟨.head e i1, fun f hf => i2 f ?_⟩
        obtain ⟨f', h1, h2⟩ := (signNext_facts e).1
        rw [h2, ← h1, hf]

/-- **[GE.E12b11]** On a closed line each half-edge is reached from each other one. -/
theorem reach_back {h k : Fin Γ.g.nH}
    (hc : Relation.TransGen (fun x y => signNext x = some y) h h)
    (hk : Relation.ReflTransGen (fun x y => signNext x = some y) h k) :
    Relation.TransGen (fun x y => signNext x = some y) k h := by
  induction hk with
  | refl => exact hc
  | tail _ e ih =>
    obtain ⟨c, e', hr⟩ := Relation.TransGen.head'_iff.mp ih
    rw [e] at e'
    cases e'
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with rfl | ht
    · exact hc
    · exact ht

/-- **[GE.E12b12]** Without left-to-right steps, a walk that starts on the left stays there. -/
theorem side_of_reach (hc : noSideStep Γ true = true) {h k : Fin Γ.g.nH}
    (hk : Relation.ReflTransGen (fun x y => signNext x = some y) h k)
    (hn : Γ.g.kind (Γ.g.vtx h) ≠ .target) (hs : Γ.side (Γ.g.vtx h) = true) :
    Γ.g.kind (Γ.g.vtx k) ≠ .target ∧ Γ.side (Γ.g.vtx k) = true := by
  induction hk with
  | refl => exact ⟨hn, hs⟩
  | tail _ e ih =>
    obtain ⟨⟨f, hf, _⟩, h1, h2, _⟩ := signNext_facts e
    have h0 := sideSteps_eq_zero hc hf
    unfold sideSteps at h0
    simp only [e, ih.2, bne_iff_ne.mpr ih.1, bne_iff_ne.mpr h1, Bool.true_and, beq_self_eq_true] at h0
    refine ⟨h2, ?_⟩
    revert h0
    cases Γ.side (Γ.g.vtx (Γ.g.pair _)) <;> cases Γ.side (Γ.g.vtx _) <;> simp

/-- **[GE.E12b13] No returns** if the quark lines cross the cut in one direction only. -/
theorem returns_eq_zero {a : Bool} (hc : noSideStep Γ a = true) :
    openReturns (Γ := Γ) = 0 ∧ loopReturns (Γ := Γ) = 0 := by
  constructor
  · refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
    have hf : ∃ f, Γ.g.field h = .quark f := by
      have := (List.mem_filter.mp hh).2
      cases hf : Γ.g.field h <;> simp_all
    obtain ⟨f, hf⟩ := hf
    have h0 : ((signWalk Γ.g.nH h).map (sideSteps a)).sum = 0 :=
      List.sum_eq_zero fun y hy => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
        exact sideSteps_eq_zero hc ((mem_signWalk hk).2 f hf)
    cases a
    · rw [h0, Nat.min_zero]
    · rw [h0, Nat.zero_min]
  · refine Finset.sum_eq_zero fun s hs => ?_
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
    have hh := (Finset.mem_filter.mp hh).2
    unfold onClosedLine at hh
    cases e : signNext h with
    | none => rw [e] at hh; cases hh
    | some h' =>
      rw [e, Option.any_some] at hh
      have hcyc : Relation.TransGen (fun x y => signNext x = some y) h h :=
        .head' e (mem_signWalk (List.contains_iff_mem.mp hh)).1
      obtain ⟨f, hf, -⟩ := (signNext_facts e).1
      rw [Finset.sum_eq_zero, Nat.zero_sub]
      intro k hk
      obtain ⟨hr, hq⟩ := mem_signWalk (List.mem_toFinset.mp hk)
      cases a with
      | false => exact sideSteps_eq_zero hc (hq f hf)
      | true =>
        have hkc := reach_back hcyc hr
        obtain ⟨k', e', hr'⟩ := Relation.TransGen.head'_iff.mp (hkc.trans_left hr)
        obtain ⟨m, _, em⟩ := Relation.TransGen.tail'_iff.mp (hkc.trans_left hr)
        have hkt := (signNext_facts em).2.2.1
        have hk't := (signNext_facts e').2.2.1
        have h0 := sideSteps_eq_zero hc (hq f hf)
        by_contra hne
        have hl : Γ.side (Γ.g.vtx k') = true → Γ.side (Γ.g.vtx k) = true := fun hs =>
          (side_of_reach hc hr' hk't hs).2
        unfold sideSteps at h0 hne
        simp only [e', bne_iff_ne.mpr hkt, bne_iff_ne.mpr (signNext_facts e').2.1,
          Bool.true_and] at h0 hne
        revert h0 hne hl
        cases Γ.side (Γ.g.vtx k) <;> cases Γ.side (Γ.g.vtx (Γ.g.pair k)) <;>
          cases Γ.side (Γ.g.vtx k') <;> simp

/-- **[GE.E12b14]** The exponent is the old count [GE.E12b1] if the quark lines cross the cut in one
direction only. -/
theorem closedFermionLoops_eq_uncut {a : Bool} (hc : noSideStep Γ a = true) :
    closedFermionLoops (Γ := Γ) = uncutFermionLoops (Γ := Γ) := by
  rw [closedFermionLoops, (returns_eq_zero hc).1, (returns_eq_zero hc).2]
  rfl

/-- **[GE.E12b15]** Without closed quark walks there is no uncut closed loop. -/
theorem uncutFermionLoops_eq_zero (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) :
    uncutFermionLoops (Γ := Γ) = 0 := by
  unfold uncutFermionLoops
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro h _
  simp [ha h]

/-- **[GE.E12b16]** The exponent is `0` without closed quark walks if the quark lines cross the cut
in one direction only. -/
theorem closedFermionLoops_eq_zero_of_oneWay {a : Bool}
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h) (hc : noSideStep Γ a = true) :
    closedFermionLoops (Γ := Γ) = 0 :=
  (closedFermionLoops_eq_uncut hc).trans (uncutFermionLoops_eq_zero ha)

/-- **[GE.E12b16a]** The exponent is `0` without uncut loops if the quark lines cross the cut in one
direction only. -/
theorem closedFermionLoops_of_uncut {a : Bool} (hc : noSideStep Γ a = true)
    (h : uncutFermionLoops (Γ := Γ) = 0) : closedFermionLoops (Γ := Γ) = 0 :=
  (closedFermionLoops_eq_uncut hc).trans h

/-- **[GE.E13b] Sign of the antiquark operator rule** (decision Q-G8, project lead 2026-12-04). It
is fixed by the tree-level normalization `f⁽⁰⁾_{q̄/q̄} = δ(1 − ξ)`, not by hand. With the
antiquark correlator `Φ̄_{ab} = ∫ e^{ik·z} ⟨ψ_b(0) ψ̄_a(z)⟩` of G.29 (Collins's `ψψ̄` order), an
antiquark of momentum `p` gives `Φ̄_{ab} ∝ v_b v̄_a`. The spin sum `Σ v v̄ = p̸` then gives
`Σ_{ab} (γ⁺/2)_{ab} p̸_{ba} = tr(γ⁺p̸)/2 = 2p⁺ > 0`, the same as the quark's
`tr[(γ⁺/2) u ū] = 2p⁺`, so `s = +1`. Agent H's Born check H.B1 (`F₂⁽⁰⁾ = x Σ e_q² (f_q + f_q̄)`)
confirms it on the DIS side. The `−1` of `f_q(ξ) = −f_q̄(−ξ)` belongs to writing `f_q̄` through the
quark correlator, not to this rule. -/
def antiquarkOpSign : ℂ := 1

/-- **[GE.E13c] Tree-level normalization of the quark operator rule:** for a quark of momentum
`p` (spin sum `Σ u ū = p̸`, `T.amp_{ab} ∝ (u ū)_{ab}`), the rule `(γ⁺/2)[hR, hL]` of [GE.E13a] gives
`Σ_{ab} (γ⁺/2)_{ba} p̸_{ab} = 2p⁺`, the normalization of `f⁽⁰⁾_{q/q} = δ(1 − ξ)`. -/
theorem quark_tree_norm (p : LC) :
    ∑ a : Fin 4, ∑ b : Fin 4,
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) b a * (D4.γ (cvec p)) a b = 2 * p.plus := by
  have h := DiracTraceRules.tr_two D4 (cvec ⟨0, 1, 0⟩) (cvec p)
  have e : ∑ a : Fin 4, ∑ b : Fin 4,
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) b a * (D4.γ (cvec p)) a b =
      (1 / 2 : ℂ) * D4.tr (D4.γ (cvec ⟨0, 1, 0⟩) * D4.γ (cvec p)) := by
    rw [Finset.sum_comm]
    simp [D4, DiracModelD.rules, Matrix.trace, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [e, h]
  simp only [D4, DiracModelD.rules]
  rw [g_cvec]
  simp [LC.dot]
  ring

/-- **[GE.E13d] The antiquark sign is fixed by the tree-level normalization** (decision Q-G8): for
an antiquark of momentum `p`, `Φ̄_{ab} ∝ v_b v̄_a = (v v̄)_{ba}` and `Σ v v̄ = p̸`, so the rule
`s · (γ⁺/2)[hL, hR]` of [GE.E13a] gives `s · Σ_{ab} (γ⁺/2)_{ab} p̸_{ba}`. With
`s = antiquarkOpSign` this is `2p⁺`, the same as the quark's [GE.E13c], i.e.
`f⁽⁰⁾_{q̄/q̄} = +δ(1 − ξ)`. Since `Σ_{ab} (γ⁺/2)_{ab} p̸_{ba} = 2p⁺ ≠ 0` for `p⁺ ≠ 0`, `s = +1` is the
only sign with this normalization ([GE.E13e]). -/
theorem antiquark_tree_norm (p : LC) :
    antiquarkOpSign * ∑ a : Fin 4, ∑ b : Fin 4,
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) a b * (D4.γ (cvec p)) b a = 2 * p.plus := by
  have h := DiracTraceRules.tr_two D4 (cvec ⟨0, 1, 0⟩) (cvec p)
  have e : ∑ a : Fin 4, ∑ b : Fin 4,
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) a b * (D4.γ (cvec p)) b a =
      (1 / 2 : ℂ) * D4.tr (D4.γ (cvec ⟨0, 1, 0⟩) * D4.γ (cvec p)) := by
    simp [D4, DiracModelD.rules, Matrix.trace, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [e, h]
  simp only [D4, DiracModelD.rules]
  rw [g_cvec]
  simp [antiquarkOpSign, LC.dot]
  ring

/-- **[GE.E13e] Uniqueness of the antiquark sign:** any `s` that gives the antiquark tree the
quark's normalization [GE.E13c] at one momentum with `p⁺ ≠ 0` is `antiquarkOpSign`. -/
theorem antiquarkOpSign_unique (s : ℂ) (p : LC) (hp : p.plus ≠ 0)
    (hs : s * ∑ a : Fin 4, ∑ b : Fin 4,
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) a b * (D4.γ (cvec p)) b a = 2 * p.plus) :
    s = antiquarkOpSign := by
  have h1 := antiquark_tree_norm p
  have hne : (2 * p.plus : ℂ) ≠ 0 := by
    have : (p.plus : ℂ) ≠ 0 := by exact_mod_cast hp
    exact mul_ne_zero two_ne_zero this
  have hS : ∑ a : Fin 4, ∑ b : Fin 4,
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) a b * (D4.γ (cvec p)) b a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact hne h1.symm
  exact mul_right_cancel₀ hS (hs.trans h1.symm)

/-- **[GE.E13a] PDF operator factor** (Q7, decision on H's Born ledger): the operator pair
`ψ̄ (γ⁺/2) W … W ψ` contributes `γ⁺/2` once, between the Dirac label of the quark entering the
left operator vertex (`hL`) and that of the quark leaving the right one (`hR`):
`(γ⁺/2)[hR, hL]`, consistent with `f_q = ∫ d⁴k/(2π)⁴ δ(k⁺ − ξP⁺) tr[(γ⁺/2) T.amp(k)]` and G.29's
`T.amp_ij = Φ_ij`. Antiquark operator (decision Q-G8, project lead 2026-12-04): the transpose
`s · (γ⁺/2)[hL, hR]`, with `s` [GE.E13b]. The gluon operator is not written yet (`0`). -/
noncomputable def opFactor (σ : Assign Γ) : ℂ :=
  let ops := (List.finRange Γ.g.nV).filter fun v => isPdfOp v
  let parton : Fin Γ.g.nV → Option (Fin Γ.g.nH) := fun v =>
    ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]?
  match ops.find? (fun v => Γ.side v), ops.find? (fun v => !Γ.side v) with
  | some vL, some vR =>
    match Γ.g.kind vL, parton vL, parton vR with
    | .pdfOp (.quark _), some hL, some hR =>
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (Γ.g.field hR) (σ hR).1)
        (spin4 (Γ.g.field hL) (σ hL).1)
    | .pdfOp (.antiquark _), some hL, some hR =>
      antiquarkOpSign * ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) (spin4 (Γ.g.field hL) (σ hL).1)
        (spin4 (Γ.g.field hR) (σ hR).1)
    | _, _, _ => 0
  | _, _ => 0

/-- **[GE.E13] The pre-integrand** of a term at full loop momenta and `i0 = η`: the labelling
factor `1/(nV!·nH!)` (Q-D2), the sign `(−1)^{#closed fermion loops}` (Q4), and the sum over index
assignments of the products of the vertex, line, pair-projection and target factors.
* DIS terms (`kin.pdf = none`): times the normalization `1/(4π)` of the hadronic tensor (Q9, Q-G5)
  and the projector weights [GE.E7] summed over the photon slots;
* PDF terms: no `1/(4π)` and no photon weights (Agent H's Born ledger); times the operator
  factor [GE.E13a].
B65 (n), lead 2026-12-14: terms of [RG.11.d8] now carry at most one pair projection ([RG.11.d7]),
old → new: the product of two pair factors in a nested approximator term → a single pair
factor from the retained projection. -/
noncomputable def preIntegrand (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ) : ℂ :=
  let tE := t
  let t := t.factorTerm
  let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
  let vT : Option (Fin Γ.g.nV) := (List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target
  let body : Fin 4 → Fin 4 → Assign Γ → ℂ := fun ρL ρR σ =>
    (∏ v, vertexFactor t σ ℓ ρL ρR v) *
    (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH =>
        h < Γ.g.pair h ∧ h ∉ pairEdges t), lineFactor t σ ℓ η h) *
    (t.pairProj.map (pairFactor t σ ℓ η)).prod *
    (match vT with
      | some v => targetFactor tE σ ℓ v
      | none => 1)
  match t.kin.pdf with
  | none =>
    label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ ρL : Fin 4, ∑ ρR : Fin 4,
        photonWeight 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i ρL ρR * ∑ σ : Assign Γ, body ρL ρR σ
  | some _ =>
    label * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * ∑ σ : Assign Γ, body 0 0 σ * opFactor σ

/-- **[GE.E14b] Free loops:** those whose minus component is integrated (virtual loops by
residues, target-leg loops and the eikonal-cut loop by Lebesgue, Q-G3). -/
abbrev FreeLoop (t : Term Γ) : Type := {j : Fin Γ.g.loops // cutLoop t j = false}

/-- **[GE.E29g] Virtual free loops** (B37 (a2)): the free loops that are neither target-leg
loops [GE.E8a] nor eikonal-cut loops [GE.E8c]; their `l⁻` is damped in [LF.27a]. -/
def virtFree (t : Term Γ) (j : FreeLoop t) : Bool := !tgtLoop t j.1 && !eikCoord t.route j.1

/-- **[GE.E14i] Momenta before the cut step:** the light-front variables, the free minus
components, and `0` for the minus components of the solve loops [GE.E14g]. -/
noncomputable def freePart (t : Term Γ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) : FullLoop Γ :=
  fun j => ⟨(ℓ j).1, if h : cutLoop t j = true then 0 else m ⟨j, by simpa using h⟩, (ℓ j).2⟩

/-- **[GE.E14] On-shell minus component of a cut line** in `d` dimensions. Its momentum
`p = Σⱼ loopCoeff h j ℓⱼ + qCoeff h q`, plus `c l_reg` (`c` from [GE.E21a] for the regulated
direction `dir`, `l_reg² = lsq`), is on shell when `p⁻ = (p_T² − c² l_reg²)/(2p⁺)` ([LF.7]; in four
dimensions `lsq = 0`). The plus and transverse components do not depend on the minus components.
Every cut line whose momentum depends on the hard loop gets its `l_reg²`, not only the hard loop's
own line (Agent H's review of #24, 2026-12-04). -/
noncomputable def cutTarget (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (L : FullLoop Γ)
    (h : Fin Γ.g.nH) : ℝ :=
  let p := lineMomentum t.route t.kin.q h L
  LF.onShellMinus p.plus p.perp - (ltCoeff t dir h).re ^ 2 * lsq / (2 * p.plus)

/-- **[GE.E14h] Cut matrix:** row `i` is cut line `i` [GE.E14f], column `i'` is solve loop `i'`
[GE.E14g], and the entry is the line's coefficient on that loop (`0` for a missing solve loop). -/
noncomputable def cutMat (t : Term Γ) :
    Matrix (Fin (cutReps (Γ := Γ)).length) (Fin (cutReps (Γ := Γ)).length) ℝ :=
  fun i i' => match (solveLoops t)[(i' : ℕ)]? with
    | some j => (t.route.loopCoeff ((cutReps (Γ := Γ)).get i) j : ℝ)
    | none => 0

/-- **[GE.E14n] The hard cut line** of a term with `hardPlus = some k` [GE.E14m]: the index of the
unique cut line [GE.E14f] whose substituted momentum (`lsub`) depends on `ℓₖ⁺`, provided no other
cut line's exact momentum depends on loop `k`; `none` otherwise. -/
noncomputable def hardCut (t : Term Γ) (k : Fin Γ.g.loops) :
    Option (Fin (cutReps (Γ := Γ)).length) :=
  open Classical in
  let reps := cutReps (Γ := Γ)
  match (List.finRange reps.length).filter (fun i => decide (plusCoeff t k (reps.get i) ≠ 0)) with
  | [i] =>
    if (List.finRange reps.length).all
        (fun i' => i' == i || t.route.loopCoeff (reps.get i') k == 0) then some i else none
  | _ => none

/-- **[GE.E14q] The hard cut line of a term:** [GE.E14n] for the term's `hardPlus` loop; `none`
without `hardPlus`. -/
noncomputable def hardCutOf (t : Term Γ) : Option (Fin (cutReps (Γ := Γ)).length) :=
  t.hardPlus.bind (hardCut t)

/-- **[GE.E14u] The term whose photon momentum a cut line reads** in its on-shell condition and its Jacobian
(B126 (B), project lead 2026-12-23). In a term with a hard cut line [GE.E14q] every other cut line reads the factor term
[GE.12.h1], so the cut conditions and the hard factors use one photon momentum `q̂`; lines of the collinear part carry no
`q` ([GE.7v]), so no rule for them is needed. The hard cut line keeps `t`: its on-shell condition with `q̂` is in [GE.E14m],
[GE.E15m6], and its exact solve is only the coordinate map `ℓₖ⁺ ↦ k⁻` of [GE.E14m]. Without a hard cut line (exact graphs,
PDF graphs) it is `t`. -/
noncomputable def cutTerm (t : Term Γ) (i : Fin (cutReps (Γ := Γ)).length) : Term Γ :=
  { t with kin := match hardCutOf t with
      | none => t.kin
      | some i' => if i = i' then t.kin else t.factorTerm.kin }

/-- **[GE.E14u1]** Without a hard cut line every cut line reads the term itself: nothing changes for exact terms. -/
theorem cutTerm_of_none (t : Term Γ) (h : hardCutOf t = none) (i : Fin (cutReps (Γ := Γ)).length) :
    cutTerm t i = t := by
  unfold cutTerm
  rw [h] <;> rfl

/-- **[GE.E14u2]** A term without `hardPlus` has no hard cut line. -/
theorem cutTerm_of_hardPlus_none (t : Term Γ) (h : t.hardPlus = none) (i : Fin (cutReps (Γ := Γ)).length) :
    cutTerm t i = t :=
  cutTerm_of_none t (by simp [hardCutOf, h]) i

/-- **[GE.E14u3]** The hard cut line reads the term itself. -/
theorem cutTerm_of_hard (t : Term Γ) {i : Fin (cutReps (Γ := Γ)).length} (h : hardCutOf t = some i) :
    cutTerm t i = t := by
  unfold cutTerm
  rw [h]
  dsimp only
  rw [ite_eq_left rfl] <;> rfl

/-- **[GE.E14u4]** With a single cut line nothing changes: it is the hard one, or there is none (`k ≤ 1`). -/
theorem cutTerm_of_subsingleton [Subsingleton (Fin (cutReps (Γ := Γ)).length)] (t : Term Γ)
    (i : Fin (cutReps (Γ := Γ)).length) : cutTerm t i = t := by
  cases h : hardCutOf t with
  | none => exact cutTerm_of_none t h i
  | some i' => exact cutTerm_of_hard t (by rw [h, Subsingleton.elim i i'])

/-- **[GE.E14u6]** [GE.E14u4] from the number of cut lines. -/
theorem cutTerm_of_length_le_one (t : Term Γ) (h : (cutReps (Γ := Γ)).length ≤ 1)
    (i : Fin (cutReps (Γ := Γ)).length) : cutTerm t i = t := by
  haveI : Subsingleton (Fin (cutReps (Γ := Γ)).length) := ⟨fun a b => Fin.ext (by omega)⟩
  exact cutTerm_of_subsingleton t i

/-- **[GE.E14u5]** The other cut lines of a term with a hard cut line read the factor term. -/
theorem cutTerm_of_ne (t : Term Γ) {i i' : Fin (cutReps (Γ := Γ)).length} (h : hardCutOf t = some i') (hne : i ≠ i') :
    cutTerm t i = t.factorTerm := by
  unfold cutTerm
  rw [h]
  dsimp only
  rw [ite_eq_right hne] <;> rfl

/-- **[GE.E14j] The solved minus components.** The cut lines' minus components are linear in the
solve loops' ones: `pᵢ⁻ = pᵢ⁻(free part) + Σ_{i'} A i i' m_{i'}`. So the cut `δ⁺` fix
`m = A⁻¹ (p⁻_on − p⁻(free part))` [GE.E14], [GE.E14i] (`A⁻¹ = 0` if `A` is singular). Old → new (B126 (B),
project lead 2026-12-23): photon momentum of row `i`, `t.kin.q` → `(cutTerm t i).kin.q` [GE.E14u]. -/
noncomputable def cutSolve (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : Fin (cutReps (Γ := Γ)).length → ℝ :=
  let L0 := freePart t ℓ m
  Matrix.mulVec (cutMat t)⁻¹ fun i =>
    cutTarget (cutTerm t i) dir lsq L0 ((cutReps (Γ := Γ)).get i) -
      (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i) L0).minus

/-- **[GE.E14c] Full loop momenta in `d` dimensions** (and in four dimensions at `dir = 0`,
`lsq = 0`): the light-front variables, the free minus components, and the solved ones
[GE.E14j]. (Old: each cut coordinate's minus component from its own `δ⁺`; the two agree when every
cut line is a coordinate with coefficient `1` and the cut lines share no loop.) -/
noncomputable def assembleD (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : FullLoop Γ :=
  fun j => ⟨(ℓ j).1,
    if h : cutLoop t j = true then
      (if hi : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length then
        cutSolve t dir lsq ℓ m ⟨_, hi⟩ else 0)
    else m ⟨j, by simpa using h⟩, (ℓ j).2⟩

/-- **[GE.E14d] Four-dimensional full loop momenta:** [GE.E14c] at `dir = 0`, `lsq = 0`. -/
noncomputable def assemble (t : Term Γ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) : FullLoop Γ :=
  assembleD t 0 0 ℓ m

/-- **[GE.E14a] Cut Jacobian:** `∏ᵢ 2π δ⁺(pᵢ²)` integrated against the solve loops' minus
components leaves `∏ᵢ π θ(pᵢ⁺)/pᵢ⁺ / |det A|` ([LF.10]; `pᵢ` flows from the left of the cut to the
right), with `A` the cut matrix [GE.E14h]. It is `0` if `A` is singular. The hard cut line
[GE.E14q] of a `hardPlus` term is left out of the product: its factor, without the exact `θ(p⁺)`,
is in [GE.E14m] (tail decision, project lead 2026-12-06 on #40). (Old: `∏ⱼ π θ(p⁺)/p⁺` over
the cut coordinate lines; before 2026-12-06 the hard cut line's `π θ(p⁺)/p⁺` was in the product.)
Old → new (B126 (B), project lead 2026-12-23): photon momentum `t.kin.q` → `(cutTerm t i).kin.q` [GE.E14u]. -/
noncomputable def cutJac (t : Term Γ) (ℓ : LoopMomenta Γ) : ℝ :=
  (∏ i, if hardCutOf t = some i then 1 else LF.cutFactor
      (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i) (fullOf ℓ 0)).plus) *
    |(cutMat t).det|⁻¹

/-- **[GE.E14l] Slope of the exact solve in a plus component:** `∂m_{i'}/∂ℓₖ⁺` of the solved minus
components [GE.E14j], at fixed transverse components and other plus components. Each on-shell
`pᵢ⁻` [GE.E14] scales like `1/pᵢ⁺`, so `∂pᵢ⁻_on/∂ℓₖ⁺ = −(pᵢ⁻_on/pᵢ⁺) · loopCoeff i k`. The free part
[GE.E14i] does not depend on `ℓₖ⁺`, so `∂m/∂ℓₖ⁺` is `A⁻¹` applied to that vector. -/
noncomputable def cutSlope (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (L : FullLoop Γ)
    (k : Fin Γ.g.loops) : Fin (cutReps (Γ := Γ)).length → ℝ :=
  Matrix.mulVec (cutMat t)⁻¹ fun i =>
    let h := (cutReps (Γ := Γ)).get i
    (cutTarget t dir lsq L h / (lineMomentum t.route t.kin.q h L).plus) *
      (-(t.route.loopCoeff h k : ℝ))

/-- **[GE.E14m] B24 (a): on-shell hard kinematics and its Jacobian** (decision of the project lead,
2026-12-04, option (a); the region-terms agent's mapping (d), accepted on #11, comment 7430891784).
The result is the momenta at which the term's factors are evaluated, and a Jacobian factor that
multiplies the cut Jacobian [GE.E14a].
* `hardPlus = none`: the solved momenta [GE.E14c] and `1`.
* `hardPlus = some k`, with hard cut line `c*` [GE.E14n] (plus coefficient `α` of loop `k` in its
  substituted momentum [GE.E29a], coefficient `a` in its exact momentum):
  - The hard part's cut final state is put on shell: `p̂² + c² l_reg² = 0` for `c*` (`c` from
    [GE.E21a]), using the factor term [GE.12.h1] (B68 (A)), solved for `k̂⁺ = ((p̂_T² − c² l_reg²)/(2p̂⁻) − p̂⁺|_{k̂⁺=0})/α`. With the region
    projection `k̂ = (k̂⁺, 0, 0_T)` in `lsub`, the virtual cut gives `k̂⁺ = −q⁺`, and the real cut
    `k̂⁺ = −q⁺ + l⁺ + l_T²/(2(q⁻ − l⁻))` (non-affine).
  - The momenta are the solved ones [GE.E14c] with loop `k`'s plus component replaced by `k̂⁺`. The
    hard factors, through `vsub`/`lsub`, see `k̂⁺`; the blob sees `(k̂⁺, k⁻_exact, k_T)`, with
    `k⁻_exact` from the exact Q9 solve at the coordinate `ℓₖ⁺`.
  - The Jacobian factor replaces `c*`'s exact factor `π θ(p⁺)/p⁺ · 1/|a|` (left out of [GE.E14a];
    the column of loop `k` in the cut matrix has the single entry `a`, so `|det A| = |a| |det A'|`)
    by the hard one, `π θ(p̂⁻)/(|α| |p̂⁻|)` (`∫ dk̂⁺ 2π δ(p̂²)`), times `|∂k⁻_exact/∂ℓₖ⁺|` [GE.E14l]:
    the factor is `|a| · π θ(p̂⁻) |∂k⁻_exact/∂ℓₖ⁺| / (|α| |p̂⁻|)`. With it, the outer `∫ dℓₖ⁺`
    over the coordinate becomes `∫ dk⁻` of the blob at fixed `k̂⁺` (the PDF form).
  - The exact `θ(p⁺)` of `c*` is dropped (tail decision, project lead 2026-12-06 on #40, proposed
    by the region-terms agent on #11): the branch `p⁺ ≤ 0` maps onto `k⁻ < −q⁻`, so the term carries
    the full PDF `k⁻` integral, and the tail goes into R.15's remainder (lead's decision on #11).
    (Old: the factor was `|a| |p⁺| θ(p̂⁻) |∂k⁻/∂ℓₖ⁺| / (|α| |p̂⁻|)` times `c*`'s `π θ(p⁺)/p⁺` in
    [GE.E14a], so the range `k⁻ ≤ −q⁻` was missed.)
  - Outside this scope (no hard cut line [GE.E14n], or `k` not a solve loop [GE.E14g]) the factor
    is `0`. The same form is used in four and in `d` dimensions (region-terms agent's question 2
    on #22). -/
noncomputable def hardMap (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ)
    (m : FreeLoop t → ℝ) : FullLoop Γ × ℝ :=
  let L := assembleD t dir lsq ℓ m
  match t.hardPlus with
  | none => (L, 1)
  | some k =>
    match hardCut t k with
    | none => (L, 0)
    | some i =>
      let h := (cutReps (Γ := Γ)).get i
      let L0 : FullLoop Γ := Function.update L k ⟨0, (L k).minus, (L k).perp⟩
      let p0 := t.factorTerm.propMom h L0
      let α := plusCoeff t k h
      let khat : ℝ :=
        ((‖p0.perp‖ ^ 2 - (ltCoeff t dir h).re ^ 2 * lsq) / (2 * p0.minus) - p0.plus) / α
      let slope : ℝ :=
        if cutLoop t k then
          (if hi : (solveLoops t).idxOf k < (cutReps (Γ := Γ)).length then
            cutSlope t dir lsq L k ⟨_, hi⟩ else 0)
        else 0
      (Function.update L k ⟨khat, (L k).minus, (L k).perp⟩,
        |(t.route.loopCoeff h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) * |slope| /
          (|α| * |p0.minus|))

/-- **[GE.E14o]** Without `hardPlus`, [GE.E14m] is the exact solve [GE.E14c] with factor `1`. -/
theorem hardMap_of_none (t : Term Γ) (h : t.hardPlus = none) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    hardMap t dir lsq ℓ m = (assembleD t dir lsq ℓ m, 1) := by
  simp [hardMap, h]

/-- **[GE.E14e]** The graph has a counterterm vertex. -/
def hasCt : Bool := (List.finRange Γ.g.nV).any fun v => (Γ.g.kind v).ctOrder.isSome

/-- **[GE.E14r] Counterterm coefficient** of a term at `ε`: the product over the counterterm
vertices `v` of `kin.ct (kind v) ε` (the scheme's value [G.33]; Q-H1: the vertex rule is linear in
it, [GE.E24i]); `1` on a graph without counterterm vertices. -/
noncomputable def ctCoeff (t : Term Γ) (ε : ℂ) : ℂ :=
  ∏ v, match (Γ.g.kind v).ctOrder with
    | some _ => t.kin.ct (Γ.g.kind v) ε
    | none => 1

/-- **[GE.E14s] Total counterterm order** `Σ_v j_v` of the counterterm vertices. A vertex of
order `j` carries `g_s^{2j}` in [G.8] but no bare-coupling factor `μ^{2jε}` ([H.1], Q-H1). -/
def ctOrderSum : ℕ := ∑ v, ((Γ.g.kind v).ctOrder.getD 0)

/-- **[GE.E15p] The `d = 4` value at finite `i0 = η` in the variables `(ℓ⁺, ℓ_T)`** (the body of
[GE.E15] before B99 (A), project lead 2026-12-22; kept because it is the `ε = 0` value of [GE.E29],
[R.15c.1.h85]): `(2π)^{−4·loops}`, the cut Jacobian
[GE.E14a], and the virtual-loop value [LF.27a] over the free minus components (virtual loops
[GE.E29g] damped; B37 (a2) and h85 (i), project lead 2026-12-14) of the pre-integrand at the
solved momenta [GE.E14d], with the on-shell hard kinematics and its Jacobian factor for a term with
`hardPlus` [GE.E14m] (B24 (a)). For an integrable integrand it is the Lebesgue integral
([LF.27e]). -/
noncomputable def termEvalPlusAt (t : Term Γ) (ℓ : LoopMomenta Γ) (η : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJac t ℓ : ℂ) *
    LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
      ((hardMap t 0 0 ℓ m).2 : ℂ) * preIntegrand t (hardMap t 0 0 ℓ m).1 η

/-- **[GE.E15p1]** If the integrand over the free minus components is integrable, [GE.E15p] is the
Lebesgue integral ([LF.27e]). -/
theorem termEvalPlusAt_of_integrable (t : Term Γ) (ℓ : LoopMomenta Γ) (η : ℝ)
    (hint : MeasureTheory.Integrable fun m : FreeLoop t → ℝ =>
      ((hardMap t 0 0 ℓ m).2 : ℂ) * preIntegrand t (hardMap t 0 0 ℓ m).1 η) :
    termEvalPlusAt t ℓ η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJac t ℓ : ℂ) *
      ∫ m : FreeLoop t → ℝ,
        ((hardMap t 0 0 ℓ m).2 : ℂ) * preIntegrand t (hardMap t 0 0 ℓ m).1 η := by
  rw [termEvalPlusAt, LF.minusValue_eq_integral _ hint]

/-! ### The four-dimensional value in the variables `(ℓ⁻, ℓ_T)` (B99 (A), 4-d side)

Project lead 2026-12-22, `NOTES/design-region-variables.md` §7. The coordinate `(ℓ j).1` of a 4-d DIS
integrand is `ℓⱼ⁻`; cut lines fix plus components, and the free plus components of virtual loops are
integrated by [LF.27a]. The dim-reg values [GE.15] stay in `(ℓ⁺, ℓ_T)`. -/

/-- **[GE.E15m1] Momenta before the cut step in `(ℓ⁻, ℓ_T)`:** the coordinates, the free plus
components `m`, and `0` for the plus components of the solve loops [GE.E14g]. Old → new
(B99 (A), project lead 2026-12-22): [GE.E14i] `(ℓ⁺, m, ℓ_T)` → `(m, ℓ⁻, ℓ_T)`. -/
noncomputable def freePartMinus (t : Term Γ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    FullLoop Γ :=
  fun j => ⟨if h : cutLoop t j = true then 0 else m ⟨j, by simpa using h⟩, (ℓ j).1, (ℓ j).2⟩

/-- **[GE.E15m2] On-shell plus component of a cut line** in `d` dimensions:
`p⁺ = (p_T² − c² l_reg²)/(2p⁻)`, notation as in [GE.E14]. Old → new (B99 (A), project lead
2026-12-22): [GE.E14] `p⁻ = (p_T² − c² l_reg²)/(2p⁺)` → this. -/
noncomputable def cutTargetPlus (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (L : FullLoop Γ)
    (h : Fin Γ.g.nH) : ℝ :=
  let p := lineMomentum t.route t.kin.q h L
  LF.onShellMinus p.minus p.perp - (ltCoeff t dir h).re ^ 2 * lsq / (2 * p.minus)

/-- **[GE.E15m3] The solved plus components** `A⁻¹ (p⁺_on − p⁺(free part))`, with the cut matrix
[GE.E14h] (the same for both components). The row of the hard cut line [GE.E14q] is set to `0`: its
loop's plus component is `k̂⁺` [GE.E15m6], and no other cut line contains that loop [GE.E14n]. Old →
new (B99 (A), project lead 2026-12-22): [GE.E14j] for the minus components → this. Old → new (B126 (B),
project lead 2026-12-23): photon momentum of row `i`, `t.kin.q` → `(cutTerm t i).kin.q` [GE.E14u]. -/
noncomputable def cutSolvePlus (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) : Fin (cutReps (Γ := Γ)).length → ℝ :=
  let L0 := freePartMinus t ℓ m
  Matrix.mulVec (cutMat t)⁻¹ fun i =>
    if hardCutOf t = some i then 0 else
      cutTargetPlus (cutTerm t i) dir lsq L0 ((cutReps (Γ := Γ)).get i) -
        (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i) L0).plus

/-- **[GE.E15m4] Full loop momenta from `(ℓ⁻, ℓ_T)`:** the free plus components and the solved ones
[GE.E15m3]. Old → new (B99 (A), project lead 2026-12-22): [GE.E14c] → this. -/
noncomputable def assembleMinusD (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) : FullLoop Γ :=
  fun j => ⟨if h : cutLoop t j = true then
      (if hi : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length then
        cutSolvePlus t dir lsq ℓ m ⟨_, hi⟩ else 0)
    else m ⟨j, by simpa using h⟩, (ℓ j).1, (ℓ j).2⟩

/-- **[GE.E15m5] Cut Jacobian in `(ℓ⁻, ℓ_T)`:** `∏ᵢ π θ(pᵢ⁻)/pᵢ⁻ / |det A|`, without the hard cut
line [GE.E14q], whose factor is in [GE.E15m6]. Old → new (B99 (A), project lead 2026-12-22):
[GE.E14a] `∏ᵢ π θ(pᵢ⁺)/pᵢ⁺ / |det A|` → this. Old → new (B126 (B), project lead 2026-12-23): photon momentum
`t.kin.q` → `(cutTerm t i).kin.q` [GE.E14u]. -/
noncomputable def cutJacMinus (t : Term Γ) (ℓ : LoopMomenta Γ) : ℝ :=
  (∏ i, if hardCutOf t = some i then 1 else LF.cutFactor
      (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i) (freePartMinus t ℓ 0)).minus) *
    |(cutMat t).det|⁻¹

/-- **[GE.E15m6] On-shell hard kinematics in `(ℓ⁻, ℓ_T)`:** as [GE.E14m], with the same `k̂⁺` from
`p̂² + c² l_reg² = 0` of the hard cut line, and the blob at `(k̂⁺, k⁻, k_T)`, where `k⁻` is the
coordinate. So the factor has no slope: `|a| π θ(p̂⁻)/(|α| |p̂⁻|)`, and `∫ dk⁻` is the outer integral.
Old → new (B99 (A), project lead 2026-12-22): `|a| π θ(p̂⁻) |∂k⁻_exact/∂ℓₖ⁺| / (|α| |p̂⁻|)` at the
exact momenta [GE.E14c] → this. [GE.E14m] itself stays for the dim-reg values [GE.15]. -/
noncomputable def hardMapMinus (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) : FullLoop Γ × ℝ :=
  let L := assembleMinusD t dir lsq ℓ m
  match t.hardPlus with
  | none => (L, 1)
  | some k =>
    match hardCut t k with
    | none => (L, 0)
    | some i =>
      let h := (cutReps (Γ := Γ)).get i
      let L0 : FullLoop Γ := Function.update L k ⟨0, (L k).minus, (L k).perp⟩
      let p0 := t.factorTerm.propMom h L0
      let α := plusCoeff t k h
      let khat : ℝ :=
        ((‖p0.perp‖ ^ 2 - (ltCoeff t dir h).re ^ 2 * lsq) / (2 * p0.minus) - p0.plus) / α
      (Function.update L k ⟨khat, (L k).minus, (L k).perp⟩,
        if cutLoop t k then
          |(t.route.loopCoeff h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) /
            (|α| * |p0.minus|)
        else 0)

/-- **[GE.E15m7]** Without `hardPlus`, [GE.E15m6] is the exact solve [GE.E15m4] with factor `1`. -/
theorem hardMapMinus_of_none (t : Term Γ) (h : t.hardPlus = none) (dir : Fin Γ.g.loops → ℤ)
    (lsq : ℝ) (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) :
    hardMapMinus t dir lsq ℓ m = (assembleMinusD t dir lsq ℓ m, 1) := by
  simp [hardMapMinus, h]

/-- **[GE.E15] The `d = 4` value at finite `i0 = η`**, in the variables `(ℓ⁻, ℓ_T)`, i.e. `(ℓ j).1` is
`ℓⱼ⁻`: `(2π)^{−4·loops}`, the cut Jacobian [GE.E15m5], and the virtual-loop value [LF.27a] over the
free plus components (virtual loops [GE.E29g] damped) of the pre-integrand at the momenta
[GE.E15m6]. For an integrable integrand it is the Lebesgue integral ([LF.27e]).
Old → new (B99 (A), project lead 2026-12-22): the value [GE.E15p] in `(ℓ⁺, ℓ_T)`, cut lines fixing
minus components and `ℓ⁻` integrated → this. Reason: real and virtual cuts of the region terms meet
at a common `ℓ⁻`, not at a common `ℓ⁺` (B99). -/
noncomputable def termEvalAt (t : Term Γ) (ℓ : LoopMomenta Γ) (η : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ) *
    LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
      ((hardMapMinus t 0 0 ℓ m).2 : ℂ) * preIntegrand t (hardMapMinus t 0 0 ℓ m).1 η

/-- **[GE.E15a]** If the integrand over the free plus components is integrable, [GE.E15] is the
Lebesgue integral ([LF.27e]). -/
theorem termEvalAt_of_integrable (t : Term Γ) (ℓ : LoopMomenta Γ) (η : ℝ)
    (hint : MeasureTheory.Integrable fun m : FreeLoop t → ℝ =>
      ((hardMapMinus t 0 0 ℓ m).2 : ℂ) * preIntegrand t (hardMapMinus t 0 0 ℓ m).1 η) :
    termEvalAt t ℓ η = ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ * (cutJacMinus t ℓ : ℂ) *
      ∫ m : FreeLoop t → ℝ,
        ((hardMapMinus t 0 0 ℓ m).2 : ℂ) * preIntegrand t (hardMapMinus t 0 0 ℓ m).1 η := by
  rw [termEvalAt, LF.minusValue_eq_integral _ hint]

/-! ### The `d`-dimensional chain layer of [GE.15]

Decision Q-G7 (a): in `d = 4 − 2ε` the Lorentz contractions of a fermion chain go through Agent
N's flat lines (`Chain.FTerm`: slashed vectors, labelled `γ^μ` occurring twice, and the regulated
`l̸_T`) and `Chain.uncrossSplit`, which returns `(w₀, w₁)` with value `w₀ + l_T² w₁` ([N.U12]).
Colour and the target's Dirac indices are explicit sums, as in four dimensions.

**Scope of this layer (stage A):** one open quark chain through the hard part, starting at the
target's quark leg in the orientation of Q-G29 and ending on the target; quark–gluon and photon
vertices; quark lines with Dirac insertions; gluon lines with both ends on the chain (Feynman or
covariant, K-gluon, transverse, cut numerators); both target orientations (quark, and the
antiquark of Q-G8, [GE.E24]); gluon target legs ending on the chain ([GE.E24l], B60 (a), project
lead 2026-12-08). Other terms (closed fermion loops, triple-gluon and ghost vertices, four-quark
targets, pair projections, PDF and eikonal chains) give `0` and are TODO. -/

/-- **[GE.E20] Product of flat lines:** coefficients multiply and atoms concatenate (the matrix
product, by distributivity). -/
def fmul {V : Type*} (ts us : List (Chain.FTerm V)) : List (Chain.FTerm V) :=
  ts.flatMap fun t => us.map fun u => (t.1 * u.1, t.2 ++ u.2)

/-- **[GE.E20a] The unit flat line.** -/
def fone {V : Type*} : List (Chain.FTerm V) := [(1, [])]

/-- **[GE.E20b] Scalar multiple of a flat line.** -/
def fsmul {V : Type*} (c : ℂ) (ts : List (Chain.FTerm V)) : List (Chain.FTerm V) :=
  ts.map fun t => (c * t.1, t.2)

/-- **[GE.E20c] Flat line of a `4 × 4` matrix:** `1` for the identity, otherwise its
Clifford-basis expansion [N.F3] (exact in every dimension, [N.F4]). Used for the Dirac
insertions `ins`. -/
noncomputable def matLine (M : Matrix (Fin 4) (Fin 4) ℂ) : List (Chain.FTerm (Fin 4 → ℂ)) := by
  classical
  exact if M = 1 then fone else
    List.ofFn fun I : Fin 16 => ((1 / 4 : ℂ) * (Chain.Clifford.dualLit I * M).trace,
      (Chain.Clifford.idx I).map fun μ => Chain.Atom.vec (Pi.single μ 1))

/-- **[GE.E21] Hard-loop split** of the loop momenta for [GE.15].
* `dir`: the regulated direction in loop space. The hard loop's regulated transverse momentum
  `l_reg` enters loop variable `k` with coefficient `dir k` (`dir = 0` for a tree term). It is the
  direction on which no target leg depends ([GE.E27d]): the target legs stay 4-dimensional (G.34,
  decision of 2026-12-02), every other line whose momentum has a nonzero `dir`-coefficient carries
  `l_reg`. For the vertex correction `dir` is the unit vector of the gluon loop; for real emission,
  whose two cut lines are the loop coordinates, it is `±(e_quark − e_gluon)`, so both cut lines
  carry `l_reg` (Agent H's review of #24, 2026-12-04).
* `loops`: the physical (unregulated) loop momenta;
* `lsq`: the Minkowski square `l_reg² ≤ 0` of the hard loop's regulated transverse part, Agent N's
  atom `l̸_T`, which multiplies `w₁`;
* `extra`: the scheme.
  - `true`: decision Q-G9 (b) (project lead, 2026-12-04), `r = 2`. `loops` holds the whole physical
    `l_T ∈ ℝ²` (the parallel variable `v` of `D.integral (2 − 2ε) 2`), and the regulated part lives
    in the `−2ε` extra dimensions: `lsq = −ρ²`, CDR by `Chain.uncrossSplitEps` ([N.E2]).
  - `false`: `r = 0` (until B87 used for Agent M's family `Fbar` [G.35s.d8]; [GE.E30a] now uses
    `true` with a `d − 2`-dim angle average). The hard loop's
    physical `l_T` is `0` in `loops`, `lsq = −l_T²`, CDR by `Chain.uncrossSplit` ([N.U12]) over all
    `d − 2` transverse dimensions.
The regulated part is orthogonal to the physical momenta, so a line's squared momentum is
`p_phys² + c² lsq` [GE.E21c], `c` its `dir`-coefficient [GE.E21a]. -/
structure HardSplit (Γ : CutGraph nf) where
  /-- the regulated direction in loop space (`0` for a tree term) -/
  dir : Fin Γ.g.loops → ℤ
  /-- the physical loop momenta -/
  loops : FullLoop Γ
  /-- Minkowski square of the regulated transverse part -/
  lsq : ℝ
  /-- the scheme: `true` for `r = 2` (Q-G9 (b)), `false` for `r = 0` -/
  extra : Bool

/-- **[GE.E21b] Slashed line momentum as a flat line:** `p̸ = v̸ + c l̸_T`, with `v` the given
physical vector and `c` [GE.E21a]. -/
noncomputable def momLine (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) (v : LC) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  [(1, [Chain.Atom.vec (cvec v)]), (ltCoeff t H.dir h, [Chain.Atom.lT])]

/-- **[GE.E21e] Coefficient of the regulated transverse momentum at a vertex:** [GE.E21a] for the
momentum [GE.12b] that the vertex at `vtx h` sees on its half-edge `h`. It is `0` when the vertex
momentum has no transverse part, e.g. for the collinear projection [RG.11.d5] (B133 (A), project lead
2026-12-26). -/
noncomputable def vtxLtCoeff (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) : ℂ :=
  let e : FullLoop Γ := fun k => ⟨0, 0, ((dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩
  let z : FullLoop Γ := fun _ => ⟨0, 0, 0⟩
  (((t.vertexMom h e).perp 0 - (t.vertexMom h z).perp 0 : ℝ) : ℂ)

/-- **[GE.E21e]** The two regulated coefficients agree where the vertex and the line have the same
momentum substitution. -/
theorem vtxLtCoeff_eq_ltCoeff (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH)
    (hv : t.vsub (Γ.g.vtx h) = t.lsub h) : vtxLtCoeff t dir h = ltCoeff t dir h := by
  simp only [vtxLtCoeff, ltCoeff, Term.vertexMom_eq_propMom t h hv]

/-- **[GE.E21f] Slashed vertex momentum as a flat line:** `k̸ + c l̸_T` with `k = t.vertexMom h` [GE.12b]
and `c` its regulated coefficient [GE.E21e] (B133 (A), project lead 2026-12-26). -/
noncomputable def vtxLine (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  [(1, [Chain.Atom.vec (cvec (t.vertexMom h H.loops))]), (vtxLtCoeff t H.dir h, [Chain.Atom.lT])]

/-- **[GE.E21f] The same slash written as `−(−k̸ − c l̸_T)`** (`k`, `c` as in `vtxLine`). A K-gluon mark
at the far end `pair h` of the representative `h` uses this form, so that the flat line is literally
that of `−k̸` with `k` the momentum of `h` when nothing is projected (B133 (A)). -/
noncomputable def vtxLineRev (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  fsmul (-1) [(1, [Chain.Atom.vec (cvec (lcNeg (t.vertexMom h H.loops)))]),
    (-vtxLtCoeff t H.dir h, [Chain.Atom.lT])]

/-- **[GE.E21c] Squared momentum** of the line of `h` in `d` dimensions:
`p_phys² + c² l_reg²`. -/
noncomputable def sqD (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) : ℂ :=
  (LC.dot (t.propMom h H.loops) (t.propMom h H.loops) : ℂ) + ltCoeff t H.dir h ^ 2 * (H.lsq : ℂ)

/-- **[GE.E21d]** On a line without momentum substitution, the regulated coefficient is the
`dir`-weighted sum of the line's loop coefficients. -/
theorem ltCoeff_eq_sum (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH)
    (hl : t.lsub h = MomSub.id Γ) :
    ltCoeff t dir h = ((∑ k, t.route.loopCoeff h k * dir k : ℤ) : ℂ) := by
  simp only [ltCoeff, Term.propMom, hl, MomSub.id_apply, lineMomentum, lcAdd, zlin, lcZsmul]
  simp

/-- **[GE.E22] Quark line as a flat line** (the `d`-dimensional [GE.E10a]): `ins · N · ins`.
* On target legs `N = 1`.
* Cut numerator, old → new, B49 decision 2026-12-08: outgoing-quark slash → positive-energy
  slash, using the left half-edge [GE.E14f] for both momentum components.
* Otherwise `N = i p̸/(p² + iη)`, conjugated right of the cut, with `p²` from [GE.E21c].
* Virtual-loop lines [GE.E8b] keep the full off-shell numerator `p̸` (B40, project lead
  2026-12-07; old: the on-shell numerator `p⁻ = (p_T² − c² l_reg²)/(2p⁺)`, Q-G2).
* Old → new (B93 (A), B94-2, project lead 2026-12-22): a line with a residue rule `t.res ho`
  [GE.11g] takes that rule; unchanged without one. -/
noncomputable def quarkLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  let hi := Γ.g.pair ho
  let tgt : Bool := Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx hi) == .target
  let cut : Bool := Canon.isCut Γ ho
  let left : Bool := Γ.side (Γ.g.vtx ho)
  let hc := if left then ho else hi
  let N : List (Chain.FTerm (Fin 4 → ℂ)) :=
    if tgt then fone
    else if cut then
      match t.res ho with
      | some .cut => fsmul (if left then 1 else -1) fone
      | _ => momLine t H hc (t.propMom hc H.loops)
    else
      match t.res ho with
      | some .prop => fsmul (Chain.sideConj left Complex.I) fone
      | some (.num g) => fsmul (Chain.sideConj left Complex.I /
          Model.SM.feynmanDenom left (sqD t H ho) η) (momLine t H g (t.propMom g H.loops))
      | _ => fsmul (Chain.sideConj left Complex.I /
          Model.SM.feynmanDenom left (sqD t H ho) η) (momLine t H ho (t.propMom ho H.loops))
  fmul (matLine (t.ins hi)) (fmul N (matLine (t.ins ho)))

/-- **[GE.E23] End of a gluon numerator term:** a Lorentz label shared with the other end
(`γ^μ ⋯ γ_μ`), or a slashed vector given as a flat line. -/
inductive GEnd
  | label
  | lin (ts : List (Chain.FTerm (Fin 4 → ℂ)))

/-- **[GE.E23a] Gluon numerator over denominator** of the line of the representative half-edge
`h`, as terms `(c, end at h, end at pair h)`: the `d`-dimensional form of [GE.E10b]. With
`s = ∓i/(k² ± iη)`:
* cut: `−g^{μν}`, i.e. `(−1, label, label)`; with a K-gluon mark (B29 (a), project lead 2026-12-06
  on #11), `−k^μ n^ν/(n·k)` at `h`, `−n^μ (−k)^ν/(n·(−k))` at `pair h` (old: `−g^{μν}` always);
* K-gluon at `h`: `s · (k^μ n^ν/(n·k))`; at `pair h`: `s · (n^μ (−k)^ν/(n·(−k)))` (decision B23,
  project lead 2026-12-04, Collins (11.5)–(11.6): `g^{μν} → +l^μ n^ν/(n·l)`; old: with a `−`);
* transverse: `s · g_T^{μν}` with `g_T = g − n n̄ − n̄ n` (`n = (0, 1, 0_T)`, `n̄ = (1, 0, 0_T)`);
* Feynman or covariant: `s · (g^{μν} − (1 − ξ) k^μ k^ν/(k² ± iη))` (`gluonPropNum`); iη in the
  gauge term too (project lead 2026-12-21, B86; old: `−(1 − ξ) k^μ k^ν/k²` with `sqD`, no iη, so the
  `l⁻` integrand had a non-integrable real-axis pole at `ξ ≠ 1`).
* Old → new (B133 (A), project lead 2026-12-26): with a K-gluon mark at the half-edge `hH`, the
  slash and `n·k` take `t.vertexMom hH` and its regulated coefficient [GE.E21e], the momentum the hard
  vertex sees, as [GE.E24m]; old: `t.propMom h` and [GE.E21a], with `−k` for a mark at `pair h`. The
  propagator denominator stays on `t.propMom` [GE.E21c]. Equal where nothing is projected
  differently at the vertex and on the line [GE.E23a.h1]. -/
noncomputable def gluonTermsD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    List (ℂ × GEnd × GEnd) :=
  let h' := Γ.g.pair h
  let left : Bool := Γ.side (Γ.g.vtx h)
  let k : LC := t.propMom h H.loops
  let kl : List (Chain.FTerm (Fin 4 → ℂ)) := momLine t H h k
  let n : LC := wilsonDir
  let nb : LC := ⟨1, 0, 0⟩
  let ln : GEnd := .lin [(1, [Chain.Atom.vec (cvec n)])]
  let lnb : GEnd := .lin [(1, [Chain.Atom.vec (cvec nb)])]
  let s : ℂ := Chain.sideConj left (-Complex.I) / Model.SM.feynmanDenom left (sqD t H h) η
  if Canon.isCut Γ h then
    match t.gnum h, t.gnum h' with
    | .kGluon, _ => [(-(1 / (LC.dot n (t.vertexMom h H.loops) : ℂ)), .lin (vtxLine t H h), ln)]
    | _, .kGluon =>
      [(-(1 / (LC.dot n (t.vertexMom h' H.loops) : ℂ)), ln, .lin (vtxLineRev t H h'))]
    | _, _ => [(-1, .label, .label)]
  else match t.gnum h, t.gnum h' with
    | .kGluon, _ =>
      [(s * (1 / (LC.dot n (t.vertexMom h H.loops) : ℂ)), .lin (vtxLine t H h), ln)]
    | _, .kGluon =>
      [(s * (1 / (LC.dot n (t.vertexMom h' H.loops) : ℂ)), ln, .lin (vtxLineRev t H h'))]
    | .transverse, _ | _, .transverse =>
      [(s, .label, .label), (-s, ln, lnb), (-s, lnb, ln)]
    | _, _ =>
      [(s, .label, .label),
        (s * (-(1 - (t.kin.gaugeParam : ℂ))) / Model.SM.feynmanDenom left (sqD t H h) η,
          .lin kl, .lin kl)]

/-- **[GE.E23a.h0]** The reversed vertex line is `−k̸` of the line of `h` where the substitutions of
the vertex at `pair h` and of the line agree. -/
theorem vtxLineRev_eq (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH)
    (hv : t.vsub (Γ.g.vtx (Γ.g.pair h)) = t.lsub h) :
    vtxLineRev t H (Γ.g.pair h) = fsmul (-1) (momLine t H h (t.propMom h H.loops)) := by
  have hc : vtxLtCoeff t H.dir (Γ.g.pair h) = -ltCoeff t H.dir h := by
    simp only [vtxLtCoeff, ltCoeff, t.vertexMom_rev_eq h hv, lcNeg, PiLp.neg_apply]
    push_cast
    ring
  have hn : ∀ k : LC, lcNeg (lcNeg k) = k := fun k => by cases k; simp [lcNeg]
  simp only [vtxLineRev, momLine, hc, neg_neg, t.vertexMom_rev_eq h hv, hn]

/-- **[GE.E23a.h0]** The vertex line is the line slash where the two substitutions agree. -/
theorem vtxLine_eq (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH)
    (hv : t.vsub (Γ.g.vtx h) = t.lsub h) :
    vtxLine t H h = momLine t H h (t.propMom h H.loops) := by
  simp only [vtxLine, momLine, vtxLtCoeff_eq_ltCoeff t H.dir h hv, t.vertexMom_eq_propMom h hv]

/-- **[GE.E23a.h1]** Where each K-marked end sees the momentum of the line, the gluon terms [GE.E23a]
are the ones before B133 (A), with `t.propMom` and [GE.E21a] in all places. -/
theorem gluonTermsD_eq_propMom (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH)
    (hv : t.gnum h = .kGluon → t.vsub (Γ.g.vtx h) = t.lsub h)
    (hv' : t.gnum (Γ.g.pair h) = .kGluon → t.vsub (Γ.g.vtx (Γ.g.pair h)) = t.lsub h) :
    gluonTermsD t H η h =
      let left : Bool := Γ.side (Γ.g.vtx h)
      let k : LC := t.propMom h H.loops
      let kl : List (Chain.FTerm (Fin 4 → ℂ)) := momLine t H h k
      let n : LC := wilsonDir
      let ln : GEnd := .lin [(1, [Chain.Atom.vec (cvec n)])]
      let lnb : GEnd := .lin [(1, [Chain.Atom.vec (cvec ⟨1, 0, 0⟩)])]
      let s : ℂ := Chain.sideConj left (-Complex.I) / Model.SM.feynmanDenom left (sqD t H h) η
      if Canon.isCut Γ h then
        match t.gnum h, t.gnum (Γ.g.pair h) with
        | .kGluon, _ => [(-(1 / (LC.dot n k : ℂ)), .lin kl, ln)]
        | _, .kGluon => [(-(1 / (LC.dot n (lcNeg k) : ℂ)), ln, .lin (fsmul (-1) kl))]
        | _, _ => [(-1, .label, .label)]
      else match t.gnum h, t.gnum (Γ.g.pair h) with
        | .kGluon, _ => [(s * (1 / (LC.dot n k : ℂ)), .lin kl, ln)]
        | _, .kGluon => [(s * (1 / (LC.dot n (lcNeg k) : ℂ)), ln, .lin (fsmul (-1) kl))]
        | .transverse, _ | _, .transverse =>
          [(s, .label, .label), (-s, ln, lnb), (-s, lnb, ln)]
        | _, _ => [(s, .label, .label),
            (s * (-(1 - (t.kin.gaugeParam : ℂ))) / Model.SM.feynmanDenom left (sqD t H h) η,
              .lin kl, .lin kl)] := by
  have e := fun hg => t.vertexMom_eq_propMom h (hv hg) H.loops
  have e' := fun hg => t.vertexMom_rev_eq h (hv' hg) H.loops
  have l := fun hg => vtxLine_eq t H h (hv hg)
  have l' := fun hg => vtxLineRev_eq t H h (hv' hg)
  unfold gluonTermsD
  rcases h1 : t.gnum h <;> rcases h2 : t.gnum (Γ.g.pair h) <;>
    simp only [h1, h2, reduceCtorEq, false_implies, true_implies] at e e' l l' <;>
    simp only [h1, h2, e, e', l, l']

/-- **[GE.E23b] Projector split** of the `d`-dimensional photon weight [GE.E7]:
`w_i = a_i (−g_{ρρ'}) + b_i P_ρ P_{ρ'}`, returned as `(a_i, b_i)`. -/
noncomputable def photonSplit (d : ℂ) (P q : LC) (Q : ℝ) : StructFn → ℂ × ℂ
  | .F1 =>
    let Pq : ℂ := (LC.dot P q : ℂ)
    let Pt2 : ℂ := (LC.dot P P : ℂ) + Pq ^ 2 / (Q : ℂ) ^ 2
    (1 / (d - 2), 1 / ((d - 2) * Pt2))
  | .F2 =>
    let Pq : ℂ := (LC.dot P q : ℂ)
    let Pt2 : ℂ := (LC.dot P P : ℂ) + Pq ^ 2 / (Q : ℂ) ^ 2
    (Pq / ((d - 2) * Pt2), Pq * (d - 1) / ((d - 2) * Pt2 ^ 2))

/-- **[GE.E24] The open quark chain** of a DIS term: the outgoing quark half-edges along the
fermion flow, starting with the target's quark leg and ending with the line that enters the
target. For a quark target the quark leg leaves the target on the left of the cut (Q-G29); for an
antiquark target (decision Q-G8, legs `[(.antiquark f, true), (.quark f, false)]`) it leaves on the
right, the flow crosses the cut from right to left and enters the target on the left. In both cases
[GE.E26] contracts `M[row at the end of the flow, column at the start]` with `T.amp` on the two
legs: for the antiquark this is `Σ_{ab} M_{ab} Φ̄_{ab}` with `a` the left (antiquark) leg, the
transposed contraction of Agent H's check (#24); no extra sign (no closed loop, `Σ v v̄ = p̸`). `none` outside the scope of stage A:
no such leg, a target with other than two legs, the walk not returning to the target, a
non-target vertex off the chain or of a kind other than `qqg`/`current` or their counterterms
`ctQuark`/`ctCurrent` ([GE.E24i]), pair projections (those go through [GE.E24u]), or a PDF
term.

Target legs, old → new (B60 option (a), project lead 2026-12-08): "a target with other than two
legs" → "a target with other than two quark/antiquark legs, or with a leg that is neither a quark,
an antiquark, nor a gluon whose other end is off the target". Target gluon legs (the `k = 1`
target-gluon graphs) end at a chain vertex; [GE.E24l] contracts them with `T.amp`. Four-quark
targets stay out of scope. -/
def openChain (t : Term Γ) : Option (List (Fin Γ.g.nH)) :=
  match (List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target with
  | none => none
  | some vT =>
    match (hList Γ vT).find? (fun h =>
        (match Γ.g.field h with | .quark _ => true | _ => false)) with
    | none => none
    | some h0 =>
      let hs := h0 :: walkQuark Γ.g.nH h0
      let onChain : Fin Γ.g.nV → Bool := fun v => hs.tail.any fun h => Γ.g.vtx h == v
      let okKind : Fin Γ.g.nV → Bool := fun v =>
        match Γ.g.kind v with
        | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
        | _ => false
      if (((hList Γ vT).filter fun h =>
              match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false).length == 2 &&
            (hList Γ vT).all fun h =>
              match Γ.g.field h with
              | .quark _ | .antiquark _ => true
              | .gluon => !(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)
              | _ => false) && t.pairProj.isEmpty && t.kin.pdf.isNone &&
          (match hs.getLast? with
            | some hk => Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) == .target
            | none => false) &&
          (List.finRange Γ.g.nV).all (fun v => Γ.g.kind v == .target || (onChain v && okKind v))
      then some hs else none

/-- **[GE.E24a] Gluon lines** of a term: representative half-edges `h < pair h` of gluon lines. -/
def gluonReps : List (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).filter fun h => h < Γ.g.pair h && Γ.g.field h == .gluon

/-- **[GE.E24b] Photon mode** of the projector split [GE.E23b]: the `−g` part (a Lorentz label
shared by the two photon vertices) or the `P P` part (`P̸` at both). -/
inductive PhotonMode
  | metric
  | momenta

/-- **[GE.E24c] Flat line at a vertex** of the chain, for a choice of gluon numerator terms
`ch` (one per gluon line, [GE.E23a]): the coupling of the model layer's `lineRule` (`g_s = 4π`,
`e = 1`, Q-D6, Q-G5; conjugated right of the cut) times the vertex's Lorentz atom (the gluon's end
or the photon's, [GE.E24b]). The photon label is `nH`, distinct from the gluon labels `h < nH`. A
gluon whose other end is on a Wilson line (PDF graphs) has its label contracted with that
vertex's `n^μ` (Q7), so its chain end is `n̸`; the eikonal vertex keeps the coupling [GE.E32b]. -/
noncomputable def vertexLineD (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (v : Fin Γ.g.nV) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  let th : QCDTheory := ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
  let zero : ℕ → (Fin 4 → ℂ) := fun _ => 0
  let left := Γ.side v
  let coup : ℂ :=
    match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 left (Γ.g.kind v) zero zero 0
      with
    | some (.vertex _ c _, _) => Chain.sideConj left c
    | _ => 0
  let atoms : List (Chain.FTerm (Fin 4 → ℂ)) :=
    match Γ.g.kind v with
    | .current _ =>
      match pm with
      | .metric => [(1, [Chain.Atom.idx Γ.g.nH])]
      | .momenta => [(1, [Chain.Atom.vec (cvec t.kin.projectorP)])]
    | _ =>
      match findField Γ v .gluon 0 with
      | none => []
      | some hg =>
        match ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) with
        | none => []
        | some (r, (_, e1, e2)) =>
          match (if r == hg then e1 else e2) with
          | .label =>
            if Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .eikonalG then
              [(1, [Chain.Atom.vec (cvec wilsonDir)])]
            else [(1, [Chain.Atom.idx (r : ℕ)])]
          | .lin ts => ts
  fsmul coup atoms

/-- **[GE.E24i] Counterterm vertex as a flat line**, at the vertex where the quark of the line
`ho` starts, with unit counterterm coefficient (the coefficients `kin.ct` multiply the value in
[GE.15d], [GE.E14r]). The model layer's rules (Q-H1, [N.CT1], [N.CT2], `lineRule` with
`ct = 1`, `e = 1`; no bare-coupling factor, [H.1]):
* `ctQuark f j`: `+i p̸` (conjugated right of the cut), `p` the momentum leaving along the fermion
  flow, as seen by the vertex: the vertex's own substitution `t.vertexMom ho` [GE.12b] (projected in
  region terms when the vertex is outside `A`; on base terms it is the momentum of the line `ho`),
  in `d` dimensions [GE.E21b] (the on-shell numerators of Q-G2 are for propagators, not vertices;
  decision of the project lead, 2026-12-13, B61);
* `ctCurrent f j`: `+i Q_f` (conjugated right of the cut) times the photon atom, as for
  `current f` [GE.E24c].
Every other kind gives the empty line (`0`), so [GE.E24f] is unchanged on graphs without
counterterm vertices. -/
noncomputable def ctVertexLineD (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode)
    (ho : Fin Γ.g.nH) : List (Chain.FTerm (Fin 4 → ℂ)) :=
  let left := Γ.side (Γ.g.vtx ho)
  match Γ.g.kind (Γ.g.vtx ho) with
  | .ctQuark _ _ => fsmul (Chain.sideConj left Complex.I) (momLine t H ho (t.vertexMom ho H.loops))
  | .ctCurrent f _ =>
    fsmul (Chain.sideConj left (Complex.I * 1 * (t.kin.charge f : ℂ)))
      (match pm with
        | .metric => [(1, [Chain.Atom.idx Γ.g.nH])]
        | .momenta => [(1, [Chain.Atom.vec (cvec t.kin.projectorP)])])
  | _ => []


/-- **[GE.E24f] Factors of a piece of fermion chain** along the flow `h₀, …, h_k`, rows at the end:
`[L(h_k), V(vtx h_k), …, V(vtx h₁), L(h₀)]` (lines [GE.E22], vertices [GE.E24c]). The vertex at
the start of `h₀` and the one at the end of `h_k` are not included. -/
noncomputable def chainElemsD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    List (List (Chain.FTerm (Fin 4 → ℂ))) :=
  match hs with
  | [] => []
  | h0 :: rest =>
    (rest.reverse.flatMap fun ho =>
        [quarkLineD t H η ho, vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho]) ++
      [quarkLineD t H η h0]

/-- **[GE.E24d] The flat line of the chain** for a photon mode and a choice of gluon terms: along
the fermion flow `h₀, …, h_k` the product `L(h_k) V(vtx h_k) ⋯ V(vtx h₁) L(h₀)` (rows at the end
of the flow), times the choice's coefficients. -/
noncomputable def chainLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  fsmul (ch.map fun e => e.2.1).prod ((chainElemsD t H η pm hs ch).foldr fmul fone)

/-- **[GE.E24g] The `4 × 4` Dirac matrix of a flat line** in `d` dimensions ([GE.E24e]).
B58 (b) removes zero-coefficient words before CDR [N.U11] and Lorentz-pair elimination [N.U8].
`H.extra` selects the `r = 2` pipeline [N.E2] or the `r = 0` pipeline [N.U12] (Q-G6, Q-G7).
Returns `w₀ + l_reg² w₁` in `DiracModelD.rules d`, or `0` when the pipeline returns `none`. -/
noncomputable def flatMatD (H : HardSplit Γ) (d : ℂ) (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let ts := ts.filter fun t => decide (t.1 ≠ 0)
  let red := if H.extra then
      Chain.uncrossSplitEps Chain.FourD.nP Chain.FourD.nM Chain.FourD.e1 Chain.FourD.e2 d ts
    else Chain.uncrossSplit Chain.FourD.nP Chain.FourD.nM d ts
  match red with
  | some (w₀, w₁) =>
    (Chain.toWord w₀).eval (DiracModelD.rules d) +
      (H.lsq : ℂ) • (Chain.toWord w₁).eval (DiracModelD.rules d)
  | none => 0

/-- **[GE.E24h] A single slashed vector passes the pipeline unchanged:** in either scheme,
`flatMatD` of `c · v̸` is `c γ(v)`. -/
theorem flatMatD_vec (H : HardSplit Γ) (d c : ℂ) (v : Fin 4 → ℂ) :
    flatMatD H d [(c, [Chain.Atom.vec v])] = c • DiracModel4.γ v := by
  have he : Chain.elimN d 1 (c, [Chain.Atom.vec v]) = [(c, [Chain.Atom.vec v])] := rfl
  by_cases hc : c = 0 <;> cases hx : H.extra <;>
    simp [flatMatD, hc, hx, Chain.uncrossSplitEps, Chain.uncrossSplit, Chain.cdrTermEps, Chain.cdrTerm,
      Chain.elimN, Chain.toWord, Chain.wsum, Chain.Atom.vecOf, Chain.ltCount, Chain.pickLabel,
      Chain.labelFree, Chain.DiracWord.prod, Chain.rules_γ, Chain.Atom.isLT, Chain.LPoly.zeroW, he]

/-- **[GE.E24e] Dirac matrix of the chain in `d` dimensions:** the sum over the choices of gluon
terms of [GE.E24d], reduced by Agent N's pipeline (CDR of `l̸_T`, then elimination of every Lorentz
pair, crossed or nested; Q-G6, Q-G7), and evaluated in `DiracModelD.rules d` as `w₀ + l_reg² w₁`.
* Scheme `r = 2` (Q-G9 (b)): `Chain.uncrossSplitEps` [N.E2] over the extra dimensions. In the model
  the extra pair is exactly `l_ε² · L γ₅ M γ₅ R` ([N.E3], `eps_pair_rules`): its `1/(d − 4)`
  cancels inside the Dirac algebra, so `w₁` has no pole.
* Scheme `r = 0`: `Chain.uncrossSplit` [N.U12].
The value is `0` if the pipeline returns `none`. -/
noncomputable def chainMatD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (((gluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap (chainLineD t H η pm hs))

/-- **[GE.E24j] Gluon lines at the target** (B60 (a)): the representatives [GE.E24a] of gluon
lines with an end at the target. They carry no propagator (`T.amp` is unamputated, Q-G4). -/
def tgtGluonReps : List (Fin Γ.g.nH) :=
  (gluonReps (Γ := Γ)).filter fun h =>
    Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target

/-- **[GE.E24k] Inner gluon lines** (B60 (a)): the representatives [GE.E24a] of gluon lines with
no end at the target. -/
def innerGluonReps : List (Fin Γ.g.nH) :=
  (gluonReps (Γ := Γ)).filter fun h =>
    !(Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)

/-- **[GE.E24m] The chain entry of a target gluon line** (B60 (a)) for target Lorentz labels
`μT`: coefficient `1` (no propagator, as the identity line factor of [GE.E10]) and the slashed
basis slot `γ(e_μ)` at the chain end, `μ = μT` at the target's half-edge (the 4-d vertex
[GE.E9] has `basisSlot μ` in the gluon slot; Q17: four-dimensional target indices). -/
noncomputable def tgtGluonEntry (μT : Fin Γ.g.nH → Fin 4) (h : Fin Γ.g.nH) :
    Fin Γ.g.nH × (ℂ × GEnd × GEnd) :=
  let hT := if Γ.g.kind (Γ.g.vtx h) == .target then h else Γ.g.pair h
  let e : GEnd := .lin [(1, [Chain.Atom.vec (Chain.basisSlot (μT hT))])]
  (h, (1, e, e))

/-- **[GE.E24m]** On a K-marked target gluon the hard end receives the slash of its
projected momentum. The coefficient contracts the target's covariant slot with `n` and
divides by `n·k`, using the same momentum `k` as in the slash. The target leg carries no
propagator (Q-G4). Without a hard-end mark the entry is the ordinary target slot. -/
noncomputable def tgtGluonKEntry (t : Term Γ) (H : HardSplit Γ)
    (μT : Fin Γ.g.nH → Fin 4) (h : Fin Γ.g.nH) : Fin Γ.g.nH × (ℂ × GEnd × GEnd) :=
  let targetFirst := Γ.g.kind (Γ.g.vtx h) == .target
  let hT := if targetFirst then h else Γ.g.pair h
  let hH := if targetFirst then Γ.g.pair h else h
  match t.gnum hH with
  | .kGluon =>
    let k := t.vertexMom hH H.loops
    let slot := Chain.basisSlot (μT hT)
    let c := DiracModel4.g (cvec wilsonDir) slot / (LC.dot wilsonDir k : ℂ)
    let eT : GEnd := .lin [(1, [Chain.Atom.vec slot])]
    let eH : GEnd := .lin [(1, [Chain.Atom.vec (cvec k)])]
    if targetFirst then (h, (c, eT, eH)) else (h, (c, eH, eT))
  | _ => tgtGluonEntry μT h

/-- **[GE.E24l] Dirac matrix of the chain with target gluon legs** (B60 (a), project lead
2026-12-08): as [GE.E24e], summing over the gluon terms [GE.E23a] of the inner gluon lines
[GE.E24k] only; each target gluon line [GE.E24j] enters with its fixed entry [GE.E24m] for the
target Lorentz labels `μT`. Equals [GE.E24e] when the target has no gluon leg
([GE.15.tg1] `chainMatTD_of_tgtGluonReps_nil`). -/
noncomputable def chainMatTD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)))

/-! ### PDF terms in `d` dimensions (quark and antiquark operators; Q7, Q-G8, B22 (a)) -/

/-- **[GE.E32]** A target with one quark leg, one antiquark leg and at least one gluon leg, every
gluon ending on the Wilson line (an `eikonalG` vertex), at any order.

Old → new (B94 item 1 (A), project lead 2026-12-22, as reduced by Q-TLEG): `pdfThreeLegTarget`, i.e.
`gPower = 1` and exactly three legs `q, q̄, g` with the gluon ending off the target (B74 (A)) → any
number of gluons, all at `eikonalG` vertices. A target gluon on the quark chain at order one is a
correction on a target leg, which Q-TLEG excludes from the PDF graphs. -/
def pdfGluonLegTarget (vT : Fin Γ.g.nV) : Bool :=
  let hs := hList Γ vT
  decide (3 ≤ hs.length) &&
    hs.all (fun h => match Γ.g.field h with
      | .quark _ | .antiquark _ => true
      | .gluon => Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .eikonalG
      | _ => false) &&
    hs.countP (fun h => match Γ.g.field h with | .quark _ => true | _ => false) == 1 &&
    hs.countP (fun h => match Γ.g.field h with | .antiquark _ => true | _ => false) == 1

/-- **[GE.E32] The quark chain of a PDF term:** `(hs₁, hs₂, s)`.
* `hs₁` is the fermion flow from the target's quark leg to the first operator vertex `v₁` it
  reaches. For a quark operator `v₁` is the left operator (its parton half-edge is `a.dual`, so the
  quark enters it); for an antiquark operator it is the right one (B22 (a), project lead
  2026-12-04).
* `hs₂` is the flow from the other operator vertex `v₂` (its outgoing quark half-edge) back to the
  target.
* `s` is the operator sign: `1` for a quark, `antiquarkOpSign` [GE.E13b] for an antiquark.
The operator's `γ⁺/2` joins the two pieces [GE.E32c] as
`(γ⁺/2)[row at v₂'s outgoing quark, column at the quark entering v₁]`. This is [GE.E13a]'s
`(γ⁺/2)[hR, hL]` for a quark and `s · (γ⁺/2)[hL, hR]` for an antiquark.
`none` outside the scope: not a PDF term, the gluon operator (TODO), a target with neither two legs
nor the shape [GE.E32] `pdfGluonLegTarget` (B94 item 1 (A)), pair projections, other than two operator vertices,
walks that do not end at an operator of
parton `a` and at the target, or a vertex that is neither the target, an operator, an eikonal
vertex, nor a `qqg` vertex on the chain. -/
def pdfChain (t : Term Γ) : Option (List (Fin Γ.g.nH) × List (Fin Γ.g.nH) × ℂ) :=
  let isQ : Fin Γ.g.nH → Bool := fun h => match Γ.g.field h with | .quark _ => true | _ => false
  match t.kin.pdf, (List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target with
  | some (a, _), some vT =>
    let sgn : Option ℂ := match a with
      | .quark _ => some 1
      | .antiquark _ => some antiquarkOpSign
      | .gluon => none
    let ops := (List.finRange Γ.g.nV).filter fun v => isPdfOp v
    match sgn, (hList Γ vT).find? isQ with
    | some s, some h0 =>
      let hs1 := h0 :: walkQuark Γ.g.nH h0
      let v1 := Γ.g.vtx (Γ.g.pair (hs1.getLast?.getD h0))
      match ops.find? (fun v => v != v1) with
      | some v2 =>
        match (hList Γ v2).find? isQ with
        | some g0 =>
          let hs2 := g0 :: walkQuark Γ.g.nH g0
          let onChain : Fin Γ.g.nV → Bool := fun v =>
            (hs1.tail ++ hs2.tail).any fun h => Γ.g.vtx h == v
          let okKind : Fin Γ.g.nV → Bool := fun v =>
            match Γ.g.kind v with
            | .qqg _ => true
            | _ => false
          if ((hList Γ vT).length == 2 || pdfGluonLegTarget vT) &&
              t.pairProj.isEmpty && ops.length == 2 &&
              Γ.g.kind v1 == .pdfOp a && Γ.g.kind v2 == .pdfOp a &&
              Γ.g.kind (Γ.g.vtx (Γ.g.pair (hs2.getLast?.getD g0))) == .target &&
              (List.finRange Γ.g.nV).all (fun v => Γ.g.kind v == .target || isPdfOp v ||
                Γ.g.kind v == .eikonalG || (onChain v && okKind v))
          then some (hs1, hs2, s) else none
        | none => none
      | none => none
    | _, _ => none
  | _, _ => none

/-- **[GE.E32a] A slashed vector contracted with `n`:** for a flat line `Σ cᵢ v̸ᵢ (+ c l̸_T)` the
scalar `Σ cᵢ n·vᵢ`. The regulated transverse part drops out (`n = (0, 1, 0_T)` has no transverse
components). Other terms give `0` (they do not occur at the ends of [GE.E23a]). -/
noncomputable def ndotLine (ts : List (Chain.FTerm (Fin 4 → ℂ))) : ℂ :=
  (ts.map fun x => match x.2 with
    | [Chain.Atom.vec v] => x.1 * DiracModel4.g (cvec wilsonDir) v
    | _ => 0).sum

/-- **[GE.E32b] Eikonal vertex** in `d` dimensions, for a choice `ch` of gluon terms [GE.E23a]:
the coupling `±i g_s` of [N.W1] (Q7; `g_s = 4π`, Q-D6; conjugated right of the cut) times the
contraction of `n^μ` with the gluon's end at this vertex. For a `label` end the `n^μ` goes to the
other end: `n̸` on the chain [GE.E24c], or `n·n = 0` if the other end is on a Wilson line too. For
a slashed-vector end it is the scalar [GE.E32a]. The colour `Tᵃ` is in [GE.E25]. -/
noncomputable def eikVertexD (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (v : Fin Γ.g.nV) :
    ℂ :=
  match findField Γ v .gluon 0 with
  | none => 0
  | some hg =>
    match ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) with
    | none => 0
    | some (r, (_, e1, e2)) =>
      let lor : ℂ :=
        match (if r == hg then e1 else e2) with
        | .label => if Γ.g.kind (Γ.g.vtx (Γ.g.pair hg)) = .eikonalG then 0 else 1
        | .lin ts => ndotLine ts
      Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) * lor

/-- **[GE.E32c] The operator vertex in the chain:** `s · γ⁺/2` as a flat line, with
`γ⁺ = n̸`, `n = (0, 1, 0_T)` (as in [GE.E13a]). -/
noncomputable def pdfJunction (s : ℂ) : List (Chain.FTerm (Fin 4 → ℂ)) :=
  [(s / 2, [Chain.Atom.vec (cvec ⟨0, 1, 0⟩)])]

/-- **[GE.E32d]** The plus component in the Q7 Wilson denominator of a PDF term, [GE.E32d] `eikPlusAt` at
the loop momenta of `H`.

Old → new (B94, project lead 2026-12-22): sum over the target gluons, routed momentum if any gluon comes
from elsewhere → sum over all gluons seen by the segment. The same value for target gluons. -/
noncomputable def eikPropagatorPlus (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH) : ℝ :=
  eikPlusAt t H.loops h

/-- **[GE.E32d] Eikonal propagators** of a PDF term (Q7, [N.W2]): `±i/(p⁺ ± iη)` on each uncut
eikonal line, with `p⁺` from `eikPropagatorPlus`, and `1` on the cut eikonal line (its
`δ(p⁺ − ξP⁺)` is in the measure, [GE.E31]). -/
noncomputable def eikLinesD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) : ℂ :=
  ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH =>
      h < Γ.g.pair h ∧ (Γ.g.field h == .eikonal) = true),
    if Canon.isCut Γ h then 1 else
      Model.SM.eikonalProp (Γ.side (Γ.g.vtx h)) (eikPropagatorPlus t H h) η

/-- **[GE.E32e] The flat line of a PDF chain** for a choice `ch` of gluon terms:
`L(hs₂) · (s γ⁺/2) · L(hs₁)` (rows at the end of `hs₂`, [GE.E24f]), times the choice's
coefficients and the eikonal vertices [GE.E32b]. -/
noncomputable def pdfLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs₁ hs₂ : List (Fin Γ.g.nH))
    (s : ℂ) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) : List (Chain.FTerm (Fin 4 → ℂ)) :=
  fsmul ((ch.map fun e => e.2.1).prod *
      (((List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .eikonalG).map
        (eikVertexD ch)).prod)
    ((chainElemsD t H η .metric hs₂ ch ++ [pdfJunction s] ++ chainElemsD t H η .metric hs₁ ch).foldr
      fmul fone)

/-- **[GE.E32f] Dirac matrix of a PDF chain in `d` dimensions:** the sum over the choices of gluon
terms of [GE.E32e], reduced as in [GE.E24g]. -/
noncomputable def pdfMatD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (((gluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap (pdfLineD t H η hs₁ hs₂ s))

/-- **[GE.E26a]** The PDF matrix with target gluon legs [GE.E32] `pdfGluonLegTarget` uses the unamputated target gluon slot in both
the quark-gluon and Wilson-line vertices (Q-G4, Q7, B74 (A), B94 item 1 (A)). -/
noncomputable def pdfTargetMatD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs₁ hs₂ : List (Fin Γ.g.nH)) (s : ℂ) (μT : Fin Γ.g.nH → Fin 4) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        pdfLineD t H η hs₁ hs₂ s (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)))

/-- **[GE.E25] Colour factor** of an index assignment (colour part only): the colour matrices of
the vertices from `lineRule` (row = outgoing quark), and `δ`s along quark, gluon, ghost and eikonal lines.
PDF graphs (Q7, as in [GE.E9]): an operator vertex gives the `δ` between its parton and its Wilson
line, and a Wilson emission uses the quark colour flow [GE.E9e].

Old → new (B85 option (A), project lead 2026-12-21): a vertex without a fermion-line rule gets the
colour part [N.R3c] of its bosonic rule (`ggg`: `f^{abc}` on the slot labels; old `0`); ghost and
`gggg` vertices stay `0`. -/
noncomputable def colorFactorD (t : Term Γ) (σ : Assign Γ) : ℂ :=
  let th : QCDTheory := ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
  let zero : ℕ → (Fin 4 → ℂ) := fun _ => 0
  (∏ v, if Γ.g.kind v = .target then 1 else
    if isPdfOp v then
      match findField Γ v .eikonal 0,
        ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]? with
      | some e, some hp =>
        if col3 (Γ.g.field e) (σ e).2 = col3 (Γ.g.field hp) (σ hp).2 then 1 else 0
      | _, _ => 0
    else if Γ.g.kind v = .eikonalG then
      match findField Γ v .eikonal 0, findField Γ v .eikonal 1, findField Γ v .gluon 0 with
      | some e1, some e2, some hg =>
        eikonalVertexColor σ e1 e2 hg
      | _, _, _ => 0
    else
    match Model.SM.slotKinds (Γ.g.kind v) with
    | none => 0
    | some l =>
      let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v l
      let a : ℕ → Model.SM.Adj := fun i => match he i with
        | some h => adjOf (Γ.g.field h) (σ h).2
        | none => 0
      match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v)
          zero zero 0, he 1, he 0 with
      | some (_, colF), some hOut, some hIn =>
        colF a (col3 (Γ.g.field hOut) (σ hOut).2) (col3 (Γ.g.field hIn) (σ hIn).2)
      | none, _, _ =>
        match Model.SM.bosonColor (Γ.g.kind v) with
        | some c => c a
        | none => 0
      | _, _, _ => 0) *
  ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h),
    match Γ.g.field h with
    | .quark _ | .antiquark _ =>
      if col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
      else 0
    | .gluon | .ghost | .antighost =>
      if adjOf (Γ.g.field h) (σ h).2 = adjOf (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
      else 0
    | .eikonal =>
      if col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
      else 0

/-- **[GE.E25a]** Index assignments that carry spin labels only on the target's half-edges (the
chain's Dirac indices are contracted by the matrix product of [GE.E24e]). -/
def tgtSpinOnly (σ : Assign Γ) : Prop :=
  ∀ h, Γ.g.kind (Γ.g.vtx h) ≠ .target → spin4 (Γ.g.field h) (σ h).1 = 0

/-- **[GE.E25b]** Decidable test for target-only spin assignments. -/
instance (σ : Assign Γ) : Decidable (tgtSpinOnly σ) := by
  unfold tgtSpinOnly; infer_instance

/-- **[GE.E26a] The `d`-dimensional pre-integrand of a PDF term** (quark or antiquark operator):
the labelling factor, the sign of closed fermion loops, the eikonal propagators [GE.E32d], and the
sum over colour assignments and the target's Dirac indices of
`colour × T.amp × M[row at the end of hs₂, column at the start of hs₁]`, `M` the PDF chain
[GE.E32f], using the same assignment's unamputated gluon slots on a target with gluon legs. As in four
dimensions ([GE.E13]): no `1/(4π)` and no photon weights (Agent H's Born
ledger). `0` outside the scope of [GE.E32]. -/
noncomputable def pdfPreIntegrandD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  match pdfChain t, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some (hs₁, hs₂, s), some vT =>
    match hs₁.head?, hs₂.getLast? with
    | some h0, some hk =>
      let tE := t
      let t := t.factorTerm
      let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
      let hT := Γ.g.pair hk
      label * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * eikLinesD t H η *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          let M := if pdfGluonLegTarget vT then
              pdfTargetMatD t H η d hs₁ hs₂ s (fun h => spin4 (Γ.g.field h) (σ h).1)
            else pdfMatD t H η d hs₁ hs₂ s
          colorFactorD t σ * targetFactor tE σ H.loops vT *
            M (spin4 (Γ.g.field hT) (σ hT).1) (spin4 (Γ.g.field h0) (σ h0).1)
    | _, _ => 0
  | _, _ => 0

/-! ### Several open quark chains (four-quark targets; B60 (a), Q-B60-4q (b)) -/

/-- **[GE.E24n] The open quark chains** of a DIS term (B60 option (a), project lead 2026-12-08;
Q-B60-4q (b), 2026-12-09): one chain per quark leg of the target (half-edge of field `quark` at the
target, in the order of `hList`), each the outgoing quark half-edges along the fermion flow from
that leg back to the target, as in [GE.E24]. `none` outside the scope: no target or no quark leg,
a target leg that is neither a quark, an antiquark, nor a gluon whose other end is off the target,
quark/antiquark legs other than two per chain, a walk not returning to the target, an inner gluon
line [GE.E24k] whose ends are not on one chain, a non-target vertex off every chain or of a kind
other than `qqg`/`current`/`ctQuark`/`ctCurrent`, pair projections, or a PDF term. [GE.E26] uses
it only where [GE.E24] is `none` (four-quark targets: cat's ears, the `k = 1` graphs with target
legs `q q̄ q q̄ g`). -/
def openChains (t : Term Γ) : Option (List (List (Fin Γ.g.nH))) :=
  match (List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target with
  | none => none
  | some vT =>
    let starts := (hList Γ vT).filter fun h =>
      (match Γ.g.field h with | .quark _ => true | _ => false)
    let hss := starts.map fun h0 => h0 :: walkQuark Γ.g.nH h0
    let onC : List (Fin Γ.g.nH) → Fin Γ.g.nV → Bool := fun hs v =>
      hs.tail.any fun h => Γ.g.vtx h == v
    let okKind : Fin Γ.g.nV → Bool := fun v =>
      match Γ.g.kind v with
      | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
      | _ => false
    if (!starts.isEmpty &&
          ((hList Γ vT).filter fun h =>
              match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false).length ==
            2 * starts.length &&
          (hList Γ vT).all fun h =>
            match Γ.g.field h with
            | .quark _ | .antiquark _ => true
            | .gluon => !(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)
            | _ => false) && t.pairProj.isEmpty && t.kin.pdf.isNone &&
        hss.all (fun hs => match hs.getLast? with
          | some hk => Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) == .target
          | none => false) &&
        (innerGluonReps (Γ := Γ)).all (fun h =>
          hss.any fun hs => onC hs (Γ.g.vtx h) && onC hs (Γ.g.vtx (Γ.g.pair h))) &&
        (List.finRange Γ.g.nV).all (fun v =>
          Γ.g.kind v == .target || (hss.any (fun hs => onC hs v) && okKind v))
    then some hss else none

/-- **[GE.E24o] Inner gluon lines of one chain** `hs` (B60 (a)): the inner gluon lines [GE.E24k]
with an end at a vertex of `hs`. In the scope of [GE.E24n] both ends are on the same chain, so
every inner gluon line belongs to exactly one chain. -/
def chainGluonReps (hs : List (Fin Γ.g.nH)) : List (Fin Γ.g.nH) :=
  (innerGluonReps (Γ := Γ)).filter fun h => hs.tail.any fun h' => Γ.g.vtx h' == Γ.g.vtx h

/-- **[GE.E24p] Photon index fixed to a four-dimensional basis slot** (Q-B60-4q (b)): every
atom `γ^n` with label `n` (the photon label `nH` of [GE.E24c]) becomes `γ(e_ρ)`; other atoms are
unchanged. -/
noncomputable def photonSubst (n : ℕ) (ρ : Fin 4) (ts : List (Chain.FTerm (Fin 4 → ℂ))) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  ts.map fun x => (x.1, x.2.map fun a =>
    match a with
    | .idx k => if k = n then .vec (Chain.basisSlot ρ) else .idx k
    | a => a)

/-- **[GE.E24q] Dirac matrix of one of several chains** (B60 (a), Q-B60-4q (b)): as [GE.E24l],
summing over the gluon terms [GE.E23a] of the chain's own inner gluon lines [GE.E24o]; each target
gluon line enters with [GE.E24m]. With `ρ = some r` the photon index is the basis slot `e_r`
[GE.E24p] (the photon joins two chains); with `ρ = none` it is the label `nH`, contracted inside
the chain in `d` dimensions. -/
noncomputable def chainMatMD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        match ρ with
        | none => chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))
        | some r => photonSubst Γ.g.nH r
            (chainLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))))

/-- **[GE.E24r] Entry of a chain matrix at the target's Dirac indices**, as in [GE.E26]:
`M[row at the target end of the flow, column at h₀]` for the assignment `σ`. `0` for an empty
chain. -/
noncomputable def chainEntryD (M : Matrix (Fin 4) (Fin 4) ℂ) (σ : Assign Γ)
    (hs : List (Fin Γ.g.nH)) : ℂ :=
  match hs.head?, hs.getLast? with
  | some h0, some hk =>
    M (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1) (spin4 (Γ.g.field h0) (σ h0).1)
  | _, _ => 0

/-- **[GE.E24s] Number of photon vertices** (`current`, `ctCurrent`) on a chain. -/
def photonCount (hs : List (Fin Γ.g.nH)) : ℕ :=
  (hs.tail.filter fun h =>
    match Γ.g.kind (Γ.g.vtx h) with
    | .current _ | .ctCurrent _ _ => true
    | _ => false).length

/-- **[GE.E24t] Amplitude of several chains** for an assignment `σ` (B60 (a), project lead
2026-12-08; Q-B60-4q (b), project lead 2026-12-09): with the projector split [GE.E23b]
`(a, b)`, `−a · (metric part) + b · ∏_c M_c^{PP}`, where `M_c` is the entry [GE.E24r] of the chain
matrix [GE.E24q] of chain `c`, the target gluon labels read from `σ` as in [GE.E26].
* Metric part, both photon vertices on one chain: `∏_c M_c` with the photon label contracted in
  `d` dimensions inside that chain (as [GE.E26]).
* Metric part, the photon joins two chains: `Σ_{ρ ∈ Fin 4} η^{ρρ} ∏_c M_c(ρ)`, the photon index
  summed over four dimensions (Q-B60-4q (b)); the `d`-dependence is in `a, b` and inside each chain.
No fermion-ordering sign here beyond [GE.E26]'s closed-loop sign: the sign of the open chains
[GE.E11m] is in `targetFactor` [GE.E11], for this amplitude and for the four-dimensional [GE.E13],
which contracts the Dirac indices with `T.amp` in the same way (docstring only; Q-IDFERM (a), project
lead 2026-12-25). -/
noncomputable def multiChainAmpD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hss : List (List (Fin Γ.g.nH))) (σ : Assign Γ) : ℂ :=
  let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
  let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
  let prodE : PhotonMode → Option (Fin 4) → ℂ := fun pm ρ =>
    (hss.map fun hs => chainEntryD (chainMatMD t H η d pm hs μT ρ) σ hs).prod
  let metric : ℂ :=
    if hss.any fun hs => decide (2 ≤ photonCount (Γ := Γ) hs) then prodE .metric none
    else ∑ ρ : Fin 4, DiracModel4.η ρ * prodE .metric (some ρ)
  (-ab.1) * metric + ab.2 * prodE .momenta none

/-! ### Pair-projected DIS terms (B61 option (a), project lead 2026-12-09) -/

/-- **[GE.E24y] Target-line pair projection** (B61 option (a), project lead 2026-12-09; the scope
of the first version of [GE.E24u]): `ps` is a single quark projection `.quark hL hR` [GE.11d] on
the two target lines `h₀`, `h_k` of the chain `hs`: each of `hL`, `hR` is an end of one of them,
in either order (quark and antiquark targets). -/
def pairOnTargets (hs : List (Fin Γ.g.nH)) : List (PairProj Γ) → Bool
  | [.quark hL hR] =>
    match hs.head?, hs.getLast? with
    | some h0, some hk =>
      let on0 : Fin Γ.g.nH → Bool := fun h => h == h0 || h == Γ.g.pair h0
      let onk : Fin Γ.g.nH → Bool := fun h => h == hk || h == Γ.g.pair hk
      (on0 hL && onk hR) || (onk hL && on0 hR)
    | _, _ => false
  | _ => false

/-- **[GE.E24y1.h1] Chain positions of a projected line pair along the quark flow** (the old
[GE.E24y1] quark body): with `hO` (the `A` end where the quark leaves `A`) the outgoing half-edge
`h_a` of the chain `hs` and `pair hI` (the hard end of the line where the quark enters `A`) the
half-edge `h_b`, `a < b`: the pair `(a, b)`; `none` otherwise. -/
def pairPosAt (hs : List (Fin Γ.g.nH)) (hO hI : Fin Γ.g.nH) : Option (ℕ × ℕ) :=
  if hs.contains hO && hs.contains (Γ.g.pair hI) &&
      decide (hs.idxOf hO < hs.idxOf (Γ.g.pair hI))
  then some (hs.idxOf hO, hs.idxOf (Γ.g.pair hI)) else none

/-- **[GE.E24y1] Chain positions of a quark pair projection** (B61 option (a), project lead
2026-12-09): for `.quark hL hR`, the positions [GE.E24y1.h1] of its fermion-flow orientation
[GE.E10c.h1] `.quark hO hI` (`hO` the `A` end where the quark leaves `A`, [GE.E10c]). `none` for
a gluon projection or a projected line off the chain.

Old → new (Q-B61-antiq (a), project lead 2026-12-11): old: `(hL, hR)` in place of `(hO, hI)`,
so the reversed fermion flow (antiquark targets, `hL` an antiquark half-edge) gave `none` (and the
`d`-value `0` off the target lines) → the positions of `.quark hR hL` for antiquark targets.
Unchanged for quark targets ([GE.15.pf4]). -/
def pairPos (hs : List (Fin Γ.g.nH)) : PairProj Γ → Option (ℕ × ℕ)
  | .quark hL hR =>
    match pairFlow (.quark hL hR) with
    | .quark hO hI => pairPosAt hs hO hI
    | .gluon _ _ => none
  | .gluon _ _ => none

/-- **[GE.E24y2] Strict nesting** of chain positions `(a, b)` sorted by `a`: `a` increases and
`b` decreases strictly (the outermost projection, nearest the target, first). -/
def pairNested : List (ℕ × ℕ) → Bool
  | x :: y :: r => decide (x.1 < y.1) && decide (y.2 < x.2) && pairNested (y :: r)
  | _ => true

/-- **[GE.E24y3] Cut positions of the pair projections** `ps` on the chain `hs` (B61 option (a),
project lead 2026-12-09): their positions [GE.E24y1], outermost first, if every projection has a
position and they are strictly nested [GE.E24y2] (a region term `C_R Γ` with `R` larger than the
target, or a nested term `T_{R'} C_R Γ`); `none` otherwise or for no projection.
Old → new (B65 (n), lead 2026-12-14): two positions in a nested approximator term →
the single projection of `C_R Γ` retained by [RG.11.d7]. -/
def pairCuts (hs : List (Fin Γ.g.nH)) (ps : List (PairProj Γ)) : Option (List (ℕ × ℕ)) :=
  match ps.mapM (pairPos hs) with
  | some xs =>
    let ys := xs.mergeSort (fun x y => decide (x.1 ≤ y.1))
    if !ys.isEmpty && pairNested ys then some ys else none
  | none => none

/-- **[GE.E24u] The chain of a pair-projected DIS term** (B61 option (a), project lead
2026-12-09): for a term with quark pair projections `.quark hL hR` [GE.11d], the open chain
[GE.E24] `h₀, …, h_k` of the same term without the projections, provided either
* there is one projection, on the two target lines [GE.E24y] (either end, either order), or
* the projections sit on chain lines, read in the fermion-flow orientation of [GE.E10c]
  ([GE.E24y1]), and are strictly nested [GE.E24y3] (collinear subgraphs larger than the target,
  nested terms).
`none` otherwise: no pair projection, a gluon pair projection, the unprojected term outside
[GE.E24] (e.g. four-quark targets), or projections off the chain / not nested. (The body is
unchanged by Q-B61-antiq (a); through [GE.E24y1] antiquark-target projections off the target lines
now have a chain, old `none`.)
[GE.E24] itself is unchanged (`none` on pair-projected terms).

Old → new (B61 option (a), project lead 2026-12-09, extension to any attachment lines): old
scope: exactly one quark projection, on the two target lines (now the first case). -/
def pairChain (t : Term Γ) : Option (List (Fin Γ.g.nH)) :=
  if t.pairProj.isEmpty then none else
  match openChain { t with pairProj := [] } with
  | some hs =>
    if pairOnTargets hs t.pairProj || (pairCuts hs t.pairProj).isSome then some hs else none
  | none => none

/-- **[GE.E24v] Spin part of the quark pair-projection factor** [GE.E10c] at the spin labels
`sp`, copied from [GE.E10c]: `(γ⁻/2)[sp (pair hL), sp (pair hR)] · (L_R · γ⁺/2 · L_L)[sp hR, sp hL]`
with `γ⁻ = γ(1, 0, 0_T)`, `γ⁺ = γ(0, 1, 0_T)` and the line matrices [GE.E10a] `L_L`, `L_R` at the
physical loop momenta `ℓ`. In the scope of [GE.E24u] both lines are target lines, whose line
matrices are the Dirac insertions only (no momentum, no `d`-dependence). The colour `δ`s of
[GE.E10c] are not included (in `d` dimensions they are in [GE.E25]). `0` for a gluon projection. -/
noncomputable def pairSpinFactor (t : Term Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (sp : Fin Γ.g.nH → Fin 4) : PairProj Γ → ℂ
  | .quark hL hR =>
    let gm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
    let gp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)
    gm (sp (Γ.g.pair hL)) (sp (Γ.g.pair hR)) *
      (quarkLineMat t ℓ η (Γ.g.pair hR) * gp * quarkLineMat t ℓ η hL) (sp hR) (sp hL)
  | .gluon _ _ => 0

/-- **[GE.E24w] Flat line of the hard part of a chain** for a choice of gluon terms `ch`: the
flat line [GE.E24d] without its two end lines (the target lines of [GE.E24u]),
`V(vtx h_k) L(h_{k−1}) ⋯ L(h₁) V(vtx h₁)`, rows at the outgoing quark `h_k`, columns at the
incoming quark `pair h₀`, times the choice's coefficients. -/
noncomputable def pairHardLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    List (Chain.FTerm (Fin 4 → ℂ)) :=
  fsmul (ch.map fun e => e.2.1).prod
    ((((chainElemsD t H η pm hs ch).drop 1).dropLast).foldr fmul fone)

/-- **[GE.E24x] Dirac matrix of the hard part of a chain** in `d` dimensions: as [GE.E24l], with
the hard flat line [GE.E24w] in place of [GE.E24d] and the K-aware target slots [GE.E24m]. -/
noncomputable def pairHardMatD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        pairHardLineD t H η pm hs (ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonKEntry t H μT)))

/-- **[GE.E26d] The `d`-dimensional pre-integrand of a DIS term with a quark pair projection on
the target lines** [GE.E24y] (B61 option (a), project lead 2026-12-09; the body of the first
version of [GE.E26c], unchanged): the region terms `C_R Γ` [RG.11.d8] with `R = {target}`. As
[GE.E26] (labelling factor, `1/(4π)`, closed-loop sign, projector split [GE.E23b], sum over colour
assignments and the target's Dirac indices of `colour × T.amp × …`), with the chain entry replaced
by the contraction of the `d`-dimensional hard matrix `M = −a M^{g} + b M^{PP}` [GE.E24x] with the
four-dimensional pair-projection factor [GE.E24v] of the fermion-flow orientation [GE.E10c.h1] of the projection, exactly as
[GE.13] contracts the hard vertex factors with [GE.E10c]: the hard Dirac labels `u` (at `h_k`) and
`v` (at `pair h₀`) are summed, the target's labels are read from the assignment; the hard part
enters as `tr(M γ⁻/2)` along the quark flow for both targets ([GE.15.pf5]).

Old → new (Q-B61-antiq (a), project lead 2026-12-11): old: [GE.E24v] of the projection `p` as
stored (for an antiquark target the contraction `Σ M[u,v] (γ⁻/2)[u,v]`, transposed) → [GE.E24v] of
`pairFlow p`. Unchanged for quark targets ([GE.15.pf6]). -/
noncomputable def preIntegrandPPT (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) : ℂ :=
  match t.pairProj, hs.head?, hs.getLast? with
  | [p], some h0, some hk =>
    let tE := t
    let t := t.factorTerm
    let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
    let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
    label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
        let M : Matrix (Fin 4) (Fin 4) ℂ :=
          (-ab.1) • pairHardMatD t H η d .metric hs μT + ab.2 • pairHardMatD t H η d .momenta hs μT
        colorFactorD t σ * targetFactor tE σ H.loops vT *
          ∑ u : Fin 4, ∑ v : Fin 4, M u v *
            pairSpinFactor tE H.loops η
              (Function.update (Function.update μT hk u) (Γ.g.pair h0) v) (pairFlow p)
  | _, _, _ => 0

/-- **[GE.E24z] The pair-projection matrices as flat lines** (B61 option (a)): `γ⁺/2` and `γ⁻/2`
with `γ⁺ = γ(0, 1, 0_T)`, `γ⁻ = γ(1, 0, 0_T)`, as in [GE.E10c]. -/
noncomputable def gPlusLine : List (Chain.FTerm (Fin 4 → ℂ)) :=
  [((1 / 2 : ℂ), [Chain.Atom.vec (cvec ⟨0, 1, 0⟩)])]

/-- **[GE.E24z0]** `γ⁻/2` as a flat line (see [GE.E24z] `gPlusLine`). -/
noncomputable def gMinusLine : List (Chain.FTerm (Fin 4 → ℂ)) :=
  [((1 / 2 : ℂ), [Chain.Atom.vec (cvec ⟨1, 0, 0⟩)])]

/-- **[GE.E24z1] Slice** `[s, e]` (both included) of a list. -/
def elemSlice {α : Type*} (E : List α) (s e : ℕ) : List α := (E.drop s).take (e + 1 - s)

/-- **[GE.E24z2] Flat lines of the pieces of a pair-projected chain** (B61 option (a), project
lead 2026-12-09) for a photon mode, a choice of gluon terms `ch` and the nested cut positions
`cs = [(a₁, b₁), …, (a_n, b_n)]` [GE.E24y3] (outermost first). With the factors [GE.E24f]
`E = [L(h_k), V(vtx h_k), …, V(vtx h₁), L(h₀)]` (`L(h_m)` at `2(k − m)`), the pieces are
* the hard part `V(vtx h_{b_n}) L(h_{b_n − 1}) ⋯ L(h_{a_n + 1}) V(vtx h_{a_n + 1})`;
* for consecutive projections `(a, b)` (outer), `(a', b')` (inner) the middle collinear piece
  `[V(vtx h_b) ⋯ L(h_{b'})] · γ⁺/2 · [L(h_{a'}) ⋯ V(vtx h_{a + 1})] · γ⁻/2`;
* the outer collinear piece `[L(h_k) ⋯ L(h_{b₁})] · γ⁺/2 · [L(h_{a₁}) ⋯ L(h₀)]`,
each line of a projection on its `A` side, as the line matrices `L_L`, `L_R` in [GE.E10c].
The coefficients of `ch` are not included. `[]` for no projection. -/
noncomputable def pairPieceLines (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (cs : List (ℕ × ℕ)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    List (List (Chain.FTerm (Fin 4 → ℂ))) :=
  let E := chainElemsD t H η pm hs ch
  let k := hs.length - 1
  let line : ℕ → ℕ → List (Chain.FTerm (Fin 4 → ℂ)) := fun s e => (elemSlice E s e).foldr fmul fone
  match cs.head?, cs.getLast? with
  | some o, some n =>
    line (2 * (k - n.2) + 1) (2 * (k - n.1) - 1) ::
      ((cs.zip cs.tail).map fun x =>
        fmul (line (2 * (k - x.1.2) + 1) (2 * (k - x.2.2)))
          (fmul gPlusLine (fmul (line (2 * (k - x.2.1)) (2 * (k - x.1.1) - 1)) gMinusLine))) ++
      [fmul (line 0 (2 * (k - o.2))) (fmul gPlusLine (line (2 * (k - o.1)) (2 * k)))]
  | _, _ => []

/-- **[GE.E24z3] Closed Lorentz labels:** in every term of the flat line each label atom occurs
exactly twice (no gluon or photon label shared with another piece). -/
def labelsPaired (ts : List (Chain.FTerm (Fin 4 → ℂ))) : Bool :=
  ts.all fun x => x.2.all fun a =>
    match a with
    | .idx n => x.2.countP (fun b => match b with | .idx m => m == n | _ => false) == 2
    | _ => true

/-- **[GE.E24z4] Amplitude of the pieces** [GE.E24z2] at the target's Dirac labels `(a₀, b₀)`
(row at the end of the flow, column at `h₀`, as [GE.E26]): the Fierz form of [GE.E10c] at each
projection, `tr(M_hard γ⁻/2) · ∏_{middle} tr(M_mid) · M_outer[a₀, b₀]`, each piece reduced in `d`
dimensions [GE.E24g]; the hard contraction is the double sum of [GE.E26d]. `0` for fewer than two
pieces. -/
noncomputable def pairNestAmpD (H : HardSplit Γ) (d : ℂ)
    (ls : List (List (Chain.FTerm (Fin 4 → ℂ)))) (a₀ b₀ : Fin 4) : ℂ :=
  let gm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
  match ls with
  | hard :: rest =>
    match rest.reverse with
    | outer :: midsRev =>
      (∑ u : Fin 4, ∑ v : Fin 4, flatMatD H d hard u v * gm v u) *
        (midsRev.map fun m => Matrix.trace (flatMatD H d m)).prod * flatMatD H d outer a₀ b₀
    | [] => 0
  | [] => 0

/-- **[GE.E26e] The `d`-dimensional pre-integrand of a DIS term with nested quark pair
projections on chain lines** [GE.E24y3] (B61 option (a), project lead 2026-12-09): region terms
`C_R Γ` with `R` larger than the target (e.g. `A = {target, ctQuark}`) and nested terms. As
[GE.E26d], with the amplitude [GE.E24z4] of the pieces [GE.E24z2] summed over the gluon choices
(inner gluon lines [GE.E24k] by [GE.E23a], target gluons fixed by [GE.E24m]) times their
coefficients, for each photon mode. `0` if a Lorentz label of some choice is shared between two
pieces [GE.E24z3] (not covered: the index would have to be contracted across the projection), or
outside the scope of [GE.E24y3].

Old → new (Q-B61-antiq (a), project lead 2026-12-11): the body is unchanged; through the
fermion-flow positions [GE.E24y1] antiquark-target projections off the target lines are now in
its scope (old value `0`), e.g. [GE.15.pf8]. Unchanged for quark targets. -/
noncomputable def preIntegrandPPN (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) : ℂ :=
  match pairCuts hs t.pairProj, hs.head?, hs.getLast? with
  | some cs, some h0, some hk =>
    let tE := t
    let t := t.factorTerm
    let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
    let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
    label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
        let chs := (((innerGluonReps (Γ := Γ)).map fun h =>
            (gluonTermsD t H η h).map fun x => (h, x)).sections).map fun ch =>
              ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)
        let a₀ := spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1
        let b₀ := spin4 (Γ.g.field h0) (σ h0).1
        let amp : PhotonMode → ℂ := fun pm =>
          if chs.all (fun ch => (pairPieceLines t H η pm hs cs ch).all labelsPaired) then
            (chs.map fun ch => (ch.map fun e => e.2.1).prod *
              pairNestAmpD H d (pairPieceLines t H η pm hs cs ch) a₀ b₀).sum
          else 0
        colorFactorD t σ * targetFactor tE σ H.loops vT * ((-ab.1) * amp .metric + ab.2 * amp .momenta)
  | _, _, _ => 0

/-! ### Target-fed three-gluon vertices off the chain (B85 (A), project lead 2026-12-21) -/

/-- **[GE.E24g1] A target-fed three-gluon vertex**: a `ggg` vertex with three gluon half-edges, two of
them paired with the target and the others paired with a vertex satisfying `onChain`. -/
def gggTargetFed (onChain : Fin Γ.g.nV → Bool) (v : Fin Γ.g.nV) : Bool :=
  Γ.g.kind v == .ggg && (hList Γ v).length == 3 &&
    ((hList Γ v).filter fun h => Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target).length == 2 &&
    (hList Γ v).all fun h => Γ.g.field h == .gluon &&
      (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target || onChain (Γ.g.vtx (Γ.g.pair h)))

/-- **[GE.E24g1] The open quark chain of a DIS term with target-fed three-gluon vertices** (B85 (A)):
as [GE.E24], except that a non-target vertex off the chain may also be a target-fed `ggg` vertex
(`gggTargetFed`), and at least one such vertex exists (`none` otherwise; those terms are in the
scope of [GE.E24] or outside both). -/
def openChainG (t : Term Γ) : Option (List (Fin Γ.g.nH)) :=
  match (List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target with
  | none => none
  | some vT =>
    match (hList Γ vT).find? (fun h =>
        (match Γ.g.field h with | .quark _ => true | _ => false)) with
    | none => none
    | some h0 =>
      let hs := h0 :: walkQuark Γ.g.nH h0
      let onChain : Fin Γ.g.nV → Bool := fun v => hs.tail.any fun h => Γ.g.vtx h == v
      let okKind : Fin Γ.g.nV → Bool := fun v =>
        match Γ.g.kind v with
        | .qqg _ | .current _ | .ctQuark _ _ | .ctCurrent _ _ => true
        | _ => false
      if (((hList Γ vT).filter fun h =>
              match Γ.g.field h with | .quark _ | .antiquark _ => true | _ => false).length == 2 &&
            (hList Γ vT).all fun h =>
              match Γ.g.field h with
              | .quark _ | .antiquark _ => true
              | .gluon => !(Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)
              | _ => false) && t.pairProj.isEmpty && t.kin.pdf.isNone &&
          (match hs.getLast? with
            | some hk => Γ.g.kind (Γ.g.vtx (Γ.g.pair hk)) == .target
            | none => false) &&
          (List.finRange Γ.g.nV).any (fun v => Γ.g.kind v == .ggg) &&
          (List.finRange Γ.g.nV).all (fun v => Γ.g.kind v == .target || (onChain v && okKind v) ||
            gggTargetFed onChain v)
      then some hs else none

/-- **[GE.E24g2] Lorentz part of a three-gluon vertex** `v` (B85 (A)): the UFO `GC_10 · VVV1` of
`V_36` (its colour `f(1,2,3)` is in [GE.E25] through [N.R3c]). Right of the cut, old → new (B148
(A), project lead 2026-12-27): the same as left, since `GC_10 = −g_s` is real → with the factor `−1` of
[N.R3], since `VVV1` is odd in the momenta. `g_s = 4π`, `e = 1` (Q-G5, as [GE.E9]); slots in the
order `slotKinds`, slot vectors `xs` except `y` at the half-edge `hc`, momenta of the vertex's half-edges
as in [GE.E9]. -/
noncomputable def gggLorentzD (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (xs : Fin Γ.g.nH → (Fin 4 → ℂ)) (hc : Fin Γ.g.nH) (y : Fin 4 → ℂ) : ℂ :=
  let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v [.gluon, .gluon, .gluon]
  let x : Fin 3 → (Fin 4 → ℂ) := fun i => match he (i : ℕ) with
    | some h => if h = hc then y else xs h
    | none => 0
  let p : Fin 3 → (Fin 4 → ℂ) := fun i => match he (i : ℕ) with
    | some h => cvec (t.vertexMom h H.loops)
    | none => 0
  (if Γ.side v then 1 else -1 : ℂ) * Model.SM.GC_10 (4 * Real.pi) 1 *
    Model.SM.VVV1 DiracModel4.g x p

/-- **[GE.E24g2]** The vector `∑ c v` of a flat line of single slashed vectors `∑ c v̸` (other words
contribute `0`). -/
noncomputable def ftVecD (ts : List (Chain.FTerm (Fin 4 → ℂ))) : Fin 4 → ℂ :=
  (ts.map fun x => match x.2 with
    | [Chain.Atom.vec y] => x.1 • y
    | _ => 0).sum

/-- **[GE.E24g2]** The end at `h` of the line of `h` in a choice of gluon terms. -/
def choiceEnd (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (h : Fin Γ.g.nH) : Option GEnd :=
  (ch.find? fun e => e.1 == h || Γ.g.pair e.1 == h).map fun e =>
    if e.1 == h then e.2.2.1 else e.2.2.2

/-- **[GE.E24g2] Contraction of a gluon term with a three-gluon vertex** (B85 (A)): for an entry
`(r, c, e₁, e₂)` of the choice `ch` whose line runs from a `ggg` vertex to a non-target vertex, the
vertex's Lorentz part [GE.E24g2] (other slots: the vectors of their ends in `ch`, i.e. the target
slots [GE.E24m]) is contracted with the vertex end: `(label, label)` gives the other end
`∑_μ η_μμ X(e_μ) e̸_μ`; a vertex end `∑ a v̸` gives the coefficient `c ∑ a X(v)`. Other entries
are unchanged. -/
noncomputable def gggEntryD (t : Term Γ) (H : HardSplit Γ)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (e : Fin Γ.g.nH × (ℂ × GEnd × GEnd)) :
    Fin Γ.g.nH × (ℂ × GEnd × GEnd) :=
  let r := e.1
  let atV : Option (Fin Γ.g.nH) :=
    if Γ.g.kind (Γ.g.vtx r) = .ggg ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair r)) ≠ .target then some r
    else if Γ.g.kind (Γ.g.vtx (Γ.g.pair r)) = .ggg ∧ Γ.g.kind (Γ.g.vtx r) ≠ .target then
      some (Γ.g.pair r)
    else none
  match atV with
  | none => e
  | some hc =>
    let xs : Fin Γ.g.nH → (Fin 4 → ℂ) := fun h =>
      match choiceEnd ch h with
      | some (.lin ts) => ftVecD ts
      | _ => 0
    let X : (Fin 4 → ℂ) → ℂ := gggLorentzD t H (Γ.g.vtx hc) xs hc
    let eV := if hc = r then e.2.2.1 else e.2.2.2
    let eC := if hc = r then e.2.2.2 else e.2.2.1
    let ce : ℂ × GEnd :=
      match eV, eC with
      | .label, .label =>
        (e.2.1, .lin ((List.finRange 4).map fun μ =>
          (DiracModel4.g (Chain.basisSlot μ) (Chain.basisSlot μ) * X (Chain.basisSlot μ),
            [Chain.Atom.vec (Chain.basisSlot μ)])))
      | .lin ts, _ =>
        (e.2.1 * (ts.map fun x => match x.2 with
          | [Chain.Atom.vec y] => x.1 * X y
          | _ => 0).sum, eC)
      | .label, .lin _ => (0, eC)
    if hc = r then (r, (ce.1, .lin [], ce.2)) else (r, (ce.1, ce.2, .lin []))

/-- **[GE.E24g3] Dirac matrix of the chain with target-fed three-gluon vertices** (B85 (A)): as
[GE.E24l], with the entries of the inner gluon lines at a `ggg` vertex contracted by [GE.E24g2]. -/
noncomputable def chainMatGD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  flatMatD H d (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap fun ch =>
        let chT := ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)
        chainLineD t H η pm hs (chT.map (gggEntryD t H chT)))

/-- **[GE.E26g] The `d`-dimensional pre-integrand of a DIS term with target-fed three-gluon
vertices** (B85 (A), project lead 2026-12-21): [GE.E26] with the chain [GE.E24g1] and the chain
matrix [GE.E24g3]; the colour `f^{abc}` of the `ggg` vertices is in [GE.E25]. `0` outside the scope
of [GE.E24g1]. -/
noncomputable def preIntegrandGD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  match openChainG t, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some hs, some vT =>
    match hs.head?, hs.getLast? with
    | some h0, some hk =>
      let tE := t
      let t := t.factorTerm
      let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
      let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
      let M : Assign Γ → Matrix (Fin 4) (Fin 4) ℂ := fun σ =>
        let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
        (-ab.1) • chainMatGD t H η d .metric hs μT + ab.2 • chainMatGD t H η d .momenta hs μT
      let hT := Γ.g.pair hk
      label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t σ * targetFactor tE σ H.loops vT *
            M σ (spin4 (Γ.g.field hT) (σ hT).1) (spin4 (Γ.g.field h0) (σ h0).1)
    | _, _ => 0
  | _, _ => 0

/-- **[GE.E26c] The `d`-dimensional pre-integrand of a pair-projected DIS term** (B61 option (a),
project lead 2026-12-09): in the scope of [GE.E24u], the target-line form [GE.E26d] for a single
projection on the target lines [GE.E24y], otherwise the nested form [GE.E26e]. `0` outside the
scope of [GE.E24u].

Old → new (B61 option (a), project lead 2026-12-09, extension to any attachment lines): the body
is now [GE.E26d] (unchanged, old scope) or [GE.E26e] (new: projections on other chain lines,
several nested projections; old value `0`).

Old → new (B85 option (A), project lead 2026-12-21): outside the scope of [GE.E24u] the value `0` →
the pre-integrand [GE.E26g] of target-fed three-gluon vertices (still `0` outside its scope). -/
noncomputable def preIntegrandPPD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  match pairChain t, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some hs, some vT =>
    if pairOnTargets hs t.pairProj then preIntegrandPPT t H η d hs vT
    else preIntegrandPPN t H η d hs vT
  | _, _ => preIntegrandGD t H η d

/-- **[GE.E26b] The `d`-dimensional pre-integrand of a DIS term with several open chains**
(B60 (a), Q-B60-4q (b)): as [GE.E26] with the amplitude [GE.E24t] of the chains [GE.E24n] in place
of the single chain entry.

Old → new (B61 option (a), project lead 2026-12-09): outside the scope of [GE.E24n] the value `0`
→ the pair-projected pre-integrand [GE.E26c] (still `0` outside the scope of [GE.E24u]). Unchanged
where [GE.E24n] has chains. -/
noncomputable def preIntegrandMCD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  match openChains t, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some hss, some vT =>
    let tE := t
    let t := t.factorTerm
    let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
    label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t σ * targetFactor tE σ H.loops vT * multiChainAmpD t H η d hss σ
  | _, _ => preIntegrandPPD t H η d

/-- **[GE.E26] The `d`-dimensional pre-integrand** of a DIS term at the hard-loop split `H` and
`i0 = η` (stage A of [GE.15]): labelling factor, `1/(4π)`, the projector split [GE.E23b] with the
chain matrices [GE.E24e], and the sum over colour assignments and the target's Dirac indices of
`colour × T.amp × M[row at the end of the flow, column at h₀]`. `0` outside the scope of
[GE.E24]. PDF terms use [GE.E26a].

Old → new (B60 option (a), project lead 2026-12-08): the chain matrix [GE.E24e] → [GE.E24l],
which depends on the assignment through the Lorentz labels of the target's gluon legs (the same
matrix when the target has none).

Old → new (B60 option (a), project lead 2026-12-08; Q-B60-4q (b), project lead 2026-12-09):
outside the scope of [GE.E24] the value `0` → the several-chain pre-integrand [GE.E26b] (four-quark
targets; still `0` outside the scope of [GE.E24n]). Unchanged where [GE.E24] is not `none`.

Old → new (B61 option (a), project lead 2026-12-09): through [GE.E26b], DIS terms with a quark
pair projection on the target lines (the region terms `C_R Γ`) get the pre-integrand [GE.E26c]
(old: `0`). -/
noncomputable def preIntegrandD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  if t.kin.pdf.isSome then pdfPreIntegrandD t H η d else
  match openChain t, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some hs, some vT =>
    match hs.head?, hs.getLast? with
    | some h0, some hk =>
      let tE := t
      let t := t.factorTerm
      let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
      let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
      let M : Assign Γ → Matrix (Fin 4) (Fin 4) ℂ := fun σ =>
        let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
        (-ab.1) • chainMatTD t H η d .metric hs μT + ab.2 • chainMatTD t H η d .momenta hs μT
      let hT := Γ.g.pair hk
      label * (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t σ * targetFactor tE σ H.loops vT *
            M σ (spin4 (Γ.g.field hT) (σ hT).1) (spin4 (Γ.g.field h0) (σ h0).1)
    | _, _ => 0
  | _, _ => preIntegrandMCD t H η d

end Eval4

/-- **[GE.15b] Dim-reg integration of a one-loop reduced integrand** (design note §7, layer 7).
`F ε l⁺ ρ` is the integrand after the `l⁻` integral (residues or the cut `δ⁺`) and the angular
average in `l_T` (the CDR split `w₀ + l_T² w₁`, N.D9), at `|l_T| = ρ`. The `l_T` integral is taken
by `D` at `r = 0` in the transverse dimension `2 − 2ε` [H.3], then the `l⁺` integral over `(0, L)` by the
`ε`-continued endpoint integral [P0.E2.d9]. -/
noncomputable def drLoop (D : DimReg) (L : ℝ) (F : ℂ → ℝ → ℝ → ℂ) : ℂ → ℂ :=
  DR.endpointDR (fun ε lp => D.integral (FR.transverseDim ε) 0 fun _ ρ => F ε lp ρ) L

/-- **[GE.15c]** Unfolding of [GE.15b]. -/
theorem drLoop_apply (D : DimReg) (L : ℝ) (F : ℂ → ℝ → ℝ → ℂ) (ε : ℂ) :
    drLoop D L F ε =
      DR.endpointRegAny (fun lp => D.integral (FR.transverseDim ε) 0 fun _ ρ => F ε lp ρ) L := rfl

/-! ### The integration step of [GE.15] -/

/-- **[GE.E27] Blob loop:** a loop that runs through the target (a target half-edge depends on it).
Its variables are 4-dimensional Lebesgue integrals (G.34: blob legs are not continued). -/
def blobLoop {Γ : CutGraph nf} (t : Term Γ) (j : Fin Γ.g.loops) : Bool :=
  (List.finRange Γ.g.nH).any fun h => Γ.g.kind (Γ.g.vtx h) == .target && t.route.loopCoeff h j != 0

/-- **[GE.E27c] A loop-space direction on which no target leg depends:** every half-edge at the
target has `∑ₖ loopCoeff h k · c k = 0`. The target legs are 4-dimensional (G.34, decision of
2026-12-02), so the regulated transverse momentum of a hard loop can only run along such a
direction. -/
def annihTarget {Γ : CutGraph nf} (R : MomentumRouting Γ) (c : Fin Γ.g.loops → ℤ) : Bool :=
  (List.finRange Γ.g.nH).all fun h =>
    Γ.g.kind (Γ.g.vtx h) != .target || (∑ k, R.loopCoeff h k * c k) == 0

/-- **[GE.E27d] Candidate regulated directions:** the unit vectors `eⱼ` and the vectors
`eⱼ ± eₖ` (`j < k`) that no target leg depends on [GE.E27c]. Each candidate has first nonzero
entry `1`. For a loop that does not touch the target (the virtual vertex, a self-energy) the
direction is its unit vector. For real emission, whose cut lines are both loop coordinates and
whose target legs carry their sum, it is `e_j − e_k` ([GE.26]). -/
def hardDirs {Γ : CutGraph nf} (R : MomentumRouting Γ) : List (Fin Γ.g.loops → ℤ) :=
  let L := List.finRange Γ.g.loops
  let cands : List (Fin Γ.g.loops → ℤ) := L.map (fun j => Pi.single j 1) ++
    L.flatMap fun j => (L.filter fun k => decide (j < k)).flatMap fun k =>
      [Pi.single j 1 - Pi.single k 1, Pi.single j 1 + Pi.single k 1]
  cands.filter (annihTarget R)

/-- **[GE.E27e] Shape of the dim-reg integration** of a term: a tree term (all loop variables are
4-dimensional target-leg variables), one hard direction `c` with its integration loop `j`
(`c j = 1`), or something else (two or more hard loops, or a hard direction outside the candidate
set [GE.E27d]: value `0`, TODO). -/
inductive HardShape (n : ℕ)
  | tree
  | one (j : Fin n) (c : Fin n → ℤ)
  | other

/-- **[GE.E27f] Target-row matrix:** the loop coefficients of the target half-edges (other rows
`0`), over `ℚ`. -/
def targetRows {Γ : CutGraph nf} (R : MomentumRouting Γ) : Matrix (Fin Γ.g.nH) (Fin Γ.g.loops) ℚ :=
  fun h k => if Γ.g.kind (Γ.g.vtx h) = .target then (R.loopCoeff h k : ℚ) else 0

/-- **[GE.E27g1]** Some target leg carries a loop momentum, i.e. the graph has a blob variable
(false for the target tadpole). -/
def tgtCarriesLoop {Γ : CutGraph nf} (R : MomentumRouting Γ) : Bool :=
  (List.finRange Γ.g.nH).any fun h => Γ.g.kind (Γ.g.vtx h) == .target &&
    (List.finRange Γ.g.loops).any fun i => R.loopCoeff h i != 0

/-- **[GE.E27g] The shape of a routing** [GE.E27e]: one hard direction when there is exactly one
candidate [GE.E27d], integrated along the eikonal-cut loop [GE.E8c] of a PDF graph if the direction
has a nonzero entry there, else along its first loop with a nonzero entry; a tree when there is
none and the target rows have full rank (no direction at all avoids the target); otherwise
`other`.
Old → new (B102, B104, project lead 2026-12-22/23): the eikonal-cut loop, whose plus component is
pinned [GE.E31], was never used, so a direction along it alone gave `other` → it is preferred
([GE.E29n] integrates its transverse momentum at fixed target legs). It is still not used when no
target leg carries a loop momentum (the target tadpole, no blob variable): value `0` as before.
DIS graphs have no eikonal lines; nothing changes for them.

**All-orders:** two or more hard loops give `.other` (value `0`) (#50). -/
noncomputable def hardShape {Γ : CutGraph nf} (R : MomentumRouting Γ) : HardShape Γ.g.loops :=
  match hardDirs R with
  | [c] =>
    match ((List.finRange Γ.g.loops).find? (fun k => c k != 0 && eikCoord R k &&
        tgtCarriesLoop R)).or
        ((List.finRange Γ.g.loops).find? (fun k => c k != 0 && !eikCoord R k)) with
    | some j => .one j c
    | none => .other
  | [] => open Classical in if (targetRows R).rank = Γ.g.loops then .tree else .other
  | _ => .other

/-- **[GE.E27h]** A single candidate gives one hard direction, integrated along its first nonzero
entry, if that direction does not touch the eikonal-cut loop. Old → new (B102, project lead
2026-12-22): hypothesis `he` added, since a direction that touches that loop is now integrated along
it [GE.E27g]. -/
theorem hardShape_of_hardDirs {Γ : CutGraph nf} (R : MomentumRouting Γ) (c : Fin Γ.g.loops → ℤ)
    (j : Fin Γ.g.loops) (hc : hardDirs R = [c]) (he : ∀ k, c k ≠ 0 → eikCoord R k = false)
    (hj : (List.finRange Γ.g.loops).find? (fun k => c k != 0 && !eikCoord R k) = some j) :
    hardShape R = .one j c := by
  have hn : (List.finRange Γ.g.loops).find? (fun k => c k != 0 && eikCoord R k &&
      tgtCarriesLoop R) = none := by
    rw [List.find?_eq_none]
    intro k _ hk
    simp only [Bool.and_eq_true, bne_iff_ne] at hk
    rw [he k hk.1.1] at hk
    exact absurd hk.1.2 (by simp)
  unfold hardShape
  rw [hc]
  simp only [hn, hj, Option.none_or]

/-- **[GE.E27b] On-shell insertion** (LSZ, decision Q-G1). An uncut, non-target line routed exactly
like a cut line (the same loop and `q` coefficients, up to orientation) carries the cut line's
on-shell momentum. Then a self-energy or counterterm insertion sits on the cut line, and its
propagator `1/(p² + i0)` is at `p² = 0`. Such terms are amputated, i.e. they get value `0`. The
residue factor `√R` of each cut or external massless line is `1` in dim reg (the on-shell
self-energy is scaleless), and the field counterterm's half on the line comes with the counterterm
graphs (`kin.ct`). Eikonal lines are left out on both sides: the cut eikonal line of a PDF graph is
not on a mass shell, and an uncut Wilson-line segment routed like it is an eikonal propagator
`1/(n·p)`, not a self-energy insertion. (Old: eikonal lines were not excluded; this matters only
for PDF graphs, new in [GE.15].) -/
def onShellInsertion {Γ : CutGraph nf} (t : Term Γ) : Bool :=
  let R := t.route
  let same : Fin Γ.g.nH → Fin Γ.g.nH → Bool := fun h h' =>
    (List.finRange Γ.g.loops).all (fun j => R.loopCoeff h j == R.loopCoeff h' j) &&
      R.qCoeff h == R.qCoeff h'
  (List.finRange Γ.g.nH).any fun h =>
    !Canon.isCut Γ h && Γ.g.kind (Γ.g.vtx h) != .target &&
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) != .target && Γ.g.field h != .eikonal &&
      (List.finRange Γ.g.nH).any fun h' => Canon.isCut Γ h' && Γ.g.field h' != .eikonal &&
        (same h h' || same h (Γ.g.pair h'))

/-- **[GE.E27q] Struck lines of an on-shell insertion** at `gPower = 2` (B93 (A), B94-2, project lead
2026-12-22): the pairs `(c, u)` of outgoing quark half-edges (along the fermion flow) with `c` cut, `u`
uncut, neither line at the target, and the same routing. Empty at other orders, where [GE.E27b]
keeps the value `0`. -/
def struckLines {Γ : CutGraph nf} (t : Term Γ) : List (Fin Γ.g.nH × Fin Γ.g.nH) :=
  let R := t.route
  let atT : Fin Γ.g.nH → Bool := fun h =>
    Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target
  let outs := (List.finRange Γ.g.nH).filter fun h =>
    (match Γ.g.field h with | .quark _ => true | _ => false) && !atT h
  if Γ.g.gPower = 2 then
    (outs.filter (Canon.isCut Γ)).flatMap fun c =>
      (outs.filter fun u => !Canon.isCut Γ u && R.qCoeff u == R.qCoeff c &&
        (List.finRange Γ.g.loops).all fun j => R.loopCoeff u j == R.loopCoeff c j).map fun u => (c, u)
  else []

/-- **[GE.E27r] Residue term of a cut-line `ctQuark` graph** (B94-2, project lead 2026-12-22): for a
single struck pair [GE.E27q] joined by a `ctQuark` vertex, the term with the residue rules [GE.11g] on
the cut and the on-shell line, so that the chain is `−1 ×` the chain with the bare cut line. -/
def struckCt {Γ : CutGraph nf} (t : Term Γ) : Option (Term Γ) :=
  match struckLines t with
  | [(c, u)] =>
    let isCt : Fin Γ.g.nV → Bool := fun v =>
      match Γ.g.kind v with | .ctQuark _ _ => true | _ => false
    if (Γ.g.vtx c == Γ.g.vtx (Γ.g.pair u) && isCt (Γ.g.vtx c)) ||
        (Γ.g.vtx u == Γ.g.vtx (Γ.g.pair c) && isCt (Γ.g.vtx u)) then
      some (t.withRes fun h => if h = c then some .cut else if h = u then some .prop else none)
    else none
  | _ => none

/-- **[GE.E27s] Residue term of a struck-line self-energy** (B93 (A), project lead 2026-12-22): for a
single struck pair `(c, u)` [GE.E27q] joined by a quark line `s` and a gluon line `g`, both uncut and
from the same first to the same second vertex of the flow, the term with the residue rules [GE.11g]:
the loop quark's numerator is the slash of the gluon's momentum. The result is regular in `p²`. -/
def struckSE {Γ : CutGraph nf} (t : Term Γ) : Option (Term Γ) :=
  match struckLines t with
  | [(c, u)] =>
    let cand : List (Fin Γ.g.nH × Fin Γ.g.nH) := (List.finRange Γ.g.nH).flatMap fun s =>
      ((List.finRange Γ.g.nH).filter fun g =>
        (match Γ.g.field s with | .quark _ => true | _ => false) && Γ.g.field g == .gluon &&
          !Canon.isCut Γ s && !Canon.isCut Γ g &&
          Γ.g.vtx g == Γ.g.vtx s && Γ.g.vtx (Γ.g.pair g) == Γ.g.vtx (Γ.g.pair s) &&
          ((Γ.g.vtx (Γ.g.pair u) == Γ.g.vtx s && Γ.g.vtx c == Γ.g.vtx (Γ.g.pair s)) ||
            (Γ.g.vtx (Γ.g.pair c) == Γ.g.vtx s && Γ.g.vtx u == Γ.g.vtx (Γ.g.pair s)))).map
        fun g => (s, g)
    match cand with
    | [(s, g)] =>
      some (t.withRes fun h =>
        if h = c then some .cut else if h = u then some .prop
        else if h = s then some (.num g) else none)
    | _ => none
  | _ => none

/-- **[GE.8b]** The minus component of a line momentum is linear in the loops' minus components. -/
theorem lineMomentum_minus {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH)
    (L : FullLoop Γ) :
    (lineMomentum R q h L).minus =
      ∑ j, (R.loopCoeff h j : ℝ) * (L j).minus + R.qCoeff h * q.minus := by
  simp [lineMomentum, lcAdd, zlin, lcZsmul]

/-- **[GE.8c]** The plus and transverse components of a line momentum depend only on those of
the loop momenta. -/
theorem lineMomentum_plus_perp {Γ : CutGraph nf} (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH)
    (L L' : FullLoop Γ) (hpl : ∀ j, (L j).plus = (L' j).plus)
    (hpe : ∀ j, (L j).perp = (L' j).perp) :
    (lineMomentum R q h L).plus = (lineMomentum R q h L').plus ∧
      (lineMomentum R q h L).perp = (lineMomentum R q h L').perp := by
  simp [lineMomentum, lcAdd, zlin, hpl, hpe]

/-- **[GE.E28d]** Reindexing a sum over the entries of a duplicate-free list `S` of length `n` by
their positions (used for the solve loops [GE.E14g]). -/
theorem sum_dite_mem_nodup {α : Type*} [Fintype α] [DecidableEq α] (S : List α) (hnd : S.Nodup)
    {n : ℕ} (hlen : S.length = n) (c : α → ℝ) (g : Fin n → ℝ) :
    ∑ j, c j * (if hj : j ∈ S then
        g ⟨S.idxOf j, hlen ▸ List.idxOf_lt_length_iff.mpr hj⟩ else 0) =
      ∑ i' : Fin n, c (S[(i' : ℕ)]'(lt_of_lt_of_eq i'.2 hlen.symm)) * g i' := by
  subst hlen
  rw [← Finset.sum_subset (Finset.subset_univ S.toFinset)]
  · rw [List.sum_toFinset _ hnd, ← Fin.sum_univ_fun_getElem]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have hm : S[(i' : ℕ)] ∈ S := List.getElem_mem _
    simp only [hm, dite_true]
    congr 2
    exact Fin.ext (List.Nodup.idxOf_getElem hnd _ _)
  · intro j _ hj
    have : j ∉ S := by simpa using hj
    simp [this]

/-- **[GE.E28b] Cut lines are on their `d`-dimensional mass shell:** if the cut matrix [GE.E14h] is
invertible and the solve loops [GE.E14g] are distinct, one per cut line, then every cut line `i`
without momentum substitution and with `p⁺ ≠ 0` has squared momentum [GE.E21c] `0` at the assembled
momenta [GE.E14c], for every regulated direction `dir` and every `l_reg²`. (Old, B25: the statement
was for the coordinate line of a cut loop, with each cut minus component solved separately.) Old → new (B126 (B),
project lead 2026-12-23): hypothesis `hu` added, the line reads the photon momentum of `t` [GE.E14u]. -/
theorem sqD_cut {Γ : CutGraph nf} (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) (extra : Bool) (i : Fin (cutReps (Γ := Γ)).length)
    (hu : cutTerm t i = t)
    (hl : t.lsub ((cutReps (Γ := Γ)).get i) = MomSub.id Γ) (hA : (cutMat t).det ≠ 0)
    (hnd : (solveLoops t).Nodup) (hlen : (solveLoops t).length = (cutReps (Γ := Γ)).length)
    (hp : (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (fullOf ℓ 0)).plus ≠ 0) :
    sqD t ⟨dir, assembleD t dir lsq ℓ m, lsq, extra⟩ ((cutReps (Γ := Γ)).get i) = 0 := by
  -- the assembled momenta: the free part plus the solved minus components
  have hmin : ∀ j, (assembleD t dir lsq ℓ m j).minus = (freePart t ℓ m j).minus +
      (if hj : j ∈ solveLoops t then cutSolve t dir lsq ℓ m
        ⟨(solveLoops t).idxOf j, hlen ▸ List.idxOf_lt_length_iff.mpr hj⟩ else 0) := by
    intro j
    by_cases hj : j ∈ solveLoops t
    · have hcl : cutLoop t j = true := by simpa [cutLoop] using hj
      have hi : (solveLoops t).idxOf j < (cutReps (Γ := Γ)).length :=
        hlen ▸ List.idxOf_lt_length_iff.mpr hj
      simp [assembleD, freePart, hcl, hj, hi]
    · have hcl : cutLoop t j = false := by simpa [cutLoop] using hj
      simp [assembleD, freePart, hcl, hj]
  have hpl : ∀ j, (assembleD t dir lsq ℓ m j).plus = (freePart t ℓ m j).plus := fun j => by
    simp [assembleD, freePart]
  have hpe : ∀ j, (assembleD t dir lsq ℓ m j).perp = (freePart t ℓ m j).perp := fun j => by
    simp [assembleD, freePart]
  have hpl' : ∀ j, (freePart t ℓ m j).plus = (fullOf ℓ 0 j).plus := fun j => by
    simp [fullOf, freePart]
  have hpe' : ∀ j, (freePart t ℓ m j).perp = (fullOf ℓ 0 j).perp := fun j => by
    simp [fullOf, freePart]
  -- the cut matrix entries
  have hmat : ∀ i' : Fin (cutReps (Γ := Γ)).length, cutMat t i i' =
      (t.route.loopCoeff ((cutReps (Γ := Γ)).get i)
        ((solveLoops t)[(i' : ℕ)]'(lt_of_lt_of_eq i'.2 hlen.symm)) : ℝ) := by
    intro i'
    simp only [cutMat, List.getElem?_eq_getElem (lt_of_lt_of_eq i'.2 hlen.symm)]
  -- the solve: `A (A⁻¹ v) = v`
  have hunit : IsUnit (cutMat t).det := isUnit_iff_ne_zero.mpr hA
  have hsolve : ∑ i' : Fin (cutReps (Γ := Γ)).length, cutMat t i i' * cutSolve t dir lsq ℓ m i' =
      cutTarget t dir lsq (freePart t ℓ m) ((cutReps (Γ := Γ)).get i) -
        (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (freePart t ℓ m)).minus := by
    have := congrFun (Matrix.mulVec_mulVec (fun i =>
      cutTarget (cutTerm t i) dir lsq (freePart t ℓ m) ((cutReps (Γ := Γ)).get i) -
        (lineMomentum t.route (cutTerm t i).kin.q ((cutReps (Γ := Γ)).get i) (freePart t ℓ m)).minus)
      (cutMat t) (cutMat t)⁻¹) i
    rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, hu] at this
    rw [← this]
    simp only [cutSolve, Matrix.mulVec, dotProduct]
  -- the minus component of the cut line at the assembled momenta is on shell
  have hminus : (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i)
      (assembleD t dir lsq ℓ m)).minus =
      cutTarget t dir lsq (freePart t ℓ m) ((cutReps (Γ := Γ)).get i) := by
    have e1 :=
      lineMomentum_minus t.route t.kin.q ((cutReps (Γ := Γ)).get i) (assembleD t dir lsq ℓ m)
    have e2 := lineMomentum_minus t.route t.kin.q ((cutReps (Γ := Γ)).get i) (freePart t ℓ m)
    simp only [hmin, mul_add, Finset.sum_add_distrib] at e1
    rw [sum_dite_mem_nodup _ hnd hlen] at e1
    simp only [← hmat] at e1
    rw [e1, hsolve, e2]
    ring
  -- assemble
  obtain ⟨hpa, hpt⟩ := lineMomentum_plus_perp t.route t.kin.q ((cutReps (Γ := Γ)).get i) _ _ hpl hpe
  obtain ⟨hpa', hpt'⟩ :=
    lineMomentum_plus_perp t.route t.kin.q ((cutReps (Γ := Γ)).get i) _ _ hpl' hpe'
  set r : ℝ := (ltCoeff t dir ((cutReps (Γ := Γ)).get i)).re with hr
  have hlt : ltCoeff t dir ((cutReps (Γ := Γ)).get i) = (r : ℂ) := by
    simp only [hr, ltCoeff, Complex.ofReal_re]
  have hprop : t.propMom ((cutReps (Γ := Γ)).get i) (assembleD t dir lsq ℓ m) =
      lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (assembleD t dir lsq ℓ m) := by
    simp only [Term.propMom, hl, MomSub.id_apply]
  simp only [sqD, hprop, hlt, LC.dot]
  rw [hminus]
  simp only [cutTarget, LF.onShellMinus, ← hr]
  rw [hpa, hpt, hpa', hpt']
  generalize (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (fullOf ℓ 0)).plus = a at hp ⊢
  generalize (lineMomentum t.route t.kin.q ((cutReps (Γ := Γ)).get i) (fullOf ℓ 0)).perp = P
  rw [real_inner_self_eq_norm_sq]
  have e : a * (‖P‖ ^ 2 / (2 * a) - r ^ 2 * lsq / (2 * a)) +
      (‖P‖ ^ 2 / (2 * a) - r ^ 2 * lsq / (2 * a)) * a - ‖P‖ ^ 2 = -(r ^ 2 * lsq) := by
    field_simp
    ring
  rw [e]
  push_cast
  ring

/-- **[GE.E14p] The plus component of a propagator momentum is affine in the loops' plus
components:** if `L'` differs from `L` only by `x` in loop `k`'s plus component, the propagator
momentum's plus component moves by `x · plusCoeff` [GE.E29a] and its minus and transverse
components do not change. -/
theorem propMom_shift {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH) (L L' : FullLoop Γ)
    (k : Fin Γ.g.loops) (x : ℝ)
    (hpl : ∀ k', (L' k').plus = (L k').plus + if k' = k then x else 0)
    (hmi : ∀ k', (L' k').minus = (L k').minus) (hpe : ∀ k', (L' k').perp = (L k').perp) :
    t.propMom h L' =
      ⟨(t.propMom h L).plus + x * plusCoeff t k h, (t.propMom h L).minus,
        (t.propMom h L).perp⟩ := by
  have hpc : plusCoeff t k h = ∑ j, (t.route.loopCoeff h j : ℝ) * (t.lsub h j k).plus := by
    simp [plusCoeff, Term.propMom, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply,
      CompScale.apply, apply_ite]
  simp only [Term.propMom, lineMomentum, lcAdd, zlin, lcZsmul, MomSub.apply, CompScale.apply,
    hpl, hmi, hpe, LC.mk.injEq, and_true]
  rw [hpc, Finset.mul_sum, ← sub_eq_iff_eq_add', add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [mul_add, add_sub_cancel_left, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

/-- **[GE.E14p']** [GE.E14p] for `Function.update` of loop `k`'s plus component from `0` to `x`. -/
theorem propMom_update_plus {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH) (L : FullLoop Γ)
    (k : Fin Γ.g.loops) (x : ℝ) :
    t.propMom h (Function.update L k ⟨x, (L k).minus, (L k).perp⟩) =
      ⟨(t.propMom h (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)).plus + x * plusCoeff t k h,
        (t.propMom h (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)).minus,
        (t.propMom h (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)).perp⟩ := by
  apply propMom_shift
  · intro k'
    by_cases hk : k' = k
    · subst hk; simp
    · simp [Function.update_of_ne hk, hk]
  · intro k'
    by_cases hk : k' = k
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  · intro k'
    by_cases hk : k' = k
    · subst hk; simp
    · simp [Function.update_of_ne hk]

open Classical in
/-- **[GE.E14q] B24 (a): the hard cut line is on shell at the mapped momenta.** For a term with
`hardPlus = some k` and hard cut line `c*` [GE.E14n], the momentum its propagator sees at the
mapped momenta [GE.E14m] satisfies `p̂² + c² l_reg² = 0` (in four dimensions `lsq = 0`), for the
virtual and for the real cut alike, provided `p̂⁻ ≠ 0` and the plus coefficient `α` of loop `k`
on `c*` is nonzero. -/
theorem sqD_hardMap {Γ : CutGraph nf} (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) (extra : Bool) (k : Fin Γ.g.loops)
    (i : Fin (cutReps (Γ := Γ)).length) (hk : t.hardPlus = some k) (hi : hardCut t k = some i)
    (hα : plusCoeff t k ((cutReps (Γ := Γ)).get i) ≠ 0)
    (hm : (t.factorTerm.propMom ((cutReps (Γ := Γ)).get i)
      (Function.update (assembleD t dir lsq ℓ m) k
        ⟨0, (assembleD t dir lsq ℓ m k).minus, (assembleD t dir lsq ℓ m k).perp⟩)).minus ≠ 0) :
    sqD t.factorTerm ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, extra⟩ ((cutReps (Γ := Γ)).get i) = 0 := by
  set L := assembleD t dir lsq ℓ m with hL
  set h := (cutReps (Γ := Γ)).get i with hh
  have hmap : (hardMap t dir lsq ℓ m).1 = Function.update L k ⟨((‖(t.factorTerm.propMom h
      (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)).perp‖ ^ 2 -
        (ltCoeff t dir h).re ^ 2 * lsq) /
      (2 * (t.factorTerm.propMom h (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)).minus) -
      (t.factorTerm.propMom h (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)).plus) /
        plusCoeff t k h, (L k).minus, (L k).perp⟩ := by
    simp only [hardMap, hk, hi] <;> rfl
  simp only [sqD, hmap]
  rw [propMom_update_plus]
  set p0 := t.factorTerm.propMom h (Function.update L k ⟨0, (L k).minus, (L k).perp⟩)
  set r : ℝ := (ltCoeff t dir h).re with hr
  have hlt : ltCoeff t.factorTerm dir h = (r : ℂ) := by
    change ltCoeff t dir h = (r : ℂ)
    simp only [hr, ltCoeff, Complex.ofReal_re]
  have hpc : plusCoeff t.factorTerm k h = plusCoeff t k h := by
    simp only [plusCoeff, Term.propMom, lineMomentum, lcAdd, add_sub_add_right_eq_sub]
    rfl
  rw [hlt, hpc]
  simp only [LC.dot, real_inner_self_eq_norm_sq]
  have e : (p0.plus + (((‖p0.perp‖ ^ 2 - r ^ 2 * lsq) / (2 * p0.minus) - p0.plus) /
      plusCoeff t k h) * plusCoeff t k h) * p0.minus +
      p0.minus * (p0.plus + (((‖p0.perp‖ ^ 2 - r ^ 2 * lsq) / (2 * p0.minus) - p0.plus) /
      plusCoeff t k h) * plusCoeff t k h) - ‖p0.perp‖ ^ 2 = -(r ^ 2 * lsq) := by
    field_simp
    ring
  rw [e]
  push_cast
  ring

/-- **[GE.E28c] The `d − 2`-dimensional two-body sphere** (Agent H's check, `scripts/oracle/real_qg.py`).
Two cut lines with plus momenta `y P⁺`, `(1 − y) P⁺`, opposite physical transverse momenta `±v`, both
carrying the regulated momentum (coefficient `±1`, so `c² = 1`), on their `d`-dimensional mass
shells [GE.E28] (`p⁻ = (|v|² − l_reg²)/(2p⁺)`), and with minus components adding up to `P⁻`
(`P_T = 0`): then `|v|² − l_reg² = ŝ y (1 − y)` with `ŝ = 2P⁺P⁻`. With `l_reg² = −ρ²` this is the
sphere `|l_T|² = |v|² + ρ² = ŝ y(1 − y)` in `d − 2` transverse dimensions. -/
theorem twoBody_sphere (Pp Pm y lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (hP : Pp ≠ 0)
    (hy0 : y ≠ 0) (hy1 : 1 - y ≠ 0)
    (hsum : (LF.onShellMinus (y * Pp) v - lsq / (2 * (y * Pp))) +
      (LF.onShellMinus ((1 - y) * Pp) (-v) - lsq / (2 * ((1 - y) * Pp))) = Pm) :
    ‖v‖ ^ 2 - lsq = 2 * Pp * Pm * y * (1 - y) := by
  rw [← hsum]
  simp only [LF.onShellMinus, norm_neg]
  field_simp
  ring

/-- **[GE.E31] Pinned plus component** of loop `k`: for a PDF term at momentum fraction `ξ`, the
eikonal-cut loop [GE.E8c] has `p⁺ = ξP⁺` on its coordinate line, `p` oriented from the left of the
cut to the right (the parton momentum leaves through the left operator vertex and comes back at the
right one, Q7); with `p = ℓₖ + c q` this fixes `ℓₖ⁺`. Every other loop is free (`none`). The
zero-routed cut Wilson-line case of the plus constraint is handled in [GE.20] (#96, B39). -/
noncomputable def pinPlus {Γ : CutGraph nf} (t : Term Γ) (k : Fin Γ.g.loops) : Option ℝ :=
  match t.kin.pdf with
  | some (_, ξ) =>
    if eikCoord t.route k then
      let c : ℝ := (t.route.qCoeff (t.route.coord k) : ℝ)
      let pp : ℝ := ξ * t.kin.T.Pplus
      some ((if Γ.side (Γ.g.vtx (t.route.coord k)) then pp else -pp) - c * t.kin.q.plus)
    else none
  | none => none

/-- **[GE.E31a] Loop measure with pinned plus components:** the product over the loops of the
Lebesgue measure on `(ℓ⁺, ℓ_T)`, except that a loop with a pinned plus value `x` [GE.E31] has
`δ(ℓ⁺ − x) dℓ⁺ d²ℓ_T`. -/
noncomputable def pinMeasure {ι : Type*} [Fintype ι] (pin : ι → Option ℝ) :
    MeasureTheory.Measure (ι → LF.Momentum) :=
  MeasureTheory.Measure.pi fun i => match pin i with
    | some x => (MeasureTheory.Measure.dirac x).prod MeasureTheory.volume
    | none => MeasureTheory.volume

/-- **[GE.E31b]** With no pinned loop the measure is Lebesgue measure. -/
theorem pinMeasure_of_none {ι : Type*} [Fintype ι] (pin : ι → Option ℝ) (h : ∀ i, pin i = none) :
    pinMeasure pin = MeasureTheory.volume := by
  have e : (fun i => match pin i with
      | some x => (MeasureTheory.Measure.dirac x).prod
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
      | none => (MeasureTheory.volume : MeasureTheory.Measure LF.Momentum)) =
      fun _ => MeasureTheory.volume := by
    funext i; rw [h i]
  unfold pinMeasure
  rw [e]
  rfl

/-- **[GE.E31c]** DIS terms pin nothing: their integrals are Lebesgue. -/
theorem pinPlus_dis {Γ : CutGraph nf} (t : Term Γ) (h : t.kin.pdf = none) (k : Fin Γ.g.loops) :
    pinPlus t k = none := by
  simp [pinPlus, h]

/-- **[GE.E29] The `d`-dimensional value at fixed light-front variables and `i0 = η`.** It is the
loop measure `(2π)^{−4}` per loop, times `(2π)^{2ε}` if there is a hard direction (`hard`; one
`dᵈl/(2π)ᵈ`, Q4), times the cut Jacobians [GE.E14a], times the virtual-loop value [LF.27a] over the
free minus components of the pre-integrand [GE.E26] in the scheme `r = 2` (Q-G9 (b)), with the
regulated direction `dir` and `l_reg² = lsq`. B37 (a2) (project lead 2026-12-14): for a virtual or
hard loop the `l⁻` value at finite `η` is the [LF.20] residue sum, also for numerator degree
`n − 1` (no arc term, [LF.27j]); for an integrable integrand it is the Lebesgue integral
([LF.27e], [GE.E29f]). A term with `hardPlus` is evaluated at the on-shell hard
kinematics, with its Jacobian factor [GE.E14m] (B24 (a)). -/
noncomputable def termEvalDAt {Γ : CutGraph nf} (t : Term Γ) (hard : Bool)
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (if hard then (2 * Real.pi : ℂ) ^ (2 * ε) else 1) * (cutJac t ℓ : ℂ) *
    LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
      ((hardMap t dir lsq ℓ m).2 : ℂ) *
        preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η (4 - 2 * ε)

/-- **[GE.E29f]** If the integrand over the free minus components is integrable, [GE.E29] is the
Lebesgue integral ([LF.27e]). -/
theorem termEvalDAt_of_integrable {Γ : CutGraph nf} (t : Term Γ) (hard : Bool)
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ)
    (hint : MeasureTheory.Integrable fun m : FreeLoop t → ℝ =>
      ((hardMap t dir lsq ℓ m).2 : ℂ) *
        preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η (4 - 2 * ε)) :
    termEvalDAt t hard dir lsq ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (if hard then (2 * Real.pi : ℂ) ^ (2 * ε) else 1) * (cutJac t ℓ : ℂ) *
        ∫ m : FreeLoop t → ℝ,
          ((hardMap t dir lsq ℓ m).2 : ℂ) *
            preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η (4 - 2 * ε) := by
  rw [termEvalDAt, LF.minusValue_eq_integral _ hint]

/-- **[GE.E29h]** Without virtual free loops [GE.E29g] (all free loops target-leg or eikonal),
[GE.E29] is the Lebesgue integral ([LF.27e]). -/
theorem termEvalDAt_of_virtFree {Γ : CutGraph nf} (t : Term Γ) (hard : Bool)
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ)
    (hv : ∀ j, virtFree t j = false) :
    termEvalDAt t hard dir lsq ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (if hard then (2 * Real.pi : ℂ) ^ (2 * ε) else 1) * (cutJac t ℓ : ℂ) *
        ∫ m : FreeLoop t → ℝ,
          ((hardMap t dir lsq ℓ m).2 : ℂ) *
            preIntegrandD t ⟨dir, (hardMap t dir lsq ℓ m).1, lsq, true⟩ η (4 - 2 * ε) := by
  rw [termEvalDAt, LF.minusValue_of_forall_false _ hv]

/-- **[GE.E30] Input `F` of the ray subtraction** [G.35s.d9] for the `uvSub` entry on loop `u`:
the term's 4-dimensional integrand at fixed light-front variables `ℓ` (plus components fixed or
integrated, `i0 → 0⁺`; old → new, B99 (A), project lead 2026-12-22: fixed `ℓ⁺` → fixed `ℓ⁻`), as a function of loop `u`'s transverse momentum `v`. -/
noncomputable def uvRayInput {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) : EuclideanSpace ℝ (Fin 2) → ℂ := fun v =>
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => termEvalAt t (Function.update ℓ u ((ℓ u).1, v)) η

/-- **[GE.E30b] Pointwise input of the split angle average** [GE.E30a] (B87, option 1, project lead
2026-12-21): the term's `d`-dimensional integrand at fixed `ℓ`, with loop `u`'s physical transverse
momentum `v ∈ ℝ²` and the `−2ε` extra part `l_ε` of its transverse momentum, `l_ε² = −lsq`, in the
`r = 2` pipeline (`HardSplit.extra = true`, [N.E2]); all lines see `v`, so the denominators keep the
cross terms `−2κ·v`. The free minus components are integrated by the virtual-loop value [LF.27a]
(B37 (a2)); numerators in `d = 4 − 2ε`; the 4-dimensional measure factors of [GE.E15]. Old → new
(B99 (A), project lead 2026-12-22): at fixed `ℓ⁺`, with [GE.E14a], [GE.E14m], free minus components →
at fixed `ℓ⁻`, with [GE.E15m5], [GE.E15m6], free plus components. -/
noncomputable def uvBarPoint {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) (ε : ℂ) (lsq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) : ℂ :=
  let ℓv : LoopMomenta Γ := Function.update ℓ u ((ℓ u).1, v)
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (cutJacMinus t ℓv : ℂ) *
    LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
      ((hardMapMinus t (Pi.single u 1) lsq ℓv m).2 : ℂ) *
        preIntegrandD t ⟨Pi.single u 1, (hardMapMinus t (Pi.single u 1) lsq ℓv m).1, lsq, true⟩ η
          (4 - 2 * ε)

/-- **[GE.E30c] Shell average** `G(σ)` of [GE.E30a] (B87): at `l_T,u² = tt`, the part `σ tt` in the
extra dimensions (`lsq = −σ tt`) and `|v|² = (1 − σ) tt`, averaged over the direction of `v`. -/
noncomputable def uvBarShell {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) (ε : ℂ) (tt η σ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    uvBarPoint t u ℓ ε (-(tt * σ)) (Real.sqrt (tt * (1 - σ)) • !₂[Real.cos φ, Real.sin φ]) η

/-- **[GE.E30a] Input `Fbar` of the compensator** [G.35s.d7] for the `uvSub` entry on loop `u`:
the `d`-dimensional family `Fbar ε tt`, `tt = l_T,u²`, averaged over the directions of loop `u`'s
transverse momentum in `d − 2` dimensions (B87, option 1, project lead 2026-12-21; replaces the
`r = 0` scheme, which dropped the cross terms `κ·l_T`, B67).
* `l_T = v + l_ε`, `v ∈ ℝ²` physical, `l_ε` in the `−2ε` extra dimensions, `|v|² = (1−σ) tt`,
  `l_ε² = σ tt`. The uniform measure on `S^{d−3}` is `dφ/2π × (−ε) σ^{−1−ε} dσ` (`Re ε < 0`),
  continued to `Re ε < 1` as `G(0) − ε ∫₀¹ σ^{−1−ε} (G(σ) − G(0)) dσ` with `G` the shell average
  [GE.E30c] of the pointwise input [GE.E30b] (`r = 2` pipeline, numerators in `d = 4 − 2ε`).
* Its moments are the isotropic `(d−2)`-dimensional ones (`l_T^i → 0`, `l_T^i l_T^j → δ^{ij} tt/(d−2)`,
  …); at `ε = 0` it is the circle average of the 4-dimensional integrand.
* Loop `u`'s transverse entry of `ℓ` is not used. `i0 → 0⁺` is taken last.
(Old: `r = 0`: `ℓ0 = update ℓ u ((ℓ u).1, 0)`, `lsq = −tt`, `HardSplit.extra = false`, no average.) -/
noncomputable def uvBarInput {Γ : CutGraph nf} (t : Term Γ) (u : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) : ℂ → ℝ → ℂ := fun ε tt =>
  limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
    uvBarShell t u ℓ ε tt η 0 -
      ε * ∫ σ in (0 : ℝ)..1,
        (σ : ℂ) ^ (-1 - ε) * (uvBarShell t u ℓ ε tt η σ - uvBarShell t u ℓ ε tt η 0)

/-- **[GE.14r] 4-d value of an on-shell insertion** (B93 (A), project lead 2026-12-22): for a
struck-line self-energy [GE.E27s] in Feynman gauge (`gaugeParam = 1`), half (one factor `√R` per side
of the cut, Q-G1) of the residue integrand, minus its `uvSub` ray subtractions as in [GE.14]. In the
loop variables shared by the cuts it cancels the real cut's `1/P²` at `l_T = z p_T`. `0` for every
other insertion (counterterm graphs count on the UV side, [R.15a.d1b]), for PDF terms and for
`gaugeParam ≠ 1` (the gauge terms are scaleless `1/(l²)²` tadpoles with support at `l⁺ = 0`, which this
form does not see). Old value: `0` always. -/
noncomputable def struckEval {Γ : CutGraph nf} (t : Term Γ) : Integrand Γ := fun ℓ =>
  open Classical in
  if t.pdfCt.isSome || t.kin.pdf.isSome || hasCt (Γ := Γ) || decide (t.kin.gaugeParam ≠ 1) then 0
  else match struckSE t with
    | none => 0
    | some t' => (1 / 2 : ℂ) *
        (limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t' ℓ η) -
          (t'.uvSub.map fun u => uvSubtractionRay (uvRayInput t' u.loop ℓ) (uvBarInput t' u.loop ℓ)
            t'.kin.μ (ℓ u.loop).2).sum)

/-- **[GE.14] TODO-def (partial). Four-dimensional evaluation of one term**
(`NOTES/design-graph-values.md` §1–§4, §7). At light-front loop variables `(k⁻, k_T)` (old: `(k⁺, k_T)`;
B99 (A), project lead 2026-12-22, `NOTES/design-region-variables.md` §7), the
`i0 → 0⁺` limit (taken last) of [GE.E15]:
1. the open indices are contracted with the Feynman rules of the model layer (Agent N,
   `Model/Rules.lean`; Q4–Q7, Q-H1) in `d = 4`, by an explicit sum over index assignments
   ([GE.E2a]): vertex factors [GE.E9] at `vertexMom`, line factors [GE.E10] at `propMom` with
   `+iη` (Dirac insertions `ins`, gluon numerators `gnum`, full off-shell numerators on
   virtual-loop quark lines, B40 [GE.E8b]), `T.amp` on the target legs [GE.E11], the
   projector of `kin.i` [GE.E7], the labelling factor, `(−1)^{#closed fermion loops}`
   ([GE.E13]); counterterm graphs, PDF-counterterm terms and on-shell insertions [GE.E27b]
   (amputated, Q-G1, as in [GE.15d]; B33 (a), project lead 2026-12-07) give `0`;
2. each solve loop's plus component is fixed by a cut `δ⁺` with the Jacobian `π θ(p⁻)/p⁻`
   ([GE.E15m5]); the other plus components (virtual loops, whose Lebesgue integral is the residue
   sum [LF.20]; target-leg loops, Q-G3) are integrated by Lebesgue at finite `η`.
The collinear pair projections `pairProj` [GE.11d] replace their lines by [GE.E10c].
A term with `hardPlus` (B24 (a)) is evaluated at the on-shell hard kinematics, the blob at
`(k̂⁺, k⁻, k_T)`, with the Jacobian factor of [GE.E15m6].
PDF terms (`kin.pdf ≠ none`) give `0` here: PDF graph values are dim-reg values (G.36 =
`evalD D pdfExpr`), and a four-dimensional PDF integrand would carry the cut eikonal line's
`δ(k⁺ − ξP⁺)` in an integration variable; their rules (operator `γ⁺/2` [GE.E13a], eikonal vertices
and lines [GE.E9], [GE.E10]) are in the shared factor layer for [GE.15].
**UV subtractions (G.35, option (iii′)):** for each `uvSub` entry `u` [GE.11f] the term subtracts
Agent M's ray subtraction [G.35s.d9] `uvSubtractionRay F Fbar μ v` at `v = l_T,u`, with `F` the
term's integrand as a function of `l_T,u` [GE.E30] and `Fbar` the `(d−2)`-dim angle-averaged
family [GE.E30a] (B87) for the compensator, at `μ = kin.μ` (the renormalization scale). These subtractions are
for `disIntegrand` only: `termEvalD` ignores `uvSub` ([GE.15]; B21 (b)).
**Not yet included (hence still TODO-def):** the B15 (b′) detour near non-pinch ring zeros ([LF.25], [LF.26]); the overall
normalization (Q-G5: `1/(4π)` of Q9, `(2π)^{−4}` per loop including target loops, `e` stripped)
is to be fixed by the Born check (Agent H).
**On-shell insertions**, old → new (B93 (A), project lead 2026-12-22): value `0` → [GE.14r], which is
nonzero only for the struck-line self-energy at `gPower = 2`, `gaugeParam = 1`. -/
noncomputable def termEval {Γ : CutGraph nf} (t : Term Γ) : Integrand Γ := fun ℓ =>
  if t.pdfCt.isSome || t.kin.pdf.isSome || hasCt (Γ := Γ) || onShellInsertion t then struckEval t ℓ
  else limUnder (𝓝[>] (0 : ℝ)) (fun η : ℝ => termEvalAt t ℓ η) -
    (t.uvSub.map fun u => uvSubtractionRay (uvRayInput t u.loop ℓ) (uvBarInput t u.loop ℓ)
      t.kin.μ (ℓ u.loop).2).sum

/-- **[GE.E29b] Light-front breakpoints** of the hard loop `j` at the other loops' variables `ℓ`:
the values of `l⁺_j` where a line's plus momentum vanishes, sorted. Between two consecutive
breakpoints every line's `x_i` has a fixed sign. Beyond the extreme ones all lines of the loop have
the same sign, and the `l⁻` integral vanishes ([LF.21]); a cut line's `θ(p⁺)` bounds the support
in the same way. -/
noncomputable def breakpoints {Γ : CutGraph nf} (t : Term Γ) (j : Fin Γ.g.loops)
    (ℓ : LoopMomenta Γ) : List ℝ :=
  let ℓ0 : FullLoop Γ := fun k => if k = j then ⟨0, 0, 0⟩ else ⟨(ℓ k).1, 0, (ℓ k).2⟩
  (((List.finRange Γ.g.nH).filter fun h => plusCoeff t j h != 0).map fun h =>
      -(t.factorTerm.propMom h ℓ0).plus / plusCoeff t j h).dedup.insertionSort (· ≤ ·)

/-- **[GE.E29c] Loop momenta** from the other loops' variables and the hard loop's `(l⁺, l_T)`. -/
def withHard {Γ : CutGraph nf} (j : Fin Γ.g.loops) (b : {k // k ≠ j} → LF.Momentum) (lp : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : LoopMomenta Γ :=
  fun k => if h : k = j then (lp, v) else b ⟨k, h⟩

/-- **[GE.E29e] The reduced hard-loop integrand** (for Agent H's agreement lemma on #12): the
value [GE.E29] at the blob variables `b`, hard `l⁺ = lp`, physical hard `l_T = v` and extra-dimensional
magnitude `ρ` (`l_reg² = −ρ²`), regulated direction `c` along loop `j`, `i0 = η`. All minus
components are done (cut `δ⁺` with [GE.E28], the rest by Lebesgue at finite `η`, i.e. residues). -/
noncomputable def hardIntegrand {Γ : CutGraph nf} (t : Term Γ) (j : Fin Γ.g.loops)
    (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) (lp : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  termEvalDAt t true c (-ρ ^ 2) (withHard j b lp v) η ε

/-- **[GE.E29f] The hard loop's `l⁺` integrand:** [GE.E29e] with `l_T` integrated by
`D.integral (2 − 2ε) 2` (Q-G9 (b)). -/
noncomputable def hardPlusIntegrand {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) (j : Fin Γ.g.loops)
    (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) (lp : ℝ) : ℂ :=
  D.integral (FR.transverseDim ε) 2 fun v ρ => hardIntegrand t j c b η ε lp v ρ

/-- **[GE.E29g] A term with on-shell hard kinematics** (B24 (a)): `t` with `hardPlus := some k`
[GE.E14m], the hard factors at `k̂⁺` (cut final state on shell, `K̂⁺ = 0`), the blob at
`(k̂⁺, k⁻_exact, k_T)`. -/
def Term.withHardPlus {Γ : CutGraph nf} (t : Term Γ) (k : Fin Γ.g.loops) : Term Γ :=
  { t with hardPlus := some k, leadingPower := true }

/-- **[GE.E29h] The on-shell hard-loop integrand** (B24 (a); B27 (a), for the partonic-values
agent's vertex agreement lemma on #12): [GE.E29e] for the term [GE.E29g], i.e. at the blob
variables `b`, hard loop `j` at `l⁺ = lp`, physical `l_T = v`, extra magnitude `ρ`, regulated
direction `c`, with the hard factors at the on-shell `k̂` of the collinear loop `k` and the
Jacobian factor of [GE.E14m]. All minus components are done; `l_T` is not integrated. -/
noncomputable def onShellHardIntegrand {Γ : CutGraph nf} (t : Term Γ) (k j : Fin Γ.g.loops)
    (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) (lp : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  hardIntegrand (t.withHardPlus k) j c b η ε lp v ρ

/-- **[GE.E29i] The on-shell hard loop's `l⁺` integrand** (B24 (a), B27 (a)): [GE.E29h] with
`l_T` integrated by `D.integral (2 − 2ε) 2`, i.e. [GE.E29f] for the term [GE.E29g]. -/
noncomputable def onShellHardPlusIntegrand {Γ : CutGraph nf} (D : DimReg) (t : Term Γ)
    (k j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ)
    (ε : ℂ) (lp : ℝ) : ℂ :=
  hardPlusIntegrand D (t.withHardPlus k) j c b η ε lp

/-- **[GE.E29j]** [GE.E29i] is [GE.E29h] integrated over `l_T`. -/
theorem onShellHardPlusIntegrand_eq {Γ : CutGraph nf} (D : DimReg) (t : Term Γ)
    (k j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ)
    (ε : ℂ) (lp : ℝ) :
    onShellHardPlusIntegrand D t k j c b η ε lp =
      D.integral (FR.transverseDim ε) 2 fun v ρ => onShellHardIntegrand t k j c b η ε lp v ρ :=
  rfl

/-- **[GE.E29d] The hard loop's dim-reg integral** at fixed blob variables `b` and `i0 = η`, for the
regulated direction `c` integrated along loop `j` (`c j = 1`, [GE.E27g]).
* `l_T` by `D.integral (2 − 2ε) 2` [H1.d2] (Q-G9 (b)): the physical `l_T` is the parallel variable
  `v`, and `ρ` the magnitude in the `−2ε` extra dimensions, with `l_reg² = −ρ²`. The other loops
  carry `c k · l_reg` on top of their fixed physical variables `b`: at fixed physical target legs
  this is the translation `ℓₖ ↦ ℓₖ + c k l_reg` of the 4-dimensional blob variables, which keeps
  the target legs 4-dimensional (G.34).
* `l⁺` by the `ε`-continued endpoint integral [P0.E2.d9] on each interval between consecutive
  breakpoints [GE.E29b].

**The `ρ²` term (Q-G9 (b)).** `w₁` carries no `1/(d − 4)`: in the model the extra pair is
`l_ε² · Lγ₅Mγ₅R` exactly (Agent N, `eps_pair_rules`). The `l_ε²` term meets only the
`−2ε`-dimensional radial measure: `∫ dⁿρ⃗ ρ² f = Ω_n ∫₀^∞ ρ^{n+1} f dρ` with
`Ω_n = 2π^{n/2}/Γ(n/2) = O(n)` as `n = −2ε → 0`. It is `ε` times an integral
whose only singularities are the UV poles of the `r = 0` evaluation. So the product is finite: it
gives rational terms, adds no pole, and the poles are those of the `r = 0` evaluation.

**B3 audit (scaleless summands).** At fixed `l^±` the residue-evaluated summands are rational in
`v` and `ρ²`, with denominators `x_i(l⁺)(l⁻ + r_i⁻) − |l_T + r_{iT}|² + ρ²`-type. Such a summand is
scaleless only if every denominator is homogeneous in `(v, ρ)`, i.e. all `r_i⁻ = 0` and
`r_{iT} = 0` at nonzero `x_i`. That is a massless self-energy at zero external momentum, on a line
with `p² = 0`, which is excluded by the LSZ amputation [GE.E27b]. With `Q² > 0` and the target
blob's legs, every other hard loop has a scale at fixed `l^±`. -/
noncomputable def hardValue {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) (j : Fin Γ.g.loops)
    (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) : ℂ :=
  let bps := breakpoints t j (withHard j b 0 0)
  ((bps.zip bps.tail).map fun ab =>
    DR.endpointDR (fun ε' x => hardPlusIntegrand D t j c b η ε' (ab.1 + x)) (ab.2 - ab.1) ε).sum

/-- **[GE.E29k] On-shell hard kinematics at a given blob `k⁻`** (B104 (A), project lead 2026-12-23): as
[GE.E14m], but the coordinate `(ℓ k).1` of the `hardPlus` loop `k` is `k⁻`, as in [GE.E15m6]; the other
loops keep their plus components. `k̂⁺` is the same, and the blob is at `(k̂⁺, k⁻, k_T)`, so the factor
`|a| π θ(p̂⁻)/(|α| |p̂⁻|)` has no slope `|∂k⁻_exact/∂ℓₖ⁺|`. No other cut line contains loop `k` [GE.E14n], so
the other solved minus components [GE.E14c] do not depend on `(ℓ k).1`. `0` outside the scope of
[GE.E14m]; without `hardPlus`, [GE.E14m] itself. -/
noncomputable def hardMapBlob (t : Term Γ) (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ)
    (ℓ : LoopMomenta Γ) (m : FreeLoop t → ℝ) : FullLoop Γ × ℝ :=
  let L := assembleD t dir lsq ℓ m
  match t.hardPlus with
  | none => (L, 1)
  | some k =>
    match hardCut t k with
    | none => (L, 0)
    | some i =>
      let h := (cutReps (Γ := Γ)).get i
      let p0 := t.factorTerm.propMom h (Function.update L k ⟨0, (ℓ k).1, (ℓ k).2⟩)
      let α := plusCoeff t k h
      let khat : ℝ :=
        ((‖p0.perp‖ ^ 2 - (ltCoeff t dir h).re ^ 2 * lsq) / (2 * p0.minus) - p0.plus) / α
      (Function.update L k ⟨khat, (ℓ k).1, (ℓ k).2⟩,
        if cutLoop t k then
          |(t.route.loopCoeff h k : ℝ)| * Real.pi * (if 0 < p0.minus then 1 else 0) /
            (|α| * |p0.minus|)
        else 0)

/-- **[GE.E29l]** [GE.E29] with the momenta and the factor of [GE.E29k], i.e. at a given blob `k⁻` for a
`hardPlus` term (B104 (A), project lead 2026-12-23). -/
noncomputable def termEvalDBlobAt {Γ : CutGraph nf} (t : Term Γ) (hard : Bool)
    (dir : Fin Γ.g.loops → ℤ) (lsq : ℝ) (ℓ : LoopMomenta Γ) (η : ℝ) (ε : ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
    (if hard then (2 * Real.pi : ℂ) ^ (2 * ε) else 1) * (cutJac t ℓ : ℂ) *
    LF.minusValue (virtFree t) fun m : FreeLoop t → ℝ =>
      ((hardMapBlob t dir lsq ℓ m).2 : ℂ) *
        preIntegrandD t ⟨dir, (hardMapBlob t dir lsq ℓ m).1, lsq, true⟩ η (4 - 2 * ε)

/-- **[GE.E29m] Loop momenta along the hard direction** (B102, project lead 2026-12-22): the hard loop `j`
is at `(lp, v)`, every other loop is moved by `c_j c_k (lp, v)` from its blob variable `b k`. As `c`
avoids the target legs [GE.E27d] and `c_j = ±1`, the target legs do not depend on `(lp, v)`. -/
def withHardDir {Γ : CutGraph nf} (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ)
    (b : {k // k ≠ j} → LF.Momentum) (lp : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : LoopMomenta Γ :=
  fun k => if h : k = j then (lp, v) else
    b ⟨k, h⟩ + (((c j * c k : ℤ) : ℝ) * lp, ((c j * c k : ℤ) : ℝ) • v)

/-- **[GE.E14v] The hard cut line contains `l_T`:** the hard cut line [GE.E14q] has a nonzero coefficient [GE.E21d] of
the hard transverse momentum along `c`, after the projections of the term (`lsub`). -/
def hardCutHasLT {Γ : CutGraph nf} (t : Term Γ) (c : Fin Γ.g.loops → ℤ) : Prop :=
  ∃ i, hardCutOf t = some i ∧ ltCoeff t c ((cutReps (Γ := Γ)).get i) ≠ 0

/-- **[GE.E14v1]** The condition [GE.E14v] is false if the coefficient of `l_T` in the hard cut line is `0`. -/
theorem not_hardCutHasLT {Γ : CutGraph nf} (t : Term Γ) (c : Fin Γ.g.loops → ℤ)
    (h : ∀ i, hardCutOf t = some i → ltCoeff t c ((cutReps (Γ := Γ)).get i) = 0) : ¬ hardCutHasLT t c :=
  fun ⟨i, hi, hn⟩ => hn (h i hi)

/-- **[GE.E29n] The hard loop's value at fixed blob variables** and `i0 = η`, by the kind of term
(B102, B104 (A), project lead 2026-12-22/23; `NOTES/design-dimreg-limit.md`, sections 2 and 5).
* **Pinned hard loop** `j` (PDF graph with a real gluon, `pinPlus t j = some x₀` [GE.E31]): `j` is the
  cut Wilson line `p`, `p⁺ = x₀`, and `l = k − p`, so `δ(k⁺ − l⁺ − ξP⁺)` fixes `l⁺`. Only `l_T` is
  integrated, by `D.integral (2 − 2ε) 2` at fixed target legs [GE.E29m]. Old: value `0`.
* **`hardPlus` term** (DIS region term): the blob variables are `(k⁻, k_T)` [GE.E29l], and `l⁺` is
  integrated over `ℝ` by Lebesgue. Old: [GE.E29d], which holds `ℓₖ⁺` fixed, so that the outer integral
  diverges for `Re ε ≤ 0`, and takes the breakpoints at `ℓₖ⁺` instead of `k̂⁺`.
  Old → new (B136 (A), project lead 2026-12-26): old, for every `hardPlus` term,
  `∫ lp, D.integral (2 − 2ε) 2 (fun v ρ => termEvalDBlobAt t true c (−ρ²) (withHard j b lp v) η ε)`. New: if the hard
  cut line contains `l_T` [GE.E14v] (real emission), `DR.lebesgueDR` [P0.d43] in place of `D.integral`; there the
  target density depends on `l_T`, `l_T` is bounded, and the continuation is `0` for a density with a jump at `ξ = 1`.
  Otherwise the old form.
* **Every other term** (exact DIS graphs, virtual PDF graphs): [GE.E29d], unchanged. -/
noncomputable def hardValueOne {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) (j : Fin Γ.g.loops)
    (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) : ℂ :=
  match pinPlus t j with
  | some x₀ => D.integral (FR.transverseDim ε) 2 fun v ρ =>
      termEvalDAt t true c (-ρ ^ 2) (withHardDir j c b x₀ v) η ε
  | none =>
    match t.hardPlus with
    | some _ => open Classical in
      if hardCutHasLT t c then
        ∫ lp : ℝ, DR.lebesgueDR (FR.transverseDim ε) 2 fun v ρ =>
          termEvalDBlobAt t true c (-ρ ^ 2) (withHard j b lp v) η ε
      else
        ∫ lp : ℝ, D.integral (FR.transverseDim ε) 2 fun v ρ =>
          termEvalDBlobAt t true c (-ρ ^ 2) (withHard j b lp v) η ε
    | none => hardValue D t j c b η ε

/-- **[GE.E29n1]** For a `hardPlus` term whose hard cut line does not contain `l_T` [GE.E14v], [GE.E29n] is the
continued transverse integral, as before B136 (A). -/
theorem hardValueOne_of_not_hasLT {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) (j : Fin Γ.g.loops)
    (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ) {k : Fin Γ.g.loops}
    (hp : pinPlus t j = none) (hh : t.hardPlus = some k) (hl : ¬ hardCutHasLT t c) :
    hardValueOne D t j c b η ε = ∫ lp : ℝ, D.integral (FR.transverseDim ε) 2 fun v ρ =>
      termEvalDBlobAt t true c (-ρ ^ 2) (withHard j b lp v) η ε := by
  simp only [hardValueOne, hp, hh, if_neg hl]

/-- **[GE.E29o]** For a term without `hardPlus` whose hard loop is not pinned, [GE.E29n] is the old
value [GE.E29d]. -/
theorem hardValueOne_of_none {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) (j : Fin Γ.g.loops)
    (c : Fin Γ.g.loops → ℤ) (b : {k // k ≠ j} → LF.Momentum) (η : ℝ) (ε : ℂ)
    (hp : pinPlus t j = none) (hh : t.hardPlus = none) :
    hardValueOne D t j c b η ε = hardValue D t j c b η ε := by
  simp only [hardValueOne, hp, hh]

/-- **[GE.15r] Dim-reg value of an on-shell insertion** (B94-2, B93 (A), project lead 2026-12-22):
for a cut-line `ctQuark` graph [GE.E27r], half (one factor `√R` per graph, Q-G1) of the tree value of
the residue term, i.e. `−½ ct(ctQuark f 1) ×` the Born value; the coefficient and coupling prefactors
are those of [GE.15d]. Feynman gauge only for now: `0` for `gaugeParam ≠ 1`, as its partner [GE.14r].
`0` for every other insertion: the struck-line self-energy is scaleless. Old value: `0` always. -/
noncomputable def struckValueD {Γ : CutGraph nf} (t : Term Γ) (ε : ℂ) : ℂ :=
  open Classical in
  if t.pdfCt.isSome || t.kin.pdf.isSome || decide (t.kin.gaugeParam ≠ 1) then 0
  else match struckCt t with
    | none => 0
    | some t' => (1 / 2 : ℂ) * (ctCoeff t' ε *
        FR.couplingFactor t'.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        match hardShape t'.route with
        | .tree => limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
            ∫ ℓ : LoopMomenta Γ, termEvalDAt t' false 0 0 ℓ η ε ∂pinMeasure (pinPlus t')
        | _ => 0)

/-- **[GE.15d] The value of [GE.15] without the PDF-counterterm branch** (B30; the body of [GE.15]
before the branch was added): `0` on PDF-counterterm terms and on-shell insertions, else the bare
dim-reg value described in [GE.15]. A counterterm graph is evaluated with unit counterterm
coefficients in the chain ([GE.E24i]) times their product [GE.E14r], and its bare-coupling factor
counts only the `g_s` that are not part of a counterterm coefficient ([GE.E14s]; Q-H1, [H.1]). [GE.15] uses it for every term
without a `pdfCt` replacement, and the PDF-counterterm branch [GE.E33o] uses it for the tree PDF
[GE.E33n] (so that [GE.15] is not defined by recursion on itself).
Old → new (B94-2, project lead 2026-12-22): on-shell insertions `0` → [GE.15r], nonzero only for the
cut-line `ctQuark` graphs (`−½ δ₂ ×` Born each).
Old → new (B102 (E), B104 (A), project lead 2026-12-22/23), only for terms with a hard loop (`.one`):
`lim_{η→0⁺} ∫ hardValue` at each `ε` → `DR.limCont` [P0.d41], the limit at `Re ε < 0` continued
meromorphically to a ball around `ε = 0`, of the integral of [GE.E29n]. Tree terms are unchanged. -/
noncomputable def termEvalDBare {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) : ℂ → ℂ := fun ε =>
  if t.pdfCt.isSome || onShellInsertion t then struckValueD t ε
  else
    ctCoeff t ε * FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
    match hardShape t.route with
    | .tree => limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
        ∫ ℓ : LoopMomenta Γ, termEvalDAt t false 0 0 ℓ η ε ∂pinMeasure (pinPlus t)
    | .one j c => DR.limCont (fun (η : ℝ) (ε' : ℂ) =>
        ∫ b : {k // k ≠ j} → LF.Momentum, hardValueOne D t j c b η ε'
          ∂pinMeasure fun k : {k // k ≠ j} => pinPlus t k.1) ε
    | .other => 0


/-! ### The expression of a cut graph -/

/-- **[GE.18] Kinematic data of a DIS graph value.** -/
def disKin (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) : Kin th.nf :=
  ⟨th.charge, th.gaugeParam, ct, T, i, x, Q, μ, none, false⟩

/-- **[GE.19a] The one-loop UV-divergent subgraphs** of a routed graph (G.35: the current vertex
and the quark self-energy), as `uvSub` entries [GE.11f]: a loop whose lines are all uncut and none
at the target, and which runs through either exactly one quark and one gluon line (a quark
self-energy) or exactly three lines with a current vertex on them (the current vertex). In the
spanning-tree routing a loop's lines are the fundamental cycle of its chord.

**All-orders:** detects only single-loop subgraphs with 2 or 3 lines (#49). -/
def uvSubsOf {Γ : CutGraph nf} (R : MomentumRouting Γ) : List (UVSub Γ) :=
  (List.finRange Γ.g.loops).filterMap fun u =>
    let lines := (List.finRange Γ.g.nH).filter fun h =>
      decide (h < Γ.g.pair h) && R.loopCoeff h u != 0
    let atT : Fin Γ.g.nH → Bool := fun h =>
      Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target
    let atCurrent : Fin Γ.g.nH → Bool := fun h =>
      (Γ.g.kind (Γ.g.vtx h)).photonFlavor.isSome || (Γ.g.kind (Γ.g.vtx (Γ.g.pair h))).photonFlavor.isSome
    let isQuark : Fin Γ.g.nH → Bool := fun h =>
      match Γ.g.field h with
      | .quark _ | .antiquark _ => true
      | _ => false
    if lines.any atT || lines.any (Canon.isCut Γ) then none
    else if lines.length == 2 && lines.any isQuark && lines.any (fun h => Γ.g.field h == .gluon)
    then some ⟨u, .selfEnergy⟩
    else if lines.length == 3 && lines.any atCurrent then some ⟨u, .vertex⟩
    else none

/-- **[GE.19] The expression of a DIS cut graph** (interface N3): its term with the chosen routing
[GE.7] and the UV subtractions of its one-loop UV-divergent subgraphs [GE.19a] (otherwise the
unmodified term [GE.12a]), or `0` if the graph has no routing. The `uvSub` entries act only in
the four-dimensional `termEval` (G.35 `disIntegrand`); `termEvalD` ignores them, so
`disGraphValue` (G.34) is the bare dim-reg value (B21 (b)). -/
noncomputable def disExpr (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μ : ℝ) : GraphExpr Γ :=
  match routing Γ with
  | some R => Finsupp.single { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R } 1
  | none => 0

/-- **[GE.20] The expression of a PDF cut graph** for parton `a` at momentum fraction `ξ`. The
structure function, `x` and `Q` are unused for PDF graphs (set to `F₂`, `ξ`, `μ`). The plus
constraint applies to any cut Wilson line (issue #96, B39, project lead 2026-12-07). For a cut
Wilson line with zero loop and `q` coefficients, it gives `δ(−ξP⁺)`, so the expression is `0`
when `ξP⁺ ≠ 0`. A coordinate cut Wilson line is pinned by [GE.E31]. -/
noncomputable def pdfExpr (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ) : GraphExpr Γ :=
  match routing Γ with
  | some R =>
    open Classical in
    if ∃ h, Γ.IsCutEikonal h ∧ R.loopCoeff h = 0 ∧ R.qCoeff h = 0 ∧ ξ * T.Pplus ≠ 0 then 0
    else Finsupp.single
      (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ), false⟩ R) 1
  | none => 0


/-! ### B22 (a), B30: the tree-level PDF graphs -/

/-- **[GE.27] Tree-level PDF graph for parton `a`** (moved into the library from
`GraphExprExamples.lean` for B30 Q2; for every parton, the gluon included). Vertices: `0` target,
`1` operator `pdfOp a` (left of the cut), `2` operator (right). Half-edges: `0`, `1` at the target
(species `a` towards the left operator, `a.dual` towards the right one), `2`, `3` at the left
operator (`a.dual`, Wilson line), `4`, `5` at the right operator (`a`, Wilson line). The Wilson line
`3`–`5` is cut. -/
abbrev pdfTree (a : Parton nf) : CutGraph nf where
  g :=
    { nV := 3
      nH := 6
      vtx := ![0, 0, 1, 1, 2, 2]
      kind := ![.target, .pdfOp a, .pdfOp a]
      pair := ![2, 4, 0, 5, 1, 3]
      pair_invol := by decide
      field := ![a.toField, a.toField.dual, a.toField.dual, .eikonal, a.toField, .eikonal] }
  side := ![true, true, false]

section HardPart

variable {Γ : CutGraph nf}

/-! ### B30 (a): the hard part of a PDF-counterterm term

Decisions of the project lead, 2026-12-05 (B30, #34): option (a), a hard-part-only evaluation;
Q1: `P⁺` and `1/ξ` are in the hard part, `f⁰_b` is the bare tree PDF value; Q2: `f⁰_b` is the
[G.36] value of the tree PDF graph `pdfTree b` [GE.27], refined 2026-12-06 (#40) to the full order-0
PDF, the sum over all labelled PDF graphs with `gPower = 0`; Q3: the hard cut `δ⁺` is solved in `ξ`,
the on-shell hard kinematics of B24 (a).

A PDF-counterterm term `t` with `pdfCt = ⟨A, b, Z⟩` stands for its graph with the collinear subgraph
`A` replaced by `Z ⊗ A⁰_b`. Its value is `∫ dξ (Z(ε) ⊗ f⁰_b)(ξ) Ĥ_t(ξ, ε)` [GE.E33o], where `Ĥ_t` is
the hard part `H = Aᶜ` alone: the parton enters it at `k̂ = (ξP⁺, 0, 0_T)` through the quark pair
projection `γ⁻/2` on the `A`–`H` attachments (Collins's trace form, decision Q-I4, as in
[GE.E10c]), and `dk⁺ = P⁺ dξ`.

**Scope (tree hard part).** At `gPower ≤ 2` (decision Q-D6) a term with a nonzero counterterm has
`collinearOrder A ≥ 1`, so `A` holds every QCD vertex and `H` consists of the two photon vertices
joined by the cut final-state quark: the hard part is the tree `γ* q → q`. The branch evaluates
exactly this class: an open quark chain through `H` from one quark attachment to the other, every
line of `H` on the chain, `H` without loops of its own. Then the loop momenta that `H` sees are
collinear, `ℓ̂ = (ℓ̂⁺, 0, 0_T)` [GE.E33f], and the hard factors read only the plus parts of the
substitutions on `H`'s lines [GE.E33l]. Gluon attachments (the projection `g_T/(d − 2)`, Q-I5),
`H` with loops or with more than one cut line give `0` (they first occur at `gPower ≥ 4`). -/

/-- **[GE.E33] Attachments of `A`** on side `s` of the cut: the `A`-end half-edges of the `A`–`H`
lines whose `H` end is on side `s` (the half-edges of [RG.2] `attachments`), in index order. -/
def hardAtt (A : Finset (Fin Γ.g.nV)) (s : Bool) : List (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).filter fun h =>
    decide (Γ.g.vtx h ∈ A) && !decide (Γ.g.vtx (Γ.g.pair h) ∈ A) &&
      Γ.side (Γ.g.vtx (Γ.g.pair h)) == s

/-- **[GE.E33a]** A quark or antiquark species. -/
def isQuarkField : FieldKind nf → Bool
  | .quark _ | .antiquark _ => true
  | _ => false

/-- **[GE.E33b]** A line of the hard part `H = Aᶜ`: both ends outside `A`. -/
def hardLine (A : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) : Prop :=
  Γ.g.vtx h ∉ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A

instance (A : Finset (Fin Γ.g.nV)) (h : Fin Γ.g.nH) : Decidable (hardLine A h) := by
  unfold hardLine; infer_instance

/-- **[GE.E33c] The hard chain of a PDF-counterterm term** for the replaced vertex set `A`, with
the routing `R`:
`(hL, fromLeft, hs)`.
* `hL`, `hR` are the attachments [GE.E33] on the left and on the right of the cut, one on each
  side, both quark or antiquark lines, and carrying no `q` (Q-I6, [GE.7v]).
* The quark flow enters `H` at the attachment whose `A`-end half-edge is a quark
  (`fromLeft = true`: at `hL`; else at `hR`) and leaves `H` through the other one.
* `hs = [h₁, …, h_k]` are the outgoing quark half-edges along the flow in `H`, from the vertex where
  the quark enters `H` to `h_k`, the `H` end of the other attachment.
`none` outside the scope (section note): other attachments, a flow that does not reach the other
attachment, a vertex of `H` off the chain or not a current / `qqg` vertex, or a line of `H` off the
chain. -/
def hardChain (R : MomentumRouting Γ) (A : Finset (Fin Γ.g.nV)) :
    Option (Fin Γ.g.nH × Bool × List (Fin Γ.g.nH)) :=
  match hardAtt A true, hardAtt A false with
  | [hL], [hR] =>
    let fromLeft : Bool := match Γ.g.field hL with | .quark _ => true | _ => false
    let h0 := if fromLeft then hL else hR
    let hEnd := if fromLeft then hR else hL
    let w := walkQuark Γ.g.nH h0
    let hs := w.take ((w.findIdx fun h => decide (Γ.g.vtx (Γ.g.pair h) ∈ A)) + 1)
    let okKind : Fin Γ.g.nV → Bool := fun v =>
      match Γ.g.kind v with
      | .qqg _ | .current _ => true
      | _ => false
    if isQuarkField (Γ.g.field hL) && isQuarkField (Γ.g.field hR) &&
        R.qCoeff hL == 0 && R.qCoeff hR == 0 &&
        hs.getLast? == some (Γ.g.pair hEnd) &&
        (List.finRange Γ.g.nV).all (fun v =>
          decide (v ∈ A) || (hs.any (fun h => Γ.g.vtx h == v) && okKind v)) &&
        (List.finRange Γ.g.nH).all (fun h =>
          !decide (hardLine A h) || hs.contains h || hs.contains (Γ.g.pair h))
    then some (hL, fromLeft, hs) else none
  | _, _ => none

/-- **[GE.E33d] The hard cut line:** the unique cut line [GE.E14f] of `H` (its half-edge left of
the cut), `none` if there is not exactly one. -/
def hardCutLine (A : Finset (Fin Γ.g.nV)) : Option (Fin Γ.g.nH) :=
  match (cutReps (Γ := Γ)).filter fun h => decide (hardLine A h) with
  | [h] => some h
  | _ => none

/-- **[GE.E33e] Inflow loop:** the first loop with a nonzero coefficient on the attachment `hL`. -/
def inflowLoop (R : MomentumRouting Γ) (hL : Fin Γ.g.nH) : Option (Fin Γ.g.loops) :=
  (List.finRange Γ.g.loops).find? fun j => R.loopCoeff hL j != 0

/-- **[GE.E33f] Collinear loop momenta at momentum fraction `ξ`:** loop `j` (the inflow loop
[GE.E33e] of `hL`) is `(ξP⁺/c, 0, 0_T)` with `c` its coefficient on `hL`, every other loop is `0`.
The momentum leaving `A` through `hL` is then `k̂ = (ξP⁺, 0, 0_T)` ([GE.E33p]; `hL` carries no `q`),
and every line of a tree hard part carries `k̂` plus its multiple of `q`. -/
noncomputable def hatLoops (t : Term Γ) (hL : Fin Γ.g.nH) (j : Fin Γ.g.loops) (ξ : ℝ) :
    FullLoop Γ :=
  fun i => if i = j then ⟨ξ * t.kin.T.Pplus / (t.route.loopCoeff hL j : ℝ), 0, 0⟩ else ⟨0, 0, 0⟩

/-- **[GE.E33g] The hard cut solved in `ξ`** (B30 Q3: the on-shell hard kinematics of B24 (a)): for
the hard cut line `hc`, with `p(ξ)` its momentum at [GE.E33f], `p⁻` and `p_T` do not depend on `ξ`
and `p⁺(ξ) = p₀⁺ + α ξ`. The cut `2π δ⁺(p²)` fixes `ξ* = (p_T²/(2p⁻) − p₀⁺)/α` with the factor
`∫ dξ 2π δ⁺(p(ξ)²) = π θ(p⁻)/(|α| |p⁻|)` (`p` flows from the left of the cut to the right; as in
[GE.E14m]). Returns `(ξ*, factor)`. -/
noncomputable def hardXiSolve (t : Term Γ) (hL : Fin Γ.g.nH) (j : Fin Γ.g.loops)
    (hc : Fin Γ.g.nH) : ℝ × ℝ :=
  let p0 := t.propMom hc (hatLoops t hL j 0)
  let α := (t.propMom hc (hatLoops t hL j 1)).plus - p0.plus
  ((‖p0.perp‖ ^ 2 / (2 * p0.minus) - p0.plus) / α,
    Real.pi * (if 0 < p0.minus then 1 else 0) / (|α| * |p0.minus|))

/-- **[GE.E33h] The flat line of the hard chain** `hs = [h₁, …, h_k]` [GE.E33c]:
`V(vtx h_k) L(h_{k−1}) V(vtx h_{k−1}) ⋯ L(h₁) V(vtx h₁)` (vertices [GE.E24c], lines [GE.E22]; rows
at the end of the flow). The two attachment lines are not included: the pair projection replaces
them. -/
noncomputable def hardLineD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) : List (Chain.FTerm (Fin 4 → ℂ)) :=
  match hs.reverse with
  | [] => fone
  | hk :: rest =>
    (vertexLineD t pm [] (Γ.g.vtx hk) ::
      rest.flatMap fun ho => [quarkLineD t H η ho, vertexLineD t pm [] (Γ.g.vtx ho)]).foldr
      fmul fone

/-- **[GE.E33i] Colour matrix of a chain vertex:** the colour factor of the model layer's
`lineRule` (row = outgoing quark), as in [GE.E25]. -/
noncomputable def vertexColorMat (t : Term Γ) (v : Fin Γ.g.nV) : Matrix (Fin 3) (Fin 3) ℂ :=
  let th : QCDTheory := ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
  let zero : ℕ → (Fin 4 → ℂ) := fun _ => 0
  match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v) zero zero 0
    with
  | some (_, colF) => fun i j => colF (fun _ => 0) i j
  | none => 0

/-- **[GE.E33j] Colour factor of the hard chain:** `(1/N_c) tr_c` of the product of its vertices'
colour matrices [GE.E33i] along the flow. The quark projection's colour part: `A` is summed over
colour (`Σ_c`, G.29 and [H3.d4]), so `H` enters colour averaged. -/
noncomputable def hardColor (t : Term Γ) (hs : List (Fin Γ.g.nH)) : ℂ :=
  (1 / 3 : ℂ) * Matrix.trace ((hs.reverse.map fun h => vertexColorMat t (Γ.g.vtx h)).prod)

/-- **[GE.E33k] The hard pre-integrand** at loop momenta `L` and `i0 = η` in `d` dimensions: the
labelling factor of `Γ` (Q-D2), the `1/(4π)` of the hadronic tensor (Q9), the colour factor
[GE.E33j], and the projector split [GE.E23b] of the hard chain [GE.E33h] contracted with the quark
pair projection [GE.E10c.h1] on the `H` ends of the attachments. Q-FLOW orders the hard trace
`tr((γ⁻/2) M)` in the fermion-flow orientation for either cut side, as in [GE.15.pf5].
No regulated direction: the hard part is a tree. -/
noncomputable def hardPreD (t : Term Γ) (_fromLeft : Bool) (hs : List (Fin Γ.g.nH))
    (L : FullLoop Γ) (η : ℝ) (d : ℂ) : ℂ :=
  let H : HardSplit Γ := ⟨0, L, 0, true⟩
  let label : ℂ := 1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ))
  let ab := photonSplit d t.kin.projectorP t.kin.q t.kin.Q t.kin.i
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    (-ab.1) • flatMatD H d (hardLineD t H η .metric hs) +
      ab.2 • flatMatD H d (hardLineD t H η .momenta hs)
  let gm : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
  label * (1 / (4 * Real.pi : ℂ)) * hardColor t hs *
    Matrix.trace (gm * M)

/-- **[GE.E33l] Plus part of a momentum substitution:** the entries `(σⱼₖ⁺, 0, 0)`. On collinear
loop momenta it acts as `σ` does ([GE.E33q]). -/
def MomSub.plusPart (σ : MomSub Γ) : MomSub Γ := fun j k => ⟨(σ j k).plus, 0, 0⟩

/-- **[GE.E33m] The hard data of a term** for the replaced vertex set `A`: what the hard part
[GE.E33o] reads. The kinematic data and the routing, and on the lines of `H` [GE.E33b] the plus
parts [GE.E33l] of the propagator substitutions (the hard part sees collinear loop momenta only),
the Dirac insertions and the gluon numerators. Everything at `A` and its attachments, the vertex
substitutions (the chain's vertex factors do not depend on momenta), the pair projections, the UV
subtractions, `blobMap` and `hardPlus` are dropped. -/
def hardTerm (t : Term Γ) (A : Finset (Fin Γ.g.nV)) : Term Γ where
  kin := { t.kin with leadingPower := true }
  route := t.route
  vsub := fun _ => MomSub.id Γ
  lsub := fun h => if hardLine A h then (t.lsub h).plusPart else MomSub.id Γ
  ins := fun h => if hardLine A h then t.ins h else 1
  gnum := fun h => if hardLine A h then t.gnum h else .feynman
  pdfCt := none
  pairProj := []
  uvSub := []
  blobMap := none
  hardPlus := none

/-- **[GE.E33n] The order-0 PDF `f⁰_b(ξ)`** at `ε` (B30 Q2; full order-0 PDF, project lead
2026-12-06 on #40): the sum over all labelled PDF cut graphs for `b` with `gPower = 0` [G.26] of the
value [GE.15d] of their expression [GE.20], with the kinematic data's theory, counterterms, target
and scale. It is the sum of the [G.36] values `pdfGraphValue` over `pdfGraphs nf b 0` ([GE.E33r]),
i.e. the bare PDF [H2.d3] at `k = 0`; each labelled graph carries its own `1/(nV! · nH!)` (Q-D2), so
the labellings of the tree graph `pdfTree b` [GE.27] add up to one physical tree PDF. -/
noncomputable def treePdfD (D : DimReg) (k : Kin nf) (b : Parton nf) (ε : ℂ) (ξ : ℝ) : ℂ :=
  ∑ Γ' ∈ pdfGraphs nf b 0, Finsupp.linearCombination ℂ (fun t' => termEvalDBare D t' ε)
    (pdfExpr ⟨nf, k.charge, k.gaugeParam⟩ k.ct k.T b Γ' ξ k.μ)

/-- **[GE.E33o] Value of a PDF-counterterm term** (B30 option (a), decisions Q1–Q3 of the project
lead, 2026-12-05): for `pdfCt = ⟨A, b, Z⟩`,
`∫ dξ (Z(ε) ⊗ f⁰_b)(ξ) Ĥ_t(ξ, ε)`, with
* `f⁰_b` the tree PDF [GE.E33n] and `⊗` the Mellin convolution [R.8] `conv`;
* `Ĥ_t(ξ, ε) = P⁺ · 2π δ⁺(p_c(ξ)²) · Ĥpre`: the Jacobian `dk⁺ = P⁺ dξ`, the hard cut line's
  `δ⁺` solved in `ξ` [GE.E33g], and the hard pre-integrand [GE.E33k] at the collinear loop
  momenta [GE.E33f], `i0 → 0⁺` taken last;
* times `μ^{ε}` per `g_s` of `H` [H.1a] (the kernel `Z` carries its own coupling, [P4.d1.d7]).
The `ξ`-integral against `δ(ξ − ξ*)` is done: the value is the integrand at `ξ*` times the factor
of [GE.E33g]. It reads the term only through its hard data [GE.E33m] and `pdfCt`. `0` outside the
scope of the section note. -/
noncomputable def pdfCtValueD (D : DimReg) (t : Term Γ) (ε : ℂ) : ℂ :=
  match t.pdfCt with
  | none => 0
  | some p =>
    let th := hardTerm t p.A
    match hardChain t.route p.A, hardCutLine (Γ := Γ) p.A with
    | some (hL, fromLeft, hs), some hc =>
      match inflowLoop t.route hL with
      | some j =>
        let s := hardXiSolve th hL j hc
        FR.couplingFactor t.kin.μ ε
            (∑ v ∈ Finset.univ.filter (fun v => v ∉ p.A), (Γ.g.kind v).gPower) *
          ((t.kin.T.Pplus * s.2 : ℝ) : ℂ) * conv (p.kernel ε) (treePdfD D t.kin p.b ε) s.1 *
          limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ => hardPreD th fromLeft hs (hatLoops th hL j s.1) η
            (4 - 2 * ε)
      | none => 0
    | _, _ => 0

end HardPart


/-- **[GE.15] TODO-def (partial). Dim-reg evaluation of one term**, as a function of `ε`
(`NOTES/design-graph-values.md` §1, §7). It is the `i0 → 0⁺` limit (taken last), times
`μ^{ε}` per `g_s` ([H.1], B20 (a): `g₀ = μ^ε Z_g g`), i.e. `μ^{ε · gPower}` [H.1a], of:
* a tree term (no direction in loop space avoids the target legs, [GE.E27g]): the integral over
  all loop variables of [GE.E29];
* a term with one hard direction `c`, integrated along loop `j` [GE.E27g]: the integral over the
  other loops' variables of the hard loop's dim-reg integral [GE.E29d] (`l_T` by
  `D.integral (2 − 2ε) 2`, Q-G9 (b); `l⁺` by `endpointDR`). Every line with a nonzero
  `c`-coefficient carries the regulated momentum, cut lines included ([GE.E28]).
The outer integrals are Lebesgue, except that for a PDF term the eikonal-cut loop's plus component
is pinned by the cut eikonal line's `δ(p⁺ − ξP⁺)` ([GE.E31a]; Q7: no `2π`, no `1/(2p⁺)`), its minus
and transverse components staying Lebesgue. PDF terms (quark and antiquark operators) use the PDF
chain [GE.E26a]: `γ⁺/2` at the operators, Wilson-line vertices and propagators (Q7, Q-G8, B22 (a)).
Numerators are in `d = 4 − 2ε` (Q-M3, Q-G6 (a), Q-G7 (a)) via the chain layer [GE.E24e]. B19 (A)
enters through `blobMap` in `T.amp` [GE.E11]. LSZ (Q-G1): `√R = 1`, and on-shell insertions are
amputated [GE.E27b].
**UV subtractions.** The `uvSub` entries [GE.11f] are integrand-level subtractions of the
four-dimensional `disIntegrand` only ([GE.14]); `termEvalD` ignores them and gives the bare
dim-reg value. So `disGraphValue` (G.34) is the bare graph, the MS-bar counterterms coming from
the counterterm graphs, and region terms take the MS-bar counterterm (B21 (b), project lead
2026-12-04), not the subtraction.
**PDF-counterterm terms** (B30 option (a), decisions Q1–Q3 of the project lead, 2026-12-05):
a term with `pdfCt = ⟨A, b, Z⟩` has the value [GE.E33o] `∫ dξ (Z(ε) ⊗ f⁰_b)(ξ) Ĥ_t(ξ, ε)`, with
`f⁰_b` the order-0 PDF [GE.E33n] (sum of the [G.36] values over `pdfGraphs nf b 0`) and `Ĥ_t` the hard part alone at
`k̂ = (ξP⁺, 0, 0_T)` with the quark pair projection, its cut `δ⁺` solved in `ξ`; the rest of the
term is not read ([GE.15f]). Other terms take [GE.15d].
**Counterterm graphs** (vertices with `ctOrder ≠ none`): the counterterm vertex rules of Q-H1
([N.CT1], [N.CT2]) in the chain [GE.E24i], times the coefficients `kin.ct` [GE.E14r], with
`μ^{ε (gPower − 2 Σ j_v)}` ([GE.E14s]): a counterterm vertex carries no bare-coupling factor ([H.1]).
**Value `0`, i.e. not yet included (hence still TODO-def):**
* counterterm vertices other than `ctQuark`, `ctCurrent` (no rule in the model layer; outside the
  chain scope [GE.E24]), counterterm vertices in PDF graphs (outside [GE.E32]), and
  PDF-counterterm terms of counterterm graphs;
* PDF-counterterm terms outside the scope of [GE.E33o] (gluon attachments, hard parts with loops);
* gluon-operator PDF terms, and terms outside the chain scopes [GE.E24], [GE.E24n], [GE.E32] (since
  B60 (a), project lead 2026-12-08, [GE.E24] covers targets with gluon legs on the chain [GE.E24l];
  since Q-B60-4q (b), 2026-12-09, [GE.E24n] covers four-quark targets with several open chains,
  [GE.E26b]; old: "four-quark targets are still outside"; since B61 (a), project lead 2026-12-09,
  [GE.E24u] covers DIS terms with a quark pair projection on the target lines, [GE.E26c]; old:
  "pair-projected terms are outside"; since B85 (A), project lead 2026-12-21, [GE.E24g1] covers
  single-chain DIS terms with target-fed three-gluon vertices, [GE.E26g], and [GE.E25] gives `ggg`
  vertices the colour `f^{abc}` [N.R3c]; still outside: `ggg` vertices in loops or
  between two bosonic vertices, ghost loops, `gggg`, pair-projected and PDF terms with `ggg`);
* terms with two or more hard loops, or a hard direction outside [GE.E27d] ([GE.E27e] `other`);
* terms whose cut lines cannot be solved (singular cut matrix, [GE.E14h]), and `hardPlus` terms
  outside the scope of [GE.E14m].
(Old: terms with a cut line that is not a loop coordinate gave `0`; B25 removes that.)
**Cut step (B25, B24 (a)).** The cut `δ⁺` are solved jointly for the minus components of the solve
loops [GE.E14g] with the Jacobian [GE.E14a]. A term with `hardPlus` evaluates its hard factors at
the on-shell `k̂⁺` and the blob at `(k̂⁺, k⁻_exact, k_T)`, with the Jacobian factor of [GE.E14m]: the
same pointwise form as in [GE.14] (region-terms agent's question 2 on #22).

**All-orders:** `.other` terms (several hard loops), counterterm vertices other than `ctQuark`,
`ctCurrent`, PDF counterterms outside
the scope of [GE.E33o] and the gluon operator give `0` (#50). -/
noncomputable def termEvalD {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) : ℂ → ℂ := fun ε =>
  if t.pdfCt.isSome then (if hasCt (Γ := Γ) then 0 else pdfCtValueD D t ε)
  else termEvalDBare D t ε


/-- **[GE.16] Four-dimensional evaluation** of a graph expression: the linear extension of
[GE.14] (interface N2). -/
noncomputable def eval {Γ : CutGraph nf} : GraphExpr Γ →ₗ[ℂ] Integrand Γ :=
  Finsupp.linearCombination ℂ termEval

/-- **[GE.17] Dim-reg evaluation** of a graph expression with the functional `D`: the linear
extension of [GE.15] (interface N2). -/
noncomputable def evalD {Γ : CutGraph nf} (D : DimReg) : GraphExpr Γ →ₗ[ℂ] (ℂ → ℂ) :=
  Finsupp.linearCombination ℂ (termEvalD D)

/-- **[GE.17a]** `eval` of a single term. -/
theorem eval_single {Γ : CutGraph nf} (t : Term Γ) (c : ℂ) :
    eval (Finsupp.single t c) = c • termEval t := by
  simp [eval]

/-- **[GE.17b]** `evalD` of a single term. -/
theorem evalD_single {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) (c : ℂ) :
    evalD D (Finsupp.single t c) = c • termEvalD D t := by
  simp [evalD]


/-! ### B30: the PDF-counterterm branch reads only the hard data -/

/-- **[GE.15e]** On a term without a PDF-counterterm replacement, [GE.15] is [GE.15d]. -/
theorem termEvalD_of_pdfCt_none {Γ : CutGraph nf} (D : DimReg) (t : Term Γ)
    (h : t.pdfCt = none) : termEvalD D t = termEvalDBare D t := by
  funext ε
  simp [termEvalD, h]

/-- **[GE.15f] The PDF-counterterm branch reads only the hard data** (B30, for the region-terms
agent's [P4.d1.2]): two PDF-counterterm terms with the same `pdfCt` and the same hard data
[GE.E33m] have the same
value. -/
theorem termEvalD_congr_hardTerm {Γ : CutGraph nf} (D : DimReg) {t t' : Term Γ}
    (hs : t.pdfCt.isSome) (hp : t'.pdfCt = t.pdfCt) (hμ : t'.kin = t.kin)
    (hh : ∀ p, t.pdfCt = some p → hardTerm t' p.A = hardTerm t p.A) :
    termEvalD D t' = termEvalD D t := by
  funext ε
  unfold termEvalD
  rw [hp]
  cases hq : t.pdfCt with
  | none =>
    simp [hq] at hs
  | some p =>
    simp only [Option.isSome_some, ite_true]
    congr 1
    have hr : t'.route = t.route := by
      have := congrArg Term.route (hh p hq)
      exact this
    unfold pdfCtValueD
    rw [hp, hq, hμ]
    simp only
    rw [hh p hq, hr]

/-- **[GE.15g] Equal hard data** [GE.E33m]: terms with the same kinematic data and routing, and on
the lines of `H = Aᶜ` the same plus parts of the propagator substitutions, the same Dirac
insertions and the same gluon numerators. -/
theorem hardTerm_eq {Γ : CutGraph nf} {t t' : Term Γ} (A : Finset (Fin Γ.g.nV))
    (hk : t'.kin = t.kin) (hr : t'.route = t.route)
    (hl : ∀ h, hardLine A h → (t'.lsub h).plusPart = (t.lsub h).plusPart)
    (hi : ∀ h, hardLine A h → t'.ins h = t.ins h)
    (hg : ∀ h, hardLine A h → t'.gnum h = t.gnum h) :
    hardTerm t' A = hardTerm t A := by
  unfold hardTerm
  rw [hk, hr]
  congr 1
  · funext h; split_ifs with hh
    · exact hl h hh
    · rfl
  · funext h; split_ifs with hh
    · exact hi h hh
    · rfl
  · funext h; split_ifs with hh
    · exact hg h hh
    · rfl

/-- **[GE.15h] The T_H invariance of a PDF-counterterm term, in the form [P4.d1.2] needs**
(B30): for a PDF-counterterm term `t`, a term `t'` obtained from `t` by changes that keep
`pdfCt`, the kinematic data, the routing,
and, on the lines of `H`, the Dirac insertions, the gluon numerators and the plus parts of the
propagator substitutions, has the same value. The maximal approximator `T_H` with `A(H) ⊆ A`
([RG.11.d8]) is such a change: it keeps `kin`, `route`, `ins` and `pdfCt`; it changes `gnum` only at
the hard ends of the lines at `A(H)`, which are not lines of `H`; it composes the substitutions of
the lines of `H` with the hard-part substitution [RG.11.d4], whose plus part is the identity, so
their plus parts are unchanged; and `vsub` and `pairProj` are not read. -/
theorem termEvalD_eq_of_hard {Γ : CutGraph nf} (D : DimReg) {t t' : Term Γ}
    (hs : t.pdfCt.isSome) (hp : t'.pdfCt = t.pdfCt) (hk : t'.kin = t.kin) (hr : t'.route = t.route)
    (hl : ∀ p, t.pdfCt = some p → ∀ h, hardLine p.A h →
      (t'.lsub h).plusPart = (t.lsub h).plusPart)
    (hi : ∀ p, t.pdfCt = some p → ∀ h, hardLine p.A h → t'.ins h = t.ins h)
    (hg : ∀ p, t.pdfCt = some p → ∀ h, hardLine p.A h → t'.gnum h = t.gnum h) :
    termEvalD D t' = termEvalD D t :=
  termEvalD_congr_hardTerm D hs hp hk fun p hq =>
    hardTerm_eq p.A hk hr (hl p hq) (hi p hq) (hg p hq)

/-- **[GE.15i]** The plus part of a diagonal substitution whose diagonal entries have plus
component `1` (e.g. the collinear projection `(1, 0, 0)` [GE.9b], or `(1, 1, 1)`) is that of the
identity. -/
theorem MomSub.plusPart_eq_id {Γ : CutGraph nf} (σ : MomSub Γ)
    (h : ∀ j k, (σ j k).plus = if j = k then 1 else 0) :
    σ.plusPart = (MomSub.id Γ).plusPart := by
  funext j k
  simp only [MomSub.plusPart, h, MomSub.id]
  split_ifs <;> rfl


/-- **[GE.E33q] The plus part of a substitution acts as the substitution on collinear loop
momenta** (minus and transverse components `0`, as at [GE.E33f]). -/
theorem MomSub.plusPart_apply {Γ : CutGraph nf} (σ : MomSub Γ) (L : FullLoop Γ)
    (hL : ∀ j, (L j).minus = 0 ∧ (L j).perp = 0) :
    σ.plusPart.apply L = σ.apply L := by
  funext j
  simp [MomSub.apply, MomSub.plusPart, CompScale.apply, hL]

/-- **[GE.E33s]** The loop momenta [GE.E33f] are collinear. -/
theorem hatLoops_collinear {Γ : CutGraph nf} (t : Term Γ) (hL : Fin Γ.g.nH) (j : Fin Γ.g.loops)
    (ξ : ℝ) (i : Fin Γ.g.loops) :
    (hatLoops t hL j ξ i).minus = 0 ∧ (hatLoops t hL j ξ i).perp = 0 := by
  unfold hatLoops
  split_ifs <;> exact ⟨rfl, rfl⟩

/-- **[GE.E33p] The parton enters `H` at `k̂ = (ξP⁺, 0, 0_T)`:** at the loop momenta [GE.E33f], an
attachment `hL` that carries no `q`, with `j` its inflow loop [GE.E33e], carries `(ξP⁺, 0, 0_T)` out
of `A`. -/
theorem lineMomentum_hatLoops {Γ : CutGraph nf} (t : Term Γ) (hL : Fin Γ.g.nH)
    (j : Fin Γ.g.loops) (hj : inflowLoop t.route hL = some j) (hq : t.route.qCoeff hL = 0)
    (ξ : ℝ) :
    lineMomentum t.route t.kin.q hL (hatLoops t hL j ξ) = ⟨ξ * t.kin.T.Pplus, 0, 0⟩ := by
  have hc : t.route.loopCoeff hL j ≠ 0 := by
    have := List.find?_some hj
    simpa using this
  have hc' : (t.route.loopCoeff hL j : ℝ) ≠ 0 := by exact_mod_cast hc
  simp only [lineMomentum, zlin, lcAdd, lcZsmul, hq, hatLoops]
  simp [apply_ite LC.plus, apply_ite LC.minus, apply_ite LC.perp, mul_ite, Finset.sum_ite_eq']
  field_simp

end GE

end DISFact
