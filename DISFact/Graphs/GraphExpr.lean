import DISFact.Graphs.FeynmanRules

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

open Finset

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

/-- **[GE.5] Photon charge of a vertex:** the multiple of `q` absorbed there, `+1` at the photon
vertex (current or its counterterm, [G.9a]) left of the cut, `−1` at the one right of the cut,
`0` elsewhere. -/
def photonCharge (Γ : CutGraph nf) (v : Fin Γ.g.nV) : ℤ :=
  if (Γ.g.kind v).photonFlavor.isSome then (if Γ.side v then 1 else -1) else 0

/-- **[GE.6] Momentum routing** of a cut graph (`NOTES/agent-D.md` §4.1; B18 decision S1). The
momentum flowing out of `vtx h` along the line of `h` is `∑ⱼ loopCoeff h j · ℓⱼ + qCoeff h · q`.
It is antisymmetric under `pair`, conserved at every vertex (the outgoing momenta at a vertex add
up to `photonCharge v · q`; at the target this is H3 conservation), and each loop momentum is the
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
  cons_q : ∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, qCoeff h = photonCharge Γ v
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

/-- **[GE.7a'] Root of the spanning tree:** the photon vertex left of the cut if there is one
(so that `q` takes a shortest path between the photon vertices, away from the target where
possible; interface Q-I6), else vertex `0`. -/
def isRoot (v : Fin Γ.g.nV) : Bool :=
  match (List.finRange Γ.g.nV).find? (fun u => photonCharge Γ u == 1) with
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

/-- **[GE.7b''] The spanning-tree search:** first through uncut lines only (so that cut lines
become chords, i.e. loop coordinates whose `δ⁺` fixes a minus component, [LF.9]), then through all
lines (fallback). -/
def bfs : Fin Γ.g.nV → Option (Option (Fin Γ.g.nH)) :=
  bfsFrom Γ (fun _ => true) (bfsFrom Γ (fun h => !isCut Γ h) (rootInit Γ) Γ.g.nV) Γ.g.nV

/-- **[GE.7c] Up half-edge** of a vertex in the spanning tree (`none` at the root). -/
def up (v : Fin Γ.g.nV) : Option (Fin Γ.g.nH) := (bfs Γ v).bind id

/-- **[GE.7c'] Shortest-path search for `q`** from the root (the left photon vertex) through all
lines. -/
def qUp (v : Fin Γ.g.nV) : Option (Fin Γ.g.nH) :=
  (bfsFrom Γ (fun _ => true) (rootInit Γ) Γ.g.nV v).bind id

/-- **[GE.7c''] The `q` path:** the up half-edges of the shortest path from the photon vertex right
of the cut back to the root (empty if there is none). -/
def qPathAux : ℕ → Fin Γ.g.nV → List (Fin Γ.g.nH)
  | 0, _ => []
  | n + 1, v => match qUp Γ v with
    | some h => h :: qPathAux n (Γ.g.vtx (Γ.g.pair h))
    | none => []

/-- **[GE.7c'''] The `q` path** from the right photon vertex. -/
def qPath : List (Fin Γ.g.nH) :=
  match (List.finRange Γ.g.nV).find? (fun u => photonCharge Γ u == -1) with
  | some r => qPathAux Γ Γ.g.nV r
  | none => []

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
i.e. the sum over the subtree of the photon charges minus the chord momenta leaving each
vertex. -/
def subLoop (hlen : (chords Γ).length = Γ.g.loops) (v : Fin Γ.g.nV) : Fin Γ.g.loops → ℤ :=
  fun j => ∑ u, if inSubtree Γ v u then -∑ h ∈ Γ.g.halfEdgesAt u, chordCoeff hlen h j else 0

/-- **[GE.7l] Candidate loop coefficients** from the spanning tree and the chords. -/
def loopCoeff (hlen : (chords Γ).length = Γ.g.loops) (h : Fin Γ.g.nH) : Fin Γ.g.loops → ℤ :=
  if up Γ (Γ.g.vtx h) = some h then subLoop hlen (Γ.g.vtx h)
  else if up Γ (Γ.g.vtx (Γ.g.pair h)) = some (Γ.g.pair h) then -subLoop hlen (Γ.g.vtx (Γ.g.pair h))
  else chordCoeff hlen h

/-- **[GE.7m] Candidate `q` coefficients:** `q` flows along the shortest path [GE.7c'''] from
the left photon vertex to the right one: `+1` out of each path vertex towards the right photon
vertex, `−1` on the opposite half-edge, `0` elsewhere. -/
def qCoeff (h : Fin Γ.g.nH) : ℤ :=
  if (qPath Γ).contains h then -1 else if (qPath Γ).contains (Γ.g.pair h) then 1 else 0

/-- **[GE.7n] Candidate coordinates:** the chord representatives. -/
def coord (hlen : (chords Γ).length = Γ.g.loops) (j : Fin Γ.g.loops) : Fin Γ.g.nH :=
  (chords Γ).get ⟨j, by rw [hlen]; exact j.isLt⟩

/-- **[GE.7o] The routing conditions** for the candidate, as a decidable proposition. -/
def Checks (hlen : (chords Γ).length = Γ.g.loops) : Prop :=
  (∀ h, loopCoeff hlen (Γ.g.pair h) = -loopCoeff hlen h) ∧
  (∀ h, qCoeff (Γ.g.pair h) = -qCoeff h) ∧
  (∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, loopCoeff hlen h = 0) ∧
  (∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, qCoeff h = photonCharge Γ v) ∧
  (∀ j, loopCoeff hlen (coord hlen j) = Pi.single j 1)

instance (hlen : (chords Γ).length = Γ.g.loops) : Decidable (Checks hlen) := by
  unfold Checks; infer_instance

end Canon

/-- **[GE.7p] Canonical routing** (computable): the spanning-tree routing [GE.7a]–[GE.7n] if it
passes the checks [GE.7o], else `none`. For concrete graphs it evaluates by `decide`. -/
def canonicalRouting (Γ : CutGraph nf) : Option (MomentumRouting Γ) :=
  if hlen : (Canon.chords Γ).length = Γ.g.loops then
    if hc : Canon.Checks hlen then
      some ⟨Canon.loopCoeff hlen, Canon.qCoeff, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
        Canon.coord hlen, hc.2.2.2.2⟩
    else none
  else none

/-- **[GE.7q] (TODO) Existence of the canonical routing.** For a well-formed cut graph with at
least one vertex and total photon charge `0` (every DIS and PDF cut graph), the spanning-tree
routing passes its checks. Proof plan: the BFS with `nV` sweeps reaches every vertex
(connectedness); the chords number `nH/2 − (nV − 1) = loops`; conservation at a non-root vertex
holds because the up flow is the subtree sum, and at the root because the total charge is `0`. -/
theorem canonicalRouting_isSome (Γ : CutGraph nf) (hwf : Γ.g.WellFormed) (hV : 0 < Γ.g.nV)
    (hq : ∑ v, photonCharge Γ v = 0) : (canonicalRouting Γ).isSome = true := by
  sorry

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

/-- **[GE.7] The routing used by the graph values:** the canonical routing [GE.7p] when it applies,
else any routing (classical choice), else `none`. (That a routing exists for connected well-formed
cut graphs with total photon charge `0`, and that the canonical one passes its checks, is a
spanning-tree argument, TODO.) -/
noncomputable def routing (Γ : CutGraph nf) : Option (MomentumRouting Γ) :=
  match canonicalRouting Γ with
  | some R => some R
  | none =>
    open Classical in
    if h : Nonempty (MomentumRouting Γ) then some h.some else none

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

/-- **[GE.11b]** The photon momentum of the kinematic data [GE.3a]. -/
noncomputable def Kin.q (k : Kin nf) : LC := photonMom k.T.Pplus k.T.m k.x k.Q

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

/-- **[GE.12b] Momentum seen by the vertex factor** at `vtx h` for its half-edge `h`. -/
noncomputable def Term.vertexMom {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH)
    (ℓ : FullLoop Γ) : LC :=
  lineMomentum t.route t.kin.q h ((t.vsub (Γ.g.vtx h)).apply ℓ)

/-- **[GE.12c] Momentum of the propagator** on the line of `h` (out of `vtx h`). -/
noncomputable def Term.propMom {Γ : CutGraph nf} (t : Term Γ) (h : Fin Γ.g.nH)
    (ℓ : FullLoop Γ) : LC :=
  lineMomentum t.route t.kin.q h ((t.lsub h).apply ℓ)

/-- **[GE.13] Graph expressions:** the free `ℂ`-module on factorized terms (interface N1). -/
abbrev GraphExpr (Γ : CutGraph nf) : Type := Term Γ →₀ ℂ

/-! ### Evaluation -/

/-- **[GE.14] TODO-def. Four-dimensional evaluation of one term** (`NOTES/design-graph-values.md`
§1–§4). At light-front loop variables `(k⁺, k_T)`:
1. contract the open indices with the Feynman rules (Q4–Q7) in `d = 4` (`DiracModel4`): vertex
   factors at `vertexMom`, propagators at `propMom` with `+i0`, cut lines `δ⁺` with `p̸` or
   `−g^{μν}` numerators, `ins` and `gnum` as marked, `T.amp` on the target legs, the projector of
   `kin.i` (Q9) and the labelling factor `1/(nV!·nH!)`; counterterm graphs give `0`;
2. do each virtual loop's `l⁻` integral by residues ([LF.20]), dropping instantaneous terms
   (Q-G2); fix each cut line's remaining component by `δ⁺` ([LF.9]–[LF.12]); integrate a
   target-leg loop's `k⁻` with no `δ⁺` by Lebesgue (Q-G3, proposed);
3. subtract the option (iii) fixed-`l⁺` transverse asymptotes of the one-loop UV subgraphs
   (G.35 docstring);
4. near non-pinch ring zeros, evaluate on the B15 (b′) detour in `u = |l_T − c|²` with its
   Jacobian ([LF.25], [LF.26]).
A PDF-counterterm term (`pdfCt ≠ none`) evaluates to `0` here (it enters only `evalD`). -/
noncomputable def termEval {Γ : CutGraph nf} (t : Term Γ) : Integrand Γ :=
  sorry

/-- **[GE.15] TODO-def. Dim-reg evaluation of one term**, as a function of `ε`
(`NOTES/design-graph-values.md` §1): numerators in `d = 4 − 2ε` with `DiracModelD.rules d`
(Q-M3); `l⁻` by residues or the cut `δ⁺`; `l_T` by the functional `D` at `r = 0` (phase C; the
transverse dimension [H.3]); `l⁺` by the `ε`-continued endpoint integral (E2); blob legs
4-dimensional Lebesgue integrals; counterterm vertices valued by `kin.ct`; LSZ factors on
external and cut lines (Q-G1); a PDF-counterterm term replaces its collinear subgraph `A` by
`kernel ε` convolved with the tree-level value (interface N5). -/
noncomputable def termEvalD {Γ : CutGraph nf} (D : DimReg) (t : Term Γ) : ℂ → ℂ :=
  sorry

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

/-! ### The expression of a cut graph -/

/-- **[GE.18] Kinematic data of a DIS graph value.** -/
def disKin (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn)
    (x Q μ : ℝ) : Kin th.nf :=
  ⟨th.charge, th.gaugeParam, ct, T, i, x, Q, μ, none⟩

/-- **[GE.19] The expression of a DIS cut graph** (interface N3): its unmodified term with the
chosen routing [GE.7], or `0` if the graph has no routing. -/
noncomputable def disExpr (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (Γ : CutGraph th.nf) (i : StructFn) (x Q μ : ℝ) : GraphExpr Γ :=
  match routing Γ with
  | some R => Finsupp.single (Term.base (disKin th ct T i x Q μ) R) 1
  | none => 0

/-- **[GE.20] The expression of a PDF cut graph** for parton `a` at momentum fraction `ξ`. The
structure function, `x` and `Q` are unused for PDF graphs (set to `F₂`, `ξ`, `μ`). -/
noncomputable def pdfExpr (th : QCDTheory) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (ξ μ : ℝ) : GraphExpr Γ :=
  match routing Γ with
  | some R => Finsupp.single
      (Term.base ⟨th.charge, th.gaugeParam, ct, T, .F2, ξ, μ, μ, some (a, ξ)⟩ R) 1
  | none => 0

end GE

end DISFact
