import DISFact.Graphs.CutGraph

/-!
# Chapter 5 — Regions: regions of a DIS cut graph and their order

A region `R` of a DIS cut graph splits the vertices into a target-collinear subgraph `A`
(containing the target blob) and a hard subgraph `H` (the rest, containing both currents),
each connected. On each side of the cut, the propagators joining `A` to `H` are one physically
polarized parton (quark, antiquark or gluon) plus any number of gluons that the approximator
treats as longitudinally polarized (`A⁺`) gluons. Topologically: on each side at least one
`A`–`H` propagator, all of them quarks/antiquarks/gluons, at most one of them a quark/antiquark,
and no quark/antiquark among them a cut line (decision Q-D3, 2026-12-02, relaxed by B29 (a),
2026-12-06: a cut collinear gluon may attach to `H`, and the approximator makes it a K-gluon
across the cut).

**Order (pending, `NOTES/questions.md` Q12):** `R ≤ R'` iff `A(R') ⊆ A(R)`: a region with a
larger collinear subgraph has a smaller pinch surface and is subtracted first.
-/

namespace DISFact

variable {nf : ℕ}

namespace FGraph

/-- **[RG.1]** The vertex set `S` induces a connected subgraph. -/
def InducedConnected (G : FGraph nf) (S : Finset (Fin G.nV)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, Relation.ReflTransGen
    (fun a b => a ∈ S ∧ b ∈ S ∧ ∃ h, G.vtx h = a ∧ G.vtx (G.pair h) = b) v w

end FGraph

namespace CutGraph

variable (Γ : CutGraph nf)

/-- **[RG.2]** Half-edges on the `A` end of `A`–`H` propagators whose `H` end is on side `s` of
the cut. -/
def attachments (A : Finset (Fin Γ.g.nV)) (s : Bool) : Finset (Fin Γ.g.nH) :=
  Finset.univ.filter fun h =>
    Γ.g.vtx h ∈ A ∧ Γ.g.vtx (Γ.g.pair h) ∉ A ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = s

/-- **[RG.3]** A species is a parton (quark, antiquark or gluon). -/
def isParton : FieldKind nf → Prop
  | .quark _ | .antiquark _ | .gluon => True
  | _ => False

/-- **[RG.4]** A species is a quark or antiquark. -/
def isQuarkLike : FieldKind nf → Prop
  | .quark _ | .antiquark _ => True
  | _ => False

/-- **[RG.4a]** A species is a ghost or antighost. -/
def isGhostLike : FieldKind nf → Prop
  | .ghost | .antighost => True
  | _ => False

/-- **[RG.4b] Target legs on side `s`:** half-edges at a target vertex whose other end lies on
side `s` of the cut (B32 (g)). -/
def targetLegs (s : Bool) : Finset (Fin Γ.g.nH) :=
  Finset.univ.filter fun h =>
    Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = s

/-- **[RG.5a] Hard-part exclusion of target-leg self-energies.**
An uncut line internal to the hard part cannot separate off a component
without a photon vertex or a cut line into the collinear part. The half-edge `h` orients
the line, and `W` is closed under all other hard lines (B65 (c), lead 2026-12-14). -/
def NoTargetSelfEnergy (A : Finset (Fin Γ.g.nV)) : Prop :=
  ∀ h, Γ.g.vtx h ∉ A → Γ.g.vtx (Γ.g.pair h) ∉ A → ¬ Γ.IsCut h →
    ∀ W : Finset (Fin Γ.g.nV), W ⊆ Aᶜ → Γ.g.vtx h ∈ W → Γ.g.vtx (Γ.g.pair h) ∉ W →
      (∀ e, e ≠ h → e ≠ Γ.g.pair h → Γ.g.vtx e ∈ W →
        Γ.g.vtx (Γ.g.pair e) ∉ A → Γ.g.vtx (Γ.g.pair e) ∈ W) →
      (∃ v ∈ W, (Γ.g.kind v).photonFlavor.isSome) ∨
        (∃ e, Γ.g.vtx e ∈ W ∧ Γ.g.vtx (Γ.g.pair e) ∈ A ∧ Γ.IsCut e)

/-- **[RG.5b] One hard scattering:** every connected piece of the hard part `Aᶜ` on one side of the
cut contains a photon vertex: from every `v ∉ A` a path inside `Aᶜ`, on the side of `v` (so through
uncut lines only), leads to a photon vertex ([G.9a]). Compare `photon_reach` in [G.20], where the
path may cross the cut. Collins 2011, §5.3.3, §8.1.1, §11.2: the hard scattering is at the photon
vertex; a piece without a photon, e.g. `gluon → q q̄` with `q`, `q̄` cut, has only collinear momentum
coming in and no hard phase space (B107 (A), project lead 2026-12-23). -/
def HardPhoton (A : Finset (Fin Γ.g.nV)) : Prop :=
  ∀ v, v ∉ A → ∃ w, (Γ.g.kind w).photonFlavor.isSome ∧
    Relation.ReflTransGen (fun a b => (a ∉ A ∧ Γ.side a = Γ.side v) ∧
      (b ∉ A ∧ Γ.side b = Γ.side v) ∧ ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v w

/-- **[RG.5] Region condition** on the collinear vertex set `A`. The clause `attach_not_cut`
(decision Q-D3, 2026-12-02) says that no quark or antiquark `A`–`H` propagator is a cut line.
Gluon `A`–`H` propagators may be cut (decision of the project lead, 2026-12-06, B29 option (a);
old clause: no `A`–`H` propagator is a cut line): a cut collinear gluon attaching to `H` belongs to
the PDF's Wilson-line emission and gets the K-gluon approximation across the cut ([RG.11.d8]). It is not stated as a
side equality, because the target blob is one vertex straddling the cut, so its side carries no
information; `IsCut` already excludes lines ending on the target. Photon vertices ([G.9a]: the
current and its counterterm, decision of the project lead, 2026-12-03, B16) are never in `A`.
The clauses `target_one_quark`, `target_no_ghost` (decision of the project lead, 2026-12-07,
B32 (g); Collins Sec. 5.8 after (5.82): extra collinear lines into `H` are power suppressed except
scalar-polarized gluons) say that on each side of the cut the target has at most one quark-like
leg and no ghost leg; gluon legs are unrestricted. Graphs failing them have no region and stay in
the remainder (H4/H5).

Old → new (B65 (c), lead 2026-12-14): the previous clauses are augmented by
`no_target_selfEnergy` [RG.5a], placing target-leg self-energies in `A`.

Old → new (B107 (A), project lead 2026-12-23): the previous clauses are augmented by `H_photon`
[RG.5b]: every connected piece of `H` on one side of the cut contains a photon vertex. At `k = 2`
this removes 32 region terms (`NOTES/blockers/B107.md` §5); their graphs stay in the remainder. -/
structure IsRegion (A : Finset (Fin Γ.g.nV)) : Prop where
  target_mem : ∀ v, Γ.g.kind v = .target → v ∈ A
  current_not_mem : ∀ v f, (Γ.g.kind v).photonFlavor = some f → v ∉ A
  A_connected : Γ.g.InducedConnected A
  H_connected : Γ.g.InducedConnected Aᶜ
  attach_nonempty : ∀ s, (Γ.attachments A s).Nonempty
  attach_parton : ∀ s, ∀ h ∈ Γ.attachments A s, isParton (Γ.g.field h)
  attach_one_quark : ∀ s, ∀ h ∈ Γ.attachments A s, ∀ h' ∈ Γ.attachments A s,
    isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → h = h'
  attach_not_cut : ∀ s, ∀ h ∈ Γ.attachments A s, isQuarkLike (Γ.g.field h) → ¬ Γ.IsCut h
  target_one_quark : ∀ s, ∀ h ∈ Γ.targetLegs s, ∀ h' ∈ Γ.targetLegs s,
    isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → h = h'
  target_no_ghost : ∀ s, ∀ h ∈ Γ.targetLegs s, ¬ isGhostLike (Γ.g.field h)
  no_target_selfEnergy : Γ.NoTargetSelfEnergy A
  H_photon : Γ.HardPhoton A

end CutGraph

/-- **[RG.6] Region** of a cut graph: a collinear vertex set satisfying the region condition. -/
def Region {nf : ℕ} (Γ : CutGraph nf) : Type := {A : Finset (Fin Γ.g.nV) // Γ.IsRegion A}

namespace Region

variable {Γ : CutGraph nf}

/-- **[RG.7]** The collinear subgraph `A(R)`. -/
def A (R : Region Γ) : Finset (Fin Γ.g.nV) := R.1

/-- **[RG.8] Region order:** `R ≤ R'` iff `A(R') ⊆ A(R)`. -/
instance : PartialOrder (Region Γ) :=
  PartialOrder.lift (fun R => OrderDual.toDual R.1) fun _ _ h => Subtype.ext h

/-- **[RG.9]** Unfolding the region order. -/
theorem le_iff (R R' : Region Γ) : R ≤ R' ↔ R'.A ⊆ R.A := Iff.rfl

/-- **[RG.10]** Finitely many regions. -/
noncomputable instance : Fintype (Region Γ) := by unfold Region; exact Fintype.ofFinite _

end Region

end DISFact
