import DISFact.Graphs.GraphExpr

/-!
# Contributor tasks: graphs that vanish by colour (statements only)

Project lead review, 2026-12-07 (PR #11): among DIS graphs with `k ≤ 2`, three families vanish by
colour: a closed quark loop attached by a single gluon (`tr Tᵃ = 0`), the same with a ghost loop
(`f^{abb} = 0`), and photon–gluon mixing through a quark loop (`tr Tᵃ = 0`). The statements are
colour-factor level (`colorFactorD`, [GE.E25]); a value-level corollary for `evalD (disExpr …)`
needs the chain colour `hardColor` ([GE.E33j]) and is not stated here.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.CZ0] A vertex set joined to the rest of the graph by exactly one gluon line:** `S` does
not contain the target, and the only propagators with one end in `S` and the other outside are the
gluon line `h0`–`pair h0` (`h0` at a vertex of `S`). External legs (`pair h = h`) are not joined to
anything. -/
def OneGluonBlob (Γ : CutGraph nf) (S : Finset (Fin Γ.g.nV)) (h0 : Fin Γ.g.nH) : Prop :=
  (∀ v ∈ S, Γ.g.kind v ≠ .target) ∧
  Γ.g.vtx h0 ∈ S ∧ Γ.g.vtx (Γ.g.pair h0) ∉ S ∧ Γ.g.field h0 = .gluon ∧
  ∀ h, Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∉ S → h = h0

/-- **[GE.CZ1] (TODO) A blob joined by one gluon has vanishing colour factor** (covers the closed
quark-loop tadpole, `tr Tᵃ = 0`, and photon–gluon mixing through a quark loop, where `S`
contains a current vertex): if `S` consists of quark–gluon, three- and four-gluon and current
vertices only ([G.6]) and is joined to the rest by exactly one gluon line, then the colour factor
[GE.E25], summed over all index assignments, is `0`. Proof idea: the colour sum over the labels
inside `S` is an `SU(3)`-invariant vector in the adjoint representation, hence `0`
(colour invariance of the vertices: [N.K11]). -/
theorem colorFactorD_sum_eq_zero_of_oneGluonBlob (t : Term Γ) (S : Finset (Fin Γ.g.nV))
    (h0 : Fin Γ.g.nH) (hS : OneGluonBlob Γ S h0)
    (hkind : ∀ v ∈ S, (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .ggg ∨ Γ.g.kind v = .gggg ∨
      ∃ f, Γ.g.kind v = .current f) :
    ∑ σ : Assign Γ, colorFactorD t σ = 0 := by
  sorry

/-- **[GE.CZ2] (TODO) A ghost tadpole has vanishing colour factor** (`f^{abb} = 0`): a ghost
vertex `v` whose ghost and antighost legs are joined to each other (a closed ghost loop at one
vertex) has colour factor `0`, summed over all index assignments. (The ghost propagator carries no
`δ` in [GE.E25]; the claim holds either way, since `Σ_{b,c} f^{abc} = 0` as well.) -/
theorem colorFactorD_sum_eq_zero_of_ghostTadpole (t : Term Γ) (v : Fin Γ.g.nV)
    (hv : Γ.g.kind v = .ghost)
    (hloop : ∀ h, Γ.g.vtx h = v → Γ.g.field h ≠ .gluon →
      Γ.g.pair h ≠ h ∧ Γ.g.vtx (Γ.g.pair h) = v) :
    ∑ σ : Assign Γ, colorFactorD t σ = 0 := by
  sorry

end GE

end DISFact
