import DISFact.Graphs.MultiChainD
import DISFact.Graphs.TargetGluonD
import DISFact.Regions.Examples

/-!
# Checks of the several-chain `d`-dimensional evaluator (B60 (a), Q-B60-4q (b))

* [GE.15.mc7]–[GE.15.mc9]: cat's ears (`k = 0`, four target quark legs) is outside the
  single-chain scope [GE.E24] and inside [GE.E24n], with two chains of one photon vertex each, so
  [GE.E24t] sums the photon index over four dimensions.
* [GE.15.mc10]–[GE.15.mc12]: a `k = 1` graph with target legs `q q̄ q q̄ g` and two chains, the
  second carrying only the `qqg` vertex, whose gluon ends at the target.
-/

namespace DISFact

namespace GE

variable {nf : ℕ}

/-- **[GE.15.mc7]** Cat's ears is outside the single-chain scope [GE.E24] (four quark legs). -/
theorem openChain_catEars (f : Fin nf) (k : Kin nf) (R : MomentumRouting (catEars f)) :
    openChain (Term.base k R) = none := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
    List.finRange_succ, List.find?, List.filter, FieldKind.dual]

/-- **[GE.15.mc8]** Cat's ears is in the scope of [GE.E24n]: one chain per current vertex, from a
target quark leg through the current back to the target. -/
theorem openChains_catEars (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (catEars f)) :
    openChains (Term.base k R) = some [[0, 4], [2, 6]] := by
  simp (config := {decide := true}) [openChains, Term.base, hList, walkQuark, nextQuark,
    findField, innerGluonReps, gluonReps, List.finRange_succ, List.find?, List.filter, hk,
    (tgGluonGraph_beq f).1, (tgGluonGraph_beq f).2.1, (tgGluonGraph_beq f).2.2.1,
    (tgGluonGraph_beq f).2.2.2.1, (tgGluonGraph_beq f).2.2.2.2.1, (tgGluonGraph_beq f).2.2.2.2.2,
    FieldKind.dual]

/-- **[GE.15.mc9]** Each chain of cat's ears has one photon vertex: the photon joins the two
chains, so [GE.E24t] takes the four-dimensional sum over its index (Q-B60-4q (b)). -/
theorem photonCount_catEars (f : Fin nf) :
    photonCount (Γ := catEars f) [0, 4] = 1 ∧ photonCount (Γ := catEars f) [2, 6] = 1 := by
  simp (config := {decide := true}) [photonCount, List.filter]

/-- **[GE.15.mc10] A `k = 1` two-chain graph** for quark flavour `f` (B60). Vertices: `0` target,
`1` current (left), `2` current (right), `3` `qqg` (right). Chain 1: target → `1` (quark `0 → 4`),
the cut quark `5 → 6` from `1` to `2`, and `2` → target (`7 → 1`). Chain 2: target → `3` (quark
`2 → 9`) and `3` → target (`10 → 3`). The gluon `8`–`11` runs from the target to the `qqg`
vertex. Target legs `q q̄ q q̄ g`. -/
abbrev twoChainGraph (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 12
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 0, 3, 3, 3]
      kind := ![.target, .current f, .current f, .qqg f]
      pair := ![4, 7, 9, 10, 0, 6, 5, 1, 11, 2, 3, 8]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .quark f, .antiquark f, .antiquark f, .quark f,
        .antiquark f, .quark f, .gluon, .antiquark f, .quark f, .gluon] }
  side := ![true, true, false, false]

/-- **[GE.15.mc11]** The two-chain graph [GE.15.mc10] is outside [GE.E24] and inside [GE.E24n]. -/
theorem openChains_twoChainGraph (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (twoChainGraph f)) :
    openChain (Term.base k R) = none ∧
      openChains (Term.base k R) = some [[0, 5, 7], [2, 10]] := by
  constructor <;>
  simp (config := {decide := true}) [openChain, openChains, Term.base, hList, walkQuark,
    nextQuark, findField, innerGluonReps, gluonReps, List.finRange_succ, List.find?, List.filter,
    hk, (tgGluonGraph_beq f).1, (tgGluonGraph_beq f).2.1, (tgGluonGraph_beq f).2.2.1,
    (tgGluonGraph_beq f).2.2.2.1, (tgGluonGraph_beq f).2.2.2.2.1, (tgGluonGraph_beq f).2.2.2.2.2,
    FieldKind.dual]

/-- **[GE.15.mc12]** Both photon vertices of [GE.15.mc10] are on the first chain: [GE.E24t]
contracts the photon label inside that chain in `d` dimensions. -/
theorem photonCount_twoChainGraph (f : Fin nf) :
    photonCount (Γ := twoChainGraph f) [0, 5, 7] = 2 ∧
      photonCount (Γ := twoChainGraph f) [2, 10] = 0 := by
  simp (config := {decide := true}) [photonCount, List.filter]

end GE

end DISFact
