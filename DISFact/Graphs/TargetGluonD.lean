import DISFact.Graphs.GraphExpr

/-!
# Target gluon legs in the `d`-dimensional evaluator (B60 option (a))

The project lead decided on 2026-12-08 (B60 option (a)) to extend [GE.15] so that the
`d`-dimensional value covers the same graphs as the four-dimensional [GE.14]. This file has the
lemmas and checks for that extension:
* [GE.15.tg1]: the new chain matrix [GE.E24l] is [GE.E24e] when the target has no gluon leg, so
  the value of every term that was in scope before is unchanged;
* [GE.15.tg2]–[GE.15.tg4]: a `k = 1` target-gluon graph (target legs `q`, `q̄`, `g`) is now in the
  scope of [GE.E24], with its gluon line handled by [GE.E24m].
The definitions live in `GraphExpr.lean` (they precede [GE.E26] there).
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.15.tg1]** Without gluon legs at the target, the chain matrix [GE.E24l] is the chain
matrix [GE.E24e] (for every choice of target Lorentz labels). -/
theorem chainMatTD_of_tgtGluonReps_nil (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4)
    (h : tgtGluonReps (Γ := Γ) = []) :
    chainMatTD t H η d pm hs μT = chainMatD t H η d pm hs := by
  have hi : innerGluonReps (Γ := Γ) = gluonReps (Γ := Γ) := by
    unfold innerGluonReps
    rw [List.filter_eq_self]
    intro a ha
    unfold tgtGluonReps at h
    rw [List.filter_eq_nil_iff] at h
    simpa using h a ha
  simp [chainMatTD, chainMatD, hi, h]

/-- **[GE.15.tg0] A `k = 1` target-gluon graph** for quark flavour `f` (B60). Vertices: `0`
target, `1` current (left of the cut), `2` current (right), `3` `qqg` (right). Lines: target–`1`
(quark `0 → 3`), `1`–`2` (the cut quark `4 → 5`), `2`–`3` (quark `6 → 7`), `3`–target (quark
`9 → 1`) and the target gluon `2`–`8` from the target to the `qqg` vertex. -/
abbrev tgGluonGraph (f : Fin nf) : CutGraph nf where
  g :=
    { nV := 4
      nH := 10
      vtx := ![0, 0, 0, 1, 1, 2, 2, 3, 3, 3]
      kind := ![.target, .current f, .current f, .qqg f]
      pair := ![3, 9, 8, 0, 5, 4, 7, 6, 2, 1]
      pair_invol := by decide
      field := ![.quark f, .antiquark f, .gluon, .antiquark f, .quark f, .antiquark f, .quark f,
        .antiquark f, .gluon, .quark f] }
  side := ![true, true, false, false]

/-- **[GE.15.tg2]** The target-gluon graph [GE.15.tg0] is in the scope of [GE.E24]: its open
quark chain runs from the target's quark leg through both currents and the `qqg` vertex back to
the target. -/
theorem openChain_tgGluonGraph (f : Fin nf) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting (tgGluonGraph f)) :
    openChain (Term.base k R) = some [0, 4, 6, 9] := by
  simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark, findField,
    List.finRange_succ, List.find?, List.filter, hk, FieldKind.dual]

/-- **[GE.15.tg5]** Boolean equality tests of [GE.15.tg0]'s field and vertex kinds. -/
theorem tgGluonGraph_beq (f : Fin nf) :
    (FieldKind.antiquark f == (FieldKind.gluon : FieldKind nf)) = false ∧
    (FieldKind.quark f == (FieldKind.gluon : FieldKind nf)) = false ∧
    ((FieldKind.gluon : FieldKind nf) == FieldKind.gluon) = true ∧
    ((VertexKind.target : VertexKind nf) == VertexKind.target) = true ∧
    (VertexKind.current f == (VertexKind.target : VertexKind nf)) = false ∧
    (VertexKind.qqg f == (VertexKind.target : VertexKind nf)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[GE.15.tg3]** The target gluon line of [GE.15.tg0] is its only gluon line at the target. -/
theorem tgtGluonReps_tgGluonGraph (f : Fin nf) :
    tgtGluonReps (Γ := tgGluonGraph f) = [2] := by
  simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ, List.filter, (tgGluonGraph_beq f).1, (tgGluonGraph_beq f).2.1,
    (tgGluonGraph_beq f).2.2.1, (tgGluonGraph_beq f).2.2.2.1, (tgGluonGraph_beq f).2.2.2.2.1,
    (tgGluonGraph_beq f).2.2.2.2.2]

/-- **[GE.15.tg4]** The target-gluon graph [GE.15.tg0] has no inner gluon line: its chain matrix
[GE.E24l] is a single flat line (no sum over gluon numerator terms). -/
theorem innerGluonReps_tgGluonGraph (f : Fin nf) :
    innerGluonReps (Γ := tgGluonGraph f) = [] := by
  simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ, List.filter, (tgGluonGraph_beq f).1, (tgGluonGraph_beq f).2.1,
    (tgGluonGraph_beq f).2.2.1, (tgGluonGraph_beq f).2.2.2.1, (tgGluonGraph_beq f).2.2.2.2.1,
    (tgGluonGraph_beq f).2.2.2.2.2]

end GE

end DISFact
