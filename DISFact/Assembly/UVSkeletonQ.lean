import DISFact.Assembly.UVSkeleton
import DISFact.Graphs.GraphExpr

/-!
# [R.15a.3.p3] Route (Q): the vertex skeletons parametrised by the field flavour (B62)

Decided by lead 2026-12-22 (route (Q), B62 "Other vertex skeletons: design"): the `vertexLeft`
stack is restated over `vertexLeftQ a f` (`a = false`: `vertexLeft f`, `a = true`:
`antiVertexLeft f`, both by `rfl`), the `vertexRight` stack is one mirror copy over `vertexRightQ`.
Facts read only from `vtx`, `pair`, `side` transport along any field map (`routingOfFieldMap`).
-/

namespace DISFact

variable {nf : ℕ}

namespace CtGraphs

/-- **[R.15a.3.p3.q1] The quark/antiquark family of `vertexLeft`:** the fields of
[R.15a.3.p3.h4r] `vertexLeft f`, dualised when `a = true` (same vertices, pairing and sides). -/
abbrev vertexLeftQ (a : Bool) (f : Fin nf) : CutGraph nf :=
  ⟨{ (vertexLeft f).g with
      field := fun h => cond a ((vertexLeft f).g.field h).dual ((vertexLeft f).g.field h) },
    (vertexLeft f).side⟩

/-- **[R.15a.3.p3.q1] The quark/antiquark family of `vertexRight`:** the fields of
[R.15a.3.p3.h4v] `vertexRight f`, dualised when `a = true`. -/
abbrev vertexRightQ (a : Bool) (f : Fin nf) : CutGraph nf :=
  ⟨{ (vertexRight f).g with
      field := fun h => cond a ((vertexRight f).g.field h).dual ((vertexRight f).g.field h) },
    (vertexRight f).side⟩

/-- **[R.15a.3.p3.q1]** `vertexLeftQ false f` is `vertexLeft f`. -/
theorem vertexLeftQ_false (f : Fin nf) : vertexLeftQ false f = vertexLeft f := rfl

/-- **[R.15a.3.p3.q1]** `vertexLeftQ true f` is [R.15a.3.p3.h4z1] `antiVertexLeft f`. -/
theorem vertexLeftQ_true (f : Fin nf) : vertexLeftQ true f = antiVertexLeft f := rfl

/-- **[R.15a.3.p3.q1]** `vertexRightQ false f` is `vertexRight f`. -/
theorem vertexRightQ_false (f : Fin nf) : vertexRightQ false f = vertexRight f := rfl

/-- **[R.15a.3.p3.q1]** `vertexRightQ true f` is [R.15a.3.p3.h4z3] `antiVertexRight f`. -/
theorem vertexRightQ_true (f : Fin nf) : vertexRightQ true f = antiVertexRight f := rfl

/-- **[R.15a.3.p3.q2] Routing transport along a field map** (generalises [R.15a.3.p2m.h8]): a
routing of `Γ` with its fields replaced by any `φ` is a routing of `Γ` with the same coefficients
([GE.6] only reads the vertex, pairing and side data). -/
def routingOfFieldMap (Γ : CutGraph nf) (φ : Fin Γ.g.nH → FieldKind nf)
    (R : GE.MomentumRouting ⟨{ Γ.g with field := φ }, Γ.side⟩) : GE.MomentumRouting Γ where
  loopCoeff := R.loopCoeff
  qCoeff := R.qCoeff
  pair_loop := R.pair_loop
  pair_q := R.pair_q
  cons_loop := R.cons_loop
  cons_q := R.cons_q
  coord := R.coord
  coord_loop := R.coord_loop

end CtGraphs

end DISFact
