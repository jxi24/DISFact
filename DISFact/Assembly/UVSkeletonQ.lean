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

/-- **[R.15a.3.p3.h4z10] Inflow loops of target plus vertex on `vertexLeftQ a f`** (both flavours): for any routing, the
inflow loops [RG.11.d3] of `A₁ = {0, 3}` are all loops: a loop absent from the `A₁`–`H` lines
`3`–`1`, `3`–`4` (gluon), `0`–`2` would be absent from every line, contradicting its coordinate
half-edge. -/
theorem inflowLoops_vertexLeftQ_targetVertex (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexLeftQ a f)) :
    inflowLoops R {0, 3} = Finset.univ := by
  have hA : hardAttach (vertexLeftQ a f) {0, 3} = {6, 9, 10} := by
    ext h; fin_cases h <;> simp [hardAttach]
  ext j
  simp only [inflowLoops, hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, iff_true]
  by_contra hj
  simp only [not_or, not_not] at hj
  obtain ⟨h6, h9, h10⟩ := hj
  have cv : ∀ v : Fin 5, ∑ h ∈ (vertexLeftQ a f).g.halfEdgesAt v, R.loopCoeff h j = 0 := fun v => by
    rw [← Finset.sum_apply]; exact congrFun (R.cons_loop v) j
  have c0 := cv 0
  have c1 := cv 1
  have c2 := cv 2
  have c3 := cv 3
  have c4 := cv 4
  simp only [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    at c0 c1 c2 c3 c4
  simp at c0 c1 c2 c3 c4
  have p0 : R.loopCoeff 3 j = -R.loopCoeff 0 j := congrFun (R.pair_loop 0) j
  have p1 : R.loopCoeff 10 j = -R.loopCoeff 1 j := congrFun (R.pair_loop 1) j
  have p2 : R.loopCoeff 6 j = -R.loopCoeff 2 j := congrFun (R.pair_loop 2) j
  have p4 : R.loopCoeff 9 j = -R.loopCoeff 4 j := congrFun (R.pair_loop 4) j
  have p5 : R.loopCoeff 8 j = -R.loopCoeff 5 j := congrFun (R.pair_loop 5) j
  have p7 : R.loopCoeff 11 j = -R.loopCoeff 7 j := congrFun (R.pair_loop 7) j
  have hz : ∀ h, R.loopCoeff h j = 0 := by
    intro h; fin_cases h <;> simp <;> omega
  have hc := congrFun (R.coord_loop j) j
  rw [hz, Pi.single_eq_same] at hc
  exact zero_ne_one hc

end CtGraphs

end DISFact
