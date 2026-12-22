import DISFact.Assembly.UVCancelAntiVertexLeftChain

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

/-- **[R.15a.3.p3.q2]** [R.15a.3.p2m.h8] `routingOfDualFields` is `routingOfFieldMap` at the dual
field map. -/
theorem routingOfDualFields_eq (Γ : CutGraph nf)
    (R : GE.MomentumRouting ⟨{ Γ.g with field := fun h => (Γ.g.field h).dual }, Γ.side⟩) :
    routingOfDualFields Γ R = routingOfFieldMap Γ _ R := rfl

end CtGraphs

namespace GE
open CtGraphs

/-- **[R.15a.3.p3.q2]** [R.15a.3.p3.h5zz34] for both flavours: the loop-`1` coefficient vanishes on
the lines `0, 3, 1, 10, 7, 11` of `vertexLeftQ a f` (transport by `routingOfFieldMap`). -/
theorem vertexLeftQ_loopCoeff_one_eq_zero {th : QCDTheory} (a : Bool) (f : Fin th.nf)
    (R : MomentumRouting (vertexLeftQ a f))
    (hc0 : R.coord ⟨0, by simp [FGraph.loops]⟩ = 1)
    (h : Fin 12) (hh : h ∈ ({0, 3, 1, 10, 7, 11} : Finset (Fin 12))) :
    R.loopCoeff h ⟨1, by simp [FGraph.loops]⟩ = 0 :=
  vertexLeft_loopCoeff_one_eq_zero f (routingOfFieldMap (vertexLeft f) _ R) hc0 h hh

/-- **[R.15a.3.p3.q2]** [R.15a.3.p3.h5p] for both flavours: the quark attachments of the regions
`{0}` and `{0, 3}` of `vertexLeftQ a f` (a field-reading fact, proved uniformly in `a`). -/
theorem vertexLeftQ_quarkAttach {th : QCDTheory} (a : Bool) (f : Fin th.nf) :
    quarkAttach (vertexLeftQ a f) {0} true = {0} ∧
      quarkAttach (vertexLeftQ a f) {0, 3} true = {2} := by
  refine ⟨?_, ?_⟩ <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, Finset.mem_filter, CutGraph.attachments, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert] <;>
    cases a <;> simp [CutGraph.isQuarkLike, FieldKind.dual]

end GE
end DISFact
