import DISFact.Assembly.GraphRemainder

/-!
# Chapter 8: the assumptions of the one-loop theorem can hold together ([P5.V.1])

[P5.S.5] proves one-loop factorization from H1–H3 and one power-counting assumption per forward
graph ([P5.S.d2]). [P5.V.1] states that a nontrivial target satisfies all of them at once. It is the
first step towards [P5.V] (`DISFact/Main.lean`), which asks the same with H4 and H5.

It is a proposition here, not a theorem: it is not proved. The theorem
`oneLoop_graphRemainder_hypotheses_nonvacuous` is added with its proof.

The proof must not use [P5.S.4] or [P5.S.5], and must not assume H1: otherwise it would be circular.
Plan and task list: `NOTES/plan-nonvacuity.md`.
-/

namespace DISFact

/-- **[P5.V.1] Statement, not proved: the assumptions of [P5.S.5] are jointly satisfiable, by a nontrivial target**
(decision of the project lead, 2026-12-29). For every theory in Feynman gauge there is one valid
MS-bar scheme (H2) such that, for every flavor `f` with nonzero charge, one target obeys H3, H1
finiteness through `K = 2` and `GraphRemainderSuppressed` [P5.S.d2] at once; its tree-level
flavor-`f` quark density and its `g_s⁰` structure function are nonzero.

This says nothing about H4 and H5: that is [P5.V], which implies this statement by [P5.S.3]. -/
def OneLoopGraphRemainderNonvacuous : Prop :=
  ∀ th : QCDTheory, th.gaugeParam = 1 →
    ∃ ren : MSbarScheme th radialDimReg, ren.Valid ∧ -- H2
    ∀ f : Fin th.nf, th.charge f ≠ 0 →
    ∃ T : TargetSubgraph th.nf, T.CollinearScaling ∧ -- H3
      ren.FiniteFor T 2 ∧ -- H1 finiteness through one loop
      GraphRemainderSuppressed ren T 2 ∧ -- power counting per forward graph
      (∃ k, T.treeQuarkDensity f k ≠ 0) ∧ -- nontrivial target
      ∃ (i : StructFn) (x Q μr : ℝ), 0 < x ∧ x < 1 ∧ 0 < Q ∧ 0 < μr ∧
        F ren T 0 i x Q μr ≠ 0 -- nontrivial conclusion

end DISFact
