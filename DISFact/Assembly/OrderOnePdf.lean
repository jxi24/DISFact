import DISFact.Assembly.OrderOneClassify
import DISFact.Renorm.Hypotheses

/-! # PDF side of the order-one classification

The order-one bare PDF graph sum for a quark or antiquark regroups into the two labelling
classes of the one-emission Wilson representatives [P4.h8.d2]. -/

namespace DISFact

open Filter Set Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.h8.s2.z] (TODO) Order-one PDF graphs outside the one-emission classes.** An
order-one PDF graph for a quark or antiquark that is no relabelling of a one-emission Wilson
representative [P4.h8.d2] has value `0` for small nonzero `ε`. Remaining work: such a graph is
a target-only insertion (a `qqg` vertex between the target and an operator, its gluon on the
target), whose value vanishes by lightlikeness (B76 note). -/
theorem pdfGraphValue_one_eq_zero_of_not_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1)
    (hn : ∀ left, Γ ∉ CtGraphs.labellings (orderOneWilsonGraph f left anti)) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ), pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε = 0 := by
  sorry

/-- **[P4.h8.s2.m10] (TODO)** For a quark or antiquark, the order-one bare PDF graph sum is the
sum over the two one-emission Wilson labelling classes, for small nonzero `ε`. Remaining work:
the regrouping below elaborates but the kernel hits deep recursion (or `whnf` times out), see
NOTES/blockers/P4.md, Resume; the same pattern works for [P4.h8.s1]. -/
theorem sum_pdfGraphs_one_eq_wilson (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (x : Ioo (0 : ℝ) 1) (μr : ℝ)
    (f : Fin th.nf) (anti : Bool) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      ∑ Γ ∈ pdfGraphs th.nf (orderOneParton f anti) 1,
          pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε =
        ∑ left : Bool, ∑ Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f left anti),
          pdfGraphValue th D ren.ct T (orderOneParton f anti) Γ x μr ε := by
  sorry

end DISFact
