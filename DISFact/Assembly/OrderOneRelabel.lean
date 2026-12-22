import DISFact.Assembly.OrderOneTargetOnlyClass
import DISFact.Assembly.CtHandbagRelabelRegion
import DISFact.Graphs.GraphValues

/-! # Relabelling invariance at order one

The dim-reg values of the order-one representatives do not depend on the labelling: projected
region terms (DIS side) and PDF graph values. Used by the matching of the target-only classes
[P4.h8.s4] and by the Ward matching of the cut-adjacent classes [P4.h8.s3]. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs

variable {th : QCDTheory}

/-- **[P4.h8.r1] (TODO) Relabelling invariance of the order-one projected DIS terms.** For a
cut-adjacent [P4.h8.d1] or target-only [P4.h8.d5] representative with region `A`, `T_{σV A}` of a
relabelled graph has the dim-reg value of `T_A` of the representative. True because the labels enter
only through the weight `1/(nV! nH!)` and the choice of the two loop coordinates: at fixed `η` the
two routings differ by a unimodular change of the loop momenta, the on-shell map [GE.E14m] depends
only on the total cut momentum, and the three target legs have distinct ordering keys [GE.E11].
One-loop model: [P4.h7.h73]. -/
theorem evalD_orderOne_relabel (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) {Γ₀ : CutGraph th.nf}
    (h₀ : (∃ left anti, Γ₀ = orderOneAdjacentGraph f left anti) ∨
      ∃ left anti, Γ₀ = targetOnlyDIS f left anti)
    {A : Finset (Fin Γ₀.g.nV)} (hA : Γ₀.IsRegion A)
    (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)) (i : StructFn) {x Q : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : Q ≠ 0) (μ : ℝ) (ε : ℂ) :
    evalD D (Finsupp.linearCombination ℂ
        (approxTerm (Γ := Γ₀.relabel σV σH) (A.map σV.toEmbedding))
        (disExpr th ct T (Γ₀.relabel σV σH) i x Q μ)) ε =
      evalD D (Finsupp.linearCombination ℂ (approxTerm A) (disExpr th ct T Γ₀ i x Q μ)) ε := by
  sorry

/-- **[P4.h8.r2] (TODO) Relabelling invariance of the order-one PDF values.** For a one-emission
Wilson [P4.h8.d2] or target-only [P4.h8.d6] representative, every relabelling has the value of the
representative. True for the same reason as [P4.h8.r1]; the pinned loop is the one of the cut Wilson
line in every labelling, and the two eikonal slots of the emission are ordered by quark flow
([P4.h8.h8]). -/
theorem pdfGraphValue_orderOne_relabel (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (anti : Bool)
    {Γ₀ : CutGraph th.nf}
    (h₀ : (∃ left, Γ₀ = orderOneWilsonGraph f left anti) ∨ ∃ left, Γ₀ = targetOnlyPDF f left anti)
    (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH))
    (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f)
        (Γ₀.relabel σV σH) x μ ε =
      pdfGraphValue th D ct T (if anti then Parton.antiquark f else Parton.quark f) Γ₀ x μ ε := by
  sorry

end DISFact
