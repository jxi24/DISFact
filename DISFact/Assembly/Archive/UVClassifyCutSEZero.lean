-- superseded by #211, not built
import DISFact.Assembly.UVClassify

/-!
# [R.15a.3.p3.h6p] Cut-line self-energy graphs contribute `0` (out of the build after #211)

Moved out of `UVClassify.lean` in the merge of `origin/main` after #211 (2026-12-22): since B93 (A)
the on-shell insertions evaluate to `struckEval`, not `0`, and
`evalD_disExpr_and_regions_of_onShellInsertion` asks `∀ t, struckCt t = none`, which fails on these
graphs. The statement is false under the new evaluator; kept here, not imported by `DISFact.lean`.
-/

namespace DISFact

namespace CtGraphs

open DISFact.GE

/-- **[R.15a.3.p3.h6p] The cut-line self-energy graphs contribute `0`** (B85 option (a), as
[R.15a.3.p2h.h2]): for any labelling `G.relabel σV σH` of one of the four cut-line self-energy
skeletons [R.15a.3.p3.h6a], [R.15a.3.p3.h6b], [R.15a.3.p3.h6m], [R.15a.3.p3.h6n], every term is an
on-shell insertion [GE.E27b] ([R.15a.3.p3.h6o1]–[R.15a.3.p3.h6o4], [R.15a.3.p2i.h3]), so the graph
and its region terms evaluate to `0`. -/
theorem evalD_disExpr_and_regions_cutSelfEnergy {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {f : Fin th.nf} {G : CutGraph th.nf}
    (hG : G = selfEnergyCutLeft f ∨ G = selfEnergyCutRight f ∨ G = antiSelfEnergyCutLeft f ∨
      G = antiSelfEnergyCutRight f)
    (σV : Equiv.Perm (Fin G.g.nV)) (σH : Equiv.Perm (Fin G.g.nH))
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T (G.relabel σV σH) i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T (G.relabel σV σH) i x Q μr A) ε) = 0 := by
  refine evalD_disExpr_and_regions_of_onShellInsertion ct T i x Q μr ε fun R _ => ?_
  rw [onShellInsertion_unrelabel]
  rcases hG with rfl | rfl | rfl | rfl
  · exact onShellInsertion_selfEnergyCutLeft f _
  · exact onShellInsertion_selfEnergyCutRight f _
  · exact onShellInsertion_antiSelfEnergyCutLeft f _
  · exact onShellInsertion_antiSelfEnergyCutRight f _

end CtGraphs

end DISFact
