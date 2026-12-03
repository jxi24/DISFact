import DISFact.Regions.Examples
import DISFact.Graphs.GraphExpr

/-!
# Chapter 3 — Examples: the canonical routing of the example cut graphs

The computable spanning-tree routing [GE.7p] passes its checks on the handbag
and on the one-loop real-emission graph, so `GE.routing` is the canonical routing there and
`GE.disExpr` is a single explicit term.
-/

namespace DISFact

namespace GE

/-- **[GE.21]** The handbag has a canonical momentum routing. -/
theorem canonicalRouting_handbag_isSome : (canonicalRouting (handbag (0 : Fin 1))).isSome = true := by
  decide

/-- **[GE.22]** The one-loop real-emission graph has a canonical momentum routing. -/
theorem canonicalRouting_realEmission_isSome :
    (canonicalRouting (realEmission (0 : Fin 1))).isSome = true := by
  decide

/-- **[GE.23]** In the canonical routing of the real-emission graph, `q` avoids the collinear
region `A = {target, both quark–gluon vertices}` ([RG.ex2c]; interface Q-I6). -/
theorem canonicalRouting_realEmission_qAvoids :
    ∀ R ∈ canonicalRouting (realEmission (0 : Fin 1)), R.QAvoids ({0, 3, 4} : Finset (Fin 5)) := by
  decide

end GE

end DISFact
