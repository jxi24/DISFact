import DISFact.Graphs.GraphExprExamples

namespace DISFact.GE

/-- **[GE.E33ab.h1]** The canonical tree already lists its target legs left first. -/
theorem targetFactorEdges_pdfTree {nf : ℕ} (b : Parton nf) (t : Term (pdfTree b)) :
    targetFactorEdges t 0 = [0, 1] := by
  unfold targetFactorEdges
  split <;> rfl

end DISFact.GE
