import DISFact.Graphs.GluonPDFRouted

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

/-- **[G.38]** Route the real cubic example by the physical and Wilson
cuts respectively. The incoming target carries their sum. -/
def realCubicRoute : MomentumRouting realCubic where
  loopCoeff := ![![1,1], ![-1,-1], ![-1,-1], ![1,0], ![0,1],
                  ![0,1], ![0,-1], ![-1,0], ![0,-1], ![1,1]]
  qCoeff := fun _ => 0
  pair_loop := by decide
  pair_q := by decide
  cons_loop := by decide
  cons_q := by decide
  coord := ![3,4]
  coord_loop := by decide

/-- **[G.38]** Opposite shifts of the two cuts preserve both target
momenta. The evaluator integrates along the physical cut. -/
theorem realCubic_hardShape :
    hardShape realCubicRoute = .one ⟨0, by decide⟩ ![1,-1] := by
  apply hardShape_of_hardDirs
  · decide
  · decide

/-- **[G.38]** The target search chooses the incoming leg and pins the
physical coordinate. The selected point enforces the parton momentum. -/
theorem realCubic_externalPoint (q : LC) :
    ∃ L, externalPoint realCubicRoute q = some (0, 1, L) ∧
      lineMomentum realCubicRoute q 0 L = momentum 1 := by
  refine ⟨pinExternal realCubicRoute q (momentum 1) 0 ⟨0, by decide⟩ (fun _ => ⟨0, 0, 0⟩), ?_, ?_⟩
  · rfl
  · exact lineMomentum_pinExternal _ _ _ _ _ _ (by decide)

end DISFact.GluonPDF
