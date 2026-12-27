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
momenta. B102 selects the Wilson coordinate for the hard integration. -/
theorem realCubic_hardShape :
    hardShape realCubicRoute = .one ⟨1, by decide⟩ ![1,-1] := by
  have dirs : hardDirs realCubicRoute = [![1,-1]] := by
    change [Pi.single (0 : Fin 2) (1 : ℤ) - Pi.single 1 1] = [![1,-1]]
    apply congrArg (fun c : Fin 2 → ℤ => [c])
    funext i
    fin_cases i <;> rfl
  unfold hardShape
  rw [dirs]
  rfl

/-- **[G.38]** The target search chooses the incoming leg and pins the
physical coordinate. The selected point enforces the parton momentum. -/
theorem realCubic_externalPoint (q : LC) :
    ∃ L, externalPoint realCubicRoute q = some (0, 1, L) ∧
      lineMomentum realCubicRoute q 0 L = momentum 1 := by
  refine ⟨pinExternal realCubicRoute q (momentum 1) 0 ⟨0, by decide⟩ (fun _ => ⟨0, 0, 0⟩), ?_, ?_⟩
  · rfl
  · exact lineMomentum_pinExternal _ _ _ _ _ _ (by decide)

end DISFact.GluonPDF
