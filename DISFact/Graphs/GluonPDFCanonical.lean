import DISFact.Graphs.GluonPDFRouting

namespace DISFact.GluonPDF

open _root_.DISFact.GE

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- **[G.38]** The canonical tree leaves the second target leg and
the Wilson line as chords. The only target-preserving shift is along
the Wilson coordinate, selected by the B102 hard integration. -/
theorem realCubic_canonical :
    ∃ R, routing realCubic = some R ∧ R.coord = ![1,4] ∧
      hardDirs R = [![0,1]] ∧ hardShape R = .one ⟨1, by decide⟩ ![0,1] := by
  have wire : Canon.hasCutWilson realCubic = true := by decide
  unfold routing
  rw [ite_eq_left wire]
  let route := (canonicalRouting realCubic).map MomentumRouting.orientWilson
  let coords : Fin realCubic.g.loops → Fin realCubic.g.nH := ![1,4]
  let dirs : List (Fin realCubic.g.loops → ℤ) := [![0,1]]
  have data : route.map (fun R => (R.coord, hardDirs R, tgtCarriesLoop R)) = some (coords, dirs, true) := by
    unfold route coords dirs
    decide
  change ∃ R, route = some R ∧ R.coord = ![1,4] ∧ hardDirs R = [![0,1]] ∧ hardShape R = .one ⟨1, by decide⟩ ![0,1]
  cases hr : route with
  | none => rw [hr] at data; contradiction
  | some R =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at data
    refine ⟨R, rfl, data.1, data.2.1, ?_⟩
    unfold hardShape
    rw [data.2.1]
    unfold dirs
    simp only [eikCoord, data.1, data.2.2]
    rfl

end DISFact.GluonPDF
