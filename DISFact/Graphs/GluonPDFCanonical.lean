import DISFact.Graphs.GluonPDFRouting

namespace DISFact.GluonPDF

open _root_.DISFact.GE

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- **[G.38]** The canonical tree leaves the second target leg and
the Wilson line as chords. The only target-preserving shift is along
the Wilson coordinate, which the hard integration excludes. -/
theorem realCubic_canonical :
    ∃ R, routing realCubic = some R ∧ R.coord = ![1,4] ∧
      hardDirs R = [![0,1]] ∧ hardShape R = .other := by
  have wire : Canon.hasCutWilson realCubic = true := by decide
  unfold routing
  rw [ite_eq_left wire]
  let route := (canonicalRouting realCubic).map MomentumRouting.orientWilson
  let coords : Fin realCubic.g.loops → Fin realCubic.g.nH := ![1,4]
  let dirs : List (Fin realCubic.g.loops → ℤ) := [![0,1]]
  have data : route.map (fun R => (R.coord, hardDirs R)) = some (coords, dirs) := by
    unfold route coords dirs
    decide
  change ∃ R, route = some R ∧ R.coord = ![1,4] ∧ hardDirs R = [![0,1]] ∧ hardShape R = .other
  cases hr : route with
  | none => rw [hr] at data; contradiction
  | some R =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at data
    refine ⟨R, rfl, data.1, data.2, ?_⟩
    unfold hardShape
    rw [data.2]
    unfold dirs
    simp only [eikCoord, data.1]
    rfl

end DISFact.GluonPDF
