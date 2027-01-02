import DISFact.Graphs.FusionIncidence
import DISFact.Graphs.FusionFixtures

/-!
# [GE.E32f1] Wilson cancellation for the three representative paths

A Wilson end uses the spin label on its own target leg. The internal
fermion vertices can use only the other leg. With two Wilson ends the
fermion path has a single propagator and no internal vertex.
-/

namespace DISFact.GE

/-- **[GE.E32f1]** The operator path always contains the cut spectator. -/
private def repPath (l r : Bool) : List (Fin (pdfPairGraph l r).g.nH) :=
  (if r then [] else [6]) ++ [4] ++ (if l then [] else [2])

/-- **[GE.E32f1]** The target and operator selectors on the three
graphs with at least one Wilson attachment. -/
private theorem repWilson_select (l r : Bool) (hw : (l || r) = true) :
    fusionTarget (pdfPairGraph l r) = some 0 ∧
      pdfWilsonPath (pdfPairGraph l r) (.quark 0) = some (repPath l r) := by
  cases l <;> cases r
  · contradiction
  · decide
  · decide
  · decide

/-- **[GE.E32f1]** The two covariant D1 slot equalities kill all
three Wilson numerators, at arbitrary routing and split momenta. -/
theorem pdfPairGraph_wilson_zero_of_D1 (l r : Bool) (hw : (l || r) = true)
    (t : Term (pdfPairGraph l r)) (H : HardSplit (pdfPairGraph l r))
    (η : ℝ) (d : ℂ) {ξ : ℝ} (pdf : t.kin.pdf = some (.quark 0, ξ))
    (bare : t.pairProj = []) (d1 : WilsonPairD1 t.kin.T) :
    pdfWilsonPre t H η d = some 0 := by
  have he : targetFactorEdges t 0 = [0, 1] := by
    apply targetFactorEdges_opposite
    · apply List.Perm.of_eq
      cases l <;> cases r <;> decide
    · rfl
    · rfl
  obtain ⟨target, walk⟩ := repWilson_select l r hw
  refine pdfWilsonPre_zero_of_incidence t H η d (s := 1) pdf rfl bare target walk ?_
    (if l then 0 else 1) ?_ ?_ rfl ?_ ?_ d1
  · rw [he]; rfl
  · cases l <;> rfl
  · cases l <;> rfl
  · cases l <;> cases r <;> first | contradiction | rfl
  · cases l <;> cases r <;> first | contradiction | decide

end DISFact.GE
