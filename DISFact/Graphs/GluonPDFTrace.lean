import DISFact.Graphs.GluonPDFSpin
import DISFact.Graphs.CDR

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

/-- **[G.38]** Scalar metric trace from the production dimensionally
continued rules, with the auxiliary Dirac identity normalized to one. -/
noncomputable def metricTrace (D : ℂ) : ℂ :=
  let R := DiracModelD.rules D
  R.tr (R.contract (R.g.compr₂ (Algebra.linearMap ℂ (Matrix (Fin 4) (Fin 4) ℂ)))) / 4

/-- **[G.38]** The shared metric counts all D components before the
two light-cone corrections in the target density. -/
theorem metricTrace_eq (D : ℂ) : metricTrace D = D := by
  let R := DiracModelD.rules D
  unfold metricTrace
  dsimp only
  rw [R.contract_metric, Algebra.algebraMap_eq_smul_one, map_smul, R.tr_one, smul_eq_mul]
  ring

/-- **[G.38]** The transverse identity evaluated by the production
CDR sandwich at the two actual collinear density vectors. -/
noncomputable def transverseTrace (D : ℂ) : ℂ :=
  let R := DiracModelD.rules D
  R.tr ((Chain.sandwichT (cvec wilsonDir) (cvec (momentum 1)) .one).eval R) / 4

/-- **[G.38]** The CDR sandwich removes two components, agreeing with
the affine continuation of the integer transverse multiplicity. -/
theorem transverseTrace_eq (D : ℂ) : transverseTrace D = D - 2 := by
  let R := DiracModelD.rules D
  have hn : R.g (cvec wilsonDir) (cvec (momentum 1)) = 1 := by
    change DiracModel4.g _ _ = 1
    rw [RealThreePorts.wilson_plus]
    simp [momentum]
  unfold transverseTrace
  dsimp only
  rw [Chain.eval_sandwichT_one R _ _ hn, Algebra.algebraMap_eq_smul_one, map_smul,
    R.tr_one, smul_eq_mul]
  ring

/-- **[G.38]** Contract a shared label or pair of single-vector ends
against minus the metric. Other tensor ends use the supplied evaluator. -/
noncomputable def traceEnds (D : ℂ) (other : GEnd → GEnd → ℂ) : GEnd → GEnd → ℂ
  | .label, .label => -metricTrace D
  | .lin [(u, [.vec x])], .lin [(v, [.vec y])] => -(u * v * DiracModel4.g x y)
  | a, b => other a b

/-- **[G.38]** Trace of the labelled production gluon density, including
its spin and color average. -/
noncomputable def densityTrace (D : ℂ) (a b : Adj) (other : GEnd → GEnd → ℂ) : ℂ :=
  ((gluonDensity D a b).map fun (w, l, r) => w * traceEnds D other l r).sum

/-- **[G.38]** The production density and the transverse sandwich give
the same scalar trace, including at D = 2 under totalized division. -/
theorem densityTrace_eq (D : ℂ) (a b : Adj) (other : GEnd → GEnd → ℂ) :
    densityTrace D a b other =
      if a = b then (8 * (D - 2))⁻¹ * transverseTrace D else 0 := by
  have hn : DiracModel4.g (cvec wilsonDir) (cvec (momentum 1)) = 1 := by
    rw [RealThreePorts.wilson_plus]
    simp [momentum]
  have hb : DiracModel4.g (cvec (momentum 1)) (cvec wilsonDir) = 1 := by
    rw [g_cvec]
    simp [LC.dot, wilsonDir, momentum]
  by_cases h : a = b
  · simp [densityTrace, gluonDensity, h, traceEnds, metricTrace_eq, hn, hb,
      transverseTrace_eq]
    ring
  · simp [densityTrace, gluonDensity, h]

/-- **[G.38]** Keep the zero-dimensional transverse case separate
from the eight-color average. -/
theorem densityTrace_cases (D : ℂ) (a b : Adj) (other : GEnd → GEnd → ℂ) :
    densityTrace D a b other = if a = b ∧ D ≠ 2 then 1 / 8 else 0 := by
  rw [densityTrace_eq, transverseTrace_eq]
  by_cases eq : a = b
  · by_cases h : D = 2
    · simp [h]
    · simp [eq, h]
      have nz : D - 2 ≠ 0 := sub_ne_zero.mpr h
      field_simp
  · simp [eq]

/-- **[G.38]** For a single transverse diagonal coefficient the full
spin sum is the trace of the actual density times that coefficient.
No cancellation of the spin denominator is needed. -/
theorem densityTrace_component (D : ℂ) (a b : Adj) (other : GEnd → GEnd → ℂ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (fallback : GEnd → ℂ) :
    transverseTrace D * contractTerms (densityVectors fallback F) F (gluonDensity D a b) =
      densityTrace D a b other * F 0 1 0 1 := by
  rw [density_component, densityTrace_eq]
  by_cases h : a = b
  · simp [h]
    ring
  · simp [h]

end DISFact.GluonPDF
