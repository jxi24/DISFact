import DISFact.Graphs.GluonPDFCutTerms
import DISFact.Graphs.PartonicEval

namespace DISFact.GluonPDF

open _root_.DISFact.GE

/-- **[G.38]** Flat vector end used in the incoming gluon density. -/
noncomputable def densityEnd (k : LC) : GEnd :=
  .lin [(1, [.vec (cvec k)])]

/-- **[G.38]** Evaluate [G.37.E15] on a tensor exposing plus and one
transverse component. The two hypotheses specify its vector evaluations
on n and n̄. The shared label supplies the metric term. -/
theorem density_contract (d : ℂ) (a b : Model.SM.Adj)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (lin : GEnd → GEnd → ℂ)
    (hn : lin (densityEnd wilsonDir) (densityEnd (PartonicEval.momentum 1)) = F 0 0 1 0)
    (hb : lin (densityEnd (PartonicEval.momentum 1)) (densityEnd wilsonDir) = F 1 0 0 0) :
    contractTerms lin F (PartonicEval.gluonDensity d a b) =
      if a = b then (8 * (d - 2))⁻¹ * targetTransverse F else 0 := by
  unfold densityEnd at hn hb
  by_cases he : a = b
  · simp [PartonicEval.gluonDensity, he, contractTerms, hn, hb, targetTransverse]
    ring
  · simp [PartonicEval.gluonDensity, he, contractTerms]

/-- **[G.38]** Any tensor removed by the transverse projection vanishes
in the full density including color matching and spin normalization. -/
theorem density_zero (d : ℂ) (a b : Model.SM.Adj)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (lin : GEnd → GEnd → ℂ)
    (hn : lin (densityEnd wilsonDir) (densityEnd (PartonicEval.momentum 1)) = F 0 0 1 0)
    (hb : lin (densityEnd (PartonicEval.momentum 1)) (densityEnd wilsonDir) = F 1 0 0 0)
    (hz : targetTransverse F = 0) :
    contractTerms lin F (PartonicEval.gluonDensity d a b) = 0 := by
  rw [density_contract d a b F lin hn hb, hz]
  simp

/-- **[G.38]** Recover plus from a single lowered vector in a density end.
Other flat words are delegated to the caller. -/
noncomputable def densityPlus (fallback : GEnd → ℂ) (e : GEnd) : ℂ :=
  match e with
  | .lin [(c, [.vec k])] => c * ((k 0 - k 3) * (Real.sqrt 2 : ℝ) / 2)
  | _ => fallback e

/-- **[G.38]** Lowering the spatial component reverses its sign. -/
theorem densityPlus_end (fallback : GEnd → ℂ) (k : LC) :
    densityPlus fallback (densityEnd k) = (k.plus : ℂ) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  simp [densityPlus, densityEnd, cvec, LC.toMink, DiracModel4.η]
  field_simp
  ring

/-- **[G.38]** The only vector ends in the collinear density are n and n̄.
Both have zero transverse component. -/
noncomputable def densityVectors (fallback : GEnd → ℂ) (F : ℂ → ℂ → ℂ → ℂ → ℂ)
    (a b : GEnd) : ℂ :=
  F (densityPlus fallback a) 0 (densityPlus fallback b) 0

/-- **[G.38]** Concrete [G.37.E15] contraction for a transverse-null tensor.
No values of the fallback are needed. -/
theorem projected_density_zero (d : ℂ) (a b : Model.SM.Adj)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (fallback : GEnd → ℂ) (hz : targetTransverse F = 0) :
    contractTerms (densityVectors fallback F) F (PartonicEval.gluonDensity d a b) = 0 := by
  refine density_zero d a b F _ ?_ ?_ hz <;>
    simp [densityVectors, densityPlus_end, wilsonDir, PartonicEval.momentum]

/-- **[G.38]** Combine the ordinary cut and collinear density for a
double contact, before any equality of the two target colors is imposed. -/
theorem double_density_zero {nf : ℕ} {Γ : CutGraph nf} {v w : Fin Γ.g.nV}
    (t : Term Γ) (H : HardSplit Γ) (η g : ℝ)
    (color : Fin Γ.g.nH → Fin (3 ^ 2 - 1)) (other : GEnd → GEnd → ℂ)
    (s : ContactSlots Γ v) (s' : ContactSlots Γ w)
    (pair : Γ.g.pair s.c = s'.c) (cut : Canon.isCut Γ s.c = true)
    (l : t.gnum s.c ≠ .kGluon) (r : t.gnum s'.c ≠ .kGluon)
    (d : ℂ) (fallback : GEnd → ℂ) :
    let F := fun p u q z => contractTerms other (fun x y a b =>
      s.openCut g color p u x y * s'.openCut g color q z a b) (gluonTermsD t H η s.c)
    contractTerms (densityVectors fallback F) F
      (PartonicEval.gluonDensity d (color s.b) (color s'.b)) = 0 := by
  exact projected_density_zero d _ _ _ fallback
    (double_terms_zero t H η g color other s s' pair cut l r)

end DISFact.GluonPDF
