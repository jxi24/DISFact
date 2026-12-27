import DISFact.Graphs.GluonPDFCut
import DISFact.Graphs.GraphExpr

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf} {v w : Fin Γ.g.nV}

/-- **[GE.E23a]** On the ordinary cut the production numerator is the
negative shared metric. Exclude K marks independently at both ends. -/
theorem ordinary_terms (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH)
    (cut : Canon.isCut Γ h = true) (l : t.gnum h ≠ .kGluon)
    (r : t.gnum (Γ.g.pair h) ≠ .kGluon) :
    gluonTermsD t H η h = [(-1, .label, .label)] := by
  simp only [gluonTermsD, cut, ite_true]

/-- **[G.38]** Evaluate shared labels with the metric on the exposed
components. The production weight supplies the minus sign of the cut.
Non-shared ends retain their own evaluator. -/
noncomputable def contractTerms (other : GEnd → GEnd → ℂ)
    (F : ℂ → ℂ → ℂ → ℂ → ℂ) (terms : List (ℂ × GEnd × GEnd)) : ℂ :=
  (terms.map fun (weight, a, b) => weight * match a, b with
    | .label, .label => -unmarkedCut F
    | _, _ => other a b).sum

variable (t : Term Γ) (H : HardSplit Γ) (η g : ℝ)
  (color : Fin Γ.g.nH → Fin (3 ^ 2 - 1)) (other : GEnd → GEnd → ℂ)

/-- **[G.38]** Mixed contact and Wilson tensor contracted with [GE.E23a],
for arbitrary labels, either side and every hard momentum split. -/
theorem mixed_terms_zero (s : ContactSlots Γ v) (near far : Fin Γ.g.nH) (p u : ℂ)
    (cut : Canon.isCut Γ s.c = true) (l : t.gnum s.c ≠ .kGluon)
    (r : t.gnum (Γ.g.pair s.c) ≠ .kGluon) :
    contractTerms other (s.mixedTensor g color near far p u) (gluonTermsD t H η s.c) = 0 := by
  rw [ordinary_terms t H η s.c cut l r]
  simp [contractTerms, mixedTensor_zero]

/-- **[G.38]** For a cut connecting two contact slots, the transverse
target projection removes the residual plus-plus term of [GE.E23a]. -/
theorem double_terms_zero (s : ContactSlots Γ v) (s' : ContactSlots Γ w)
    (pair : Γ.g.pair s.c = s'.c) (cut : Canon.isCut Γ s.c = true)
    (l : t.gnum s.c ≠ .kGluon) (r : t.gnum s'.c ≠ .kGluon) :
    targetTransverse (fun p u q z => contractTerms other (fun x y a b =>
      s.openCut g color p u x y * s'.openCut g color q z a b) (gluonTermsD t H η s.c)) = 0 := by
  rw [ordinary_terms t H η s.c cut l (by rwa [pair])]
  simpa [contractTerms] using doubleTensor_zero g color s s'

end DISFact.GluonPDF
