import DISFact.Graphs.GluonPDFSelect

namespace DISFact.GluonPDF.RealThreePorts

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf} (r : RealThreePorts Γ)

/-- **[G.38]** Evaluate the physical cut and target trace inside
the constrained color sum. The contact supplies the two assignments
of plus and transverse polarizations. -/
noncomputable def cutSum (t : Term Γ) (g : ℝ) (j e : LC)
    (other cut : GEnd → GEnd → ℂ) (H : HardSplit Γ) (η : ℝ) (D : ℂ) : ℂ :=
  graphWeight Γ * ∑ σ ∈ adjointAssignments Γ,
    densityTrace D (σ (Γ.g.pair r.s.b)) (σ (Γ.g.pair r.ext)) other *
      metricLine t H η r.s.c cut
        (r.s.openCut g σ 0 1 1 0 * r.derivative t g j H σ (cvec wilsonDir) (cvec e) -
         r.s.openCut g σ 0 1 0 1 * r.derivative t g j H σ (cvec j) (cvec e))

/-- **[G.38]** The unmarked cut produces the projected tensor per
assignment with the target spin and color average applied once. -/
theorem cutSum_eq (t : Term Γ) (g : ℝ) (j e : LC)
    (other cut : GEnd → GEnd → ℂ) (H : HardSplit Γ) (η : ℝ) (D : ℂ)
    (left : t.gnum r.s.c ≠ .kGluon) (right : t.gnum (Γ.g.pair r.s.c) ≠ .kGluon) :
    r.cutSum t g j e other cut H η D = r.traced t g j e other H D := by
  unfold cutSum traced
  apply congrArg (fun z : ℂ => graphWeight Γ * z)
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := r.projected_cut t g j e H σ 0 1 0 1 η cut left right
  dsimp only at h
  simp only [zero_smul, one_smul, zero_add] at h
  rw [h]

/-- **[G.38]** Include the uncut propagator and the phase of the
linear field strength on the cubic side. -/
noncomputable def lines (t : Term Γ) (g : ℝ) (j e : LC)
    (other : GEnd → GEnd → ℂ) (cut uncut : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (H : HardSplit Γ) (η : ℝ) (D : ℂ) : ℂ :=
  metricLine t H η r.i (uncut H η D) (Chain.sideConj (Γ.side (Γ.g.vtx r.i)) (-Complex.I) *
    r.cutSum t g j e other (cut H η D) H η D)

/-- **[G.38]** The two production line sums agree pointwise with the
traced real kernel, before integration or regulator removal. -/
theorem lines_eq (t : Term Γ) (g : ℝ) (j e : LC)
    (other : GEnd → GEnd → ℂ) (cut uncut : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (gauge : t.kin.gaugeParam = 1) (ordinary : ∀ h, t.gnum h = .feynman) :
    r.lines t g j e other cut uncut = realThreeKernel t r.i (r.traced t g j e other) := by
  funext H η D
  unfold lines
  rw [r.cutSum_eq t g j e other _ H η D (by simp [ordinary]) (by simp [ordinary])]
  have same : Canon.isCut Γ r.i = false := by
    cases h : Canon.isCut Γ r.i
    · rfl
    · exact (r.internal (by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using h)).elim
  simp [metricLine, gluonTermsD, same, ordinary, gauge, realThreeKernel, cubic_phase]

end DISFact.GluonPDF.RealThreePorts
