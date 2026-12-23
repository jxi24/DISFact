import DISFact.Graphs.GluonPDFRouting
import DISFact.Graphs.GluonPDFLines

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** At PDF kinematics the base term supplies identity
substitutions, collinear photon momentum and ordinary numerators. -/
theorem RealThreePorts.base_zero (r : RealThreePorts Γ) (ok : Γ.IsGluonPDF)
    (kin : Kin nf) (R : MomentumRouting Γ) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (other : GEnd → GEnd → ℂ) (cut uncut : HardSplit Γ → ℝ → ℂ → GEnd → GEnd → ℂ)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (l k : Fin Γ.g.nH) (pin : externalPoint R kin.q = some (l, k, L))
    (z : ℝ) (ε : ℂ) :
    let t := Term.base kin R
    let h := if Γ.side r.v then r.s.c else Γ.g.pair r.s.c
    let w := if Γ.side r.v then r.s.a else Γ.g.pair r.s.a
    pdfReal radialDimReg t L c w h (r.lines t g j e other cut uncut) z ε = 0 := by
  intro t h w
  rw [r.lines_eq t g j e other cut uncut gauge (fun _ => rfl)]
  exact r.traced_zero ok t g j e hj he other L c (fun _ => rfl) (fun _ => rfl)
    (pdfBase_q_collinear kin R hx) l k pin z ε

/-- **[G.38]** For the real cubic example in cut coordinates, the
pinned base kernel vanishes along the evaluator's hard direction. -/
theorem realCubic_base_zero (kin : Kin 0) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0)
    (other : GEnd → GEnd → ℂ)
    (cut uncut : HardSplit realCubic → ℝ → ℂ → GEnd → GEnd → ℂ) (z : ℝ) (ε : ℂ) :
    let t := Term.base kin realCubicRoute
    hardShape t.route = .one ⟨0, by decide⟩ ![1,-1] ∧
    ∃ L, externalPoint t.route kin.q = some (0, 1, L) ∧
      pdfReal radialDimReg t L ![1,-1] 4 3
        (realCubicPorts.lines t g j e other cut uncut) z ε = 0 := by
  obtain ⟨L, pin, _⟩ := realCubic_externalPoint kin.q
  exact ⟨realCubic_hardShape, L, pin, realCubicPorts.base_zero realCubic_valid kin
    realCubicRoute hx gauge g j e hj he other cut uncut L ![1,-1] 0 1 pin z ε⟩

end DISFact.GluonPDF
