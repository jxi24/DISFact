import DISFact.Graphs.GluonPDFOrder

namespace DISFact.GluonPDF

open _root_.DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The absorbed-wave derivative phase of B76 and the
uncut metric propagator contribute the same product on either side.
No cancellation of a possibly zero denominator is used. -/
theorem cubic_phase (left : Bool) (z den : ℂ) :
    Chain.sideConj left (-Complex.I) / den *
      (Chain.sideConj left (-Complex.I) * z) = -z / den := by
  have phase : Chain.sideConj left (-Complex.I) ^ 2 = -1 := by
    cases left <;> simp [Chain.sideConj, Complex.I_sq]
  calc
    _ = Chain.sideConj left (-Complex.I) ^ 2 * z / den := by ring
    _ = _ := by rw [phase]; ring

/-- **[G.38]** The production uncut line at ξ = 1 with two ordinary
ends yields the scalar weight of the routed real kernel. The shared
metric has already been contracted into the numerator. Other tensor
ends may carry arbitrary weights because their coefficient vanishes. -/
theorem RealThreePorts.line_weight (r : RealThreePorts Γ) (t : Term Γ)
    (g : ℝ) (j e : LC) (H : HardSplit Γ) (η : ℝ) (D : ℂ)
    (other : GEnd → GEnd → ℂ)
    (gauge : t.kin.gaugeParam = 1) (l : t.gnum r.i = .feynman)
    (q : t.gnum (Γ.g.pair r.i) = .feynman) :
    ((gluonTermsD t H η r.i).map fun (weight, a, b) => weight * match a, b with
      | .label, .label => Chain.sideConj (Γ.side (Γ.g.vtx r.i)) (-Complex.I) *
          r.factor t g j e H D
      | _, _ => other a b).sum =
      realThreeKernel t r.i (r.factor t g j e) H η D := by
  have uncut : Canon.isCut Γ r.i = false := by
    cases h : Canon.isCut Γ r.i
    · rfl
    · exact (r.internal (by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using h)).elim
  simp [gluonTermsD, uncut, l, q, gauge, realThreeKernel, cubic_phase]

end DISFact.GluonPDF
