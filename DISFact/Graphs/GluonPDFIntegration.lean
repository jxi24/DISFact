import DISFact.Graphs.GluonPDFCubic
import DISFact.Graphs.PartonicPDFScaleless

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Filter Topology MeasureTheory
open Classical

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Supply the actual hard split, regulator and continued
dimension from [G.38.E5]. The pinned external plus component is one. -/
noncomputable def realKernel (t : Term Γ) (ordinary : ∀ h, t.gnum h ≠ .kGluon)
    (g z : ℝ) (rest : HardSplit Γ → ℝ → ℂ → ℂ)
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : ℂ :=
  RealInput.numerator ⟨t, H, η, g, d, 1, z, ordinary⟩ (rest H η d)

/-- **[G.38]** A pointwise zero numerator gives zero after the real
measurement, regulator limit and radial continuation, including when
the phase-space test fails. -/
theorem real_zero (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (w h : Fin Γ.g.nH) (num : HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ)
    (hn : ∀ H η d, num H η d = 0) :
    pdfReal radialDimReg t L c w h num z ε = 0 := by
  apply pdfReal_eq_zero_of_radial
  intro slope lp p0 pp _ _ _
  refine ⟨0, 0, fun ρ _ => ?_⟩
  simpa only [hn, zero_mul] using
    (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ))).limUnder_eq

/-- **[G.38]** A zero virtual numerator stays zero after the minus
integral, regulator limit, radial continuation and endpoint prescription. -/
theorem virtual_zero (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (num : HardSplit Γ → ℝ → ℂ → ℂ) (ε : ℂ) (hn : ∀ H η d, num H η d = 0) :
    virtualLoop radialDimReg t L c num ε = 0 := by
  apply virtualLoop_eq_zero_of_radial
  intro slope lines bps B _ lp _
  refine ⟨0, 0, fun ρ _ => ?_⟩
  simpa only [hn, integral_zero, zero_mul] using
    (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[>] (0 : ℝ))).limUnder_eq

/-- **[G.38]** The two-contact and certified mixed topologies vanish
inside the production real-cut integral. The other topologies retain
the supplied numerator, including its dependence on the hard point. -/
theorem real_reduction (t : Term Γ) (ordinary : ∀ h, t.gnum h ≠ .kGluon)
    (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ) (w h : Fin Γ.g.nH)
    (g z : ℝ) (rest : HardSplit Γ → ℝ → ℂ → ℂ) (ε : ℂ)
    (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2) (legs : partonicTreeLegs Γ .gluon) :
    pdfReal radialDimReg t L c w h (realKernel t ordinary g z rest) z ε =
      if Γ.g.gluonContacts.card = 2 ∨
        (Γ.g.gluonContacts.card = 1 ∧ Nonempty (MixedPorts Γ)) then 0
      else pdfReal radialDimReg t L c w h rest z ε := by
  split
  next hz =>
    apply real_zero
    intro H η d
    rcases hz with hd | ⟨hs, hm⟩
    · have hp := double_ports ok order hd legs
      simp [realKernel, RealInput.numerator, legs, hd, hp, RealInput.double_zero]
    · simp [realKernel, RealInput.numerator, legs, hs, hm, RealInput.mixed_zero]
  next hz =>
    have he : realKernel t ordinary g z rest = rest := by
      funext H η d
      unfold realKernel RealInput.numerator
      rw [ite_eq_left legs, dite_eq_right (fun h => hz (.inl h.1)),
        dite_eq_right (fun h => hz (.inr h))]
    rw [he]

/-- **[G.38]** A virtual one-insertion loop gives zero after tracing its
internal color, whether fundamental or adjoint. The remaining factors may
depend on both momenta and the regulator but not the traced color. -/
theorem virtual_tadpole (t : Term Γ) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ)
    (a b : Model.SM.Adj) (fundamental : Bool)
    (rest : HardSplit Γ → ℝ → ℂ → ℂ) (ε : ℂ) :
    virtualLoop radialDimReg t L c (fun H η d =>
      (if fundamental then (SU3.su3.t a).trace else SU3.su3.structConst a b b) *
        rest H η d) ε = 0 := by
  apply virtual_zero
  intro H η d
  rw [(tadpole_colors a b).1, (tadpole_colors a b).2]
  simp

end DISFact.GluonPDF
