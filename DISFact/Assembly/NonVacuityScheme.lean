import DISFact.Graphs.SelfEnergy
import DISFact.Renorm.Vacuity

/-!
# Chapter 8: the renormalization scheme of [P5.V.1]

`NOTES/plan-nonvacuity.md`, task C. The one-loop MS-bar scheme with the pole coefficient `-C_F` for
the quark field and current counterterms (Feynman gauge), all other counterterms 0, and the PDF
kernel `-δ_ab P_qq` between quarks and antiquarks. The gluon entries of the kernel are 0: with the
gluon PDF as it is now, a `P_gq` entry would contradict H1 (B138).
-/

namespace DISFact

open Filter Topology

/-- **[P5.V.1.C1] Pole coefficients of the counterterms:** `-C_F` for the quark field and for the current
at order one, 0 for every other vertex kind. -/
noncomputable def nonVacuityPole {nf : ℕ} : VertexKind nf → ℂ
  | .ctQuark _ 1 => -FR.CF
  | .ctCurrent _ 1 => -FR.CF
  | _ => 0

/-- **[P5.V.1.C2] The scheme of [P5.V.1]:** [H2.d6] with the coefficients [P5.V.1.C1] and the quark block
kernel [H2.d7]. It does not depend on a flavor or on the target. -/
noncomputable def nonVacuityScheme (th : QCDTheory) : MSbarScheme th radialDimReg :=
  MSbarScheme.oneLoop nonVacuityPole MSbarScheme.quarkBlockKernel

/-- **[P5.V.1.C3] The scheme obeys H2**, for every theory (all charges, all flavors). -/
theorem nonVacuityScheme_valid (th : QCDTheory) : (nonVacuityScheme th).Valid :=
  MSbarScheme.oneLoop_valid _ _ (fun _ => rfl) MSbarScheme.quarkBlockKernel_of_ne_gluon

/-- **[P5.V.1.C4]** The quark field counterterm is the MS-bar `δ₂` [G.34a.4a] in Feynman gauge, at every `ε`. -/
theorem nonVacuityScheme_ctQuark (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (ε : ℂ) :
    (nonVacuityScheme th).ct (.ctQuark f 1) ε = SE.msbarDelta2 th.gaugeParam ε := by
  simp only [nonVacuityScheme, MSbarScheme.oneLoop, VertexKind.ctOrder, ite_true, nonVacuityPole,
    SE.msbarDelta2, hξ, Complex.ofReal_one]
  ring

/-- **[P5.V.1.C5]** The current counterterm is the same function. -/
theorem nonVacuityScheme_ctCurrent (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (ε : ℂ) :
    (nonVacuityScheme th).ct (.ctCurrent f 1) ε = SE.msbarDelta2 th.gaugeParam ε := by
  rw [← nonVacuityScheme_ctQuark th hξ f ε]
  simp only [nonVacuityScheme, MSbarScheme.oneLoop, VertexKind.ctOrder, nonVacuityPole]

/-- **[P5.V.1.C6] The self-energy part of H1** (`se_finite` of [H1.fin]) for the scheme, in Feynman gauge. -/
theorem nonVacuityScheme_se_finite (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) (p2 μr : ℝ)
    (hp : p2 < 0) (hμ : 0 < μr) :
    ∃ L, Tendsto (fun ε => quarkSelfEnergy th radialDimReg (nonVacuityScheme th).ct f p2 μr ε) (𝓝[≠] 0) (𝓝 L) :=
  SE.quarkSelfEnergy_finite th _ f (Eventually.of_forall (nonVacuityScheme_ctQuark th hξ f)) hp hμ

end DISFact
