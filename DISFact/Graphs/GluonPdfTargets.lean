import DISFact.Graphs.GluonPdfShort
import DISFact.Graphs.GluonPdfRelabel
import DISFact.Assembly.FermionOrderWellFormed

/-! # [G.38] Relabelling the gluon PDF with arbitrary targets -/
namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** The staged bare gluon PDF pre-integrand is independent
of vertex and half-edge labels at every target arity. B184 orders
unlike same-side pairs by species. For repeated identical legs, the
crossing sign compensates the signed exchange law of the target. -/
theorem gluonOpPre_relabel_targets (pdf : Γ.IsPDF .gluon)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ) :
    gluonOpPre (Term.base k S) J η d =
      gluonOpPre (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d := by
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp pdf.one_target
  have ht : Γ.g.kind w = .target :=
    (Finset.mem_filter.mp (show w ∈ Γ.verticesOfKind .target by rw [hw]; simp)).2
  apply gluonOpPre_relabel_of_target v e pdf k S J η d w ht
  intro σ _
  exact targetFactor_unrelabel_of_complete_all v e k S σ J.loops w
    (legChainsComplete_of_isPDF pdf ht)

end DISFact.GE
