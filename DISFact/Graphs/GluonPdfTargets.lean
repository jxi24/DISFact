import DISFact.Graphs.GluonPdfShort
import DISFact.Graphs.GluonPdfRelabel
import DISFact.Assembly.FermionOrderWellFormed

/-! # [G.38] Target configurations for gluon PDF relabelling -/
namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** The one order change not covered by identical-leg
exchange. The two same-side slots are a quark and its antiquark. -/
def gluonPairReversed (w : Fin Γ.g.nV) (a b : Fin Γ.g.nH) : Prop :=
  hList Γ w = [a,b] ∧ hList (Γ.relabel v e) (v w) = [e b,e a] ∧
  Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side (Γ.g.vtx (Γ.g.pair b)) ∧
  ∃ f, (Γ.g.field a = .quark f ∧ Γ.g.field b = .antiquark f) ∨
    (Γ.g.field b = .quark f ∧ Γ.g.field a = .antiquark f)

/-- **[G.38]** All target arities. Only a reversed same-side quark
pair requires an equality between two different descriptor lists.
The hypothesis is used only when the evaluator accepts the graph. -/
theorem gluonOpPre_relabel_targets (pdf : Γ.IsPDF .gluon)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (w : Fin Γ.g.nV) (hw : Γ.g.kind w = .target)
    (pair : pdfKinds Γ → Γ.g.gPower ≤ 2 → ∀ a b, gluonPairReversed v e w a b →
      ∀ σ : Assign Γ, gluonPdfIndex σ →
        targetFactorOn (Term.base k S.unrelabel) σ J.loops [b,a] =
        targetFactorOn (Term.base k S.unrelabel) σ J.loops [a,b]) :
    gluonOpPre (Term.base k S) J η d =
      gluonOpPre (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d := by
  apply gluonPre_of_sum v e pdf k S J η d w hw
  intro hk power kg K l r hl hr ok
  refine gluonPdfSum_pdf v e pdf hk power k kg S J η d K l r hl hr w ?_ ok
  intro σ hs
  by_cases h : 3 ≤ (hList Γ w).length
  · exact targetFactor_unrelabel_of_isPDF v e k S σ J.loops pdf hw h
  have hc := legChainsComplete_of_isPDF pdf hw
  refine short_target_transport v e (Term.base k S.unrelabel) (Term.base k S)
    w (lt_of_not_ge h) hc σ (fun i => σ (e.symm i)) J.loops
    (targetFactorOn_base_unrelabel_map k S σ J.loops) ?_
  intro a b ab ba side diff
  exact pair hk power a b ⟨ab,ba,side,unlike_target_pair pdf hk hw hc ab diff⟩ σ hs

/-- **[G.38]** Unconditional transport for all configurations except
a reversed same-side quark–antiquark target pair. -/
theorem gluonOpPre_relabel_no_pair_flip (pdf : Γ.IsPDF .gluon)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (w : Fin Γ.g.nV) (hw : Γ.g.kind w = .target)
    (keep : ∀ a b, ¬ gluonPairReversed v e w a b) :
    gluonOpPre (Term.base k S) J η d =
      gluonOpPre (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d := by
  apply gluonOpPre_relabel_targets v e pdf k S J η d w hw
  exact fun _ _ a b h => (keep a b h).elim

/-- **[G.38]** Every permutation works at any target arity other than
two, including repeated species and multiple open quark chains. -/
theorem gluonOpPre_relabel_non_pair (pdf : Γ.IsPDF .gluon)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (w : Fin Γ.g.nV) (hw : Γ.g.kind w = .target) (len : (hList Γ w).length ≠ 2) :
    gluonOpPre (Term.base k S) J η d =
      gluonOpPre (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d := by
  apply gluonOpPre_relabel_no_pair_flip v e pdf k S J η d w hw
  exact fun _ _ h => len (by rw [h.1]; rfl)

end DISFact.GE
