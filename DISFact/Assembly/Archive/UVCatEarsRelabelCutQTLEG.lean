-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVCatEarsRelabelCut`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVCatEarsRelabelCut

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.E.h2s12e] Regrouping of the counterterm cat's ears with diagonal `RelabelPre` only**
([R.15a.3.E.h2s12d] with [R.15a.3.E.h2p14g]–[R.15a.3.E.h2p14j]): the four `catEarsCtQuark…Cut`
families need the pre-integrand transport only at `f = g` (identical-fermion sign, lead). -/
theorem sum_evalD_catEarsCt_eq_sum_labellings_diag {th : QCDTheory} (D : DimReg)
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μ : ℝ) (ε : ℂ)
    (hLc : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkLeftCut f f))
    (hL'c : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkLeft'Cut f f))
    (hRc : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkRightCut f f))
    (hR'c : ∀ f : Fin th.nf, RelabelPre (catEarsCtQuarkRight'Cut f f)) :
    ∑ Γ ∈ ((disGraphs th.nf 2).filter (fun Γ => ¬ Keep Γ)).filter
        (fun Γ => ∃ v f, Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1),
        evalD D (disExpr th ct T Γ i x Q μ) ε =
      ∑ p : Fin th.nf × Fin th.nf × Fin 10, (labellings (catEarsCtRep p.1 p.2.1 p.2.2)).card •
        evalD D (disExpr th ct T (catEarsCtRep p.1 p.2.1 p.2.2) i x Q μ) ε := by
  refine sum_evalD_catEarsCt_eq_sum_labellings D ct T i x Q μ ε ?_ ?_ ?_ ?_ <;> intro f g <;>
    by_cases hfg : f = g
  all_goals first
    | (subst hfg; first | exact hLc f | exact hL'c f | exact hRc f | exact hR'c f)
    | exact relabelPre_catEarsCtQuarkLeftCut f g hfg
    | exact relabelPre_catEarsCtQuarkLeft'Cut f g hfg
    | exact relabelPre_catEarsCtQuarkRightCut f g hfg
    | exact relabelPre_catEarsCtQuarkRight'Cut f g hfg

