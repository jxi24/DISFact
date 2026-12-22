-- superseded by Q-TLEG (#211), not built
-- Lemmas moved out of `DISFact.Assembly.UVClassify`: false after Q-TLEG (the graphs violate `no_target_leg`).
import DISFact.Assembly.UVClassify

namespace DISFact

variable {nf : ℕ}

/-- **[R.15a.3.p3.h6p] The cut-line self-energy graphs contribute `0`** (B85 option (a), as
[R.15a.3.p2h.h2]): for any labelling `G.relabel σV σH` of one of the four cut-line self-energy
skeletons [R.15a.3.p3.h6a], [R.15a.3.p3.h6b], [R.15a.3.p3.h6m], [R.15a.3.p3.h6n], every term is an
on-shell insertion [GE.E27b] ([R.15a.3.p3.h6o1]–[R.15a.3.p3.h6o4], [R.15a.3.p2i.h3]), so the graph
and its region terms evaluate to `0`. -/
-- Moved: false after #211 (on-shell insertions now evaluate to `struckEval`; lead, 2026-12-22).
theorem evalD_disExpr_and_regions_cutSelfEnergy {th : QCDTheory}
    (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {f : Fin th.nf} {G : CutGraph th.nf}
    (hG : G = selfEnergyCutLeft f ∨ G = selfEnergyCutRight f ∨ G = antiSelfEnergyCutLeft f ∨
      G = antiSelfEnergyCutRight f)
    (σV : Equiv.Perm (Fin G.g.nV)) (σH : Equiv.Perm (Fin G.g.nH))
    (i : StructFn) (x Q μr : ℝ) (ε : ℂ) :
    evalD radialDimReg (disExpr th ct T (G.relabel σV σH) i x Q μr) ε = 0 ∧
      (∑ A, evalD radialDimReg (regionTermExpr th ct T (G.relabel σV σH) i x Q μr A) ε) = 0 := by
  refine evalD_disExpr_and_regions_of_onShellInsertion ct T i x Q μr ε (fun R _ => ?_) ?_
  rw [onShellInsertion_unrelabel]
  rcases hG with rfl | rfl | rfl | rfl
  · exact onShellInsertion_selfEnergyCutLeft f _
  · exact onShellInsertion_selfEnergyCutRight f _
  · exact onShellInsertion_antiSelfEnergyCutLeft f _
  · exact onShellInsertion_antiSelfEnergyCutRight f _
  · intro t
    refine struckCt_of_hasCt_eq_false _ (List.any_eq_false.mpr fun v _ => ?_)
    rcases hG with rfl | rfl | rfl | rfl <;>
    · simp only [CutGraph.relabel]
      generalize σV.symm v = w
      fin_cases w <;> simp [VertexKind.ctOrder]

