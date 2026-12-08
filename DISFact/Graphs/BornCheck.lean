import DISFact.Renorm.Hypotheses
import DISFact.DimReg.WilsonAxioms
import DISFact.Graphs.GraphExprExamples
import DISFact.Graphs.PartonicValues

/-!
# Chapter 3 — Born normalization check (Q-G5, Q-G8)

The check requested by the project lead for Q-G5: at `g_s⁰` the sum of the DIS cut graphs is, at
leading power, `F₂⁽⁰⁾ = x Σ_f e_f² (f_q + f_q̄)`, with the bare tree-level PDFs of [H2.d3]. Both
sides are values of the evaluator [GE.15] (`evalD`), so the check fixes the overall normalization
of the graph values against the operator definition of the PDF (Q7, Q9, Q-G29) and, for an
antiquark target, the sign `s = +1` of the antiquark operator rule (Q-G8, decided by the project
lead, 2026-12-04).

The factor-by-factor ledger is `NOTES/report-agent-H-born.md` (quark target, and the antiquark
target in the 2026-12-04 update).
-/

namespace DISFact

open Filter Topology

namespace BornCheck

/-- **[G.38]** Each labelling of the matching partonic PDF tree contributes its share of
`δ(1 − z)` (Q-D2, Q-D5). Here the representative has three vertices and six half-edges. -/
theorem partonicPDFValue_pdfTree (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (μ : ℝ) (ε : ℂ) :
    partonicPDFValue th D ct a a (GE.pdfTree a) μ ε =
      ⟨1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)), 0, 0⟩ := by
  have hΓ : (GE.pdfTree a).IsPDF a := by
    by_cases ha : a = .gluon
    · subst a
      exact GE.pdfTree_gluon_isPDF
    · exact GE.pdfTree_isPDF a ha
  have h0 : (GE.pdfTree a).g.gPower = 0 := by
    simp [FGraph.gPower, Fin.sum_univ_three, VertexKind.gPower]
  have hlegs : partonicTreeLegs (GE.pdfTree a) a := by rfl
  simp [partonicPDFValue, h0, hΓ, hlegs, partonicTreeDelta]

/-- **[G.37]** The labelled quark handbag gives the projected Born endpoint term (Q9, Q-G5). -/
theorem partonicDISValue_handbag (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (i : StructFn) (Q μ : ℝ) (ε : ℂ) :
    partonicDISValue th D ct (.quark f) (handbag f) i Q μ ε =
      ⟨(((th.charge f : ℝ) : ℂ) ^ 2 * (if i = .F1 then 1 / 2 else 1)) /
        ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)), 0, 0⟩ := by
  have hlegs : partonicTreeLegs (handbag f) (.quark f) := by rfl
  unfold partonicDISValue
  rw [if_pos (handbag_gPower f), if_pos (And.intro (handbag_isDIS f) hlegs)] <;> rfl

/-- **[H.B1] (TODO) Born normalization check (Q-G5, Q-G8).** Waits for [GE.15] `termEvalD` with
PDF terms and the antiquark-left DIS chain (PR #24). At `g_s⁰` the DIS sum is, at leading power,
`F₂⁽⁰⁾ = x Σ_f e_f² (f_q + f_q̄)` with the bare tree-level PDFs of [H2.d3] (Q9 at lowest order,
Q-G29 for the quark-left legs, Q-G8 for the antiquark-left legs).
* At `g_s⁰` there is no loop other than the target legs, which are integrated in four dimensions,
  so neither side depends on `ε` (the `d`-dependence of the tree `γ^μ K̸ γ_μ = −(d − 2)K̸` cancels
  against the `1/(d − 2)` of the projector).
* The limit `Q → ∞` is needed: the handbag is exact only at leading power (`K̸ → q⁻γ⁺`,
  `k⁺ → xP⁺`), and `disGraphs nf 0` also holds graphs with both currents on different quark
  lines of a four-leg blob, which are power suppressed.
* B26 (lead, 2026-12-04, option (b)): the `F2` slot is the physical `F₂`, so the right side
  carries the factor `x` (the main theorems carry it through [G.3a] `StructFn.weight`). -/
theorem born_check {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x μr : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (hμr : 0 < μr) (ε : ℂ) :
    Tendsto (fun Q => ren.disSum T 0 .F2 x Q μr ε) atTop
      (𝓝 ((x : ℂ) * ∑ f, ((th.charge f : ℝ) : ℂ) ^ 2 *
        (ren.pdfBare T 0 (.quark f) μr ε x + ren.pdfBare T 0 (.antiquark f) μr ε x))) := by
  sorry

end BornCheck

end DISFact
