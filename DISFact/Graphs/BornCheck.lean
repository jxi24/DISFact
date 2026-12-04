import DISFact.Renorm.Hypotheses
import DISFact.DimReg.WilsonAxioms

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
* `NOTES/blockers.md` B25 (open): the main theorems need `F₂/x`, not `F₂`, in the `F2` slot. If
  the lead takes option (a) there, the left side becomes `F₂⁽⁰⁾/x` and the factor `x` on the
  right is dropped. -/
theorem born_check {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x μr : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (hμr : 0 < μr) (ε : ℂ) :
    Tendsto (fun Q => ren.disSum T 0 .F2 x Q μr ε) atTop
      (𝓝 ((x : ℂ) * ∑ f, ((th.charge f : ℝ) : ℂ) ^ 2 *
        (ren.pdfBare T 0 (.quark f) μr ε x + ren.pdfBare T 0 (.antiquark f) μr ε x))) := by
  sorry

end BornCheck

end DISFact
