import DISFact.Assembly.BornCheckAssembly
import DISFact.Assembly.BornCatEarsLimit

/-!
# [H.B1]: the Born normalization check

The theorem `born_check` (moved here from `Graphs/BornCheck.lean`, since its proof needs the exact
Born values of the Assembly layer). Plan: `NOTES/blockers/B130.md`.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology

namespace BornCheck

/-- **[H.B1] Born normalization check (Q-G5, Q-G8).** The integrand check uses
[GE.E22] with the B49 cut rule. At `g_s⁰` the DIS sum is, at leading power,
`F₂⁽⁰⁾ = x Σ_f e_f² (f_q + f_q̄)` with the bare tree-level PDFs of [H2.d3] (Q9 at lowest order,
Q-G29 for the quark-left legs, Q-G8 for the antiquark-left legs).
* At `g_s⁰` there is no loop other than the target legs, which are integrated in four dimensions,
  so neither side depends on `ε` (the `d`-dependence of the tree `γ^μ K̸ γ_μ = −(d − 2)K̸` cancels
  against the `1/(d − 2)` of the projector).
* The limit `Q → ∞` is needed: the handbag is exact only at leading power (`K̸ → q⁻γ⁺`,
  `k⁺ → xP⁺`), and `disGraphs nf 0` also holds graphs with both currents on different quark
  lines of a four-leg blob, which are power suppressed.
* B26 (lead, 2026-12-04, option (b)): the `F2` slot is the physical `F₂`, so the right side
  carries the factor `x` (the main theorems carry it through [G.3a] `StructFn.weight`).

Old → new (B130, project lead 2026-12-25): every `ε` → `ε ≠ 1`. At `ε = 1` (`d = 2`) the projector
[GE.E23b] has the factor `1/(d − 2)`, which is `0` in Lean, while the PDF side does not depend on `ε`. -/
theorem born_check {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {x μr : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (hμr : 0 < μr) (ε : ℂ) (hε : ε ≠ 1) :
    Tendsto (fun Q => ren.disSum T 0 .F2 x Q μr ε) atTop
      (𝓝 ((x : ℂ) * ∑ f, ((th.charge f : ℝ) : ℂ) ^ 2 *
        (ren.pdfBare T 0 (.quark f) μr ε x + ren.pdfBare T 0 (.antiquark f) μr ε x))) :=
  born_check_of_catEars ren T hT hx₀ hx₁ hμr ε hε fun f g Γ hΓ =>
    CtGraphs.tendsto_evalD_catEarsFG radialDimReg ren.ct T hT f g .F2 hx₀ hx₁ μr ε Γ hΓ

end BornCheck

end DISFact
