import DISFact.Assembly.HardKernelAntiRev

/-!
# The antiquark channel from the reversal of the graphs (P4.h13.f)

The partonic side of P4 at `k = 2` for an antiquark target, with the reversal of the order-two values as a hypothesis `hrev`.
`hrev` is checked numerically graph by graph in `scripts/antiquark_reversal.py`; it is proved in
`HardKernelAntiValue.lean`.
-/

namespace DISFact.HardKernelAnti

open _root_.DISFact.PartonicEval Complex Set Filter Topology MeasureTheory

/-- **[P4.h13.f1]** If the order-two DIS values [G.37.E33] agree graph by graph through `rev`, the partonic side of P4 at `k = 2`
[P4.h13.y57] holds for an antiquark target with the same kernel [P4.h14.d]. -/
theorem eventually_pair_antiquarkKernel_of_rev {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (f : Fin th.nf) (hG : th.gaugeParam = 1) {Q : ℝ} (μr μf : ℝ) (hQ : 0 < Q)
    (hrev : ∀ ε : ℂ, ∀ Γ ∈ disGraphs th.nf 2, disOneLoop th radialDimReg ren.ct (.antiquark f) Γ.rev .F2 Q μr ε =
      disOneLoop th radialDimReg ren.ct (.quark f) Γ .F2 Q μr ε)
    {φ : ℝ → ℂ} (hφ : ContinuousOn φ (uIcc 0 1))
    (hφ1 : IntervalIntegrable (fun z => FR.P0qq.plus z * (φ z - φ 1)) volume 0 1) :
    ∀ᶠ ε in 𝓝[{ε : ℂ | ε.re < 0}] 0,
      FR.pair (partonicDISOrderTwo th radialDimReg ren.ct (.antiquark f) .F2 Q μr ε) φ -
          (th.charge f : ℂ) ^ 2 * (((μf / μr : ℝ) : ℂ) ^ (-2 * ε) * FR.pair (FR.expectedZ1qq ε) φ) =
        (th.charge f : ℂ) ^ 2 * FR.pair (HardKernel.quarkKernel μr μf (Q ^ 2) ε) φ := by
  filter_upwards [HardKernelReal.eventually_pair_quarkKernel ren hren f hG μr μf hQ hφ hφ1] with ε hε
  rw [partonicDISOrderTwo_of_rev th radialDimReg ren.ct f .F2 Q μr ε (hrev ε)]
  exact hε

end DISFact.HardKernelAnti
