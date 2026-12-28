import DISFact.Assembly.HardKernelAntiValue
import DISFact.Assembly.HardKernelCoeffOne

/-!
# [P4.h14.g] `coeff` at order one is the hard kernel: antiquark target

The statements of `HardKernelCoeffOne.lean` for `.antiquark f`, `F₁` and `F₂`, from the equality of the order-two partonic sums
`partonicDISOrderTwo_antiquark` [P4.h13.p].
-/

namespace DISFact.HardKernel

open Filter Topology MeasureTheory Set

/-- **[P4.h14.g26] The limit predicate for `coeff` at order one**, antiquark target, `F₁` and `F₂`. As [P4.h14.g24]. -/
theorem isCoeffLimit_coeff_one_antiquark (i : StructFn) {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (hG : th.gaugeParam = 1) (f : Fin th.nf) {rr rf : ℝ} (hrr : 0 < rr) (hrf : 0 < rf) :
    IsCoeffLimit (coeffEpsPairing ren 1 i (.antiquark f) rr rf (fun l b => if l < 1 then coeff ren l i b rr rf else 0))
      (chargedLimit i (th.charge f) rf) := by
  obtain ⟨hreg, hlim⟩ := isCoeffLimit_coeff_one i ren hren hG f hrr hrf
  refine ⟨hreg, fun φ hφ x hx => (hlim φ hφ x hx).congr' ?_⟩
  filter_upwards [eventually_coeffEpsPairing_one ren hren i false f rr rf, eventually_coeffEpsPairing_one ren hren i true f rr rf]
    with ε hq ha
  have hq' := hq φ x
  have ha' := ha φ x
  have e : partonicDISOrderTwo th radialDimReg ren.ct (fermion true f) i 1 rr ε = partonicDISOrderTwo th radialDimReg ren.ct (fermion false f) i 1 rr ε :=
    HardKernelAnti.partonicDISOrderTwo_antiquark th radialDimReg ren.ct hG f i 1 rr ε
  rw [e] at ha'
  exact hq'.trans ha'.symm

/-- **[P4.h14.g27] `coeff` at order one is the hard kernel on the tree PDF**, antiquark target, `F₁` and `F₂/x`. As [P4.h14.g]; the
tree PDF may be that of any quark or antiquark. -/
theorem conv_coeff_one_antiquark_treePdf (i : StructFn) {th : QCDTheory} (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (hG : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f g : Fin th.nf) (anti : Bool)
    {rr rf μf μr x : ℝ} (hrr : 0 < rr) (hrf : 0 < rf) (hx : x ∈ Ioo (0 : ℝ) 1) :
    conv (coeff ren 1 i (.antiquark f) rr rf) (pdf ren T 0 (if anti then .antiquark g else .quark g) μf μr) x =
      (th.charge f : ℂ) ^ 2 * conv (hardLimit i (Real.log (1 / rf ^ 2)))
        (pdf ren T 0 (if anti then .antiquark g else .quark g) μf μr) x := by
  obtain ⟨α, hα, hα1, hf⟩ := exists_treePdf_holderAt ren hren T hT
  obtain ⟨F, L, hL, hF, hH, hc⟩ := hf g anti μf μr x hx
  have hs : 0 < α / 2 := half_pos hα
  obtain ⟨M, -, hb⟩ := exists_hardLimit_bound i hrf one_pos hs (by linarith)
  rw [coeff_one_eq, ← conv_smul_coeff]
  refine conv_chooseCoeff_eq (isCoeffLimit_coeff_one_antiquark i ren hren hG f hrr hrf) hx hα hα1 hL hc hF hH
    (bp := fun z => ‖(th.charge f : ℂ) ^ 2‖ * M * (z ^ (-(α / 2)) * (1 - z) ^ (-1 - α / 2))) (fun z hz => ?_)
    (integrableOn_majorant hx hs (by linarith) (by linarith : α / 2 < α) _).2
  simp only [chargedLimit]
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)

/-- **[P4.h14.g28]** [P4.h14.g27] at the scales of [P4]: `r_r = μ_r/Q`, `r_f = μ_f/Q`. As [P4.h14.g25]. -/
theorem conv_coeff_one_antiquark_treePdf_scales (i : StructFn) {th : QCDTheory} (ren : MSbarScheme th radialDimReg)
    (hren : ren.Valid) (hG : th.gaugeParam = 1) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf)
    {Q μf μr x : ℝ} (hQ : 0 < Q) (hμf : 0 < μf) (hμr : 0 < μr) (hx : x ∈ Ioo (0 : ℝ) 1) :
    conv (coeff ren 1 i (.antiquark f) (μr / Q) (μf / Q)) (pdf ren T 0 (.antiquark f) μf μr) x =
      (th.charge f : ℂ) ^ 2 * conv (hardLimit i (Real.log (Q ^ 2 / μf ^ 2))) (pdf ren T 0 (.antiquark f) μf μr) x := by
  have h := conv_coeff_one_antiquark_treePdf i ren hren hG T hT f f true (μf := μf) (μr := μr) (div_pos hμr hQ)
    (div_pos hμf hQ) hx
  rw [div_pow, one_div_div] at h
  exact h

end DISFact.HardKernel
