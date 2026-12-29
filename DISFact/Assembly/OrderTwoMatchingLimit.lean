import DISFact.Assembly.CoeffKernelAnti
import DISFact.Assembly.OrderTwoFiniteEpsSum
import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.BornCheckAssembly
import DISFact.Assembly.GluonTreePdf
import DISFact.Assembly.HardKernelF1
import DISFact.Assembly.OrderOneClassify

/-!
# Limit of the order-two matching identity

Keep the sum of region terms opaque until [P4.h15] supplies its eventual value.
Only the second convolution uses the vanishing tree gluon PDF. The Born term
retains the entire parton sum, including the order-two gluon density.
-/

namespace DISFact

open Filter Topology

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.h16.a]** The tree density entering the hard term has no regulator
dependence, including at the subtraction point of the plus distribution. -/
theorem pdfBare_tree_eq_pdf (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (f : Fin th.nf) (anti : Bool) (μf μr : ℝ) (ε : ℂ) :
    ren.pdfBare T 0 (orderOneParton f anti) μr ε =
      pdf ren T 0 (orderOneParton f anti) μf μr := by
  funext ξ
  have hb := CtGraphs.pdfBare_zero_eq_collins ren T f μr ξ ε
  have hp := pdf_tree_eq_collins ren hren T f μf μr ξ
  cases anti
  · exact hb.1.trans hp.1.symm
  · exact hb.2.trans hp.2.symm

/-- **[P4.h16.b]** Restore the full species sum in the hard term. This uses
[P4.g0] on the PDF side and requires no vanishing gluon coefficient. -/
theorem sum_conv_tree_fermions (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (C : Parton th.nf → CoeffFn) (μf μr x : ℝ) :
    ∑ a, conv (C a) (pdf ren T 0 a μf μr) x =
      ∑ p : Fin th.nf × Bool, conv (C (orderOneParton p.1 p.2))
        (pdf ren T 0 (orderOneParton p.1 p.2) μf μr) x := by
  have hg : pdf ren T 0 .gluon μf μr = 0 := by
    funext ξ
    rw [pdf_zero ren hren]
    apply Tendsto.limUnder_eq
    simpa only [ren.pdfBare_zero_gluon, Pi.zero_apply] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[≠] (0 : ℂ)))
  rw [sum_parton_eq, hg]
  simp [conv]

/-- **[P4.h16.c]** Combine the two limits at fixed scales, with the coefficient
identification supplied for both fermion orientations. The finite-regulator
identity need only hold eventually on the punctured complex neighbourhood. -/
theorem tendsto_orderTwo_of_matching (ren : MSbarScheme th D) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) {K : ℕ}
    (hfin : ren.FiniteFor T K) (hk : 2 ≤ K) (i : StructFn) (x : Set.Ioo (0 : ℝ) 1)
    {Q μr μf : ℝ} (hQ : 0 < Q) (hμr : 0 < μr) (hμf : 0 < μf)
    (S : ℂ → ℂ)
    (hcoeff : ∀ (f : Fin th.nf) (anti : Bool),
      conv (coeff ren 1 i (orderOneParton f anti) (μr / Q) (μf / Q))
        (pdf ren T 0 (orderOneParton f anti) μf μr) x =
      (th.charge f : ℂ) ^ 2 * conv (HardKernel.hardLimit i (Real.log (Q ^ 2 / μf ^ 2)))
        (pdf ren T 0 (orderOneParton f anti) μf μr) x)
    (hmatch : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), S ε = (i.weight x : ℂ) *
      ((∑ a : Parton th.nf,
        (∑ Γ ∈ disGraphs th.nf 0, (PartonicEval.disTree th a Γ i).delta) *
          ren.pdfRenEps T 2 a μf μr ε x) +
       ∑ p : Fin th.nf × Bool, (th.charge p.1 : ℂ) ^ 2 *
         conv (HardKernel.hardKernel i μr μf (Q ^ 2) ε)
           (ren.pdfBare T 0 (orderOneParton p.1 p.2) μr ε) x)) :
    Tendsto S (𝓝[≠] 0)
      (𝓝 ((i.weight x : ℂ) * ∑ j ∈ Finset.range (2 / 2 + 1), ∑ a : Parton th.nf,
        conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (2 - 2 * j) a μf μr) x)) := by
  have hborn := tendsto_sum_conv_coeff_tree ren hren T hT hfin hk i x
    (μr / Q) (μf / Q) hμf hμr
  have hhard : Tendsto (fun ε => ∑ p : Fin th.nf × Bool, (th.charge p.1 : ℂ) ^ 2 *
      conv (HardKernel.hardKernel i μr μf (Q ^ 2) ε)
        (ren.pdfBare T 0 (orderOneParton p.1 p.2) μr ε) x) (𝓝[≠] 0)
      (𝓝 (∑ a : Parton th.nf, conv (coeff ren 1 i a (μr / Q) (μf / Q))
        (pdf ren T 0 a μf μr) x)) := by
    rw [sum_conv_tree_fermions ren hren T (fun a => coeff ren 1 i a (μr / Q) (μf / Q))]
    refine tendsto_finsetSum _ fun p _ => ?_
    rw [hcoeff]
    refine ((HardKernel.tendsto_conv_hardKernel_treePdf i ren hren T hT p.1 p.2 hμr hμf
      (pow_pos hQ 2) x.property).const_mul ((th.charge p.1 : ℂ) ^ 2)).congr' ?_
    filter_upwards with ε
    rw [pdfBare_tree_eq_pdf ren hren T p.1 p.2 μf μr ε]
  rw [show 2 / 2 + 1 = (1 : ℕ) + 1 by decide, Finset.sum_range_succ, Finset.sum_range_one]
  refine ((hborn.add hhard).const_mul (i.weight x : ℂ)).congr' ?_
  filter_upwards [hmatch] with ε hε
  rw [hε]
  simp [coeff_tree_eq_delta, conv]

/-- **[P4.h16]** The remaining power of [P4], reduced to the one- and two-Wilson
class sums [P4.h15.c.d3–4]. The regulator neighbourhood may depend on Q. -/
theorem tendsto_sum_regionTermValue_two_of_classes (hξ : th.gaugeParam = 1)
    (ren : MSbarScheme th radialDimReg) (hren : ren.Valid)
    (T : TargetSubgraph th.nf) (hT : T.CollinearScaling)
    {K : ℕ} (hfin : ren.FiniteFor T K) (hk : 2 ≤ K)
    (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) {μr μf : ℝ} (hμr : 0 < μr) (hμf : 0 < μf)
    (hX : ∀ᶠ Q in atTop, ∀ (f : Fin th.nf) (anti m s : Bool), anti = true ∨ m = s →
      FiniteEps.RegionXClass ren.ct T i x Q μr f anti m s)
    (hW : ∀ᶠ Q in atTop, ∀ (f : Fin th.nf) (anti : Bool) (c : Option Bool),
      FiniteEps.RegionWClass ren.ct T i x Q μr f anti c) :
    ∀ᶠ Q in atTop,
      Tendsto (fun ε => ∑ Γ ∈ disGraphs th.nf 2, ∑ R : Region Γ,
          regionTermValue ren T Γ i x Q μr μf R ε) (𝓝[≠] 0)
        (𝓝 ((i.weight x : ℂ) * ∑ j ∈ Finset.range (2 / 2 + 1), ∑ a : Parton th.nf,
          conv (coeff ren j i a (μr / Q) (μf / Q)) (pdf ren T (2 - 2 * j) a μf μr) x)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), hX, hW] with Q hQ hx hw
  refine tendsto_orderTwo_of_matching ren hren T hT hfin hk i x hQ hμr hμf _ ?_
    (FiniteEps.sum_regionTermValue_two_finiteEps ren T i hren hξ hT x hQ hμr μf hx hw)
  intro f anti
  cases anti
  · exact HardKernel.conv_coeff_one_treePdf_scales i ren hren hξ T hT f hQ hμf hμr x.property
  · exact HardKernel.conv_coeff_one_antiquark_treePdf_scales i ren hren hξ T hT f hQ hμf hμr x.property

end DISFact
