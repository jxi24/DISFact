import DISFact.Assembly.NonVacuityPdfLadder

/-!
# Chapter 8: `pdf_finite` of [H1.fin] at `k = 2` for the witness ([P5.V.1], task P)

`NOTES/plan-nonvacuity.md`, section 6. For the scheme [P5.V.1.C2] in Feynman gauge and the witness [P5.V.1.W4] of
flavor `f`, the renormalized PDF at order two has a limit `ε → 0` for every parton, every `0 < ξ ≤ 1` and all scales. The
other partons are in `NonVacuityPdfZero`; here the parton is the quark `f`. For `ξ < 1` the pole of the graphs and of the field
counterterm is `(P_qq ⊗ f⁰)(ξ)/ε`, and the kernel removes it. At `ξ = 1` every term is 0, because the density vanishes there.
-/

namespace DISFact.NonVacuityPdf

open Complex MeasureTheory Set Filter Topology _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.RegionReal

variable {th : QCDTheory} {X : ℝ}

/-- **[P5.V.1.P4.h8]** A power of a constant off the negative axis is analytic in the exponent. -/
theorem analyticAt_const_cpow {b : ℂ} (hb : b ∈ slitPlane) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun ε => b ^ g ε) 0 := analyticAt_const.cpow hg hb

/-- **[P5.V.1.P4.h8a]** The common factor is analytic at 0, with value `(2π)⁻⁴ · 2 C_F`. -/
theorem wN_facts : AnalyticAt ℂ wN 0 ∧ wN 0 = ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (2 * FR.CF) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : (2 * Real.pi : ℂ) ∈ slitPlane := by
    have : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
  have h2 : (Real.pi : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 Real.pi_pos
  refine ⟨?_, ?_⟩
  · unfold wN loopNorm
    exact ((analyticAt_const.mul (analyticAt_const_cpow h1 (by fun_prop))).mul analyticAt_const).mul
      (analyticAt_const_cpow h2 (by fun_prop))
  · unfold wN loopNorm
    rw [mul_zero, cpow_zero, sub_zero, cpow_one, FR.CF_eq]
    field_simp
    ring

/-- **[P5.V.1.P4.h8b]** `S_ε` is analytic at 0, with value 1. -/
theorem msbar_facts : AnalyticAt ℂ msbarFactor 0 ∧ msbarFactor 0 = 1 := by
  have h1 : (4 * Real.pi : ℂ) ∈ slitPlane := by
    have : (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact ofReal_mem_slitPlane.2 (by positivity)
  have a1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 - ε)) 0 :=
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_one (by fun_prop) (by simp)
  refine ⟨?_, by simp [msbarFactor]⟩
  unfold msbarFactor
  exact (analyticAt_const_cpow h1 analyticAt_id).div a1 (by simp)

/-- **[P5.V.1.P4.h8c]** The scale factors `ρ^{cε}` are analytic at 0, with value 1. -/
theorem scale_facts {ρ : ℝ} (hρ : 0 < ρ) (c : ℂ) :
    AnalyticAt ℂ (fun ε : ℂ => (ρ : ℂ) ^ (c * ε)) 0 ∧ (ρ : ℂ) ^ (c * 0) = 1 :=
  ⟨analyticAt_const_cpow (ofReal_mem_slitPlane.2 hρ) (by fun_prop), by simp⟩

/-- **[P5.V.1.P4.h9]** The tree PDF of the witness on `[X, 1]`. -/
theorem pdfBare_zero_edge_quark (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (μ : ℝ) (ε : ℂ) (hX : 0 < X)
    {t : ℝ} (ht : t ∈ Icc X 1) : ren.pdfBare (edgeQuarkTarget th.nf f) 0 (.quark f) μ ε t =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * wF * ((1 - t) ^ 2 : ℝ) := by
  refine (CtGraphs.pdfBare_zero_eq_collins ren _ f μ t ε).1.trans ?_
  have hP : t * (edgeQuarkTarget th.nf f).Pplus = t := mul_one t
  have hi : Integrable fun k : LF.Momentum => (wG k : ℂ) := by
    have := (dominated_wP_one one_pos le_rfl).integrable (Metric.mem_ball_self one_pos)
    exact this.congr (.of_forall fun k => wP_zero 1 1 k)
  have h2 : ∫ kT : EuclideanSpace ℝ (Fin 2), ∫ km : ℝ, (wG (km, kT) : ℂ) = wF := (integral_prod_symm _ hi).symm
  unfold collinsTreePdf
  rw [hP]
  have h1 : ∀ (kT : EuclideanSpace ℝ (Fin 2)) (km : ℝ), (edgeQuarkTarget th.nf f).treeQuarkDensity f ⟨t, km, kT⟩ =
      ((1 - t) ^ 2 : ℝ) * (wG (km, kT) : ℂ) := fun kT km => (edge_density f (hX.trans_le ht.1) (km, kT)).1 ht.2
  simp only [h1, integral_const_mul, h2]
  ring

/-- **[P5.V.1.P4.h10]** The order-two bare quark PDF of the witness, from the values of the classes. -/
theorem pdfBare_two_edge (hg : th.gaugeParam = 1) (f : Fin th.nf) (hX : 0 < X) (μ : ℝ) {Gr Gv Gl : ℂ → ℂ}
    (hr : ∀ b, (fun ε => edgeClass (nonVacuityScheme th).ct f X μ ε (.mixed b (!b))) =ᶠ[𝓝[≠] 0]
      fun ε => FR.couplingFactor μ ε 2 * Gr ε)
    (hv : ∀ b, (fun ε => edgeClass (nonVacuityScheme th).ct f X μ ε (.mixed b b)) =ᶠ[𝓝[≠] 0]
      fun ε => FR.couplingFactor μ ε 2 * Gv ε)
    (hl : (fun ε => edgeClass (nonVacuityScheme th).ct f X μ ε .ladder) =ᶠ[𝓝[≠] 0] fun ε => FR.couplingFactor μ ε 2 * Gl ε) :
    (fun ε => (nonVacuityScheme th).pdfBare (edgeQuarkTarget th.nf f) 2 (.quark f) μ ε X) =ᶠ[𝓝[≠] 0] fun ε =>
      FR.couplingFactor μ ε 2 * (2 * Gr ε + 2 * Gv ε + Gl ε) + -FR.CF * (msbarFactor ε / ε) *
        (nonVacuityScheme th).pdfBare (edgeQuarkTarget th.nf f) 0 (.quark f) μ ε X := by
  filter_upwards [hr true, hr false, hv true, hv false, hl] with ε r1 r2 v1 v2 l
  rw [MSbarScheme.pdfBare_two, sum_pdfGraphs_two_edge _ hg f hX μ ε, l, v1, v2]
  have r1' : edgeClass (nonVacuityScheme th).ct f X μ ε (.mixed true false) = _ := r1
  have r2' : edgeClass (nonVacuityScheme th).ct f X μ ε (.mixed false true) = _ := r2
  rw [r1', r2']
  have hc : pdfFieldCt (nonVacuityScheme th).ct (.quark f) ε = -FR.CF * (msbarFactor ε / ε) := by
    simp [pdfFieldCt, nonVacuityScheme, MSbarScheme.oneLoop, VertexKind.ctOrder, nonVacuityPole]
  rw [hc]
  ring

/-- **[P5.V.1.P4.h11]** The quark entry of the kernel. -/
theorem scheme_Z_quark (f : Fin th.nf) (ε : ℂ) : (nonVacuityScheme th).Z 1 (.quark f) (.quark f) ε =
    ⟨FR.P0qq.delta * (-(msbarFactor ε / ε)), fun z => FR.P0qq.plus z * (-(msbarFactor ε / ε)),
      fun z => FR.P0qq.reg z * (-(msbarFactor ε / ε))⟩ := by
  simp only [nonVacuityScheme, MSbarScheme.oneLoop, MSbarScheme.quarkBlockKernel, one_ne_zero, ite_false, ite_true, ne_eq,
    reduceCtorEq, not_false_eq_true, and_self, neg_mul, mul_neg]

/-- **[P5.V.1.P4.c] The quark `f` for `0 < ξ < 1`.** -/
theorem pdf_finite_two_quark_lt (hg : th.gaugeParam = 1) (f : Fin th.nf) {μf μr : ℝ} (hμf : 0 < μf) (hμr : 0 < μr)
    (hX : 0 < X) (hX1 : X < 1) :
    ∃ L, Tendsto (fun ε => (nonVacuityScheme th).pdfRenEps (edgeQuarkTarget th.nf f) 2 (.quark f) μf μr ε X) (𝓝[≠] 0) (𝓝 L) := by
  obtain ⟨n1, n2⟩ := wN_facts
  obtain ⟨s1, s2⟩ := msbar_facts
  obtain ⟨q1, -, q3⟩ := endQ_facts hX1
  have h1X : ((1 - X : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (sub_pos.2 hX1)
  have g1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (ε + 1)) 0 :=
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_one (by fun_prop) (by simp)
  have mΓ : MeromorphicAt (fun ε : ℂ => Gamma (ε + 1) / ε) 0 := g1.meromorphicAt.div analyticAt_id.meromorphicAt
  have aI : AnalyticAt ℂ (fun ε => (((1 - X) ^ 2 : ℝ) : ℂ) * wI X ε) 0 :=
    analyticAt_const.mul (dominated_wP_one hX hX1.le).analyticAt
  have mneg : MeromorphicAt (fun ε : ℂ => -ε) 0 := analyticAt_id.neg.meromorphicAt
  have hhalf : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), ‖ε‖ < 1 / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with ε h
    exact mem_ball_zero_iff.1 h
  have hΓ : ∀ ε : ℂ, ε ≠ 0 → Gamma (ε + 1) / ε = Gamma ε := fun ε h => by rw [Gamma_add_one ε h]; field_simp
  have hne : ∀ ε : ℂ, ε.re < 0 → ε ≠ 0 := by rintro ε h rfl; simp at h
  have hr := fun b => real_class (nonVacuityScheme th).ct hg f hX μr b (G := fun ε => wN ε * (Gamma (ε + 1) / ε) *
      ((∫ y, subF X ε y) + ((1 - X : ℝ) : ℂ) ^ (-ε) / (-ε) * (((1 - X) ^ 2 : ℝ) * wI X ε)))
    ((n1.meromorphicAt.mul mΓ).mul ((dominated_subF hX hX1).analyticAt.meromorphicAt.add
      (((analyticAt_const_cpow h1X (by fun_prop)).meromorphicAt.div mneg).mul aI.meromorphicAt))) (by
      filter_upwards [self_mem_nhdsWithin, hhalf] with ε hre he
      rw [hΓ ε (hne ε hre), (integral_realF hX hX1 hre he).2])
  have hv := fun b => vir_class (nonVacuityScheme th).ct hg f hX hX1.le μr b (G := fun ε => -(wN ε * (Gamma (ε + 1) / ε) *
      (wB ε / (-ε) * (((1 - X) ^ 2 : ℝ) * wI X ε))))
    ((n1.meromorphicAt.mul mΓ).mul ((wB_facts.1.meromorphicAt.div mneg).mul aI.meromorphicAt)).neg (by
      filter_upwards [self_mem_nhdsWithin] with ε hre
      rw [hΓ ε (hne ε hre), integral_virF hre])
  have hl := lad_class (nonVacuityScheme th).ct f hX hX1.le μr (G := fun ε => wN ε * (1 - ε) * (Gamma (ε + 1) / ε) *
      ∫ y, ladF X ε y)
    (((n1.mul (by fun_prop)).meromorphicAt.mul mΓ).mul (dominated_ladF hX hX1).analyticAt.meromorphicAt) (by
      filter_upwards [self_mem_nhdsWithin] with ε hre
      rw [hΓ ε (hne ε hre)])
  have hb := pdfBare_two_edge hg f hX μr hr hv hl
  obtain ⟨m1, m2⟩ := scale_facts hμr 2
  obtain ⟨r1, r2⟩ := scale_facts (div_pos hμf hμr) (-2)
  set f0 : ℝ → ℂ := fun t => ((2 * Real.pi : ℂ) ^ 4)⁻¹ * wF * ((1 - t) ^ 2 : ℝ) with hf0
  obtain ⟨L, hL⟩ := exists_limit_cancel hX hX1 (N := fun ε => (μr : ℂ) ^ (2 * ε) * wN ε) (S := msbarFactor)
    (r := fun ε => ((μf / μr : ℝ) : ℂ) ^ (-2 * ε)) (c := ((2 * Real.pi : ℂ) ^ 4)⁻¹) (f := f0) (m1.mul n1) s1 r1 s2 r2
    (by rw [m2, one_mul, n2]) (fun t _ => rfl)
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin] with ε h1 hε
  have hε0 : ε ≠ 0 := hε
  have hf : ∀ t ∈ Icc X 1, (nonVacuityScheme th).pdfBare (edgeQuarkTarget th.nf f) 0 (.quark f) μr ε t =
      ((2 * Real.pi : ℂ) ^ 4)⁻¹ * wF * ((1 - t) ^ 2 : ℝ) := fun t ht => pdfBare_zero_edge_quark _ f μr ε hX ht
  rw [pdfRenEps_two_scheme, h1, scheme_Z_quark, conv_P0qq hX hX1 hf, conv_P0qq hX hX1 (f := f0) fun t _ => rfl,
    hf X (left_mem_Icc.2 hX1.le)]
  congr 1
  congr 1
  have hc : FR.couplingFactor μr ε 2 = (μr : ℂ) ^ (2 * ε) := by simp [FR.couplingFactor]
  unfold bareB
  rw [hc, hΓ ε hε0, q3 ε hε0]
  field_simp
  ring

/-- **[P5.V.1.P4.d] The quark `f` at `ξ = 1`:** the density is 0 there, and so is every term. -/
theorem pdf_finite_two_quark_one (hg : th.gaugeParam = 1) (f : Fin th.nf) (μf μr : ℝ) :
    ∃ L, Tendsto (fun ε => (nonVacuityScheme th).pdfRenEps (edgeQuarkTarget th.nf f) 2 (.quark f) μf μr ε 1) (𝓝[≠] 0) (𝓝 L) := by
  have m0 : MeromorphicAt (fun _ : ℂ => (0 : ℂ)) 0 := analyticAt_const.meromorphicAt
  have hr := fun b => real_class (nonVacuityScheme th).ct hg f one_pos μr b m0
    (.of_forall fun ε => by simp [realF])
  have hv := fun b => vir_class (nonVacuityScheme th).ct hg f one_pos le_rfl μr b m0
    (.of_forall fun ε => by simp [virF])
  have hl := lad_class (nonVacuityScheme th).ct f one_pos le_rfl μr m0 (.of_forall fun ε => by simp [ladF])
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [pdfBare_two_edge hg f one_pos μr hr hv hl] with ε h1
  have h0 := pdfBare_zero_edge_quark (nonVacuityScheme th) f μr ε one_pos (t := 1) ⟨le_rfl, le_rfl⟩
  rw [sub_self, zero_pow two_ne_zero, ofReal_zero, mul_zero] at h0
  rw [pdfRenEps_two_scheme, h1, h0]
  simp [conv, h0]

/-- **[P5.V.1.P] `pdf_finite` of [H1.fin] at `k = 2`** for the scheme [P5.V.1.C2] in Feynman gauge and the witness
[P5.V.1.W4]: every parton, `0 < ξ ≤ 1`, all scales. H1 is not assumed. -/
theorem pdf_finite_two (hg : th.gaugeParam = 1) (f : Fin th.nf) (a : Parton th.nf) (μf μr ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hμf : 0 < μf) (hμr : 0 < μr) :
    ∃ L, Tendsto (fun ε => (nonVacuityScheme th).pdfRenEps (edgeQuarkTarget th.nf f) 2 a μf μr ε ξ) (𝓝[≠] 0) (𝓝 L) := by
  by_cases ha : a = .quark f
  · subst ha
    rcases hξ1.lt_or_eq with h | rfl
    · exact pdf_finite_two_quark_lt hg f hμf hμr hξ h
    · exact pdf_finite_two_quark_one hg f μf μr
  · exact pdf_finite_two_of_ne hg f a ha μf μr ξ hξ

end DISFact.NonVacuityPdf
