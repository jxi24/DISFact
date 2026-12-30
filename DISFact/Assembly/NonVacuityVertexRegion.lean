import DISFact.Assembly.NonVacuityLadderRegion

/-!
# [P5.V.1.X3] The region term `T_{T}` of the real vertex cuts

For the witness the region term `T_{T}` of the two interference cuts (gluon at the hard vertex) is the explicit function
`vtxT` near `ε = 0`: a double pole (soft and collinear), a single pole, and integrals that are analytic at `ε = 0`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.RegionLim _root_.DISFact.PartonicEval NonVacuityPdf

/-- **[P5.V.1.X3.d1]** The first integral that is left after the endpoint `p = x` is split off. -/
noncomputable def vtxW1 (x Q : ℝ) (ε : ℂ) : ℂ :=
  ∫ p in Ioo x 1, (((1 - x * p) / p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)

/-- **[P5.V.1.X3.d2]** The second integral, from the numerator in `4 - 2ε` dimensions. -/
noncomputable def vtxW2 (x Q : ℝ) (ε : ℂ) : ℂ :=
  ∫ p in Ioo x 1, (((1 - p) ^ 2 / p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)

/-- **[P5.V.1.X3.d3]** The integral over `p` of the region term, continued to a neighbourhood of `ε = 0`. -/
noncomputable def vtxI (x Q : ℝ) (ε : ℂ) : ℂ :=
  (1 - ε) * (((1 - x) ^ 2 : ℝ) * (((Q ^ 2 * (1 - x) / x : ℝ) : ℂ) ^ (-ε) / (-ε)) - vtxW1 x Q ε) - ε ^ 2 * vtxW2 x Q ε

/-- **[P5.V.1.X3.d4]** The region term `T_{T}` of a real vertex cut, without the coupling factor. -/
noncomputable def vtxT (e : ℝ) (i : StructFn) (x Q : ℝ) (ε : ℂ) : ℂ :=
  ladN e ε * wF * (regCoef i x * (-(Gamma (1 - ε) / Gamma (1 - 2 * ε)) / (ε * (1 - 2 * ε))) * vtxI x Q ε)

/-- **[P5.V.1.X3.h1]** The two weights are bounded. -/
theorem abs_vtxWeight_le {x : ℝ} (hx : 0 < x) (hx1 : x < 1) {p : ℝ} (hp : p ∈ Ioo x 1) :
    |(1 - x * p) / p| ≤ x⁻¹ ∧ |(1 - p) ^ 2 / p| ≤ x⁻¹ := by
  have hp0 : 0 < p := hx.trans hp.1
  have h1 : p⁻¹ ≤ x⁻¹ := inv_anti₀ hx hp.1.le
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → |a / p| ≤ x⁻¹ := fun a h0 h2 => by
    rw [abs_of_nonneg (div_nonneg h0 hp0.le), div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.2 hp0.le) h2).trans h1
  have h3 : x * p ≤ 1 := by nlinarith [hp.2]
  refine ⟨key _ (by linarith) (by nlinarith [mul_pos hx hp0]), key _ (sq_nonneg _) (by nlinarith [hp.2])⟩

/-- **[P5.V.1.X3.h2]** The two integrals are analytic at `0`, and their integrands are integrable for `‖ε‖ < 1/2`. -/
theorem vtxW_facts {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    (AnalyticAt ℂ (vtxW1 x Q) 0 ∧ AnalyticAt ℂ (vtxW2 x Q) 0) ∧ ∀ ε : ℂ, ‖ε‖ < 1 / 2 →
      IntegrableOn (fun p : ℝ => (((1 - x * p) / p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) (Ioo x 1) ∧
      IntegrableOn (fun p : ℝ => (((1 - p) ^ 2 / p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) (Ioo x 1) := by
  obtain ⟨B1, h1⟩ := analyticAt_ladInt (x := x) (Q := Q) hx hx1 hQ (w := fun p => (1 - x * p) / p) (by fun_prop)
    fun p hp => (abs_vtxWeight_le hx hx1 hp).1
  obtain ⟨B2, h2⟩ := analyticAt_ladInt (x := x) (Q := Q) hx hx1 hQ (w := fun p => (1 - p) ^ 2 / p) (by fun_prop)
    fun p hp => (abs_vtxWeight_le hx hx1 hp).2
  exact ⟨⟨h1.analyticAt, h2.analyticAt⟩, fun ε hε => ⟨h1.integrable (mem_ball_zero_iff.2 hε), h2.integrable (mem_ball_zero_iff.2 hε)⟩⟩

/-- **[P5.V.1.X3.h3]** The endpoint integral. -/
theorem vtxEnd_integral {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {ε : ℂ} (hε : ε.re < 0) :
    IntegrableOn (fun p : ℝ => (((p - x)⁻¹ : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) (Ioo x 1) ∧
      ∫ p in Ioo x 1, (((p - x)⁻¹ : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) =
        ((Q ^ 2 * (1 - x) / x : ℝ) : ℂ) ^ (-ε) / (-ε) := by
  have hQx : 0 < Q ^ 2 / x := by positivity
  have hre : -1 < (-1 - ε).re := by simp; linarith
  have hε0 : -ε ≠ 0 := by intro h; rw [neg_eq_zero] at h; rw [h] at hε; simp at hε
  have hs : ∀ u : ℝ, 0 ≤ u → ((Q ^ 2 * u / x : ℝ) : ℂ) ^ (-ε) = ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * (u : ℂ) ^ (-ε) := fun u hu => by
    rw [show Q ^ 2 * u / x = Q ^ 2 / x * u by ring, ofReal_mul, mul_cpow_ofReal_nonneg hQx.le hu]
  have hpt : ∀ p ∈ Ioo x 1, (((p - x)⁻¹ : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) =
      ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * ((p - x : ℝ) : ℂ) ^ (-1 - ε) := fun p hp => by
    have h0 : ((p - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hp.1).ne'
    rw [hs _ (sub_pos.2 hp.1).le, show (-1 - ε : ℂ) = -ε - 1 by ring, cpow_sub _ _ h0, cpow_one, ofReal_inv]
    ring
  have hi : IntervalIntegrable (fun p : ℝ => ((p - x : ℝ) : ℂ) ^ (-1 - ε)) volume x 1 := by
    have h := (intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1 - x) hre).comp_sub_right x
    simpa using h
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun (f := fun p : ℝ => ((Q ^ 2 / x : ℝ) : ℂ) ^ (-ε) * ((p - x : ℝ) : ℂ) ^ (-1 - ε)) ?_
      (fun p hp => (hpt p hp).symm) measurableSet_Ioo
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hx1.le).1 hi).mono_set Ioo_subset_Ioc_self).const_mul _
  · rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx1.le,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => (u : ℂ) ^ (-1 - ε)) x, integral_cpow (Or.inl hre),
      show (-1 - ε + 1 : ℂ) = -ε by ring, sub_self, ofReal_zero, zero_cpow hε0, sub_zero, hs _ (sub_pos.2 hx1).le]
    ring

/-- **[P5.V.1.X3.h4] The integral over `p`** for `Re ε < 0`. -/
theorem vtxI_eq {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1 / 2) :
    ∫ p in Ioo x 1, (p : ℂ)⁻¹ * (((1 - p) ^ 2 : ℝ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) *
      ((1 - ε) * ((x / p / (1 - x / p) : ℝ) : ℂ) - ε ^ 2)) = vtxI x Q ε := by
  obtain ⟨i0, e0⟩ := vtxEnd_integral hx hx1 hQ hε
  obtain ⟨i1, i2⟩ := (vtxW_facts hx hx1 hQ).2 ε hε1
  have hpt : ∀ p ∈ Ioo x 1, (p : ℂ)⁻¹ * (((1 - p) ^ 2 : ℝ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) *
      ((1 - ε) * ((x / p / (1 - x / p) : ℝ) : ℂ) - ε ^ 2)) =
      (1 - ε) * (((1 - x) ^ 2 : ℝ) * ((((p - x)⁻¹ : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) -
        (((1 - x * p) / p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) -
      ε ^ 2 * ((((1 - p) ^ 2 / p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) := fun p hp => by
    have hp0 : p ≠ 0 := (hx.trans hp.1).ne'
    have hd : p - x ≠ 0 := (sub_pos.2 hp.1).ne'
    have h1 : p⁻¹ * (1 - p) ^ 2 * (x / p / (1 - x / p)) = (1 - x) ^ 2 * (p - x)⁻¹ - (1 - x * p) / p := by
      rw [show 1 - x / p = (p - x) / p by field_simp]
      field_simp
      ring
    have h2 : (p : ℂ)⁻¹ * ((1 - p) ^ 2 : ℝ) * ((x / p / (1 - x / p) : ℝ) : ℂ) =
        ((1 - x) ^ 2 : ℝ) * (((p - x)⁻¹ : ℝ) : ℂ) - (((1 - x * p) / p : ℝ) : ℂ) := by exact_mod_cast h1
    have h3 : (((1 - p) ^ 2 / p : ℝ) : ℂ) = (p : ℂ)⁻¹ * ((1 - p) ^ 2 : ℝ) := by push_cast; ring
    rw [h3]
    linear_combination (1 - ε) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) * h2
  rw [setIntegral_congr_fun measurableSet_Ioo hpt,
    integral_sub (f := fun p : ℝ => (1 - ε) * (((1 - x) ^ 2 : ℝ) * ((((p - x)⁻¹ : ℝ) : ℂ) *
        ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)) - (((1 - x * p) / p : ℝ) : ℂ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε)))
      (((i0.const_mul _).sub i1).const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub (i0.const_mul _) i1, integral_const_mul, e0]
  rfl

/-- **[P5.V.1.X3.h5]** The region term is meromorphic at `0`. -/
theorem meromorphicAt_vtxT (e : ℝ) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    MeromorphicAt (vtxT e i x Q) 0 := by
  obtain ⟨a1, a2⟩ := (vtxW_facts hx hx1 hQ).1
  obtain ⟨-, -, g1, -, g2⟩ := gamma_mero
  have hs : 0 < Q ^ 2 * (1 - x) / x := div_pos (mul_pos (by positivity) (sub_pos.2 hx1)) hx
  have a3 : AnalyticAt ℂ (fun ε : ℂ => ((Q ^ 2 * (1 - x) / x : ℝ) : ℂ) ^ (-ε)) 0 :=
    analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 hs)
  have m : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → MeromorphicAt g 0 := fun h => h.meromorphicAt
  have mI : MeromorphicAt (vtxI x Q) 0 := by
    unfold vtxI
    exact ((m (by fun_prop)).fun_mul (((MeromorphicAt.const _ 0).fun_mul ((m a3).fun_div (m (by fun_prop)))).fun_sub (m a1))).fun_sub
      ((m (by fun_prop)).fun_mul (m a2))
  have mN : MeromorphicAt (ladN e) 0 := by
    unfold ladN
    exact (MeromorphicAt.const _ 0).fun_mul (m analyticAt_wN)
  have mG : MeromorphicAt (fun ε : ℂ => -(Gamma (1 - ε) / Gamma (1 - 2 * ε)) / (ε * (1 - 2 * ε))) 0 := by
    simp only [div_eq_mul_inv (Gamma _)]
    exact (m (g2.fun_mul g1).neg).fun_div (m (by fun_prop))
  unfold vtxT
  exact (mN.fun_mul (MeromorphicAt.const _ 0)).fun_mul (((MeromorphicAt.const _ 0).fun_mul mG).fun_mul mI)

/-- **[P5.V.1.X3.h6]** The algebra of the integrand. -/
theorem vtx_alg {wx wz A B C N P S G1 G12 ε z p4 Y F r D : ℂ} (hD : D = 1 - 2 * ε) (hA : wx * (A / wz) * (2 * (1 - ε)) = 2 * r) (hwx : wx ≠ 0)
    (hwz : wz ≠ 0) (h1 : 1 - ε ≠ 0) (h2 : D ≠ 0) (h0 : ε ≠ 0) (hz : z ≠ 0) (hz1 : 1 - z ≠ 0) (g1 : G1 ≠ 0)
    (g2 : G12 ≠ 0) :
    wx * (N * (P / G1 * S * ((A * (8 * (ε - 1) * z / (z - 1)) + B * 0) * (G1 / (-ε) * G1 / G12) +
      (A * (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) + B * 0) * (G1 * G1 / (D * G12)) + (A * 0 + B * 0) * C)) /
        wz * (p4 * (Y * F) / z)) =
      N * P * p4 * F * 8 * (r * (-(G1 / G12) / (ε * D))) *
        (z⁻¹ * (Y * S * ((1 - ε) * (z / (1 - z)) - ε ^ 2))) := by
  have e : A = r * wz / (wx * (1 - ε)) := by
    field_simp at hA ⊢
    linear_combination hA
  have hz2 : z - 1 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hz1
  rw [e, show z - 1 = -(1 - z) by ring]
  field_simp
  rw [hD]
  ring

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X3.h7] The convolution with the PDF of the witness** for a hard factor with the coefficients of the two
interference graphs. -/
theorem vtx_conv_value (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) (Γ₀ : CutGraph th.nf)
    {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ)
    (hfam : PolyFamily (fun ε => disOneLoop th radialDimReg ct (.quark f) Γ₀ i Q μ ε) 1)
    (hplus : ∀ (ε : ℂ) (z : ℝ), ε ≠ 0 → ‖ε‖ < 1 → 0 < z → z < 1 →
      (disOneLoop th radialDimReg ct (.quark f) Γ₀ i Q μ ε).plus z = realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε
        (photonA i z ε * (8 * (ε - 1) * z / (z - 1)) + photonB i Q z ε * 0)
        (photonA i z ε * (-8 * (ε - 1) * (ε * z - ε + z) / (z - 1)) + photonB i Q z ε * 0)
        (photonA i z ε * 0 + photonB i Q z ε * 0) / (i.weight z : ℂ)) :
    (fun ε => (i.weight x : ℂ) * conv (disOneLoop th radialDimReg ct (.quark f) Γ₀ i Q μ ε)
      (collinsTreePdf (edgeQuarkTarget th.nf f) ((edgeQuarkTarget th.nf f).treeQuarkDensity f)) x) =ᶠ[𝓝[≠] 0]
      fun ε => FR.couplingFactor μ ε 2 * vtxT (th.charge f) i x Q ε := by
  set T := edgeQuarkTarget th.nf f with hTd
  have hT : T.CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨α, hα, hα1, Hf⟩ := exists_treePdf_holderAt' T hT
  obtain ⟨⟨F0, L0, hH⟩, -⟩ := Hf f x ⟨hx, hx1⟩
  set f0 := collinsTreePdf T (T.treeQuarkDensity f) with hf0
  set Ker : ℂ → CoeffFn := fun ε => disOneLoop th radialDimReg ct (.quark f) Γ₀ i Q μ ε with hKer
  have hfam' : PolyFamily Ker α := ⟨fun ε h0 h1 => hfam.poly ε h0 (h1.trans_le hα1),
    fun ε h0 h1 => hfam.delta ε h0 (h1.trans_le hα1), fun ε h0 h1 => hfam.reg ε h0 (h1.trans_le hα1),
    fun z hz ε h0 h1 => hfam.holo z hz ε h0 (h1.trans_le hα1), hfam.mero⟩
  obtain ⟨hmer, -⟩ := hH.conv_analytic hfam' hα le_rfl
  have hcA : AnalyticAt ℂ (fun ε : ℂ => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)
  refine ladder_eq_of_re_neg ((MeromorphicAt.const _ 0).fun_mul hmer)
    (hcA.meromorphicAt.fun_mul (meromorphicAt_vtxT _ i hx hx1 hQ)) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hα), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with ε h1 h2 h3
  have h2' : ε.re < 0 := h2
  have hεα : ‖ε‖ < α := mem_ball_zero_iff.1 h1
  have hεh : ‖ε‖ < 1 / 2 := mem_ball_zero_iff.1 h3
  have hε0 : ε ≠ 0 := by rintro rfl; simp at h2'
  have hε1 : ‖ε‖ < 1 := hεα.trans_le hα1
  have hne : (1 - ε : ℂ) ≠ 0 := one_sub_ne_zero_of_norm hε1
  have hne2 : (1 - 2 * ε : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [(hH.conv_eq_integral hεα h2' (hfam'.poly ε hε0 hεα) (hfam'.delta ε hε0 hεα) (hfam'.reg ε hε0 hεα)).2,
    intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo]
  have g1 : Gamma (1 - ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have g12 : Gamma (1 - 2 * ε) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have gm : Gamma (-ε) = Gamma (1 - ε) / (-ε) := by
    rw [show (1 - ε : ℂ) = -ε + 1 by ring, Gamma_add_one _ (neg_ne_zero.2 hε0)]
    field_simp
  have g22 : Gamma (2 - 2 * ε) = (1 - 2 * ε) * Gamma (1 - 2 * ε) := by
    rw [show (2 - 2 * ε : ℂ) = (1 - 2 * ε) + 1 by ring, Gamma_add_one _ hne2]
  set c : ℂ := realNorm (th.charge f) μ ε * (Real.pi : ℂ) ^ (1 - ε) * ((2 * Real.pi : ℂ) ^ 4)⁻¹ * wF * 8 *
    (regCoef i x * (-(Gamma (1 - ε) / Gamma (1 - 2 * ε)) / (ε * (1 - 2 * ε)))) with hc
  have hint : ∀ z ∈ Ioo x 1, (i.weight x : ℂ) * ((Ker ε).plus z * (f0 (x / z) / z)) =
      c * ((z : ℂ)⁻¹ * (((1 - x / z) ^ 2 : ℝ) * ((Q ^ 2 * (x / z - x) / x : ℝ) : ℂ) ^ (-ε) *
        ((1 - ε) * ((x / (x / z) / (1 - x / (x / z)) : ℝ) : ℂ) - ε ^ 2))) := by
    intro z hz
    have hz0 := hx.trans hz.1
    have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
    have hz1C : (1 - z : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hz.2).ne'
    have hf : f0 (x / z) = ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (((1 - x / z) ^ 2 : ℝ) * wF) :=
      edge_treePdf th.nf f ⟨div_pos hx hz0, (div_lt_one hz0).2 hz.1⟩
    have hs : PartonicR.shat (Q ^ 2) z = Q ^ 2 * (x / z - x) / x := by
      change Q ^ 2 * (1 - z) / z = _
      field_simp
    have hxz : x / (x / z) = z := by field_simp
    have hcast : ((z / (1 - z) : ℝ) : ℂ) = (z : ℂ) / (1 - z) := by push_cast; rfl
    rw [show (Ker ε).plus z = _ from hplus ε z hε0 hε1 hz0 hz.2, hf, yInt, hs, hxz, hcast, hc, gm, g22]
    exact vtx_alg rfl (photon_weights i (x := x) hQ hz0 hne).1 (weight_ne_zero i hx) (weight_ne_zero i hz0) hne hne2 hε0 hzC hz1C g1 g12
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hint, integral_const_mul,
    integral_inv_sub hx fun p => ((1 - p) ^ 2 : ℝ) * ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) *
      ((1 - ε) * ((x / p / (1 - x / p) : ℝ) : ℂ) - ε ^ 2), vtxI_eq hx hx1 hQ h2' hεh, hc]
  have h2p : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  have hpow : hardMeasure ε = loopNorm ε * (2 * Real.pi : ℂ) ^ 4 := by
    unfold loopNorm hardMeasure
    rw [Complex.cpow_sub _ _ h2p, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have h3 : (2 * Real.pi : ℂ) ^ (2 * ε) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2p]; exact Complex.exp_ne_zero _
    field_simp
  have hp4 : (2 * Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 h2p
  unfold vtxT ladN wN wL realNorm realPre
  rw [hpow]
  generalize ((2 * Real.pi : ℂ) ^ 4) = P4 at *
  have hP4 : P4 * P4⁻¹ = 1 := mul_inv_cancel₀ hp4
  simp only [one_div]
  generalize -(Gamma (1 - ε) / Gamma (1 - 2 * ε)) / (ε * (1 - 2 * ε)) = R0
  linear_combination (FR.couplingFactor μ ε 2 * loopNorm ε * (2 * (Real.pi : ℂ) ^ 2) *
    (((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ))⁻¹ * (2 / 3 * (4 * Real.pi) * (th.charge f : ℂ) ^ 2)) *
    (Real.pi : ℂ) ^ (1 - ε) * wF * 8 * (regCoef i x * R0 * vtxI x Q ε)) * hP4

/-- **[P5.V.1.X3.a] The region term `T_{T}` of the two real vertex cuts for the witness near `ε = 0`**, on every labelling:
the same function for both orders. -/
theorem vtx_region_real (th : QCDTheory) (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) {x Q μ : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) :
    (∀ (σV : Equiv.Perm (Fin (outerLeftG f).g.nV)) (σH : Equiv.Perm (Fin (outerLeftG f).g.nH)),
      targetTermD ren.ct (edgeQuarkTarget th.nf f) i x Q μ ((outerLeftG f).relabel σV σH) =ᶠ[𝓝[≠] 0]
        fun ε => FR.couplingFactor μ ε 2 * vtxT (th.charge f) i x Q ε) ∧
    ∀ (σV : Equiv.Perm (Fin (outerRightG f).g.nV)) (σH : Equiv.Perm (Fin (outerRightG f).g.nH)),
      targetTermD ren.ct (edgeQuarkTarget th.nf f) i x Q μ ((outerRightG f).relabel σV σH) =ᶠ[𝓝[≠] 0]
        fun ε => FR.couplingFactor μ ε 2 * vtxT (th.charge f) i x Q ε := by
  have hT : (edgeQuarkTarget th.nf f).CollinearScaling := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨-, f1, f2, -⟩ := polyFamily_real_all i th ren.ct f hQ hμ
  have hpdf0 : ∀ ε, ren.pdfBare (edgeQuarkTarget th.nf f) 0 (.quark f) μ ε =
      collinsTreePdf (edgeQuarkTarget th.nf f) ((edgeQuarkTarget th.nf f).treeQuarkDensity f) := fun ε =>
    funext fun ξ => (pdfBare_zero_eq_collins ren _ f μ ξ ε).1
  constructor
  · intro σV σH
    refine EventuallyEq.trans ?_ (vtx_conv_value th ren.ct f i (outerLeftG f) hx hx1 hQ hμ f1
      fun ε z h0 h1 hz hz1 => disOneLoop_outerLeft_all th ren.ct f hQ hz hz1 h0 h1 i)
    filter_upwards [evalD_outerLeft_relabel_all i ren ren.ct _ hT hx hx1 hQ hμ μ f σV σH] with ε hε
    rw [hε, hpdf0]
  · intro σV σH
    refine EventuallyEq.trans ?_ (vtx_conv_value th ren.ct f i (outerRightG f) hx hx1 hQ hμ f2
      fun ε z h0 h1 hz hz1 => disOneLoop_outerRight_all th ren.ct f hQ hz hz1 h0 h1 i)
    filter_upwards [evalD_outerRight_relabel_all i ren ren.ct _ hT hx hx1 hQ hμ μ f σV σH] with ε hε
    rw [hε, hpdf0]

end DISFact.NonVac
