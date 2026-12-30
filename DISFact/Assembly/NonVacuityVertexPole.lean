import DISFact.Assembly.NonVacuityVertexSum
import DISFact.Assembly.NonVacuityStruckBorn
import DISFact.Assembly.NonVacuityLadderPole
import DISFact.Assembly.NonVacuityFamilies

/-!
# [P5.V.1.X4] The poles of the region terms of the vertex orders cancel

The four region terms of a vertex order together have only a simple pole at `ε = 0`, and this is the pole of the region part
of the UV value. After this subtraction they have the limit `C₀ - R ln Q²` with `C₀`, `R` independent of `Q`. So the cut sum
of a vertex order has a limit as soon as the exact real and virtual cut, minus the UV pole of the exact Born graph, have one.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.HardKernelReal _root_.DISFact.OrderTwo _root_.DISFact.PartonicEval NonVacuityPdf _root_.DISFact.CatEarsResidue

variable {x Q : ℝ}

/-- **[P5.V.1.X4.d1]** The bracket of the double pole of the two terms `T_{T}`. It vanishes at `ε = 0`. -/
noncomputable def vtxB (x : ℝ) (ε : ℂ) : ℂ :=
  (1 - ε) * (((1 - x) / x : ℝ) : ℂ) ^ (-ε) - 1 / 2 * (Gamma (1 - ε) * Gamma (1 + ε)) * (2 - ε + 2 * ε ^ 2)

/-- **[P5.V.1.X4.d2]** `ε²` times the two terms `T_{T}`, at `Q = 1` and without the common constant. -/
noncomputable def vtxNum (x : ℝ) (ε : ℂ) : ℂ :=
  wF * (Gamma (1 - ε) * (Gamma (1 - 2 * ε))⁻¹ * (1 - 2 * ε)⁻¹) *
    (((1 - x) ^ 2 : ℝ) * vtxB x ε + ε * ((1 - ε) * vtxW1 x 1 ε + ε ^ 2 * vtxW2 x 1 ε))

/-- **[P5.V.1.X4.d3]** `ε` times the two terms `T_{T,x}`, without the common constant. -/
noncomputable def vtxPdf (x : ℝ) (ε : ℂ) : ℂ :=
  Gamma (ε + 1) * ((∫ y, subF x ε y) + endQ x ε * (((1 - x) ^ 2 : ℝ) * wI x ε))

/-- **[P5.V.1.X4.d4]** The residue of the two terms `T_{T}`: the coefficient of `-ln Q²`. -/
noncomputable def vtxR (x : ℝ) : ℂ :=
  wF * (((1 - x) ^ 2 * (-(1 / 2) - Real.log ((1 - x) / x)) + (-Real.log x - x * (1 - x)) : ℝ) : ℂ)

/-- **[P5.V.1.X4.h1]** The dependence of the two integrals on `Q`. -/
theorem vtxW_scale (hx : 0 < x) (Q : ℝ) (ε : ℂ) :
    vtxW1 x Q ε = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * vtxW1 x 1 ε ∧ vtxW2 x Q ε = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * vtxW2 x 1 ε := by
  have hs : ∀ p ∈ Ioo x 1, ((Q ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) =
      ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * ((1 ^ 2 * (p - x) / x : ℝ) : ℂ) ^ (-ε) := fun p hp => by
    rw [show Q ^ 2 * (p - x) / x = Q ^ 2 * (1 ^ 2 * (p - x) / x) by ring, ofReal_mul, mul_cpow_ofReal_nonneg (sq_nonneg Q)
      (div_nonneg (mul_nonneg (by norm_num) (sub_pos.2 hp.1).le) hx.le)]
  constructor
  · unfold vtxW1
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun p hp => by rw [hs p hp]; ring
  · unfold vtxW2
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun p hp => by rw [hs p hp]; ring

/-- **[P5.V.1.X4.h2] The four region terms** in terms of the two numerators. -/
theorem vtxReg_eq (e : ℝ) (i : StructFn) (hx : 0 < x) (hx1 : x < 1) (Q : ℝ) {ε : ℂ} (h0 : ε ≠ 0) :
    vtxReg e i x Q ε = ladN e ε * regCoef i x *
      (((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * (vtxNum x ε / ε ^ 2) + vtxPdf x ε / ε) := by
  obtain ⟨w1, w2⟩ := vtxW_scale hx Q ε
  have hs : ((Q ^ 2 * (1 - x) / x : ℝ) : ℂ) ^ (-ε) = ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) * (((1 - x) / x : ℝ) : ℂ) ^ (-ε) := by
    rw [mul_div_assoc, ofReal_mul, mul_cpow_ofReal_nonneg (sq_nonneg Q) (div_nonneg (sub_pos.2 hx1).le hx.le)]
  have hq := (endQ_facts hx1).2.2 ε h0
  have hg : Gamma ε = Gamma (ε + 1) / ε := by rw [Gamma_add_one ε h0]; field_simp
  unfold vtxReg vtxT vtxI vtxV vtxUR vtxUV vtxNum vtxPdf vtxB
  rw [w1, w2, hs, hq, hg]
  simp only [div_eq_mul_inv, mul_inv]
  have h1 : ε * ε⁻¹ = 1 := mul_inv_cancel₀ h0
  have h2 : (-ε)⁻¹ = -ε⁻¹ := inv_neg
  have h3 : (ε ^ 2)⁻¹ = ε⁻¹ * ε⁻¹ := by rw [pow_two, mul_inv]
  rw [h2, h3]
  generalize ((Q ^ 2 : ℝ) : ℂ) ^ (-ε) = q
  generalize ((1 : ℂ) - 2 * ε)⁻¹ = d
  generalize vtxW1 x 1 ε = W1
  generalize vtxW2 x 1 ε = W2
  generalize (Gamma (1 - 2 * ε))⁻¹ = g12
  generalize ε⁻¹ = u at *
  linear_combination (ladN e ε * regCoef i x * q * wF * Gamma (1 - ε) * g12 * d * u * ((1 - ε) * W1 + ε ^ 2 * W2) * (-1)) * h1

/-- **[P5.V.1.X4.h3]** The two numerators are analytic at `0`. -/
theorem analyticAt_vtxNum (hx : 0 < x) (hx1 : x < 1) :
    AnalyticAt ℂ (vtxB x) 0 ∧ AnalyticAt ℂ (vtxNum x) 0 ∧ AnalyticAt ℂ (vtxPdf x) 0 := by
  obtain ⟨-, -, g1, -, g2⟩ := gamma_mero
  obtain ⟨a1, a2⟩ := (vtxW_facts hx hx1 one_pos).1
  have gp : ∀ {h : ℂ → ℂ}, AnalyticAt ℂ h 0 → h 0 = 1 → AnalyticAt ℂ (fun ε : ℂ => Gamma (h ε)) 0 := fun h e =>
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_one h e
  have hB : AnalyticAt ℂ (vtxB x) 0 := by
    unfold vtxB
    exact ((by fun_prop : AnalyticAt ℂ (fun ε : ℂ => 1 - ε) 0).fun_mul (analyticAt_const.cpow analyticAt_id.neg
      (ofReal_mem_slitPlane.2 (div_pos (sub_pos.2 hx1) hx)))).fun_sub ((analyticAt_const.fun_mul (g2.fun_mul
        (gp (h := fun ε => 1 + ε) (by fun_prop) (by simp)))).fun_mul (by fun_prop))
  refine ⟨hB, ?_, ?_⟩
  · unfold vtxNum
    have h1 : AnalyticAt ℂ (fun ε : ℂ => (1 - 2 * ε)⁻¹) 0 := AnalyticAt.fun_inv (by fun_prop) (by simp)
    have k1 : AnalyticAt ℂ (fun ε : ℂ => wF * (Gamma (1 - ε) * (Gamma (1 - 2 * ε))⁻¹ * (1 - 2 * ε)⁻¹)) 0 :=
      analyticAt_const.fun_mul ((g2.fun_mul g1).fun_mul h1)
    have k2 : AnalyticAt ℂ (fun ε : ℂ => (1 - ε) * vtxW1 x 1 ε) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun ε : ℂ => 1 - ε) 0).fun_mul a1
    have k3 : AnalyticAt ℂ (fun ε : ℂ => ε ^ 2 * vtxW2 x 1 ε) 0 := (by fun_prop : AnalyticAt ℂ (fun ε : ℂ => ε ^ 2) 0).fun_mul a2
    have k4 : AnalyticAt ℂ (fun ε : ℂ => ε * ((1 - ε) * vtxW1 x 1 ε + ε ^ 2 * vtxW2 x 1 ε)) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun ε : ℂ => ε) 0).fun_mul (k2.fun_add k3)
    have k5 : AnalyticAt ℂ (fun ε : ℂ => (((1 - x) ^ 2 : ℝ) : ℂ) * vtxB x ε) 0 := analyticAt_const.fun_mul hB
    exact k1.fun_mul (k5.fun_add k4)
  · unfold vtxPdf
    have k1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (ε + 1)) 0 := gp (h := fun ε => ε + 1) (by fun_prop) (by simp)
    have k2 : AnalyticAt ℂ (fun ε : ℂ => ∫ y, subF x ε y) 0 := (dominated_subF hx hx1).analyticAt
    have k3 : AnalyticAt ℂ (fun ε : ℂ => (((1 - x) ^ 2 : ℝ) : ℂ) * wI x ε) 0 :=
      analyticAt_const.fun_mul (dominated_wP_one hx hx1.le).analyticAt
    have k0 : AnalyticAt ℂ (fun ε : ℂ => endQ x ε) 0 := (endQ_facts hx1).1
    have k4 : AnalyticAt ℂ (fun ε : ℂ => endQ x ε * ((((1 - x) ^ 2 : ℝ) : ℂ) * wI x ε)) 0 := k0.fun_mul k3
    exact k1.fun_mul (k2.fun_add k4)

/-- **[P5.V.1.X4.h4]** The integral `W₁` at `ε = 0`. -/
theorem vtxW1_zero (hx : 0 < x) (hx1 : x < 1) : vtxW1 x 1 0 = ((-Real.log x - x * (1 - x) : ℝ) : ℂ) := by
  unfold vtxW1
  simp only [neg_zero, cpow_zero, mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1.le, intervalIntegral.integral_ofReal,
    integral_FTC hx1.le (F := fun p => Real.log p - x * p)]
  · simp only [Real.log_one]; push_cast; ring
  · intro p hp
    have hp0 : p ≠ 0 := (hx.trans_le hp.1).ne'
    refine ((Real.hasDerivAt_log hp0).sub ((hasDerivAt_id p).const_mul x)).congr_deriv ?_
    field_simp
  · intro p hp
    have hp0 : p ≠ 0 := (hx.trans_le hp.1).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hp0))

/-- **[P5.V.1.X4.h5] The double pole cancels:** the bracket vanishes at `0`, with an explicit derivative. -/
theorem vtxB_zero (hx : 0 < x) (hx1 : x < 1) :
    vtxB x 0 = 0 ∧ HasDerivAt (vtxB x) ((-(1 / 2) - Real.log ((1 - x) / x) : ℝ) : ℂ) 0 := by
  have hy : 0 < (1 - x) / x := div_pos (sub_pos.2 hx1) hx
  refine ⟨by simp [vtxB], ?_⟩
  obtain ⟨g, hg, -⟩ := hasDerivAt_Gamma_two
  have i0 := hasDerivAt_id (0 : ℂ)
  have d1 : HasDerivAt (fun ε : ℂ => 1 - ε) (-1) 0 := by simpa using i0.const_sub 1
  have d2 : HasDerivAt (fun ε : ℂ => (((1 - x) / x : ℝ) : ℂ) ^ (-ε)) (-(Real.log ((1 - x) / x) : ℂ)) 0 := by
    have h := hasDerivAt_cpow_neg hy 0
    simpa using h
  have d3 : HasDerivAt (fun ε : ℂ => Gamma (1 - ε)) (g * -1) 0 :=
    HasDerivAt.comp (0 : ℂ) (h₂ := Gamma) (h := fun ε : ℂ => 1 - ε) (by simpa using hg) d1
  have d4 : HasDerivAt (fun ε : ℂ => Gamma (1 + ε)) (g * 1) 0 :=
    HasDerivAt.comp (0 : ℂ) (h₂ := Gamma) (h := fun ε : ℂ => 1 + ε) (by simpa using hg) (by simpa using i0.const_add 1)
  have d5 : HasDerivAt (fun ε : ℂ => 2 - ε + 2 * ε ^ 2) (-1) 0 := by
    have h := (i0.const_sub 2).add ((i0.pow 2).const_mul 2)
    exact h.congr_deriv (by simp)
  have h := (d1.mul d2).sub (((d3.mul d4).const_mul (1 / 2)).mul d5)
  refine (h.congr_deriv ?_)
  simp
  ring

/-- **[P5.V.1.X4.h6]** The numerator of the terms `T_{T}` vanishes at `0`; its derivative is [P5.V.1.X4.d4]. -/
theorem vtxNum_zero (hx : 0 < x) (hx1 : x < 1) : vtxNum x 0 = 0 ∧ HasDerivAt (vtxNum x) (vtxR x) 0 := by
  obtain ⟨b0, b1⟩ := vtxB_zero hx hx1
  refine ⟨by simp [vtxNum, b0], ?_⟩
  obtain ⟨-, -, g1, -, g2⟩ := gamma_mero
  obtain ⟨a1, a2⟩ := (vtxW_facts hx hx1 one_pos).1
  have h1 : DifferentiableAt ℂ (fun ε : ℂ => (1 - 2 * ε)⁻¹) 0 := DifferentiableAt.fun_inv (by fun_prop) (by simp)
  have k1 := ((g2.differentiableAt.fun_mul g1.differentiableAt).fun_mul h1).const_mul wF
  have k2 : DifferentiableAt ℂ (fun ε : ℂ => (1 - ε) * vtxW1 x 1 ε + ε ^ 2 * vtxW2 x 1 ε) 0 :=
    ((by fun_prop : DifferentiableAt ℂ (fun ε : ℂ => 1 - ε) 0).fun_mul a1.differentiableAt).fun_add
      ((by fun_prop : DifferentiableAt ℂ (fun ε : ℂ => ε ^ 2) 0).fun_mul a2.differentiableAt)
  have h := k1.hasDerivAt.mul ((b1.const_mul (((1 - x) ^ 2 : ℝ) : ℂ)).add ((hasDerivAt_id (0 : ℂ)).mul k2.hasDerivAt))
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, b0, id, vtxW1_zero hx hx1, vtxR]
  simp

/-- **[P5.V.1.X4.h7]** The numerator of the terms `T_{T,x}` at `0`. -/
theorem vtxPdf_zero (hx : 0 < x) (hx1 : x < 1) : vtxPdf x 0 = wF *
    ((x * (1 - x) - x * (x - 2) * Real.log x + (1 + Real.log (1 - x)) * (1 - x) ^ 2 : ℝ) : ℂ) := by
  have h1 := integral_subF_zero hx hx1
  have h2 : wI x 0 = wF := wI_zero x
  unfold vtxPdf
  rw [(endQ_facts hx1).2.1, h2, zero_add, Gamma_one]
  push_cast at h1 ⊢
  linear_combination h1 / 2

/-- **[P5.V.1.X4.h8] The single poles:** the residues of all region terms add up to `(1 - x)²/2`. -/
theorem vtx_residue_sum (hx : 0 < x) (hx1 : x < 1) : vtxR x + vtxPdf x 0 = wF * (((1 - x) ^ 2 / 2 : ℝ) : ℂ) := by
  rw [vtxPdf_zero hx hx1, vtxR, ← mul_add, ← ofReal_add, Real.log_div (sub_pos.2 hx1).ne' hx.ne']
  congr 2
  ring

/-- **[P5.V.1.X4.d5]** The residue of the UV subtraction of the region terms. -/
noncomputable def vtxRes (e : ℝ) (i : StructFn) (x : ℝ) : ℂ := ladN e 0 * regCoef i x * (wF * (((1 - x) ^ 2 / 2 : ℝ) : ℂ))

/-- **[P5.V.1.X4.d6]** The part of the limit of the region terms that does not depend on `Q`. -/
noncomputable def vtxC (e : ℝ) (i : StructFn) (x μ : ℝ) : ℂ :=
  deriv (fun ε => FR.couplingFactor μ ε 2 * (ladN e ε * regCoef i x) * (dslope (vtxNum x) 0 ε + vtxPdf x ε) -
    poleFactor ε * ((Real.pi : ℂ)⁻¹ * vtxRes e i x)) 0

/-- **[P5.V.1.X4.a] The poles of the region terms cancel** against the region part of the UV value, at every `Q > 0`. The limit
is `C - N c R ln Q²`, where `C` does not depend on `Q`. -/
theorem vtx_region_limit (e : ℝ) (i : StructFn) {μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hμ : 0 < μ) :
    ∀ Q : ℝ, 0 < Q → Tendsto (fun ε => FR.couplingFactor μ ε 2 * vtxReg e i x Q ε -
      poleFactor ε / ε * ((Real.pi : ℂ)⁻¹ * vtxRes e i x)) (𝓝[≠] 0)
        (𝓝 (vtxC e i x μ - ladN e 0 * regCoef i x * vtxR x * Real.log (Q ^ 2))) := by
  obtain ⟨-, aN, aP⟩ := analyticAt_vtxNum hx hx1
  obtain ⟨n0, n1⟩ := vtxNum_zero hx hx1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set D : ℂ → ℂ := dslope (vtxNum x) 0 with hD
  have aD : AnalyticAt ℂ D 0 := by
    obtain ⟨p, hp⟩ := aN
    exact hp.dslope_fslope.analyticAt
  have D0 : D 0 = vtxR x := by rw [hD, dslope_same]; exact n1.deriv
  have D1 : ∀ ε : ℂ, ε ≠ 0 → vtxNum x ε / ε ^ 2 = D ε / ε := fun ε h => by
    rw [hD, dslope_of_ne _ h, slope_def_field, n0]; field_simp; simp; ring
  have aL : AnalyticAt ℂ (ladN e) 0 := by unfold ladN; exact analyticAt_const.fun_mul analyticAt_wN
  have ac : AnalyticAt ℂ (fun ε : ℂ => FR.couplingFactor μ ε 2) 0 := by
    unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) (ofReal_mem_slitPlane.2 hμ)
  have c0 : FR.couplingFactor μ 0 2 = 1 := by simp [FR.couplingFactor]
  have apf : AnalyticAt ℂ poleFactor 0 := by
    unfold poleFactor
    exact (analyticAt_const.fun_mul (analyticAt_const.cpow analyticAt_id (by
      rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      exact ofReal_mem_slitPlane.2 (by positivity)))).fun_mul
        (AnalyticAt.fun_comp_of_eq analyticAt_Gamma_one (by fun_prop) (by simp))
  have p0 : poleFactor 0 = Real.pi := by simp [poleFactor]
  -- the numerator at `Q = 1`
  set K : ℂ → ℂ := fun ε => FR.couplingFactor μ ε 2 * (ladN e ε * regCoef i x) with hK
  have aK : AnalyticAt ℂ K 0 := ac.fun_mul (aL.fun_mul analyticAt_const)
  have K0 : K 0 = ladN e 0 * regCoef i x := by simp only [hK, c0, one_mul]
  set Z : ℂ → ℂ := fun ε => K ε * (D ε + vtxPdf x ε) - poleFactor ε * ((Real.pi : ℂ)⁻¹ * vtxRes e i x) with hZ
  have aZ : AnalyticAt ℂ Z 0 := (aK.fun_mul (aD.fun_add aP)).fun_sub (apf.fun_mul analyticAt_const)
  have hC : vtxC e i x μ = deriv Z 0 := rfl
  intro Q hQ
  rw [hC]
  have hQ2 : 0 < Q ^ 2 := by positivity
  have dq := hasDerivAt_cpow_neg hQ2 0
  simp only [zero_sub, cpow_zero, one_mul] at dq
  have dKD : HasDerivAt (fun ε => K ε * D ε) (deriv (fun ε => K ε * D ε) 0) 0 := (aK.fun_mul aD).differentiableAt.hasDerivAt
  set ZQ : ℂ → ℂ := fun ε => Z ε + (((Q ^ 2 : ℝ) : ℂ) ^ (-ε) - 1) * (K ε * D ε) with hZQ
  have hd : HasDerivAt ZQ (deriv Z 0 - ladN e 0 * regCoef i x * vtxR x * Real.log (Q ^ 2)) 0 := by
    refine (aZ.differentiableAt.hasDerivAt.add ((dq.sub_const 1).mul dKD)).congr_deriv ?_
    simp only [neg_zero, cpow_zero, sub_self, zero_mul, add_zero, K0, D0]
    ring
  have h0 : ZQ 0 = 0 := by
    simp only [hZQ, hZ, neg_zero, cpow_zero, sub_self, zero_mul, add_zero, K0, D0, p0, vtx_residue_sum hx hx1, vtxRes]
    rw [mul_inv_cancel_left₀ hpi]
    ring
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  rw [slope_def_field, h0, sub_zero, sub_zero, vtxReg_eq e i hx hx1 Q hε0, D1 ε hε0]
  simp only [hZQ, hZ, hK]
  field_simp
  ring

/-! ### The UV value and the reduction to the exact graph -/

variable {th : QCDTheory} (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn)

/-- **[P5.V.1.X4.h9]** The region density at the Born point. -/
theorem regPsi_born (nf : ℕ) (f : Fin nf) (hx : 0 < x) (hx1 : x < 1) (Q : ℝ) :
    regPsi nf f x Q 0 = ((1 - x) ^ 2 : ℝ) * wF := by
  have h := edge_treePdf nf f ⟨hx, hx1⟩
  have h2p : ((2 * Real.pi : ℂ) ^ 4)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 4 (by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)))
  unfold collinsTreePdf at h
  have h' := mul_left_cancel₀ h2p h
  rw [show (edgeQuarkTarget nf f).Pplus = 1 from rfl, mul_one] at h'
  rw [← h']
  unfold regPsi edgeDens
  simp only [mul_zero, zero_div, add_zero]

/-- **[P5.V.1.X4.d7]** The factor between the Born graph and the UV pole of a vertex cut. -/
noncomputable def vtxK : ℂ :=
  FR.CF * ((Nat.factorial 3 * Nat.factorial 6 : ℕ) : ℂ) / ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ)

/-- **[P5.V.1.X4.b] The UV residue** is that of the exact Born graph minus that of the region terms [P5.V.1.X4.d5]. -/
theorem vtxResidue_split (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (μ : ℝ) :
    vtxResidue ct (edgeQuarkTarget th.nf f) true f i x Q μ = (Real.pi : ℂ)⁻¹ *
      (vtxK * evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0 -
        vtxRes (th.charge f) i x) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have f3 : ((Nat.factorial 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have f6 : ((Nat.factorial 6 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have key : vtxK * (handbagConst * (4 * Real.pi * (th.charge f : ℂ) ^ 2) * (regCoef i x * (((1 - x) ^ 2 : ℝ) * wF))) =
      vtxRes (th.charge f) i x := by
    unfold vtxK handbagConst vtxRes ladN wL
    rw [wN_facts.2]
    push_cast
    generalize ((Nat.factorial 3 : ℕ) : ℂ) = n3 at *
    generalize ((Nat.factorial 6 : ℕ) : ℂ) = n6 at *
    simp only [div_eq_mul_inv, mul_inv, one_mul]
    have e3 : n3 * n3⁻¹ = 1 := mul_inv_cancel₀ f3
    have e6 : n6 * n6⁻¹ = 1 := mul_inv_cancel₀ f6
    have ep : (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hpi
    generalize n3⁻¹ = m3 at *
    generalize n6⁻¹ = m6 at *
    generalize ((2 * Real.pi : ℂ) ^ 4)⁻¹ = P4
    generalize (Real.pi : ℂ)⁻¹ = q at *
    linear_combination (FR.CF * ((Nat.factorial 5 : ℕ) : ℂ)⁻¹ * ((Nat.factorial 12 : ℕ) : ℂ)⁻¹ * P4 * (th.charge f : ℂ) ^ 2 *
      regCoef i x * (1 - (x : ℂ)) ^ 2 * wF) * (e3 * (n6 * m6 * Real.pi * q) + e6 * (Real.pi * q) + ep)
  unfold vtxResidue bornSub1
  simp only []
  rw [born_region_edge (th := th) (ct := ct) (f := f) (i := i) hx hx1 hQ μ, regPsi_born _ f hx hx1, ← key]
  unfold vtxK
  ring

/-- **[P5.V.1.X4.d8]** The limit of the region terms with their part of the UV value. -/
noncomputable def vtxLim (e : ℝ) (i : StructFn) (x Q μ : ℝ) : ℂ :=
  vtxC e i x μ - ladN e 0 * regCoef i x * vtxR x * Real.log (Q ^ 2)

/-- **[P5.V.1.X4.d9]** What is left of a vertex order: the exact real cut `Γ₁` and virtual cut `Γ₂` with the UV pole of the exact
Born graph subtracted. -/
noncomputable def vtxExact (Γ₁ Γ₂ : CutGraph th.nf) (x Q μ : ℝ) (ε : ℂ) : ℂ :=
  evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) Γ₁ i x Q μ) ε +
    evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) Γ₂ i x Q μ) ε -
      poleFactor ε / ε * ((Real.pi : ℂ)⁻¹ *
        (vtxK * evalD radialDimReg (disExpr th ct (edgeQuarkTarget th.nf f) (handbag f) i x Q μ) 0))

/-- **[P5.V.1.X4.c] Reduction of both orders to the exact cuts:** if [P5.V.1.X4.d9] has the limit `E`, the two cuts have the
limit `E - vtxLim`. -/
theorem vertex_tendsto_of_exact (ren : MSbarScheme th radialDimReg) (hξ : th.gaugeParam = 1) {μ : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) (E : ℂ) :
    (Tendsto (vtxExact ren.ct f i ((outerLeftG f).relabel σV σH) ((vertexG f).relabel σV σH) x Q μ) (𝓝[≠] 0) (𝓝 E) →
      Tendsto (fun ε => remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((outerLeftG f).relabel σV σH) i x Q μ ε +
        remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((vertexG f).relabel σV σH) i x Q μ ε) (𝓝[≠] 0)
          (𝓝 (E - vtxLim (th.charge f) i x Q μ))) ∧
    (Tendsto (vtxExact ren.ct f i ((outerRightG f).relabel σV σH) ((vertexRG f).relabel σV σH) x Q μ) (𝓝[≠] 0) (𝓝 E) →
      Tendsto (fun ε => remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((outerRightG f).relabel σV σH) i x Q μ ε +
        remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((vertexRG f).relabel σV σH) i x Q μ ε) (𝓝[≠] 0)
          (𝓝 (E - vtxLim (th.charge f) i x Q μ))) := by
  have hR := vtx_region_limit (th.charge f) i hx hx1 hμ Q hQ
  have hs := vtxResidue_split ren.ct f i hx hx1 hQ μ
  constructor
  · intro h
    refine (h.sub hR).congr' ?_
    filter_upwards [first_near f i ren hξ hx hx1 hQ hμ σV σH] with ε h1
    rw [h1, hs]; unfold vtxExact; ring
  · intro h
    refine (h.sub hR).congr' ?_
    filter_upwards [second_near f i ren hξ hx hx1 hQ hμ σV σH] with ε h1
    rw [h1, hs]; unfold vtxExact; ring

/-- **[P5.V.1.X4.d10] The open statement on the exact cuts** of the model graphs `Γ₁` (real), `Γ₂` (virtual): a limit at every
`Q > 0`, equal to [P5.V.1.X4.d8] up to a power of `1/Q`. A condition, not a theorem. -/
def ExactVertexLimit (th : QCDTheory) (f : Fin th.nf) (Γ₁ Γ₂ : Equiv.Perm (Fin 5) → Equiv.Perm (Fin 12) → CutGraph th.nf) : Prop :=
  ∀ (i : StructFn) (x : Set.Ioo (0 : ℝ) 1) (μ : ℝ), 0 < μ → ∀ σV σH, ∃ E : ℝ → ℂ,
    (∃ p > (0 : ℝ), ∃ N : ℕ, (fun Q => E Q - vtxLim (th.charge f) i x Q μ) =O[atTop]
      powerScale (edgeQuarkTarget th.nf f).m p N) ∧
    ∀ Q, 0 < Q → Tendsto (vtxExact (nonVacuityScheme th).ct f i (Γ₁ σV σH) (Γ₂ σV σH) x Q μ) (𝓝[≠] 0) (𝓝 (E Q))

/-- **[P5.V.1.X4] The two vertex orders from the exact cuts.** -/
theorem orderBound_vertex_of_exact (hξ : th.gaugeParam = 1) :
    (ExactVertexLimit th f (fun σV σH => (outerLeftG f).relabel σV σH) (fun σV σH => (vertexG f).relabel σV σH) →
      OrderBound th f .vertexFirst) ∧
    (ExactVertexLimit th f (fun σV σH => (outerRightG f).relabel σV σH) (fun σV σH => (vertexRG f).relabel σV σH) →
      OrderBound th f .vertexSecond) := by
  constructor
  · intro h i x μ hμ G _ T p q y z H
    obtain ⟨σV, σH, hs⟩ := first_cut_sum (nonVacuityScheme th).ct f H
    obtain ⟨E, hE, hl⟩ := h i x μ hμ σV σH
    refine ⟨fun Q => E Q - vtxLim (th.charge f) i x Q μ, hE, fun Q hQ => ?_⟩
    exact ((vertex_tendsto_of_exact f i (nonVacuityScheme th) hξ x.2.1 x.2.2 hQ hμ σV σH (E Q)).1 (hl Q hQ)).congr
      fun ε => (hs i x Q μ ε).symm
  · intro h i x μ hμ G _ T p q y z H
    obtain ⟨σV, σH, hs⟩ := second_cut_sum (nonVacuityScheme th).ct f H
    obtain ⟨E, hE, hl⟩ := h i x μ hμ σV σH
    refine ⟨fun Q => E Q - vtxLim (th.charge f) i x Q μ, hE, fun Q hQ => ?_⟩
    exact ((vertex_tendsto_of_exact f i (nonVacuityScheme th) hξ x.2.1 x.2.2 hQ hμ σV σH (E Q)).2 (hl Q hQ)).congr
      fun ε => (hs i x Q μ ε).symm

end DISFact.NonVac
