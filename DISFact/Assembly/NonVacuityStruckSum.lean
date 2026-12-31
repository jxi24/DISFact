import DISFact.Assembly.NonVacuityStruckCoef

/-!
# [P5.V.1.S4] The struck-line forward graph has a limit at every `Q > 0`

`struck_tendsto`: the remainder of the real cut plus the two virtual cuts tends to the explicit value `struckLim`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.CtGraphs _root_.DISFact.RegionReal
  _root_.DISFact.OrderTwo _root_.DISFact.RegionLim _root_.DISFact.PartonicEval _root_.DISFact.HardKernelReal

variable {th : QCDTheory} (f : Fin th.nf) (i : StructFn)

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.S4.c1] The real cut near `ε = 0`:** `μ^{2ε}` times the pole and the analytic rest of the two densities. -/
theorem struck_real_expand (ren : MSbarScheme th radialDimReg) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hQ : 0 < Q) (hμ : 0 < μ) : ∃ H₁ H₂ : ℂ → ℂ, AnalyticAt ℂ H₁ 0 ∧ AnalyticAt ℂ H₂ 0 ∧
      H₁ 0 = mellinConst (struckF th.nf f i x Q) (2 * nq x Q) ∧ H₂ 0 = mellinConst (struckS th.nf f x Q) (2 * nq x Q) ∧
      ∀ (σV : Equiv.Perm (Fin (struckCut f true false).g.nV)) (σH : Equiv.Perm (Fin (struckCut f true false).g.nH)),
        (fun ε => evalD radialDimReg (disExpr th ren.ct (edgeQuarkTarget th.nf f) ((struckCut f true false).relabel σV σH) i x Q μ) ε -
          targetTermD ren.ct (edgeQuarkTarget th.nf f) i x Q μ ((struckCut f true false).relabel σV σH) ε) =ᶠ[𝓝[≠] 0]
        fun ε => FR.couplingFactor μ ε 2 * struckN (struckC (th.charge f)) ε *
          (-(struckF th.nf f i x Q 0 * ((2 * nq x Q : ℝ) : ℂ) ^ (-ε) / ε) + H₁ ε +
            cB i x Q ε * (-(struckS th.nf f x Q 0 * ((2 * nq x Q : ℝ) : ℂ) ^ (-ε) / ε) + H₂ ε)) := by
  obtain ⟨hq, hz⟩ := struck_dens_props th.nf f i hx hx1 hQ
  have hB : 0 < 2 * nq x Q := by linarith
  obtain ⟨k1, k2⟩ := kin_edge ren.ct f i x Q μ
  have hG := struckDens_edge th.nf f
  obtain ⟨p1, ⟨C, p2⟩, -, C', hC', p4⟩ := outPsi_props (x := nx x Q) (α := 1) (β := 0) hG (by norm_num) hq
  obtain ⟨s1, ⟨D, s2⟩, -, D', hD', s4⟩ := outPsi_props (x := nx x Q) (α := 0) (β := 1) hG (by norm_num) hq
  obtain ⟨r1, ⟨E, r2⟩, E', hE', r4⟩ := regPsi_props th.nf f (Q := Q) hx
  obtain ⟨_, _, mP⟩ := mellin_pole p1 hB p2 (fun K hK => (hz K hK).1) p4
  obtain ⟨_, _, mR⟩ := mellin_pole r1 hB r2 (fun K hK => (hz K hK).2.2.1) r4
  obtain ⟨H₂, a2, m2, v2⟩ := mellin_pole_val (F := struckS th.nf f x Q) s1 hB s2 (fun K hK => (hz K hK).2.1) s4
  obtain ⟨H₁, a1, m1, v1⟩ := mellin_pole_val (F := struckF th.nf f i x Q) (C := ‖cA i x Q‖ * C + ‖regCoef i x‖ * E)
    (C' := ‖cA i x Q‖ * C' + ‖regCoef i x‖ * E') ((p1.const_mul _).sub (r1.const_mul _)) hB
    (fun K hK => (norm_sub_le _ _).trans (by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (p2 K hK) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (r2 K hK) (norm_nonneg _))))
    (fun K hK => (hz K hK).2.2.2) (fun K hK => by
      have e : struckF th.nf f i x Q K - struckF th.nf f i x Q 0 =
          cA i x Q * (outPsi (edgeDens th.nf f) (nx x Q) (nq x Q) 1 0 K - outPsi (edgeDens th.nf f) (nx x Q) (nq x Q) 1 0 0) -
            regCoef i x * (regPsi th.nf f x Q K - regPsi th.nf f x Q 0) := by unfold struckF; ring
      rw [e, add_mul, mul_assoc, mul_assoc]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (p4 K hK) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (r4 K hK) (norm_nonneg _)))
  refine ⟨H₁, H₂, a1 0 (by simp), a2 0 (by simp), v1, v2, fun σV σH => ?_⟩
  obtain ⟨J, -, -, -, -, hJm, -, -, hJ, hJv⟩ := struck_real_value th f ren.ct i hx hQ hμ
  obtain ⟨Jr, hrm, hr, hrv⟩ := struck_region_value th ren f i hx hx1 hQ hμ
  rw [k1, k2] at hJ
  set N := struckN (struckC (th.charge f)) with hN
  have hNa : AnalyticAt ℂ N 0 := analyticAt_struckN _
  have hbA := analyticAt_cB i x Q
  have hBc : ((2 * nq x Q : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hB
  have hpw : MeromorphicAt (fun ε : ℂ => ((2 * nq x Q : ℝ) : ℂ) ^ (-ε)) 0 :=
    (analyticAt_const.cpow analyticAt_id.neg hBc).meromorphicAt
  have hpol : ∀ φ : ℂ, MeromorphicAt (fun ε : ℂ => -(φ * ((2 * nq x Q : ℝ) : ℂ) ^ (-ε) / ε)) 0 := fun φ =>
    (((MeromorphicAt.const φ 0).fun_mul hpw).fun_div analyticAt_id.meromorphicAt).fun_neg
  have hall : (fun ε => J ε - Jr ε) =ᶠ[𝓝[≠] 0] fun ε => N ε *
      (-(struckF th.nf f i x Q 0 * ((2 * nq x Q : ℝ) : ℂ) ^ (-ε) / ε) + H₁ ε +
        cB i x Q ε * (-(struckS th.nf f x Q 0 * ((2 * nq x Q : ℝ) : ℂ) ^ (-ε) / ε) + H₂ ε)) := by
    refine eventuallyEq_of_re_neg (hJm.fun_sub hrm) (hNa.meromorphicAt.fun_mul (((hpol _).fun_add (a1 0 (by simp)).meromorphicAt).fun_add
      (hbA.meromorphicAt.fun_mul ((hpol _).fun_add (a2 0 (by simp)).meromorphicAt)))) ?_
    filter_upwards [hr, self_mem_nhdsWithin] with ε e1 h2
    have h2' : ε.re < 0 := h2
    have hne : ε ≠ 1 := by rintro rfl; simp at h2'; linarith
    obtain ⟨cA', cB'⟩ := coef_edge ren.ct f i x Q μ hne
    obtain ⟨c1, -⟩ := mP ε h2'
    obtain ⟨c3, -⟩ := mR ε h2'
    obtain ⟨c2, q2⟩ := m2 ε h2'
    obtain ⟨-, q1⟩ := m1 ε h2'
    rw [hJ ε h2', cA', cB', e1, ← q1, ← q2, ← mul_sub]
    congr 1
    have e3 : mellin (outPsi (edgeDens th.nf f) (nx x Q) (nq x Q) (cA i x Q) (cB i x Q ε)) (-ε) =
        cA i x Q * mellin (outPsi (edgeDens th.nf f) (nx x Q) (nq x Q) 1 0) (-ε) + cB i x Q ε * mellin (struckS th.nf f x Q) (-ε) := by
      unfold mellin
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (Integrable.const_mul c1 _) (Integrable.const_mul c2 _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
      have hl := outPsi_linear hG (x := nx x Q) hq (cA i x Q) (cB i x Q ε) (le_of_lt hT)
      simp only [smul_eq_mul, struckS]
      rw [hl]; ring
    have e4 : mellin (struckF th.nf f i x Q) (-ε) = cA i x Q * mellin (outPsi (edgeDens th.nf f) (nx x Q) (nq x Q) 1 0) (-ε) -
        regCoef i x * mellin (regPsi th.nf f x Q) (-ε) := by
      unfold mellin
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (Integrable.const_mul c1 _) (Integrable.const_mul c3 _)]
      refine setIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
      simp only [smul_eq_mul, struckF]
      ring
    rw [e3, e4]; ring
  filter_upwards [hall, hJv σV σH, hrv σV σH] with ε e1 e2 e3
  refine (congrArg₂ (· - ·) e2 e3).trans ?_
  rw [mul_assoc (FR.couplingFactor μ ε 2), ← e1]
  ring

/-- **[P5.V.1.S4.c2]** The factors `μ^{2ε}` and `P̃(ε)` at `ε = 0`. -/
theorem factors_at_zero {μ : ℝ} (hμ : 0 < μ) : AnalyticAt ℂ (fun ε => FR.couplingFactor μ ε 2) 0 ∧
    FR.couplingFactor μ 0 2 = 1 ∧ DifferentiableAt ℂ CatEarsResidue.poleFactor 0 ∧ CatEarsResidue.poleFactor 0 = Real.pi := by
  have hμC : (μ : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 hμ
  refine ⟨?_, by simp [FR.couplingFactor], ?_, by simp [CatEarsResidue.poleFactor]⟩
  · unfold FR.couplingFactor
    exact analyticAt_const.cpow (analyticAt_const.mul analyticAt_id) hμC
  · have h4 : (4 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have g1 : DifferentiableAt ℂ (fun ε : ℂ => (4 * Real.pi : ℂ) ^ ε) 0 := differentiableAt_id.const_cpow (.inl h4)
    have g2 : DifferentiableAt ℂ (fun ε : ℂ => Gamma (1 + ε)) 0 := by
      refine DifferentiableAt.comp (0 : ℂ) (g := Gamma) (f := fun ε : ℂ => 1 + ε) (differentiableAt_Gamma _ fun m => ?_)
        ((differentiableAt_const _).add differentiableAt_id)
      intro h
      have := congrArg Complex.re h
      simp at this
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact ((differentiableAt_const _).mul g1).mul g2

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.S4.c3] The limit of the three cuts** at every `Q > 0`, on every labelling: the final-state pole of the real cut
cancels against the two virtual cuts. -/
theorem struck_tendsto (hξ : th.gaugeParam = 1) (ren : MSbarScheme th radialDimReg) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hQ : 0 < Q) (hμ : 0 < μ) (σV : Equiv.Perm (Fin 5)) (σH : Equiv.Perm (Fin 12)) :
    Tendsto (fun ε => remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f)
        ((struckCut f true false).relabel σV σH) i x Q μ ε +
      (remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((struckCut f true true).relabel σV σH) i x Q μ ε +
        remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((struckCut f false false).relabel σV σH) i x Q μ ε))
      (𝓝[≠] 0) (𝓝 (struckLim (th.charge f) th.nf f i x Q μ)) := by
  obtain ⟨hq, -⟩ := struck_dens_props th.nf f i hx hx1 hQ
  have hB : 0 < 2 * nq x Q := by linarith
  obtain ⟨k1, k2⟩ := kin_edge ren.ct f i x Q μ
  obtain ⟨H₁, H₂, a1, a2, v1, v2, hE⟩ := struck_real_expand f i ren hx hx1 hQ hμ
  obtain ⟨hcf, hcf0, hPd, hP0⟩ := factors_at_zero hμ
  have hcan := struck_pole_cancel th f ren.ct i hx hx1 hQ μ
  simp only [k1, k2] at hcan
  obtain ⟨z1, z2⟩ := coef_edge ren.ct f i x Q μ (ε := 0) zero_ne_one
  rw [z1, z2, outPsi_linear (struckDens_edge th.nf f) hq _ _ le_rfl, hP0] at hcan
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hcan' : struckN (struckC (th.charge f)) 0 * (struckF th.nf f i x Q 0 + cB i x Q 0 * struckS th.nf f x Q 0) =
      Real.pi * vtxResidue ren.ct (edgeQuarkTarget th.nf f) true f i x Q μ := by
    rw [← hcan]; unfold struckF struckS; ring
  have hR : vtxResidue ren.ct (edgeQuarkTarget th.nf f) true f i x Q μ = (Real.pi : ℂ)⁻¹ *
      (struckN (struckC (th.charge f)) 0 * (struckF th.nf f i x Q 0 + cB i x Q 0 * struckS th.nf f x Q 0)) := by
    rw [hcan', inv_mul_cancel_left₀ hπ]
  have hNa := analyticAt_struckN (th.charge f)
  have hmain := struck_pole_limit (W := fun ε => remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f)
        ((struckCut f true false).relabel σV σH) i x Q μ ε +
      (remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((struckCut f true true).relabel σV σH) i x Q μ ε +
        remainderValueDExt radialDimReg th ren.ct (edgeQuarkTarget th.nf f) ((struckCut f false false).relabel σV σH) i x Q μ ε))
    (c := fun ε => FR.couplingFactor μ ε 2 * struckN (struckC (th.charge f)) ε) (b := cB i x Q) (P := CatEarsResidue.poleFactor)
    (H₁ := H₁) (H₂ := H₂) (φ₁ := struckF th.nf f i x Q 0) (φ₂ := struckS th.nf f x Q 0)
    (R := vtxResidue ren.ct (edgeQuarkTarget th.nf f) true f i x Q μ) hB
    (hcf.fun_mul hNa).differentiableAt.hasDerivAt (analyticAt_cB i x Q).differentiableAt.hasDerivAt hPd.hasDerivAt
    a1.continuousAt a2.continuousAt (by
      rw [hcf0, hP0, one_mul, hcan']) (by
      filter_upwards [hE σV σH, remainder_virtual ren.ct (edgeQuarkTarget th.nf f) f i x Q μ hξ hμ true σV σH,
        remainder_virtual ren.ct (edgeQuarkTarget th.nf f) f i x Q μ hξ hμ false σV σH] with ε e1 e4 e5
      rw [e4, e5]
      refine (congrArg (· + _) ((remainder_real ren.ct (edgeQuarkTarget th.nf f) f i x Q μ ε σV σH).trans e1)).trans ?_
      ring)
  refine hmain.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [v1, v2, hR]
  rw [hcf0, one_mul]
  rfl

end DISFact.NonVac
