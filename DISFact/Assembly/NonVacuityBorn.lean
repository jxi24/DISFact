import DISFact.Assembly.NonVacuityLowBound

/-!
# Chapter 8: the structure function of the witness of [P5.V.1] at order `g_s⁰` is not 0

`NOTES/plan-nonvacuity.md`, task B. At `k = 0` the DIS sum has the limit `3!·6!` times the exact handbag at `ε = 0`.
It differs by `O(1/Q²)` from the tree value `w e_f² f⁰(x)` with `f⁰(x) > 0`. So it is not 0 for large `Q`.
-/

namespace DISFact

open Filter Topology MeasureTheory CtGraphs _root_.DISFact.GE NonVacuityPdf

namespace NonVacuityZero

variable {th : QCDTheory}

/-- **[P5.V.1.B1]** The integral of the target weight is positive for `0 < x < 1`. -/
theorem integral_tw_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < ∫ y, tw x y := by
  have hc : Continuous (tw x) := continuous_const.mul (continuous_wG.div_const _)
  refine (integral_pos_iff_support_of_nonneg (fun y => (tw_bounds hx hx y).1) (integrable_tw hx)).2 ?_
  refine hc.isOpen_support.measure_pos _ ⟨((-1 : ℝ), (0 : TPlane)), ?_⟩
  have h1 : 0 < max 0 (1 - x) := lt_max_of_lt_right (by linarith)
  have h2 : 0 < wG ((-1 : ℝ), (0 : TPlane)) := by
    have : spacelikeCutoff (-1) = 1 := by norm_num [spacelikeCutoff]
    unfold wG
    simp only [this]
    positivity
  exact (mul_pos (pow_pos h1 2) (div_pos h2 (by norm_num))).ne'

/-- **[P5.V.1.B2]** The tree value of the witness is not 0 if the charge is not 0. -/
theorem bornTreeT_edge_ne (f : Fin th.nf) (hf : th.charge f ≠ 0) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    bornTreeT (edgeQuarkTarget th.nf f) f x ≠ 0 := by
  rw [bornTreeT_edge f hx hx1]
  have h1 : ((∫ y, tw x y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (integral_tw_pos hx hx1).ne'
  have h2 : (th.charge f : ℂ) ≠ 0 := by exact_mod_cast hf
  have h3 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h4 : (Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ) ≠ 0 := by norm_num [Nat.factorial]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (one_div_ne_zero h4)) (mul_ne_zero (pow_ne_zero 2 h2) (by norm_num)))
    (mul_ne_zero (by norm_num) h1)
  exact inv_ne_zero (pow_ne_zero 4 (mul_ne_zero two_ne_zero h3))

/-- **[P5.V.1.B3]** The structure function of the witness at order `g_s⁰`. -/
theorem F_zero_edge (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q)
    (μr : ℝ) : F ren (edgeQuarkTarget th.nf f) 0 i x Q μr = ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) *
      bornSum radialDimReg ren.ct (edgeQuarkTarget th.nf f) f i x Q μr 0 := by
  rw [← disSum_zero_edge]
  exact (tendsto_disSum_zero_edge ren f i hx hQ μr).limUnder_eq

/-- **[P5.V.1.B4] The structure functions of the witness at order `g_s⁰` are not 0** for all large `Q`, for every scheme,
`i`, `0 < x < 1` and `μ_r`, if the charge of `f` is not 0. -/
theorem eventually_F_zero_ne (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (hf : th.charge f ≠ 0) (i : StructFn)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (μr : ℝ) :
    ∀ᶠ Q in atTop, F ren (edgeQuarkTarget th.nf f) 0 i x Q μr ≠ 0 := by
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  obtain ⟨C, hC⟩ := bornSub_bound ren.ct f i hx hx1 μr
  have h0 : Tendsto (fun Q : ℝ => C * (1 / Q ^ 2)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).const_mul C
    simpa [Function.comp_def] using this
  have hw : slopeWeight i (2 * x) ≠ 0 := by
    cases i
    · simp [slopeWeight]
    · simp [slopeWeight, hx.ne']
  have ht : 0 < ‖slopeWeight i (2 * x) * bornTreeT (edgeQuarkTarget th.nf f) f x‖ :=
    norm_pos_iff.2 (mul_ne_zero hw (bornTreeT_edge_ne f hf hx hx1))
  filter_upwards [h0.eventually_lt_const ht, eventually_gt_atTop 0] with Q h1 hQ h2
  rw [F_zero_edge ren f i hx hQ] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (by norm_num [Nat.factorial])
  have h4 := hC Q hQ
  rw [h3, bornSumT_eq radialDimReg ren.ct _ f i μr hT hx hx1 hQ.ne' zero_ne_one, zero_sub, norm_neg] at h4
  exact absurd h4 (not_le.2 h1)

/-- **[P5.V.1.B] The last clause of [P5.V.1]** for the witness and every scheme. -/
theorem exists_F_zero_ne (ren : MSbarScheme th radialDimReg) (f : Fin th.nf) (hf : th.charge f ≠ 0) :
    ∃ (i : StructFn) (x Q μr : ℝ), 0 < x ∧ x < 1 ∧ 0 < Q ∧ 0 < μr ∧ F ren (edgeQuarkTarget th.nf f) 0 i x Q μr ≠ 0 := by
  obtain ⟨Q, h, hQ⟩ := ((eventually_F_zero_ne ren f hf .F2 (x := 1 / 2) (by norm_num) (by norm_num) 1).and
    (eventually_gt_atTop 0)).exists
  exact ⟨.F2, 1 / 2, Q, 1, by norm_num, by norm_num, hQ, one_pos, h⟩

end NonVacuityZero

end DISFact
