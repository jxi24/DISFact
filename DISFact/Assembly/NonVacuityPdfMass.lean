import DISFact.Assembly.OrderTwoLadderFubini
import DISFact.Assembly.NonVacuityLimit
import DISFact.Regions.EdgeWitness

/-!
# Chapter 8: the `(k⁻, k_T)` integrand of the PDF graphs of the witness

`NOTES/plan-nonvacuity.md`, task P. The density of the witness [P5.V.1.W4] is `(1 - k⁺)² G(k⁻, k_T)` for
`0 < k⁺ ≤ 1`, with `G = 6 ψ(k⁻)² e^{-2(|k⁻| + k_T²)}`. The order-two PDF graphs contain powers `V^{-ε}` of
`V = z k_T² - 2 X k⁻`. This file gives bounds of `G V^{-ε}`, of its change with `z`, and of `G z² k_T² V^{-1-ε}`, uniform in
`‖ε‖ ≤ 1`: the ramp `ψ(k⁻)` compensates `1/V` at `k⁻ = 0`.
-/

namespace DISFact

open Complex Filter Topology MeasureTheory Set OrderTwo

namespace NonVacuityPdf

/-- **[P5.V.1.P2.d1]** The `(k⁻, k_T)` factor of the density of the witness. -/
noncomputable def wG (k : LF.Momentum) : ℝ := 6 * spacelikeCutoff k.1 ^ 2 * Real.exp (-2 * (|k.1| + ‖k.2‖ ^ 2))

/-- **[P5.V.1.P2.d2]** The mass `V = z k_T² - 2 X k⁻`. -/
noncomputable def wV (X z : ℝ) (k : LF.Momentum) : ℝ := z * ‖k.2‖ ^ 2 - 2 * X * k.1

/-- **[P5.V.1.P2.d3]** `G V^{-ε}`. -/
noncomputable def wP (X z : ℝ) (ε : ℂ) (k : LF.Momentum) : ℂ := (wG k : ℂ) * ((wV X z k : ℝ) : ℂ) ^ (-ε)

/-- **[P5.V.1.P2.d4]** `G z² k_T² V^{-1-ε}`. -/
noncomputable def wQ (X z : ℝ) (ε : ℂ) (k : LF.Momentum) : ℂ :=
  (wG k : ℂ) * (((z ^ 2 * ‖k.2‖ ^ 2 : ℝ) : ℂ) * ((wV X z k : ℝ) : ℂ) ^ (-1 - ε))

/-- **[P5.V.1.P2.d5]** The constant of the bounds. -/
noncomputable def wK (X : ℝ) : ℝ := 256 * (6 * (2 + 1 / (2 * X)))

/-- **[P5.V.1.P2.h1]** `t^a ≤ 1 + t + 1/t` for `|a| ≤ 1`. -/
theorem rpow_le_three {t a : ℝ} (ht : 0 < t) (ha : |a| ≤ 1) : t ^ a ≤ 1 + t + t⁻¹ := by
  have hi := inv_pos.2 ht
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  rcases le_total 1 t with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    rw [Real.rpow_one] at this; linarith
  · have := Real.rpow_le_rpow_of_exponent_ge ht h h1
    rw [Real.rpow_neg_one] at this; linarith

/-- **[P5.V.1.P2.h2]** `G` is not negative. -/
theorem wG_nonneg (k : LF.Momentum) : 0 ≤ wG k := by unfold wG; positivity

/-- **[P5.V.1.P2.h2a]** If `G` is not 0, then `k⁻ < 0`. -/
theorem wG_neg {k : LF.Momentum} (h : wG k ≠ 0) : k.1 < 0 :=
  neg_of_spacelikeCutoff_ne_zero fun h0 => h (by simp [wG, h0])

/-- **[P5.V.1.P2.h2b]** The constant of the bounds is not negative. -/
theorem wK_nonneg {X : ℝ} (hX : 0 < X) : 0 ≤ wK X := by unfold wK; positivity

/-- **[P5.V.1.P2.h3]** Bounds of `V` for `k⁻ < 0`. -/
theorem wV_bounds {X z : ℝ} (hX : 0 < X) (hX1 : X ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1) {k : LF.Momentum} (hk : k.1 < 0) :
    2 * X * |k.1| ≤ wV X z k ∧ z * ‖k.2‖ ^ 2 ≤ wV X z k ∧ wV X z k ≤ 2 * (|k.1| + ‖k.2‖ ^ 2) ∧ 0 < wV X z k := by
  have h2 := sq_nonneg ‖k.2‖
  have h3 : 0 < X * -k.1 := mul_pos hX (by linarith)
  unfold wV
  rw [abs_of_neg hk]
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_right hz1 h2, mul_le_mul_of_nonneg_right hX1 (by linarith : 0 ≤ -k.1)]

/-- **[P5.V.1.P2.h4]** The main bound: `G (1 + V + 1/V)` is below an integrable function. -/
theorem wG_mul_le {X v : ℝ} (hX : 0 < X) {k : LF.Momentum} (hk : k.1 < 0) (h1 : 2 * X * |k.1| ≤ v)
    (h2 : v ≤ 2 * (|k.1| + ‖k.2‖ ^ 2)) : wG k * (1 + v + v⁻¹) ≤ wK X * legDom k := by
  have ha : 0 < |k.1| := abs_pos.2 hk.ne
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h1
  set s := |k.1| + ‖k.2‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hψ0 : 0 ≤ spacelikeCutoff k.1 := le_min zero_le_one (le_max_left _ _)
  have hψ1 : spacelikeCutoff k.1 ≤ 1 := min_le_left _ _
  have hψ2 : spacelikeCutoff k.1 ≤ |k.1| := by
    rw [abs_of_neg hk]; exact (min_le_right _ _).trans (max_le (by linarith) le_rfl)
  have hψ3 : spacelikeCutoff k.1 ^ 2 ≤ 1 := pow_le_one₀ hψ0 hψ1
  have hψ4 : spacelikeCutoff k.1 ^ 2 ≤ |k.1| := by nlinarith
  have hi : spacelikeCutoff k.1 ^ 2 * v⁻¹ ≤ 1 / (2 * X) := by
    calc _ ≤ |k.1| * (2 * X * |k.1|)⁻¹ := mul_le_mul hψ4 (inv_anti₀ (by positivity) h1) (by positivity) ha.le
      _ = _ := by field_simp
  have hj : spacelikeCutoff k.1 ^ 2 * (1 + v) ≤ 1 + 2 * s := by nlinarith
  have hexp : Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring
  have he1 : (1 + 2 * s) * Real.exp (-s) ≤ 2 := by
    have h := Real.add_one_le_exp s
    have h' : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-s)]
  have he2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 := Real.exp_pos (-s)
  have hc : 0 ≤ 1 / (2 * X) := by positivity
  have h3 : wG k * (1 + v + v⁻¹) ≤ 6 * (2 + 1 / (2 * X)) * Real.exp (-s) := by
    unfold wG
    rw [← hs, hexp]
    calc _ = 6 * ((spacelikeCutoff k.1 ^ 2 * (1 + v)) * Real.exp (-s) +
          (spacelikeCutoff k.1 ^ 2 * v⁻¹) * Real.exp (-s)) * Real.exp (-s) := by ring
      _ ≤ 6 * (2 + 1 / (2 * X)) * Real.exp (-s) := by
        gcongr
        · exact (mul_le_mul_of_nonneg_right hj he0.le).trans he1
        · exact (mul_le_mul hi he2 he0.le hc).trans (mul_one _).le
  refine le_legDom k (mul_nonneg (wG_nonneg k) (by positivity)) ?_
  have h4 : legSize k ^ 4 * Real.exp (-s) ≤ 256 := by
    have e : legSize k = 1 + s := by unfold legSize; rw [hs]; ring
    have h5 : 1 + s ≤ 4 * Real.exp (s / 4) := by linarith [Real.add_one_le_exp (s / 4)]
    have h6 : (1 + s) ^ 4 ≤ 256 * Real.exp s := by
      calc (1 + s) ^ 4 ≤ (4 * Real.exp (s / 4)) ^ 4 := by gcongr
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    rw [e]
    calc _ ≤ 256 * Real.exp s * Real.exp (-s) := by gcongr
      _ = 256 := by rw [mul_assoc, ← Real.exp_add]; simp
  have h7 : 0 ≤ legSize k ^ 4 := by unfold legSize; positivity
  calc _ ≤ 6 * (2 + 1 / (2 * X)) * Real.exp (-s) * legSize k ^ 4 := by gcongr
    _ = 6 * (2 + 1 / (2 * X)) * (legSize k ^ 4 * Real.exp (-s)) := by ring
    _ ≤ 6 * (2 + 1 / (2 * X)) * 256 := by gcongr
    _ = wK X := by unfold wK; ring

/-- **[P5.V.1.P2.h4a]** The majorant is not negative. -/
theorem legDom_nonneg' (k : LF.Momentum) : 0 ≤ legDom k := by
  have := le_legDom (a := 0) (C := 1) k le_rfl (by simp)
  linarith

variable {X z : ℝ} {ε : ℂ}

/-- **[P5.V.1.P2.h5]** The norm of a power of `V`. -/
theorem norm_wV_cpow_le {v : ℝ} (hv : 0 < v) (hε : ‖ε‖ ≤ 1) : ‖(v : ℂ) ^ (-ε)‖ ≤ 1 + v + v⁻¹ := by
  rw [norm_cpow_eq_rpow_re_of_pos hv]
  exact rpow_le_three hv (by rw [neg_re, abs_neg]; exact (abs_re_le_norm ε).trans hε)

/-- **[P5.V.1.P2.a] Bound of `G V^{-ε}`.** -/
theorem norm_wP_le (hX : 0 < X) (hX1 : X ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1) (hε : ‖ε‖ ≤ 1) (k : LF.Momentum) :
    ‖wP X z ε k‖ ≤ wK X * legDom k := by
  by_cases h0 : wG k = 0
  · simp only [wP, h0, ofReal_zero, zero_mul, norm_zero]; exact mul_nonneg (wK_nonneg hX) (legDom_nonneg' k)
  obtain ⟨h1, -, h3, h4⟩ := wV_bounds hX hX1 hz hz1 (wG_neg h0)
  unfold wP
  rw [norm_mul, norm_real, Real.norm_of_nonneg (wG_nonneg k)]
  exact (mul_le_mul_of_nonneg_left (norm_wV_cpow_le h4 hε) (wG_nonneg k)).trans (wG_mul_le hX (wG_neg h0) h1 h3)

/-- **[P5.V.1.P2.b] Bound of `G z² k_T² V^{-1-ε}`.** -/
theorem norm_wQ_le (hX : 0 < X) (hX1 : X ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1) (hε : ‖ε‖ ≤ 1) (k : LF.Momentum) :
    ‖wQ X z ε k‖ ≤ wK X * legDom k := by
  by_cases h0 : wG k = 0
  · simp only [wQ, h0, ofReal_zero, zero_mul, norm_zero]; exact mul_nonneg (wK_nonneg hX) (legDom_nonneg' k)
  obtain ⟨h1, h2, h3, h4⟩ := wV_bounds hX hX1 hz hz1 (wG_neg h0)
  have hvc : ((wV X z k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  have h5 : ‖((z ^ 2 * ‖k.2‖ ^ 2 : ℝ) : ℂ) * ((wV X z k : ℝ) : ℂ) ^ (-1 - ε)‖ ≤ 1 + wV X z k + (wV X z k)⁻¹ := by
    rw [sub_eq_add_neg, cpow_add _ _ hvc, cpow_neg_one, ← mul_assoc, norm_mul, ← ofReal_inv, ← ofReal_mul, norm_real,
      Real.norm_of_nonneg (by positivity)]
    have h6 : z ^ 2 * ‖k.2‖ ^ 2 * (wV X z k)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h4]
      nlinarith [mul_nonneg hz.le (sq_nonneg ‖k.2‖)]
    exact (mul_le_mul h6 (norm_wV_cpow_le h4 hε) (norm_nonneg _) zero_le_one).trans (one_mul _).le
  unfold wQ
  rw [norm_mul, norm_real, Real.norm_of_nonneg (wG_nonneg k)]
  exact (mul_le_mul_of_nonneg_left h5 (wG_nonneg k)).trans (wG_mul_le hX (wG_neg h0) h1 h3)

/-- **[P5.V.1.P2.c] Change of `G V^{-ε}` between `z` and 1.** -/
theorem norm_wP_sub_le (hX : 0 < X) (hX1 : X ≤ 1) (hz : X ≤ z) (hz1 : z ≤ 1) (hε : ‖ε‖ ≤ 1) (k : LF.Momentum) :
    ‖wP X z ε k - wP X 1 ε k‖ ≤ X⁻¹ * wK X * (1 - z) * legDom k := by
  have hz' : 0 ≤ 1 - z := sub_nonneg.2 hz1
  by_cases h0 : wG k = 0
  · simp only [wP, h0, ofReal_zero, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hX.le) (wK_nonneg hX)) hz') (legDom_nonneg' k)
  have hk := wG_neg h0
  set f : ℝ → ℂ := fun w => wP X w ε k with hf
  have hd : ∀ w ∈ Icc z 1, HasDerivWithinAt f
      ((wG k : ℂ) * (((‖k.2‖ ^ 2 : ℝ) : ℂ) * (-ε * ((wV X w k : ℝ) : ℂ) ^ (-ε - 1)))) (Icc z 1) w := by
    intro w hw
    obtain ⟨-, -, -, h4⟩ := wV_bounds hX hX1 (hX.trans_le (hz.trans hw.1)) hw.2 hk
    have e1 : HasDerivAt (fun w : ℝ => ((wV X w k : ℝ) : ℂ)) ((‖k.2‖ ^ 2 : ℝ) : ℂ) w := by
      have : HasDerivAt (fun w : ℝ => wV X w k) (‖k.2‖ ^ 2) w := by
        unfold wV
        simpa using ((hasDerivAt_id w).mul_const (‖k.2‖ ^ 2)).sub_const (2 * X * k.1)
      exact this.ofReal_comp
    have e2 : HasDerivAt (fun x : ℂ => x ^ (-ε)) (-ε * ((wV X w k : ℝ) : ℂ) ^ (-ε - 1)) ((wV X w k : ℝ) : ℂ) := by
      have := (hasDerivAt_id ((wV X w k : ℝ) : ℂ)).cpow_const (c := -ε) (.inl h4)
      simpa only [id_eq, mul_one] using this
    have e3 : HasDerivAt (fun w : ℝ => ((wV X w k : ℝ) : ℂ) ^ (-ε))
        (-ε * ((wV X w k : ℝ) : ℂ) ^ (-ε - 1) * ((‖k.2‖ ^ 2 : ℝ) : ℂ)) w :=
      HasDerivAt.comp (h₂ := fun x : ℂ => x ^ (-ε)) w e2 e1
    rw [mul_comm (((‖k.2‖ ^ 2 : ℝ) : ℂ))]
    exact (e3.const_mul (wG k : ℂ)).hasDerivWithinAt
  have hb : ∀ w ∈ Icc z 1, ‖(wG k : ℂ) * (((‖k.2‖ ^ 2 : ℝ) : ℂ) * (-ε * ((wV X w k : ℝ) : ℂ) ^ (-ε - 1)))‖ ≤
      X⁻¹ * (wK X * legDom k) := by
    intro w hw
    have hw0 := hX.trans_le (hz.trans hw.1)
    obtain ⟨h1, h2, h3, h4⟩ := wV_bounds hX hX1 hw0 hw.2 hk
    have hvc : ((wV X w k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
    have h6 : ‖k.2‖ ^ 2 * (wV X w k)⁻¹ ≤ X⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ h4, ← div_eq_inv_mul, le_div_iff₀ hX]
      nlinarith [mul_le_mul_of_nonneg_right (hz.trans hw.1) (sq_nonneg ‖k.2‖)]
    have h5 : ‖((‖k.2‖ ^ 2 : ℝ) : ℂ) * (-ε * ((wV X w k : ℝ) : ℂ) ^ (-ε - 1))‖ ≤
        X⁻¹ * (1 + wV X w k + (wV X w k)⁻¹) := by
      rw [cpow_sub _ _ hvc, cpow_one, show ((‖k.2‖ ^ 2 : ℝ) : ℂ) * (-ε * (((wV X w k : ℝ) : ℂ) ^ (-ε) / ((wV X w k : ℝ) : ℂ))) =
        ((‖k.2‖ ^ 2 * (wV X w k)⁻¹ : ℝ) : ℂ) * (-ε * ((wV X w k : ℝ) : ℂ) ^ (-ε)) by push_cast; ring, norm_mul, norm_mul,
        norm_real, Real.norm_of_nonneg (by positivity), norm_neg]
      refine mul_le_mul h6 ?_ (by positivity) (by positivity)
      exact (mul_le_mul hε (norm_wV_cpow_le h4 hε) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    rw [norm_mul, norm_real, Real.norm_of_nonneg (wG_nonneg k)]
    calc _ ≤ wG k * (X⁻¹ * (1 + wV X w k + (wV X w k)⁻¹)) := mul_le_mul_of_nonneg_left h5 (wG_nonneg k)
      _ = X⁻¹ * (wG k * (1 + wV X w k + (wV X w k)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (wG_mul_le hX hk h1 h3) (by positivity)
  have h := (convex_Icc z 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (right_mem_Icc.2 hz1) (left_mem_Icc.2 hz1)
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hz']
  ring

/-! ### Measurability and dependence on `ε` -/

/-- **[P5.V.1.P2.h6]** `G` is continuous. -/
theorem continuous_wG : Continuous wG := by
  unfold wG spacelikeCutoff
  fun_prop

/-- **[P5.V.1.P2.h7]** Joint measurability in `(p, (k⁻, k_T))` with `z = X/p`. -/
theorem measurable_wP (X : ℝ) (ε : ℂ) : Measurable fun y : ℝ × LF.Momentum => wP X (X / y.1) ε y.2 := by
  have h1 := continuous_wG.measurable
  unfold wP wV
  fun_prop

/-- **[P5.V.1.P2.h7a]** Measurability of `G V^{-ε}` at `z = 1`. -/
theorem measurable_wP_one (X : ℝ) (ε : ℂ) : Measurable (wP X 1 ε) := by
  have h1 := continuous_wG.measurable
  unfold wP wV
  fun_prop

/-- **[P5.V.1.P2.h7b]** Joint measurability of the second integrand. -/
theorem measurable_wQ (X : ℝ) (ε : ℂ) : Measurable fun y : ℝ × LF.Momentum => wQ X (X / y.1) ε y.2 := by
  have h1 := continuous_wG.measurable
  unfold wQ wV
  fun_prop

/-- **[P5.V.1.P2.h8]** Both integrands are entire in `ε`. -/
theorem differentiable_wP (hX : 0 < X) (hX1 : X ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1) (k : LF.Momentum) :
    Differentiable ℂ fun ε => wP X z ε k := by
  by_cases h0 : wG k = 0
  · simp only [wP, h0, ofReal_zero, zero_mul]; exact differentiable_const _
  obtain ⟨-, -, -, h4⟩ := wV_bounds hX hX1 hz hz1 (wG_neg h0)
  have hvc : ((wV X z k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  exact fun ε => (differentiableAt_id.neg.const_cpow (.inl hvc)).const_mul _

/-- **[P5.V.1.P2.h8a]** The second integrand is entire in `ε`. -/
theorem differentiable_wQ (hX : 0 < X) (hX1 : X ≤ 1) (hz : 0 < z) (hz1 : z ≤ 1) (k : LF.Momentum) :
    Differentiable ℂ fun ε => wQ X z ε k := by
  by_cases h0 : wG k = 0
  · simp only [wQ, h0, ofReal_zero, zero_mul]; exact differentiable_const _
  obtain ⟨-, -, -, h4⟩ := wV_bounds hX hX1 hz hz1 (wG_neg h0)
  have hvc : ((wV X z k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  exact fun ε => (((differentiableAt_id.const_sub (-1)).const_cpow (.inl hvc)).const_mul _).const_mul _

/-- **[P5.V.1.P2.d6]** The `(k⁻, k_T)` integral at `z = 1`, analytic at `ε = 0`. -/
noncomputable def wI (X : ℝ) (ε : ℂ) : ℂ := ∫ k, wP X 1 ε k

/-- **[P5.V.1.P2.d]** `G V^{-ε}` at `z = 1` is a dominated holomorphic family. -/
theorem dominated_wP_one (hX : 0 < X) (hX1 : X ≤ 1) :
    DR.DominatedHolo (volume : Measure LF.Momentum) (fun ε => wP X 1 ε) (fun k => wK X * legDom k) 1 where
  pos := one_pos
  bound_integrable := integrable_legDom.const_mul _
  meas := fun ε _ => (measurable_wP_one X ε).aestronglyMeasurable
  holo := .of_forall fun k => (differentiable_wP hX hX1 one_pos le_rfl k).differentiableOn
  bound := .of_forall fun k _ hε => norm_wP_le hX hX1 one_pos le_rfl (mem_ball_zero_iff.1 hε).le k

/-- **[P5.V.1.P2.h9]** At `ε = 0` the power is 1 and only `G` remains. -/
theorem wP_zero (X z : ℝ) (k : LF.Momentum) : wP X z 0 k = wG k := by simp [wP]

/-- **[P5.V.1.P2.h9a]** The value of [P5.V.1.P2.d6] at `ε = 0`. -/
theorem wI_zero (X : ℝ) : wI X 0 = ∫ k, (wG k : ℂ) := by simp only [wI, wP_zero]

end NonVacuityPdf

end DISFact
