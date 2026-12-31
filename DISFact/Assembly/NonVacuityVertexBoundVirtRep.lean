import DISFact.Assembly.NonVacuityVertexBoundVirtCont
import DISFact.Assembly.NonVacuityVertexBoundVar

/-!
# [P5.V.1.X10] The virtual vertex cut in the variables `z = (k⁻, k_T)`

`h = K⁻ = k⁻ + q⁻`, `K = K⁺ = k_T²/(2h)`. The density of the witness separates into the weight `bW z` and the profile `gk (X + K)`.
-/

namespace DISFact.NonVac

open Complex Set MeasureTheory Filter Topology _root_.DISFact.GE

/-- **[P5.V.1.X10.h21]** The substitution `K = s/h` on the half line. -/
theorem integral_inv_subst {s : ℝ} (hs : 0 < s) (f : ℝ → ℂ) :
    ∫ K in Ioi (0 : ℝ), f K = ∫ h in Ioi (0 : ℝ), ((s / h ^ 2 : ℝ) : ℂ) * f (s / h) := by
  have h1 := integral_comp_mul_left_Ioi f 0 hs
  have h2 := integral_comp_rpow_Ioi (fun t => f (s * t)) (p := -1) (by norm_num)
  rw [mul_zero] at h1
  have h3 : ∫ K in Ioi (0 : ℝ), f K = (s : ℂ) * ∫ t in Ioi (0 : ℝ), f (s * t) := by
    rw [h1, Complex.real_smul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hs.ne', ofReal_one, one_mul]
  rw [h3, ← h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun h hh => ?_
  have h0 : (0 : ℝ) < h := hh
  have e : h ^ ((-1 : ℝ) - 1) = (h ^ 2)⁻¹ := by
    rw [show ((-1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h0.le, Real.rpow_natCast]
  beta_reduce
  rw [e, Real.rpow_neg_one, Complex.real_smul, ← div_eq_mul_inv]
  push_cast
  simp
  ring_nf

/-- **[P5.V.1.X10.d18]** The integrand in `z = (k⁻, k_T)` without the weight `bW z`; `Φ` is a function of `K⁺`, `K⁻`. -/
noncomputable def vZ (X q : ℝ) (Φ : ℝ → ℝ → ℂ) (z : LF.Momentum) : ℂ :=
  if 0 < z.1 + q then ((gk (X + ‖z.2‖ ^ 2 / (2 * (z.1 + q))) * (‖z.2‖ ^ 2 / (2 * (z.1 + q) ^ 2)) : ℝ) : ℂ) *
    Φ (‖z.2‖ ^ 2 / (2 * (z.1 + q))) (z.1 + q) else 0

/-- **[P5.V.1.X10.14] The target integral in the variables `(k⁻, k_T)`.** -/
theorem target_rep (nf : ℕ) (f : Fin nf) (X q : ℝ) (Φ : ℝ → ℝ → ℂ)
    (im : Integrable fun m : LF.Momentum => vDens (edgeDens nf f) X q m * Φ (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X))))
    (iz : Integrable fun z : LF.Momentum => (bW z : ℂ) * vZ X q Φ z) :
    ∫ m : LF.Momentum, vDens (edgeDens nf f) X q m * Φ (m.1 - X) (‖m.2‖ ^ 2 / (2 * (m.1 - X))) =
      ∫ z : LF.Momentum, (bW z : ℂ) * vZ X q Φ z := by
  rw [Measure.volume_eq_prod] at im iz ⊢
  rw [integral_prod_symm _ im, integral_prod_symm _ iz]
  have h0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  refine integral_congr_ae (h0.mono fun v hv => ?_)
  obtain ⟨s, hs⟩ : ∃ s, s = ‖v‖ ^ 2 / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by have := norm_pos_iff.2 hv; rw [hs]; positivity
  have hT : ‖v‖ ^ 2 = 2 * s := by rw [hs]; ring
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun K => ((gk (X + K) * bW (s / K - q, v) : ℝ) : ℂ) * Φ K (s / K) := ⟨_, rfl⟩
  have e1 : ∫ p : ℝ, vDens (edgeDens nf f) X q (p, v) * Φ (p - X) (‖v‖ ^ 2 / (2 * (p - X))) = ∫ K in Ioi (0 : ℝ), F K := by
    rw [← integral_indicator measurableSet_Ioi]
    refine Eq.trans ?_ (integral_sub_right_eq_self (μ := volume) _ X)
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    unfold vDens
    dsimp only
    by_cases hK : 0 < p - X
    · rw [ite_eq_left hK, indicator_of_mem (mem_Ioi.2 hK), hF, edgeDens_weight, hT, mul_div_mul_left _ _ two_ne_zero]
      dsimp only
      rw [add_sub_cancel]
    · rw [ite_eq_right hK, indicator_of_notMem (by simpa using hK), zero_mul]
  have e2 : ∫ u : ℝ, (bW (u, v) : ℂ) * vZ X q Φ (u, v) = ∫ h in Ioi (0 : ℝ), ((s / h ^ 2 : ℝ) : ℂ) * F (s / h) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine Eq.trans ?_ (integral_add_right_eq_self (μ := volume) _ q)
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    unfold vZ
    dsimp only
    by_cases hK : 0 < u + q
    · have e3 : s / (s / (u + q)) = u + q := by field_simp
      rw [ite_eq_left hK, indicator_of_mem (mem_Ioi.2 hK), hF]
      dsimp only
      rw [e3, add_sub_cancel_right, hT, mul_div_mul_left _ _ two_ne_zero, mul_div_mul_left _ _ two_ne_zero]
      push_cast
      ring
    · rw [ite_eq_right hK, indicator_of_notMem (by simpa using hK), mul_zero]
  dsimp only
  rw [e1, e2, integral_inv_subst hs0]

/-- **[P5.V.1.X10.h22]** `J_n` is measurable in the mass. -/
theorem measurable_vJ (Q2 : ℝ) (n : ℕ) (ε : ℂ) : Measurable fun κ : ℝ => vJ κ Q2 n ε := by
  have h : Measurable fun p : ℝ × ℝ => (p.2 : ℂ) ^ n * ((virtM p.1 Q2 p.2 : ℝ) : ℂ) ^ (-1 - ε) := by
    unfold virtM
    exact (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2 : ℂ) ^ n).mul
      ((by fun_prop : Measurable fun p : ℝ × ℝ => ((p.2 * Q2 + (1 - p.2) * p.1 : ℝ) : ℂ)).pow_const _)
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable

/-- **[P5.V.1.X10.h23]** The integrand in `z` is measurable. -/
theorem measurable_vZ (X q : ℝ) {Φ : ℝ → ℝ → ℂ} (hΦ : Measurable fun v : ℝ × ℝ => Φ v.1 v.2) : Measurable (vZ X q Φ) := by
  unfold vZ
  have a1 : Measurable fun z : LF.Momentum => ‖z.2‖ ^ 2 / (2 * (z.1 + q)) := by fun_prop
  have a2 : Measurable fun z : LF.Momentum => ‖z.2‖ ^ 2 / (2 * (z.1 + q) ^ 2) := by fun_prop
  have a3 : Measurable fun z : LF.Momentum => z.1 + q := by fun_prop
  refine Measurable.ite (measurableSet_lt measurable_const a3) ?_ measurable_const
  exact (measurable_ofReal.comp ((gk_props.2.2.comp (a1.const_add X)).mul a2)).mul (hΦ.comp (a1.prodMk a3))

/-- **[P5.V.1.X10.h24]** The closed form is measurable in `(K⁺, K⁻)`. -/
theorem measurable_vE {c : ℂ → ℝ → ℝ → Fin 3 → Fin 3 → ℂ} {n : ℂ → ℝ → ℂ} {w : ℂ → ℝ → ℝ → ℂ × ℂ} (X q : ℝ) (ε : ℂ)
    (hc : ∀ i j, Continuous fun v : ℝ × ℝ => c ε v.1 v.2 i j) (hn : Continuous fun K => n ε K)
    (hw : Continuous fun v : ℝ × ℝ => w ε v.1 v.2) : Measurable fun v : ℝ × ℝ => vE c n w X q ε v.1 v.2 := by
  have j := fun k => (measurable_vJ (2 * X * q) k ε).comp
    (by fun_prop : Measurable fun v : ℝ × ℝ => 2 * v.1 * v.2 - 2 * (X + v.1) * (v.2 - q))
  have c1 := fun i k => (hc i k).measurable
  have c2 : Measurable fun v : ℝ × ℝ => n ε v.1 := (hn.comp continuous_fst).measurable
  have c3 : Measurable fun v : ℝ × ℝ => (w ε v.1 v.2).1 := (continuous_fst.comp hw).measurable
  have c4 : Measurable fun v : ℝ × ℝ => (w ε v.1 v.2).2 := (continuous_snd.comp hw).measurable
  have T : Measurable fun v : ℝ × ℝ => ((2 * v.1 * v.2 : ℝ) : ℂ) := by fun_prop
  have k : Measurable fun v : ℝ × ℝ => ((2 * v.1 * v.2 - 2 * (X + v.1) * (v.2 - q) : ℝ) : ℂ) := by fun_prop
  have d : Measurable fun v : ℝ × ℝ => (2 * (v.1 : ℂ) * ((X : ℂ) + v.1) ^ 2 * ε) := by fun_prop
  unfold vE vW
  simp only [Fin.sum_univ_three]
  have t := fun i : Fin 3 => (((c1 0 i).const_mul (-(1 - 2 * ε))).add (((c1 1 i).add ((c1 2 i).div_const 2)).const_mul ε)).mul (j i)
  exact ((((((t 0).add (t 1)).add (t 2)).add (((T.div_const 4).mul c2).mul (((j 1).const_mul _).add (k.mul ((j 0).sub (j 1)))))).sub
    (((c3.add (c4.div_const 2)).div_const 2).mul_const _))).div d

end DISFact.NonVac
