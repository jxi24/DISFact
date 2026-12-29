import DISFact.Assembly.NonVacuityLow
import DISFact.Assembly.NonVacuityPdfLadder

/-!
# Chapter 8: power bound of the handbag remainder of the witness of [P5.V.1]

`NOTES/plan-nonvacuity.md`, task Z. The exact handbag with the Lipschitz witness is, up to a term `O(1/Q²)`, the integral
of the target weight at `k⁺ = x_N + k_T²/(2(k⁻ + s))`, `s = q⁻`. The approximated handbag has `k⁺ = x`. The weight is
Lipschitz in `k⁺ > 0`, so the difference is `O(1/Q²)`.
-/

namespace DISFact

open Filter Topology MeasureTheory CtGraphs _root_.DISFact.GE NonVacuityPdf

namespace NonVacuityZero

variable {th : QCDTheory}

/-- **[P5.V.1.Z3.d1]** The target weight: `(1 - p)² ψ(k⁻)² exp(-2(|k⁻| + k_T²))` for `0 < p`, with `(1 - p)` cut at 0. -/
noncomputable def tw (p : ℝ) (y : ℝ × TPlane) : ℝ := (max 0 (1 - p)) ^ 2 * (wG y / 6)

/-- **[P5.V.1.Z3.d2]** The dominating function `exp(-|k⁻|) exp(-k_T²)`. -/
noncomputable def gd (y : ℝ × TPlane) : ℝ := Real.exp (-|y.1|) * Real.exp (-1 * ‖y.2‖ ^ 2)

/-- **[P5.V.1.Z3.h6a]** `exp(-|u|)` is integrable. -/
theorem integrable_exp_abs : Integrable fun u : ℝ => Real.exp (-|u|) := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg u)
  rw [sq_abs] at h
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith [abs_nonneg u]

/-- **[P5.V.1.Z3.h6b]** `exp(-k_T²)` is integrable. -/
theorem integrable_gauss : Integrable fun v : TPlane => Real.exp (-1 * ‖v‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := TPlane) (b := 1) (by simp) 0 0).norm
  refine h.congr (ae_of_all _ fun v => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- **[P5.V.1.Z3.h6]** The dominating function is integrable. -/
theorem integrable_gd : Integrable gd := by
  rw [Measure.volume_eq_prod]
  exact integrable_exp_abs.mul_prod integrable_gauss

/-- **[P5.V.1.Z3.h7]** `G/6 ≤ exp(-2(|k⁻| + k_T²))`. -/
theorem wG_le (y : ℝ × TPlane) : wG y / 6 ≤ Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) := by
  have h1 : spacelikeCutoff y.1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_spacelikeCutoff_le _)
  have h2 := Real.exp_pos (-2 * (|y.1| + ‖y.2‖ ^ 2))
  unfold wG
  nlinarith

/-- **[P5.V.1.Z3.h8]** Bounds and Lipschitz property of the weight for `p, p' > 0`. -/
theorem tw_bounds {p p' : ℝ} (hp : 0 < p) (hp' : 0 < p') (y : ℝ × TPlane) :
    0 ≤ tw p y ∧ tw p y ≤ Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) ∧
      |tw p y - tw p' y| ≤ 2 * |p - p'| * Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) := by
  have h0 : 0 ≤ wG y / 6 := div_nonneg (wG_nonneg y) (by norm_num)
  have hG := wG_le y
  have hE := Real.exp_pos (-2 * (|y.1| + ‖y.2‖ ^ 2))
  have a0 : 0 ≤ max 0 (1 - p) := le_max_left _ _
  have a1 : max 0 (1 - p) ≤ 1 := max_le zero_le_one (by linarith)
  have b0 : 0 ≤ max 0 (1 - p') := le_max_left _ _
  have b1 : max 0 (1 - p') ≤ 1 := max_le zero_le_one (by linarith)
  have hl : |max 0 (1 - p) - max 0 (1 - p')| ≤ |p - p'| := by
    refine (abs_max_sub_max_le_max 0 (1 - p) 0 (1 - p')).trans (max_le (by simp) ?_)
    rw [show (1 - p) - (1 - p') = -(p - p') by ring, abs_neg]
  refine ⟨mul_nonneg (sq_nonneg _) h0, ?_, ?_⟩
  · unfold tw; nlinarith [mul_le_mul (pow_le_one₀ a0 a1 : max 0 (1 - p) ^ 2 ≤ 1) hG h0 zero_le_one]
  · have e : tw p y - tw p' y = (max 0 (1 - p) - max 0 (1 - p')) * ((max 0 (1 - p) + max 0 (1 - p')) * (wG y / 6)) := by
      unfold tw; ring
    rw [e, abs_mul, abs_of_nonneg (mul_nonneg (add_nonneg a0 b0) h0), mul_comm 2, mul_assoc]
    refine mul_le_mul hl (mul_le_mul (by linarith) hG h0 zero_le_two) (mul_nonneg (add_nonneg a0 b0) h0) (abs_nonneg _)

/-- **[P5.V.1.Z3.h9]** The exponential weight is below the dominating function, also with a factor `k_T²`. -/
theorem exp_le_gd (y : ℝ × TPlane) :
    Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) ≤ Real.exp (-|y.1|) * gd y ∧
      ‖y.2‖ ^ 2 * Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) ≤ gd y := by
  have e : Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) = Real.exp (-|y.1|) * (gd y * Real.exp (-‖y.2‖ ^ 2)) := by
    unfold gd; simp only [← Real.exp_add]; congr 1; ring
  have g0 : 0 ≤ gd y := by unfold gd; positivity
  have h1 : Real.exp (-‖y.2‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖y.2‖])
  have h2 : Real.exp (-|y.1|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg y.1])
  have h3 : ‖y.2‖ ^ 2 * Real.exp (-‖y.2‖ ^ 2) ≤ 1 := by
    have := Real.add_one_le_exp (‖y.2‖ ^ 2)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  have p1 := Real.exp_pos (-|y.1|)
  have p2 := Real.exp_pos (-‖y.2‖ ^ 2)
  rw [e]
  constructor
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right g0 h1) p1.le
  · calc ‖y.2‖ ^ 2 * (Real.exp (-|y.1|) * (gd y * Real.exp (-‖y.2‖ ^ 2)))
        = Real.exp (-|y.1|) * (gd y * (‖y.2‖ ^ 2 * Real.exp (-‖y.2‖ ^ 2))) := by ring
      _ ≤ 1 * (gd y * 1) := by gcongr
      _ = gd y := by ring

/-- **[P5.V.1.Z3.h10]** Pointwise comparison of the exact weight, `k⁺ = A + k_T²/(2(k⁻ + s))` for `k⁻ + s > 0`, with the
approximated one, `k⁺ = x`. -/
theorem tw_compare {x A s : ℝ} (hx : 0 < x) (hA : 0 < A) (hs : 0 < s) (y : ℝ × TPlane) :
    |(if 0 < y.1 + s then tw (‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A) y else 0) - tw x y| ≤ (2 * |A - x| + 4 / s) * gd y := by
  obtain ⟨g1, g2⟩ := exp_le_gd y
  have g0 : 0 ≤ gd y := by unfold gd; positivity
  have hE := Real.exp_pos (-2 * (|y.1| + ‖y.2‖ ^ 2))
  have k0 := sq_nonneg ‖y.2‖
  have p1 : Real.exp (-|y.1|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg y.1])
  have hEg : Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) ≤ gd y := g1.trans (mul_le_of_le_one_left g0 p1)
  obtain ⟨t0, t1, -⟩ := tw_bounds hx hx y
  by_cases h : -(s / 2) ≤ y.1
  · have hu : 0 < y.1 + s := by linarith
    have hK : 0 ≤ ‖y.2‖ ^ 2 / (2 * (y.1 + s)) := by positivity
    have hK' : ‖y.2‖ ^ 2 / (2 * (y.1 + s)) ≤ ‖y.2‖ ^ 2 / s := div_le_div_of_nonneg_left k0 hs (by linarith)
    rw [ite_eq_left hu]
    refine ((tw_bounds (by linarith) hx y).2.2).trans ?_
    have h1 : |‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A - x| ≤ |A - x| + ‖y.2‖ ^ 2 / s := by
      rw [add_sub_assoc, add_comm]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hK]))
    calc 2 * |‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A - x| * Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2))
        ≤ 2 * (|A - x| + ‖y.2‖ ^ 2 / s) * Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) := by gcongr
      _ = 2 * |A - x| * Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) +
          2 / s * (‖y.2‖ ^ 2 * Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2))) := by ring
      _ ≤ 2 * |A - x| * gd y + 4 / s * gd y := by gcongr; norm_num
      _ = _ := by ring
  · have hm : s / 2 ≤ |y.1| := by rw [abs_of_neg (by linarith)]; linarith
    have h2 : Real.exp (-|y.1|) ≤ 2 / s := by
      have h3 := Real.add_one_le_exp (s / 2)
      calc Real.exp (-|y.1|) ≤ Real.exp (-(s / 2)) := Real.exp_le_exp.2 (by linarith)
        _ = (Real.exp (s / 2))⁻¹ := Real.exp_neg _
        _ ≤ (s / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = 2 / s := by rw [inv_div]
    have h3 : Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) ≤ 2 / s * gd y := g1.trans (mul_le_mul_of_nonneg_right h2 g0)
    have h4 : |(if 0 < y.1 + s then tw (‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A) y else 0) - tw x y| ≤
        Real.exp (-2 * (|y.1| + ‖y.2‖ ^ 2)) := by
      split_ifs with hu
      · obtain ⟨u0, u1, -⟩ := tw_bounds (p := ‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A) (by positivity) hx y
        rw [abs_le]; constructor <;> linarith
      · rw [zero_sub, abs_neg, abs_of_nonneg t0]; exact t1
    refine h4.trans (h3.trans (mul_le_mul_of_nonneg_right ?_ g0))
    have : 2 / s ≤ 4 / s := by gcongr; norm_num
    linarith [abs_nonneg (A - x)]

/-- **[P5.V.1.Z3.h11]** The weight at fixed `k⁺ > 0` is integrable. -/
theorem integrable_tw {x : ℝ} (hx : 0 < x) : Integrable (tw x) := by
  refine integrable_gd.mono' ((continuous_const.mul (continuous_wG.div_const _)).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  obtain ⟨t0, t1, -⟩ := tw_bounds hx hx y
  obtain ⟨g1, -⟩ := exp_le_gd y
  rw [Real.norm_eq_abs, abs_of_nonneg t0]
  exact t1.trans (g1.trans (mul_le_of_le_one_left (by unfold gd; positivity)
    (Real.exp_le_one_iff.2 (by linarith [abs_nonneg y.1]))))

/-- **[P5.V.1.Z3.h12]** The traces with `γ⁻`: `tr(γ⁻ v̸) = 4 v⁻`, and `tr(γ⁻ P̸ v̸ P̸) = 2 v⁺` for `P = (1, 1/2, 0_T)`. -/
theorem trace_gammaMinus_slash (v : LC) :
    (∑ a : Fin 4, ∑ b : Fin 4, gammaMinus a b * DiracModel4.γ (cvec v) b a) = 4 * (v.minus : ℂ) ∧
      (∑ a : Fin 4, ∑ b : Fin 4, gammaMinus a b * (DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) * DiracModel4.γ (cvec v) *
        DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩)) b a) = 2 * (v.plus : ℂ) := by
  have h2 : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := fun h => by rw [h] at h2; norm_num at h2
  have key : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (∑ a : Fin 4, ∑ b : Fin 4, gammaMinus a b * M b a) =
      (DiracModel4.γ (cvec ⟨1, 0, 0⟩) * M).trace := fun M => by
    rw [gamma_cvec_minus]; rfl
  have g1 : ∀ w : LC, DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec w) = (w.minus : ℂ) := fun w => by
    simp [DiracModel4.g, DiracModel4.η, cvec, LC.toMink]
    field_simp
    linear_combination (-(w.minus : ℂ)) * h2
  have g2 : ∀ w : LC, DiracModel4.g (cvec ⟨1, 1 / 2, 0⟩) (cvec w) = (w.minus : ℂ) + (w.plus : ℂ) / 2 := fun w => by
    simp [DiracModel4.g, DiracModel4.η, cvec, LC.toMink]
    field_simp
    linear_combination (-(2 * (w.minus : ℂ) + w.plus)) * h2
  have hP : DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) * DiracModel4.γ (cvec v) * DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) =
      (2 * DiracModel4.g (cvec ⟨1, 1 / 2, 0⟩) (cvec v)) • DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) -
        DiracModel4.g (cvec ⟨1, 1 / 2, 0⟩) (cvec ⟨1, 1 / 2, 0⟩) • DiracModel4.γ (cvec v) := by
    have hc : DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) * DiracModel4.γ (cvec v) = _ :=
      (DiracModelD.rules 4).slash_mul_slash (cvec ⟨1, 1 / 2, 0⟩) (cvec v)
    have hq : DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) * DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) = _ :=
      (DiracModelD.rules 4).slash_mul_self (cvec ⟨1, 1 / 2, 0⟩)
    rw [hc, sub_mul, ← Algebra.smul_def]
    refine congrArg₂ (· - ·) rfl ?_
    refine (mul_assoc _ _ _).trans ((congrArg (_ * ·) hq).trans ?_)
    rw [← Algebra.commutes, ← Algebra.smul_def]
    rfl
  constructor
  · rw [key, RegionReal.trace_two, g1]
  · rw [key, hP, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      RegionReal.trace_two, RegionReal.trace_two, g1, g1, g2, g2, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

/-! ### The exact cut integral -/

/-- **[P5.V.1.Z3.d3]** Spin and colour labels of the quark leg pair. -/
def sp {nf : ℕ} (f : Fin nf) (x : Fin 3 × Fin 4 × Fin 4) : ∀ j : Fin 2,
    (([(.quark f, true), (.antiquark f, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx :=
  Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)

/-- **[P5.V.1.Z3.d3]** Colour labels. -/
def co {nf : ℕ} (f : Fin nf) (x : Fin 3 × Fin 4 × Fin 4) : ∀ j : Fin 2,
    (([(.quark f, true), (.antiquark f, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx :=
  Fin.cons x.1 (Fin.cons x.1 finZeroElim)

/-- **[P5.V.1.Z3.d4]** Amplitude of the witness on the pair. -/
noncomputable abbrev ea {nf : ℕ} (f : Fin nf) : (Fin 3 × Fin 4 × Fin 4) → ℝ × ℝ × TPlane → ℂ :=
  legAmp (edgeQuarkTarget nf f) (.quark f) (.antiquark f) (sp f) (co f)

/-- **[P5.V.1.Z3.h13]** The amplitude is the weight times `γ⁻`. -/
theorem ea_eq {nf : ℕ} (f : Fin nf) {p : ℝ} (hp : 0 < p) (y : ℝ × TPlane) (x : Fin 3 × Fin 4 × Fin 4) :
    ea f x (p, y.1, y.2) = (tw p y : ℂ) * gammaMinus x.2.1 x.2.2 := by
  obtain ⟨w, h1, h2, h3⟩ := edge_amp f hp y
  have hw : w = (tw p y : ℂ) := by
    unfold tw
    rcases lt_or_ge p 1 with h | h
    · rw [h1 h, max_eq_right (by linarith)]; push_cast; ring
    · rw [h2 h, max_eq_left (by linarith)]; simp
  rw [← hw]
  exact h3 x.2.1 x.2.2 x.1

/-- **[P5.V.1.Z3.d5]** The functional with `Σ γ⁻ φ(v) = v⁻`. -/
noncomputable def φm (x : Fin 3 × Fin 4 × Fin 4) : (Fin 4 → ℂ) →L[ℂ] ℂ := (1 / 12 : ℂ) • slashEntry x.2.2 x.2.1

/-- **[P5.V.1.Z3.h14]** The spin and colour sum with [P5.V.1.Z3.d5]. -/
theorem sum_φm (v : LC) : ∑ x : Fin 3 × Fin 4 × Fin 4, gammaMinus x.2.1 x.2.2 * φm x (cvec v) = (v.minus : ℂ) := by
  have h := (trace_gammaMinus_slash v).1
  have e : ∀ x : Fin 3 × Fin 4 × Fin 4, gammaMinus x.2.1 x.2.2 * φm x (cvec v) =
      1 / 12 * (gammaMinus x.2.1 x.2.2 * DiracModel4.γ (cvec v) x.2.2 x.2.1) := fun x => by
    simp only [φm, slashEntry, smul_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Matrix.entryLinearMap_apply, smul_eq_mul]
    ring
  simp only [e, ← Finset.mul_sum, Fintype.sum_prod_type, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **[P5.V.1.Z3.d6]** The dominating function of the part `∝ p⁺`. -/
noncomputable def dp (p : LF.Momentum) : ℝ := (Set.Ioo (0 : ℝ) 1).indicator 1 p.1 * Real.exp (-1 * ‖p.2‖ ^ 2)

/-- **[P5.V.1.Z3.h15]** It is integrable. -/
theorem integrable_dp : Integrable dp := by
  change Integrable _ (volume : Measure (ℝ × TPlane))
  rw [Measure.volume_eq_prod]
  exact ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).mul_prod integrable_gauss

/-- **[P5.V.1.Z3.h16]** The two photon coefficients of the projector at `d = 4`. -/
noncomputable def ps (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) (x Q μr : ℝ) : ℂ × ℂ :=
  photonSplit 4 (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).projectorP
    (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).q Q i

/-- **[P5.V.1.Z3.h17a]** The spin and colour sum of `γ⁻` with the Born matrix. -/
theorem spinSum_edge (v : LC) (t c a b : ℂ) :
    ∑ z : Fin 3 × Fin 4 × Fin 4, t * gammaMinus z.2.1 z.2.2 * (c • ((-a) • photonChainMat 4 (cvec ⟨1, 1 / 2, 0⟩) (cvec v) .metric +
      b • photonChainMat 4 (cvec ⟨1, 1 / 2, 0⟩) (cvec v) .momenta)) z.2.2 z.2.1 =
        t * (3 * c * (8 * a * (v.minus : ℂ) + 2 * b * (v.plus : ℂ))) := by
  obtain ⟨t1, t2⟩ := trace_gammaMinus_slash v
  have e : ∀ z : Fin 3 × Fin 4 × Fin 4, t * gammaMinus z.2.1 z.2.2 *
      (c • ((-a) • photonChainMat 4 (cvec ⟨1, 1 / 2, 0⟩) (cvec v) .metric +
        b • photonChainMat 4 (cvec ⟨1, 1 / 2, 0⟩) (cvec v) .momenta)) z.2.2 z.2.1 =
      t * c * (2 * a * (gammaMinus z.2.1 z.2.2 * DiracModel4.γ (cvec v) z.2.2 z.2.1) + b *
        (gammaMinus z.2.1 z.2.2 * (DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩) * DiracModel4.γ (cvec v) *
          DiracModel4.γ (cvec ⟨1, 1 / 2, 0⟩)) z.2.2 z.2.1)) := fun z => by
    simp only [photonChainMat, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_prod_type, t1, t2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **[P5.V.1.Z3.h17b]** `P = (1, 1/2, 0_T)` for the witness. -/
theorem edge_P (nf : ℕ) (f : Fin nf) : (edgeQuarkTarget nf f).P = ⟨1, 1 / 2, 0⟩ := by
  simp [TargetSubgraph.P, edgeQuarkTarget, spacelikeQuarkTarget, TargetSubgraph.mulMomWeight, gaussQuarkTarget,
    TargetSubgraph.mulWeight, gaussTarget]

/-- **[P5.V.1.Z3.h17]** The exact cut integrand: a part `∝ p⁻` and a part bounded by [P5.V.1.Z3.d6]. -/
theorem ctCurrentVal_edge (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (Q μr : ℝ)
    (p : LF.Momentum) :
    let k := disKin th ct (edgeQuarkTarget th.nf f) i x Q μr
    ‖ctCurrentVal k f 4 p - 24 * (th.charge f : ℂ) ^ 2 * (ps ct f i x Q μr).1 *
        bornCutFun (ea f) φm (-k.q.plus) k.q.minus p‖ ≤
      6 * Real.pi * ‖(th.charge f : ℂ) ^ 2 * (ps ct f i x Q μr).2‖ * dp p := by
  intro k
  have hA : k.q.plus < 0 := disKin_q_plus_neg ct _ i Q μr hx
  by_cases hp : 0 < p.1
  swap
  · have h0 : LF.cutFactor p.1 = 0 := by simp [LF.cutFactor, hp]
    simp only [ctCurrentVal, bornCutFun, h0, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero, norm_zero]
    have : 0 ≤ dp p := mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
    positivity
  set y : ℝ × TPlane := (LF.onShellMinus p.1 p.2 - k.q.minus, p.2) with hy
  set t := tw (p.1 + -k.q.plus) y with ht
  have hpos : 0 < p.1 + -k.q.plus := by linarith
  have hm : CtGraphs.legMom k.q p = ⟨p.1 + -k.q.plus, y.1, y.2⟩ := by
    obtain ⟨h1, h2, h3⟩ := legMom_comps k.q rfl p
    calc CtGraphs.legMom k.q p = ⟨(CtGraphs.legMom k.q p).plus, (CtGraphs.legMom k.q p).minus, (CtGraphs.legMom k.q p).perp⟩ := rfl
      _ = _ := by rw [h1, h2, h3]; rfl
  have hamp : ∀ z, handbagAmp k f (CtGraphs.legMom k.q p) (CtGraphs.legMom k.q p) z = (t : ℂ) * gammaMinus z.2.1 z.2.2 := fun z => by
    rw [hm]; exact ea_eq f hpos y z
  have hX : bornCutFun (ea f) φm (-k.q.plus) k.q.minus p = (LF.cutFactor p.1 : ℂ) * (t * (LF.onShellMinus p.1 p.2 : ℂ)) := by
    unfold bornCutFun
    congr 1
    have e : ∀ z, ea f z (p.1 + -k.q.plus, LF.onShellMinus p.1 p.2 - k.q.minus, p.2) = (t : ℂ) * gammaMinus z.2.1 z.2.2 :=
      fun z => ea_eq f hpos y z
    simp only [e, mul_assoc, ← Finset.mul_sum, sum_φm]
    rfl
  have hV : ctCurrentVal k f 4 p = (LF.cutFactor p.1 : ℂ) * (t * (3 * (th.charge f : ℂ) ^ 2 *
      (8 * (ps ct f i x Q μr).1 * (LF.onShellMinus p.1 p.2 : ℂ) + 2 * (ps ct f i x Q μr).2 * (p.1 : ℂ)))) := by
    refine congrArg ((LF.cutFactor p.1 : ℂ) * ·) ((Finset.sum_congr rfl fun z _ => ?_).trans
      (spinSum_edge (LF.onShell p) t ((th.charge f : ℂ) ^ 2) (ps ct f i x Q μr).1 (ps ct f i x Q μr).2))
    rw [hamp, ← edge_P th.nf f]
    rfl
  have hc : (LF.cutFactor p.1 : ℂ) * (p.1 : ℂ) = Real.pi := by
    rw [← Complex.ofReal_mul, LF.cutFactor, ite_eq_left hp, div_mul_cancel₀ _ hp.ne']
  have hd : ctCurrentVal k f 4 p - 24 * (th.charge f : ℂ) ^ 2 * (ps ct f i x Q μr).1 *
      bornCutFun (ea f) φm (-k.q.plus) k.q.minus p =
        ((6 * Real.pi : ℝ) : ℂ) * ((th.charge f : ℂ) ^ 2 * (ps ct f i x Q μr).2) * (t : ℂ) := by
    rw [hX, hV]
    push_cast
    linear_combination (6 * (th.charge f : ℂ) ^ 2 * (ps ct f i x Q μr).2 * t) * hc
  obtain ⟨u0, u1, -⟩ := tw_bounds hpos hpos y
  have ht' : t ≤ dp p := by
    unfold dp
    by_cases h1 : p.1 < 1
    · rw [Set.indicator_of_mem (show p.1 ∈ Set.Ioo (0 : ℝ) 1 from ⟨hp, h1⟩), Pi.one_apply, one_mul]
      refine u1.trans (Real.exp_le_exp.2 ?_)
      show -2 * (|y.1| + ‖p.2‖ ^ 2) ≤ _
      nlinarith [abs_nonneg y.1, sq_nonneg ‖p.2‖]
    · have : t = 0 := by rw [ht, tw, max_eq_left (by linarith)]; simp
      rw [this]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
  rw [hd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg u0]
  exact mul_le_mul_of_nonneg_left ht' (by positivity)

/-- **[P5.V.1.Z3.d7]** The exact weight in the variables `(k⁻, k_T)`. -/
noncomputable def ew (A s : ℝ) (y : ℝ × TPlane) : ℝ :=
  if 0 < y.1 + s then tw (‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A) y else 0

/-- **[P5.V.1.Z3.h18]** The pulled-back integrand is `π` times [P5.V.1.Z3.d7]. -/
theorem bornPull_edge {nf : ℕ} (f : Fin nf) {A : ℝ} (hA : 0 < A) (s : ℝ) (y : ℝ × TPlane) :
    bornPull (ea f) φm A s y = ((Real.pi * ew A s y : ℝ) : ℂ) := by
  unfold bornPull ew
  split_ifs with h
  · have e : ∀ z, ea f z (‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A, y.1, y.2) =
        (tw (‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A) y : ℂ) * gammaMinus z.2.1 z.2.2 := fun z => ea_eq f (by positivity) y z
    simp only [e, mul_assoc, ← Finset.mul_sum, sum_φm]
    have : ((y.1 + s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    push_cast at this ⊢
    field_simp
  · simp

/-- **[P5.V.1.Z3.h19]** The exact weight is integrable and below [P5.V.1.Z3.d2]. -/
theorem ew_facts {nf : ℕ} (f : Fin nf) {A s : ℝ} (hA : 0 < A) (hA1 : A < 1) :
    Integrable (ew A s) ∧ ∀ y, |ew A s y| ≤ gd y := by
  have hb : ∀ y, |ew A s y| ≤ gd y := fun y => by
    unfold ew
    have g0 : 0 ≤ gd y := by unfold gd; positivity
    split_ifs with h
    · obtain ⟨u0, u1, -⟩ := tw_bounds (p := ‖y.2‖ ^ 2 / (2 * (y.1 + s)) + A) (by positivity) hA y
      rw [abs_of_nonneg u0]
      exact u1.trans ((exp_le_gd y).1.trans (mul_le_of_le_one_left g0
        (Real.exp_le_one_iff.2 (by linarith [abs_nonneg y.1]))))
    · simpa using g0
  refine ⟨?_, hb⟩
  have hT := edgeQuarkTarget_collinearScaling nf f
  have hm := aestronglyMeasurable_bornPull (bornAmp_of_H3 hT (.quark f) (.antiquark f) (sp f) (co f)) φm hA
    (show A < (edgeQuarkTarget nf f).Pplus from hA1) s
  have hm2 : AEStronglyMeasurable (ew A s) := by
    refine ((Complex.continuous_re.comp_aestronglyMeasurable hm).const_mul Real.pi⁻¹).congr (ae_of_all _ fun y => ?_)
    show Real.pi⁻¹ * (bornPull (ea f) φm A s y).re = _
    rw [bornPull_edge f hA, Complex.ofReal_re]
    field_simp
  exact integrable_gd.mono' hm2 (ae_of_all _ hb)

/-- **[P5.V.1.Z3.h20]** The integral of the part `∝ p⁻`. -/
theorem integral_bornCut_edge (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (Q μr : ℝ)
    (h1 : -(disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).q.plus < 1) :
    let q := (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).q
    Integrable (bornCutFun (ea f) φm (-q.plus) q.minus) ∧
      ∫ p, bornCutFun (ea f) φm (-q.plus) q.minus p = ((Real.pi * ∫ y, ew (-q.plus) q.minus y : ℝ) : ℂ) := by
  intro q
  have hA : q.plus < 0 := disKin_q_plus_neg ct _ i Q μr hx
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  have i1 : Integrable (bornCutFun (ea f) φm (-q.plus) q.minus) := by
    refine (integrable_target_handbag_cut (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr) hT (.quark f) (.antiquark f)
      (sp f) (co f) φm hA rfl).congr (ae_of_all _ fun p => ?_)
    have hm : CtGraphs.legMom q p = ⟨p.1 + -q.plus, LF.onShellMinus p.1 p.2 - q.minus, p.2⟩ := by
      obtain ⟨h1, h2, h3⟩ := legMom_comps q rfl p
      calc CtGraphs.legMom q p = ⟨(CtGraphs.legMom q p).plus, (CtGraphs.legMom q p).minus, (CtGraphs.legMom q p).perp⟩ := rfl
        _ = _ := by rw [h1, h2, h3]; rfl
    simp only [bornCutFun, ea, legAmp]
    rw [show CtGraphs.legMom (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).q p = _ from hm]
    rfl
  have hp : bornPull (ea f) φm (-q.plus) q.minus = fun y => ((Real.pi * ew (-q.plus) q.minus y : ℝ) : ℂ) :=
    funext (bornPull_edge f (by linarith) _)
  have i2 : Integrable (bornPull (ea f) φm (-q.plus) q.minus) := by
    rw [hp]; exact ((ew_facts f (by linarith) h1).1.const_mul _).ofReal
  refine ⟨i1, ?_⟩
  rw [integral_bornCutFun_eq _ _ _ _ i1 i2, hp, integral_complex_ofReal, integral_const_mul]

/-! ### Coefficients and the bound -/

/-- **[P5.V.1.Z3.h21]** The Nachtmann variable for `m = 1`: `0 < x_N ≤ x` and `x - x_N ≤ 1/Q²`. -/
theorem xN_facts {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) :
    0 < xNachtmann 1 x Q ∧ xNachtmann 1 x Q ≤ x ∧ x - xNachtmann 1 x Q ≤ 1 / Q ^ 2 := by
  set r := Real.sqrt (1 + 4 * x ^ 2 * 1 ^ 2 / Q ^ 2) with hr
  have h1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith [show 0 ≤ 4 * x ^ 2 * 1 ^ 2 / Q ^ 2 by positivity])
  have h2 : r ^ 2 = 1 + 4 * x ^ 2 * 1 ^ 2 / Q ^ 2 := Real.sq_sqrt (by positivity)
  have hd : x - xNachtmann 1 x Q = x * (4 * x ^ 2 / Q ^ 2) / (1 + r) ^ 2 := by
    rw [xNachtmann, ← hr, show 4 * x ^ 2 / Q ^ 2 = r ^ 2 - 1 by rw [h2]; ring]
    field_simp
    ring
  have h3 : 0 ≤ x * (4 * x ^ 2 / Q ^ 2) := by positivity
  refine ⟨by rw [xNachtmann, ← hr]; positivity, ?_, ?_⟩
  · have : 0 ≤ x - xNachtmann 1 x Q := by rw [hd]; positivity
    linarith
  · rw [hd, div_le_iff₀ (by positivity)]
    have h4 : (4 : ℝ) ≤ (1 + r) ^ 2 := by nlinarith
    have h5 : x * x ^ 2 ≤ 1 := by nlinarith [mul_pos hx hx, mul_pos (mul_pos hx hx) hx]
    calc x * (4 * x ^ 2 / Q ^ 2) = 1 / Q ^ 2 * (4 * (x * x ^ 2)) := by ring
      _ ≤ 1 / Q ^ 2 * (1 + r) ^ 2 := by gcongr; linarith

/-- **[P5.V.1.Z3.d8]** The leading weight: 1 for `F1`, `2x` for `F2`. -/
def wr (i : StructFn) (x : ℝ) : ℝ := match i with
  | .F1 => 1
  | .F2 => 2 * x

/-- **[P5.V.1.Z3.h22]** The photon coefficients: `2a = w + O(1/Q²)`, `b = O(1/Q²)`. -/
theorem ps_bounds (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) {x Q : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q)
    (μr : ℝ) : ∃ a b : ℝ, ps ct f i x Q μr = ((a : ℂ), (b : ℂ)) ∧ |2 * a - wr i x| ≤ 8 / Q ^ 2 ∧ |b| ≤ 12 / Q ^ 2 := by
  have hPq : LC.dot (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).projectorP
      (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).q = Q ^ 2 / (2 * x) := dot_P_photonMom _ hx hQ.ne'
  have hPP : LC.dot (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).projectorP
      (disKin th ct (edgeQuarkTarget th.nf f) i x Q μr).projectorP = 1 := by
    change LC.dot (edgeQuarkTarget th.nf f).P (edgeQuarkTarget th.nf f).P = 1
    rw [edge_P]; norm_num [LC.dot]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hS : 0 < 4 * x ^ 2 + Q ^ 2 := by positivity
  have hSc : (4 * (x : ℂ) ^ 2 + (Q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hS.ne'
  have x3 : x ^ 3 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have x2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have hPt : (1 : ℂ) + ((Q ^ 2 / (2 * x) : ℝ) : ℂ) ^ 2 / (Q : ℂ) ^ 2 = (4 * (x : ℂ) ^ 2 + (Q : ℂ) ^ 2) / (4 * (x : ℂ) ^ 2) := by
    push_cast; field_simp; ring
  cases i with
  | F1 =>
    refine ⟨1 / 2, 2 * x ^ 2 / (4 * x ^ 2 + Q ^ 2), ?_, by
      have : (0 : ℝ) ≤ 8 / Q ^ 2 := by positivity
      simpa [wr] using this, ?_⟩
    · simp only [ps, photonSplit, hPq, hPP, Complex.ofReal_one]
      rw [hPt]
      refine Prod.ext (by push_cast; norm_num) ?_
      push_cast; field_simp; norm_num
    · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hS (by positivity)]
      nlinarith [sq_nonneg x, sq_nonneg Q, mul_nonneg (sub_nonneg.2 x2) (sq_nonneg Q)]
  | F2 =>
    refine ⟨x * Q ^ 2 / (4 * x ^ 2 + Q ^ 2), 12 * x ^ 3 * Q ^ 2 / (4 * x ^ 2 + Q ^ 2) ^ 2, ?_, ?_, ?_⟩
    · simp only [ps, photonSplit, hPq, hPP, Complex.ofReal_one]
      rw [hPt]
      refine Prod.ext ?_ ?_
      · push_cast; field_simp; norm_num
      · push_cast; field_simp; norm_num
    · have e : 2 * (x * Q ^ 2 / (4 * x ^ 2 + Q ^ 2)) - wr .F2 x = -(8 * x ^ 3 / (4 * x ^ 2 + Q ^ 2)) := by
        simp only [wr]; field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_div₀ (by norm_num) (by linarith) (by positivity) (by nlinarith [sq_nonneg x])
    · rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : Q ^ 2 * Q ^ 2 ≤ (4 * x ^ 2 + Q ^ 2) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg Q, mul_nonneg (sq_nonneg x) (sq_nonneg Q)]
      calc 12 * x ^ 3 * Q ^ 2 * Q ^ 2 = 12 * (x ^ 3 * (Q ^ 2 * Q ^ 2)) := by ring
        _ ≤ 12 * (1 * (4 * x ^ 2 + Q ^ 2) ^ 2) := by gcongr
        _ = _ := by ring

/-- **[P5.V.1.Z3.h23]** The tree value [R.15a.3.p2.v129d] of the witness. -/
theorem bornTreeT_edge (f : Fin th.nf) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    bornTreeT (edgeQuarkTarget th.nf f) f x = ((2 * Real.pi : ℂ) ^ 4)⁻¹ *
      (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))) * ((th.charge f : ℂ) ^ 2 * (1 / 2)) *
        (6 * ((∫ y, tw x y : ℝ) : ℂ)) := by
  have hq : ∀ (kT : TPlane) (m : ℝ), (edgeQuarkTarget th.nf f).treeQuarkDensity f ⟨x * (edgeQuarkTarget th.nf f).Pplus, m, kT⟩ =
      6 * ((tw x (m, kT) : ℝ) : ℂ) := fun kT m => by
    rw [show x * (edgeQuarkTarget th.nf f).Pplus = x from mul_one x, (edge_density f hx (m, kT)).1 hx1.le, tw,
      max_eq_right (by linarith)]
    push_cast; ring
  have ha : ∀ k, (edgeQuarkTarget th.nf f).treeAntiquarkDensity f k = 0 := fun k => by
    unfold TargetSubgraph.treeAntiquarkDensity
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    refine mul_eq_zero_of_right _ ?_
    by_contra h
    simpa using edge_onlyPair th.nf f _ _ _ _ h
  unfold bornTreeT
  congr 1
  simp only [hq, ha, integral_zero, add_zero, integral_const_mul]
  congr 1
  rw [← integral_complex_ofReal, Measure.volume_eq_prod]
  have hi := (integrable_tw hx).ofReal (𝕜 := ℂ)
  rw [Measure.volume_eq_prod] at hi
  exact (integral_prod_symm _ hi).symm

/-- **[P5.V.1.Z3.h24] The handbag remainder is `O(1/Q²)`** at `ε = 0`, for every `Q > 0`. -/
theorem bornSub_bound (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (μr : ℝ) :
    ∃ C : ℝ, ∀ Q : ℝ, 0 < Q → ‖bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0 -
      bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0‖ ≤ C * (1 / Q ^ 2) := by
  have hT := edgeQuarkTarget_collinearScaling th.nf f
  set E : ℂ := (th.charge f : ℂ) ^ 2 with hE
  set K0 : ℂ := ((2 * Real.pi : ℂ) ^ 4)⁻¹ * (1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ))) with hK0
  set G := ∫ y, gd y with hG
  set D := ∫ p, dp p with hD
  set Ji := ∫ y, tw x y with hJi
  have hG0 : 0 ≤ G := integral_nonneg fun y => by unfold gd; positivity
  have hD0 : 0 ≤ D := integral_nonneg fun p => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Real.exp_pos _).le
  refine ⟨‖3 * K0 * E‖ * (28 * G) + ‖handbagConst‖ * (6 * Real.pi * (‖E‖ * 12) * D), fun Q hQ => ?_⟩
  obtain ⟨a, b, hab, ha, hb⟩ := ps_bounds ct f i hx hx1 hQ μr
  obtain ⟨n0, n1, n2⟩ := xN_facts hx hx1 hQ
  set k := disKin th ct (edgeQuarkTarget th.nf f) i x Q μr with hk
  have hA : -k.q.plus = xNachtmann 1 x Q := by
    show - -(xNachtmann 1 x Q * 1) = _
    ring
  have hs : k.q.minus = Q ^ 2 / (2 * xNachtmann 1 x Q) := by
    show Q ^ 2 / (2 * xNachtmann 1 x Q * 1) = _
    rw [mul_one]
  obtain ⟨iX, hX⟩ := integral_bornCut_edge ct f i hx Q μr (by rw [← hk, hA]; linarith)
  rw [← hk] at iX hX
  set J := ∫ y, ew (-k.q.plus) k.q.minus y with hJ
  have iC : Integrable fun p => ctCurrentVal k f 4 p :=
    integrable_ctCurrentVal k hT f 4 (disKin_q_plus_neg ct _ i Q μr hx) rfl
  set R := ∫ p, (ctCurrentVal k f 4 p - 24 * E * (a : ℂ) * bornCutFun (ea f) φm (-k.q.plus) k.q.minus p) with hR
  have hsplit : ∫ p, ctCurrentVal k f 4 p = 24 * E * (a : ℂ) * ((Real.pi * J : ℝ) : ℂ) + R := by
    rw [hR, integral_sub iC (iX.const_mul _), integral_const_mul, hX]; ring
  have hRb : ‖R‖ ≤ 6 * Real.pi * (‖E‖ * (12 / Q ^ 2)) * D := by
    have h1 : ‖R‖ ≤ ∫ p, 6 * Real.pi * ‖E * (b : ℂ)‖ * dp p := by
      refine norm_integral_le_of_norm_le (integrable_dp.const_mul _) (ae_of_all _ fun p => ?_)
      have := ctCurrentVal_edge ct f i hx Q μr p
      rwa [hab] at this
    rw [integral_const_mul] at h1
    refine h1.trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hw : slopeWeight i (2 * x) = (wr i x : ℂ) := by cases i <;> simp [slopeWeight, wr]
  have hw0 : 0 ≤ wr i x ∧ wr i x ≤ 2 := by cases i <;> simp only [wr] <;> constructor <;> linarith
  have hid : bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0 -
      bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0 =
        3 * K0 * E * ((2 * a * J - wr i x * Ji : ℝ) : ℂ) + handbagConst * R := by
    rw [bornSumT_eq radialDimReg ct _ f i μr hT hx hx1 hQ.ne' zero_ne_one, hw, bornTreeT_edge f hx hx1, bornSum_edge, exactBorn,
      (evalD_handbag_eq radialDimReg ct _ f i x Q μr 0).1, show (4 - 2 * 0 : ℂ) = 4 by norm_num, hsplit, ← hK0, ← hE, ← hJi]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have hc : handbagConst = K0 * (1 / (4 * Real.pi : ℂ)) := by rw [handbagConst, hK0]; ring
    rw [hc]
    push_cast
    field_simp
    ring
  have hJb : |J| ≤ G := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le integrable_gd (ae_of_all _ (ew_facts f (by rw [hA]; exact n0) (by rw [hA]; linarith)).2)
  have hJd : |J - Ji| ≤ 10 / Q ^ 2 * G := by
    have hs0 : 0 < k.q.minus := by rw [hs]; positivity
    have hA0 : 0 < -k.q.plus := by rw [hA]; exact n0
    rw [hJ, hJi, ← integral_sub (ew_facts f hA0 (by rw [hA]; linarith)).1 (integrable_tw hx), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_gd.const_mul _) (ae_of_all _ (tw_compare hx hA0 hs0))).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_right ?_ hG0
    have e1 : |-k.q.plus - x| ≤ 1 / Q ^ 2 := by rw [hA, abs_sub_comm, abs_of_nonneg (by linarith)]; exact n2
    have e2 : 4 / k.q.minus ≤ 8 / Q ^ 2 := by
      rw [hs, show 4 / (Q ^ 2 / (2 * xNachtmann 1 x Q)) = 8 * xNachtmann 1 x Q / Q ^ 2 by field_simp; ring]
      gcongr; linarith
    calc 2 * |-k.q.plus - x| + 4 / k.q.minus ≤ 2 * (1 / Q ^ 2) + 8 / Q ^ 2 := by gcongr
      _ = 10 / Q ^ 2 := by ring
  have hmain : |2 * a * J - wr i x * Ji| ≤ 28 * G * (1 / Q ^ 2) := by
    rw [show 2 * a * J - wr i x * Ji = (2 * a - wr i x) * J + wr i x * (J - Ji) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hw0.1]
    calc |2 * a - wr i x| * |J| + wr i x * |J - Ji| ≤ 8 / Q ^ 2 * G + 2 * (10 / Q ^ 2 * G) :=
          add_le_add (mul_le_mul ha hJb (abs_nonneg _) (by positivity)) (mul_le_mul hw0.2 hJd (abs_nonneg _) zero_le_two)
      _ = _ := by ring
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul handbagConst, Complex.norm_real, Real.norm_eq_abs]
  calc ‖3 * K0 * E‖ * |2 * a * J - wr i x * Ji| + ‖handbagConst‖ * ‖R‖
      ≤ ‖3 * K0 * E‖ * (28 * G * (1 / Q ^ 2)) + ‖handbagConst‖ * (6 * Real.pi * (‖E‖ * (12 / Q ^ 2)) * D) := by gcongr
    _ = _ := by ring

/-- **[P5.V.1.Z3.h25]** The handbag remainder at `ε = 0` is power suppressed, with `p = 2` and no logarithm. -/
theorem isBigO_bornSub_edge (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (μr : ℝ) :
    (fun Q => bornSum radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0 -
      bornSumT radialDimReg ct (edgeQuarkTarget th.nf f) f i x Q μr 0) =O[atTop] powerScale (edgeQuarkTarget th.nf f).m 2 0 := by
  obtain ⟨C, hC⟩ := bornSub_bound ct f i hx hx1 μr
  refine Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop 0).mono fun Q hQ => (hC Q hQ).trans (le_of_eq ?_))
  have e : powerScale (edgeQuarkTarget th.nf f).m 2 0 Q = 1 / Q ^ 2 := by
    show (1 / Q) ^ (2 : ℝ) * _ ^ 0 = _
    rw [pow_zero, mul_one, Real.rpow_two, one_div_pow]
  rw [e, Real.norm_of_nonneg (by positivity)]

/-- **[P5.V.1.Z3] The clause of `GraphRemainderSuppressed` [P5.S.d2] at `k ≤ 1` for the witness**, for every scheme: at `k = 0`
the limit is `O((m/Q)²)`, at `k = 1` it is 0. -/
theorem graphClause_le_one (ct : CounterTerms th.nf) (f : Fin th.nf) {k : ℕ} (hk : k ≤ 1) (i : StructFn)
    (x : Set.Ioo (0 : ℝ) 1) (μr : ℝ) (G : FGraph th.nf) :
    ∃ L : ℝ → ℂ, (∃ p > (0 : ℝ), ∃ N : ℕ, L =O[atTop] powerScale (edgeQuarkTarget th.nf f).m p N) ∧
      ∀ᶠ Q in atTop, Tendsto (fun ε => ∑ s ∈ cutsOf th.nf k G,
        remainderValueDExt radialDimReg th ct (edgeQuarkTarget th.nf f) ⟨G, s⟩ i x Q μr ε) (𝓝[≠] 0) (𝓝 (L Q)) :=
  graphClause_le_one_of_bound ct f hk i x μr G ⟨2, two_pos, 0, isBigO_bornSub_edge ct f i x.2.1 x.2.2 μr⟩

end NonVacuityZero

end DISFact
