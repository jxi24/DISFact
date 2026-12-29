import DISFact.Assembly.NonVacuityPdfPole
import DISFact.Assembly.NonVacuityPdfZero

/-!
# Chapter 8: the pole of the quark PDF of the witness and its cancellation

`NOTES/plan-nonvacuity.md`, task P, steps P3 and P4. At `ε = 0` the integrals of [P5.V.1.P3] are elementary. With the
endpoint terms and the field counterterm of the operator the coefficient of `1/ε` is `(P_qq ⊗ f⁰)(X)`, with the full plus
distribution, and the renormalization factor removes it.
-/

namespace DISFact

open Complex Filter Topology MeasureTheory Set OrderTwo

namespace NonVacuityPdf

/-! ### The endpoint factor -/

/-- **[P5.V.1.P4.h1]** `Γ'(2) = 1 + Γ'(1)`. -/
theorem hasDerivAt_Gamma_two : ∃ g : ℂ, HasDerivAt Gamma g 1 ∧ HasDerivAt Gamma (1 + g) 2 := by
  have h1 : DifferentiableAt ℂ Gamma 1 := differentiableAt_Gamma_one
  refine ⟨deriv Gamma 1, h1.hasDerivAt, ?_⟩
  have h2 : HasDerivAt (fun s : ℂ => s - 1) 1 2 := (hasDerivAt_id 2).sub_const 1
  have h3 : HasDerivAt (fun s : ℂ => Gamma (s - 1)) (deriv Gamma 1) 2 := by
    have : HasDerivAt Gamma (deriv Gamma 1) ((2 : ℂ) - 1) := by
      rw [show (2 : ℂ) - 1 = 1 by norm_num]; exact h1.hasDerivAt
    exact this.comp_sub_const 2 1
  have h4 := h2.mul h3
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [show (2 : ℂ) - 1 = 1 by norm_num, Gamma_one]; ring
  · filter_upwards [isOpen_ne.mem_nhds (by norm_num : (2 : ℂ) ≠ 1)] with s hs
    have := Gamma_add_one (s - 1) (sub_ne_zero.2 hs)
    rw [sub_add_cancel] at this
    exact this

/-- **[P5.V.1.P4.h1a]** `Γ` is analytic at 1. -/
theorem analyticAt_Gamma_one : AnalyticAt ℂ Gamma 1 := by
  refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) (fun s hs => ?_)
    ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
  refine (differentiableAt_Gamma _ fun m h => ?_).differentiableWithinAt
  have hs' : 0 < s.re := hs
  rw [h] at hs'; simp at hs'; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **[P5.V.1.P4.h1b]** `Γ` is analytic at 2. -/
theorem analyticAt_Gamma_two : AnalyticAt ℂ Gamma 2 := by
  refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) (fun s hs => ?_)
    ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp))
  refine (differentiableAt_Gamma _ fun m h => ?_).differentiableWithinAt
  have hs' : 0 < s.re := hs
  rw [h] at hs'; simp at hs'; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **[P5.V.1.P4.h2]** `Γ(1-ε)Γ(2-ε)/Γ(2-2ε) = 1 + ε + O(ε²)`. -/
theorem wB_facts : AnalyticAt ℂ wB 0 ∧ wB 0 = 1 ∧ HasDerivAt wB 1 0 := by
  have a1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (1 - ε)) 0 :=
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_one (by fun_prop) (by simp)
  have a2 : AnalyticAt ℂ (fun ε : ℂ => Gamma (2 - ε)) 0 :=
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_two (by fun_prop) (by simp)
  have a3 : AnalyticAt ℂ (fun ε : ℂ => Gamma (2 - 2 * ε)) 0 :=
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_two (by fun_prop) (by simp)
  refine ⟨(a1.mul a2).div a3 (by simp), by simp [wB], ?_⟩
  obtain ⟨g, h1, h2⟩ := hasDerivAt_Gamma_two
  have d1 : HasDerivAt (fun ε : ℂ => Gamma (1 - ε)) (g * -1) 0 :=
    HasDerivAt.comp (h₂ := Gamma) 0 (by simpa using h1) ((hasDerivAt_id (0 : ℂ)).const_sub 1)
  have d2 : HasDerivAt (fun ε : ℂ => Gamma (2 - ε)) ((1 + g) * -1) 0 :=
    HasDerivAt.comp (h₂ := Gamma) 0 (by simpa using h2) ((hasDerivAt_id (0 : ℂ)).const_sub 2)
  have d3 : HasDerivAt (fun ε : ℂ => Gamma (2 - 2 * ε)) ((1 + g) * -(2 * 1)) 0 :=
    HasDerivAt.comp (h₂ := Gamma) 0 (by simpa using h2) (((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 2)
  have d := (d1.mul d2).div d3 (by simp)
  refine d.congr_deriv ?_
  simp; ring

/-- **[P5.V.1.P4.d1]** The endpoint factor of real plus virtual graphs: `(Γ(1-ε)Γ(2-ε)/Γ(2-2ε) - (1-X)^{-ε})/ε`, with its
value at `ε = 0`. -/
noncomputable def endQ (X : ℝ) : ℂ → ℂ := dslope (fun ε => wB ε - ((1 - X : ℝ) : ℂ) ^ (-ε)) 0

/-- **[P5.V.1.P4.h3]** It is analytic at 0, with value `1 + ln(1 - X)`: the double pole cancels. -/
theorem endQ_facts {X : ℝ} (hX1 : X < 1) : AnalyticAt ℂ (endQ X) 0 ∧ endQ X 0 = 1 + Real.log (1 - X) ∧
    ∀ ε, ε ≠ 0 → endQ X ε = (wB ε - ((1 - X : ℝ) : ℂ) ^ (-ε)) / ε := by
  have h1 : 0 < 1 - X := sub_pos.2 hX1
  have hc : ((1 - X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  obtain ⟨b1, b2, b3⟩ := wB_facts
  have p1 : AnalyticAt ℂ (fun ε : ℂ => ((1 - X : ℝ) : ℂ) ^ (-ε)) 0 :=
    AnalyticAt.cpow analyticAt_const analyticAt_id.neg (ofReal_mem_slitPlane.2 h1)
  have ha : AnalyticAt ℂ (fun ε => wB ε - ((1 - X : ℝ) : ℂ) ^ (-ε)) 0 := b1.sub p1
  refine ⟨?_, ?_, fun ε hε => ?_⟩
  · obtain ⟨P, hP⟩ := ha
    exact ⟨_, hP.dslope_fslope⟩
  · have d : HasDerivAt (fun ε : ℂ => ((1 - X : ℝ) : ℂ) ^ (-ε)) (((1 - X : ℝ) : ℂ) ^ (-(0 : ℂ)) * log ((1 - X : ℝ) : ℂ) * -1) 0 :=
      (hasDerivAt_neg (0 : ℂ)).const_cpow (.inl hc)
    have d' : HasDerivAt (fun ε => wB ε - ((1 - X : ℝ) : ℂ) ^ (-ε)) _ 0 := b3.sub d
    unfold endQ
    rw [dslope_same, d'.deriv, ofReal_log h1.le]
    simp
  · unfold endQ
    rw [dslope_of_ne _ hε, slope_def_field, b2]
    simp

/-! ### The elementary integrals -/

/-- **[P5.V.1.P4.h4]** The integral `∫ G` of the witness. -/
noncomputable def wF : ℂ := ∫ k, (wG k : ℂ)

/-- **[P5.V.1.P4.h4a]** An integral over `(X, 1)` of a real integrand as an interval integral. -/
theorem integral_Ioo_ind {X : ℝ} (hX1 : X ≤ 1) {f : ℝ → ℂ} {g : ℝ → ℝ} (h : ∀ p ∈ Ioo X 1, f p = g p) :
    ∫ p, (Ioo X 1).indicator f p = ((∫ p in X..1, g p : ℝ) : ℂ) := by
  rw [integral_indicator measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo h, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hX1, ← intervalIntegral.integral_ofReal]

/-- **[P5.V.1.P4.h4b]** An interval integral from an antiderivative. -/
theorem integral_FTC {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ} (h : ∀ p ∈ Icc a b, HasDerivAt F (f p) p)
    (hc : ContinuousOn f (Icc a b)) : ∫ p in a..b, f p = F b - F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p hp => h p (by rwa [uIcc_of_le hab] at hp)) ?_
  exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

variable {X : ℝ}

/-- **[P5.V.1.P4.h5]** The subtracted Wilson integral at `ε = 0`. -/
theorem integral_subF_zero (hX : 0 < X) (hX1 : X < 1) :
    2 * ∫ y, subF X 0 y = ((2 * X * (1 - X) - 2 * X * (X - 2) * Real.log X : ℝ) : ℂ) * wF := by
  have e : subF X 0 = fun y : ℝ × LF.Momentum =>
      (Ioo X 1).indicator (fun p => wW X 0 p * (((1 - p) ^ 2 - (1 - X) ^ 2 : ℝ) : ℂ)) y.1 * (wG y.2 : ℂ) := by
    funext y
    unfold subF
    by_cases hp : y.1 ∈ Ioo X 1
    · simp only [indicator_of_mem hp, wP_zero]; push_cast; ring
    · simp only [indicator_of_notMem hp, zero_mul]
  have h1 : ∫ p, (Ioo X 1).indicator (fun p => wW X 0 p * (((1 - p) ^ 2 - (1 - X) ^ 2 : ℝ) : ℂ)) p =
      ((∫ p in X..1, X * (1 + (X - 2) * p⁻¹) : ℝ) : ℂ) := by
    refine integral_Ioo_ind hX1.le fun p hp => ?_
    obtain ⟨h0, -, -, -, h4, -, -, -, -, h9⟩ := z_facts hX hp
    unfold wW
    rw [sub_zero, cpow_neg_one, ← ofReal_inv, ← ofReal_mul, ← ofReal_mul]
    congr 1
    have e1 : 1 - X / p = (p - X) / p := by field_simp
    rw [e1]
    field_simp
    ring
  have h2 : ∫ p in X..1, X * (1 + (X - 2) * p⁻¹) = X * (1 + (X - 2) * Real.log 1) - X * (X + (X - 2) * Real.log X) := by
    refine integral_FTC (F := fun p => X * (p + (X - 2) * Real.log p)) hX1.le (fun p hp => ?_) ?_
    · exact ((hasDerivAt_id p).add ((Real.hasDerivAt_log (hX.trans_le hp.1).ne').const_mul _)).const_mul X
    · exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
        (continuousOn_inv₀.mono fun p hp => (hX.trans_le hp.1).ne')))
  have hm := integral_pm ((Ioo X 1).indicator (fun p => wW X 0 p * (((1 - p) ^ 2 - (1 - X) ^ 2 : ℝ) : ℂ))) fun k => (wG k : ℂ)
  rw [h1, h2] at hm
  rw [e]
  refine (congrArg (fun x : ℂ => 2 * x) hm).trans ?_
  rw [wF, Real.log_one]
  push_cast; ring

/-- **[P5.V.1.P4.h6]** The ladder integral at `ε = 0`. -/
theorem integral_ladF_zero (hX : 0 < X) (hX1 : X < 1) :
    ∫ y, ladF X 0 y = ((-5 / 2 + 2 * X + X ^ 2 / 2 - (1 + 2 * X) * Real.log X : ℝ) : ℂ) * wF := by
  have e : ladF X 0 = fun y : ℝ × LF.Momentum =>
      (Ioo X 1).indicator (fun p => (((1 - p) ^ 2 / p * (1 - X / p) : ℝ) : ℂ)) y.1 * (wG y.2 : ℂ) := by
    funext y
    unfold ladF
    by_cases hp : y.1 ∈ Ioo X 1
    · simp only [indicator_of_mem hp, wP_zero, neg_zero, cpow_zero]; push_cast; ring
    · simp only [indicator_of_notMem hp, zero_mul]
  have h1 := integral_Ioo_ind hX1.le (f := fun p => (((1 - p) ^ 2 / p * (1 - X / p) : ℝ) : ℂ))
    (g := fun p => (1 + 2 * X) * p⁻¹ - (2 + X) + p + X * -(p ^ 2)⁻¹) fun p hp => by
      have := (z_facts hX hp).1.ne'
      congr 1; field_simp; ring
  have h2 : ∫ p in X..1, ((1 + 2 * X) * p⁻¹ - (2 + X) + p + X * -(p ^ 2)⁻¹) =
      ((1 + 2 * X) * Real.log 1 - (2 + X) * 1 + 1 ^ 2 / 2 + X * (1 : ℝ)⁻¹) -
        ((1 + 2 * X) * Real.log X - (2 + X) * X + X ^ 2 / 2 + X * X⁻¹) := by
    refine integral_FTC (F := fun p => (1 + 2 * X) * Real.log p - (2 + X) * p + p ^ 2 / 2 + X * p⁻¹) hX1.le (fun p hp => ?_) ?_
    · have h0 := (hX.trans_le hp.1).ne'
      have d1 := (Real.hasDerivAt_log h0).const_mul (1 + 2 * X)
      have d2 := (hasDerivAt_id p).const_mul (2 + X)
      have d3 := (hasDerivAt_pow 2 p).div_const 2
      have d4 := (hasDerivAt_inv h0).const_mul X
      refine (((d1.sub d2).add d3).add d4).congr_deriv ?_
      norm_num
    · have h0 : ∀ p ∈ Icc X 1, p ≠ 0 := fun p hp => (hX.trans_le hp.1).ne'
      have h3 : ∀ p ∈ Icc X 1, p ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (h0 p hp)
      fun_prop (disch := assumption)
  have hm := integral_pm ((Ioo X 1).indicator (fun p => (((1 - p) ^ 2 / p * (1 - X / p) : ℝ) : ℂ))) fun k => (wG k : ℂ)
  rw [h1, h2] at hm
  rw [e]
  refine hm.trans ?_
  rw [wF, Real.log_one, mul_inv_cancel₀ hX.ne']
  push_cast; ring

/-- **[P5.V.1.P4.a] `P_qq ⊗ f⁰` in closed form** for `f⁰(t) = c (1 - t)²` on `[X, 1]`, with the plus distribution. -/
theorem conv_P0qq (hX : 0 < X) (hX1 : X < 1) {f : ℝ → ℂ} {c : ℂ} (hf : ∀ t ∈ Icc X 1, f t = c * ((1 - t) ^ 2 : ℝ)) (s : ℂ) :
    conv ⟨FR.P0qq.delta * s, fun z => FR.P0qq.plus z * s, fun z => FR.P0qq.reg z * s⟩ f X = s * (c * (2 * FR.CF *
      ((-1 + 3 / 2 * X ^ 2 - X ^ 4 / 2 - (1 - 2 * X + 2 * X ^ 2) * Real.log X +
        (1 - X) ^ 2 * (2 * Real.log (1 - X) + X + X ^ 2 / 2) : ℝ) : ℂ))) := by
  have hlt : ∀ z ∈ Icc (0 : ℝ) X, 1 - z ≠ 0 := fun z hz => by linarith [hz.2]
  have h4 : ∫ z in (0 : ℝ)..X, (1 + z ^ 2) / (1 - z) = (-2 * Real.log (1 - X) - X - X ^ 2 / 2) -
      (-2 * Real.log (1 - 0) - 0 - 0 ^ 2 / 2) := by
    refine integral_FTC (F := fun z => -2 * Real.log (1 - z) - z - z ^ 2 / 2) hX.le (fun z hz => ?_) ?_
    · have h0 := hlt z hz
      have d1 := (((hasDerivAt_id z).const_sub 1).log h0).const_mul (-2)
      refine ((d1.sub (hasDerivAt_id z)).sub ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv ?_
      simp only [id_eq]; field_simp; norm_num; ring
    · fun_prop (disch := assumption)
  have h3 : ∫ z in X..1, (z⁻¹ + z - 2 * X * ((z ^ 2)⁻¹ + z⁻¹ + 1 + z) + X ^ 2 * ((z ^ 3)⁻¹ + (z ^ 2)⁻¹ + 2 * z⁻¹ + 1 + z)) =
      (Real.log 1 + 1 ^ 2 / 2 - 2 * X * (-(1 : ℝ)⁻¹ + Real.log 1 + 1 + 1 ^ 2 / 2) +
        X ^ 2 * (-((1 : ℝ) ^ 2)⁻¹ / 2 - (1 : ℝ)⁻¹ + 2 * Real.log 1 + 1 + 1 ^ 2 / 2)) -
      (Real.log X + X ^ 2 / 2 - 2 * X * (-X⁻¹ + Real.log X + X + X ^ 2 / 2) +
        X ^ 2 * (-(X ^ 2)⁻¹ / 2 - X⁻¹ + 2 * Real.log X + X + X ^ 2 / 2)) := by
    refine integral_FTC (F := fun z => Real.log z + z ^ 2 / 2 - 2 * X * (-z⁻¹ + Real.log z + z + z ^ 2 / 2) +
        X ^ 2 * (-(z ^ 2)⁻¹ / 2 - z⁻¹ + 2 * Real.log z + z + z ^ 2 / 2)) hX1.le (fun z hz => ?_) ?_
    · have h0 := (hX.trans_le hz.1).ne'
      have l := Real.hasDerivAt_log h0
      have q := (hasDerivAt_pow 2 z).div_const 2
      have i := hasDerivAt_inv h0
      have j := (hasDerivAt_pow 2 z).inv (pow_ne_zero 2 h0)
      have u := hasDerivAt_id z
      refine (((l.add q).sub ((((i.neg.add l).add u).add q).const_mul (2 * X))).add
        (((((j.neg.div_const 2).sub i).add (l.const_mul 2)).add u |>.add q).const_mul (X ^ 2))).congr_deriv ?_
      field_simp; norm_num; ring
    · have h0 : ∀ p ∈ Icc X 1, p ≠ 0 := fun p hp => (hX.trans_le hp.1).ne'
      have h3 : ∀ p ∈ Icc X 1, p ^ 2 ≠ 0 := fun p hp => pow_ne_zero 2 (h0 p hp)
      have h4 : ∀ p ∈ Icc X 1, p ^ 3 ≠ 0 := fun p hp => pow_ne_zero 3 (h0 p hp)
      fun_prop (disch := assumption)
  have hfX := hf X (left_mem_Icc.2 hX1.le)
  have e3 : ∫ z in X..1, FR.P0qq.plus z * s * (f (X / z) / z - f X) = s * (c * (2 * FR.CF)) *
      ((∫ z in X..1, (z⁻¹ + z - 2 * X * ((z ^ 2)⁻¹ + z⁻¹ + 1 + z) + X ^ 2 * ((z ^ 3)⁻¹ + (z ^ 2)⁻¹ + 2 * z⁻¹ + 1 + z)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hX1.le,
      intervalIntegral.integral_of_le hX1.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have h0 : 0 < z := hX.trans hz.1
    have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hz1 : (1 : ℂ) - z ≠ 0 := by
      have : (1 : ℝ) - z ≠ 0 := by linarith [hz.2]
      exact_mod_cast this
    rw [hfX, hf (X / z) ⟨by rw [le_div_iff₀ h0]; nlinarith [hz.2], by rw [div_le_one h0]; exact hz.1.le⟩]
    simp only [FR.P0qq]
    push_cast
    field_simp
    ring
  have e4 : ∫ z in (0 : ℝ)..X, FR.P0qq.plus z * s = s * (2 * FR.CF) * ((∫ z in (0 : ℝ)..X, (1 + z ^ 2) / (1 - z) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    simp only [FR.P0qq]; push_cast; ring
  unfold conv
  dsimp only
  rw [e3, e4, h3, h4, hfX]
  have h0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  simp only [FR.P0qq, Pi.zero_apply, zero_mul, zero_div, intervalIntegral.integral_zero, Real.log_one, sub_zero, inv_one, one_pow]
  push_cast
  field_simp
  ring

/-! ### The cancellation -/

/-- **[P5.V.1.P4.h7]** An analytic function that is 0 at 0, divided by `ε`, has a limit. -/
theorem exists_tendsto_div {n : ℂ → ℂ} (hn : AnalyticAt ℂ n 0) (h0 : n 0 = 0) :
    ∃ L, Tendsto (fun ε => n ε / ε) (𝓝[≠] 0) (𝓝 L) := by
  refine ⟨deriv n 0, (hasDerivAt_iff_tendsto_slope.1 hn.differentiableAt.hasDerivAt).congr fun ε => ?_⟩
  rw [slope_def_field, h0, sub_zero, sub_zero]

/-- **[P5.V.1.P4.d2]** The bracket of the bare order-two quark PDF: Wilson graphs, real and virtual, both sides, and ladder. -/
noncomputable def bareB (X : ℝ) (ε : ℂ) : ℂ :=
  2 * (∫ y, subF X ε y) + 2 * (endQ X ε * (((1 - X) ^ 2 : ℝ) * wI X ε)) + (1 - ε) * ∫ y, ladF X ε y

/-- **[P5.V.1.P4.b] Cancellation of the pole.** `N Γ(ε)` times the bracket, plus field counterterm and kernel, has a limit
at `ε → 0`, if `N(0) f⁰`-normalization is the one of `2 C_F` and all scale factors are 1 at `ε = 0`. -/
theorem exists_limit_cancel (hX : 0 < X) (hX1 : X < 1) {N S r : ℂ → ℂ} (hN : AnalyticAt ℂ N 0) (hS : AnalyticAt ℂ S 0)
    (hr : AnalyticAt ℂ r 0) (hS0 : S 0 = 1) (hr0 : r 0 = 1) {c : ℂ} (hN0 : N 0 = c * (2 * FR.CF)) {f : ℝ → ℂ}
    (hf : ∀ t ∈ Icc X 1, f t = c * wF * ((1 - t) ^ 2 : ℝ)) :
    ∃ L, Tendsto (fun ε => N ε * Gamma ε * bareB X ε + -FR.CF * (S ε / ε) * f X + r ε *
      conv ⟨FR.P0qq.delta * (-(S ε / ε)), fun z => FR.P0qq.plus z * (-(S ε / ε)), fun z => FR.P0qq.reg z * (-(S ε / ε))⟩ f X)
      (𝓝[≠] 0) (𝓝 L) := by
  obtain ⟨q1, q2, -⟩ := endQ_facts hX1
  have g1 : AnalyticAt ℂ (fun ε : ℂ => Gamma (ε + 1)) 0 :=
    AnalyticAt.fun_comp_of_eq analyticAt_Gamma_one (by fun_prop) (by simp)
  have hB : AnalyticAt ℂ (bareB X) 0 :=
    ((analyticAt_const.mul (dominated_subF hX hX1).analyticAt).add
      (analyticAt_const.mul (q1.mul (analyticAt_const.mul (dominated_wP_one hX hX1.le).analyticAt)))).add
      ((analyticAt_const.sub analyticAt_id).mul (dominated_ladF hX hX1).analyticAt)
  set K : ℂ := ((-1 + 3 / 2 * X ^ 2 - X ^ 4 / 2 - (1 - 2 * X + 2 * X ^ 2) * Real.log X +
        (1 - X) ^ 2 * (2 * Real.log (1 - X) + X + X ^ 2 / 2) : ℝ) : ℂ) with hK
  have hn : AnalyticAt ℂ (fun ε => N ε * Gamma (ε + 1) * bareB X ε + -FR.CF * S ε * f X +
      r ε * (-S ε * (c * wF * (2 * FR.CF * K)))) 0 :=
    (((hN.mul g1).mul hB).add ((analyticAt_const.mul hS).mul analyticAt_const)).add (hr.mul (hS.neg.mul analyticAt_const))
  obtain ⟨L, hL⟩ := exists_tendsto_div hn (by
    have b0 : bareB X 0 = 2 * (∫ y, subF X 0 y) + 2 * ((1 + Real.log (1 - X)) * (((1 - X) ^ 2 : ℝ) * wF)) + ∫ y, ladF X 0 y := by
      unfold bareB; rw [q2, wI_zero, sub_zero, one_mul]; rfl
    rw [b0, integral_subF_zero hX hX1, integral_ladF_zero hX hX1, hN0, hS0, hr0, hf X (left_mem_Icc.2 hX1.le), zero_add,
      Gamma_one, hK]
    push_cast
    ring)
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := hε
  rw [conv_P0qq hX hX1 hf, ← hK, Gamma_add_one ε hε0]
  field_simp

end NonVacuityPdf

end DISFact
