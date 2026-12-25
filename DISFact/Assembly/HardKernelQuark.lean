import DISFact.Assembly.HardKernelLimit
import DISFact.Assembly.TreePdfHolder
import DISFact.Graphs.PartonicRealZ
import DISFact.Ward.CurrentWard

/-!
# [P4.h14.d] The one-loop quark kernel of `F₂/x` at finite `ε` and its limit

The kernel is the closed form of phase C: real emission [G.37.R14], both vertex graphs [G.37.V6], minus the
renormalized partonic PDF `ρ^{−2ε} Z¹` with the MS-bar value [H.P2] `expectedZ1qq` (`ρ = μ_f/μ_r`; the field
counterterms cancel, B120 item 2). Its `δ` coefficient is `0` at every `ε` ([G.37.R17]), so it is a pure plus
distribution. As `ε → 0` it tends, pointwise with a majorant `M z^{−s} (1 − z)^{−1−s}`, to
`C_F [2(1 + z²)(ln((1 − z)/z) + ln(Q²/μ_f²)) + 3 − 2z − 4z²]/(1 − z)`, the textbook coefficient.
Nothing here evaluates graphs; the kernel is used only in proofs. Charges and the Born factor are left out.
-/

namespace DISFact

open Filter Topology MeasureTheory Set

namespace HardKernel

/-- **[P4.h14.d0]** `‖ε‖ < r` near `ε = 0`. -/
theorem eventually_norm_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < r := by
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with ε h
  exact mem_ball_zero_iff.1 h

/-- **[P4.h14.d1]** `Γ(1 − ε)²/Γ(1 − 2ε)`, the regular factor of `realB1` [G.37.R12b]. -/
noncomputable def gammaRatio (ε : ℂ) : ℂ :=
  Complex.Gamma (1 - ε) * Complex.Gamma (1 - ε) / Complex.Gamma (1 - 2 * ε)

/-- **[P4.h14.d2]** `ε/(d − 2)` times the coefficients `realCoef` [G.37.R12c], in a form regular at `ε = 0`. -/
noncomputable def coefReg (ε : ℂ) : Fin 3 → ℂ
  | 0 => (-4 * (ε - 1) ^ 2 * gammaRatio ε + ε * (-4 * (ε ^ 2 - 1) * PartonicR.realB2 ε -
      4 * (ε - 1) ^ 2 * PartonicR.realB3 ε)) / (2 - 2 * ε)
  | 1 => (ε * (8 * (ε - 1) * gammaRatio ε + 8 * (ε ^ 2 - 1) * PartonicR.realB2 ε -
      8 * (3 - 2 * ε) * (ε - 1) * PartonicR.realB3 ε)) / (2 - 2 * ε)
  | 2 => (-4 * (ε - 1) ^ 2 * gammaRatio ε + ε * (8 * (3 - 2 * ε) * (ε - 1) * PartonicR.realB3 ε)) /
      (2 - 2 * ε)

/-- **[P4.h14.d3]** Values of [P4.h14.d2] at `ε = 0`. -/
def coefZero : Fin 3 → ℂ
  | 0 => -2
  | 1 => 0
  | 2 => -2

/-- **[P4.h14.d4]** Derivatives of [P4.h14.d2] at `ε = 0`. -/
def coefDeriv : Fin 3 → ℂ
  | 0 => 3
  | 1 => -2
  | 2 => -4

/-- **[P4.h14.d5]** `Γ` along an affine map is differentiable where the argument has positive real part. -/
theorem differentiableAt_gamma_affine (a b : ℂ) (ha : 0 < a.re) :
    DifferentiableAt ℂ (fun ε : ℂ => Complex.Gamma (a - b * ε)) 0 := by
  have hG : DifferentiableAt ℂ Complex.Gamma (a - b * 0) := by
    refine Complex.differentiableAt_Gamma _ fun m h => ?_
    have := congrArg Complex.re h
    simp at this
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  exact hG.comp (0 : ℂ) (by fun_prop)

/-- **[P4.h14.d6]** The regular Gamma factor is `1 + O(ε²)`: the Euler constants cancel. -/
theorem hasDerivAt_gammaRatio : HasDerivAt gammaRatio 0 0 := by
  have hd : DifferentiableAt ℂ Complex.Gamma 1 :=
    Complex.differentiableAt_Gamma _ fun m h => by
      have := congrArg Complex.re h
      simp at this
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
  set γ := deriv Complex.Gamma 1
  have h1 : HasDerivAt (fun ε : ℂ => Complex.Gamma (1 - ε)) (γ * -1) 0 := by
    have hi : HasDerivAt (fun ε : ℂ => 1 - ε) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
    have hg : HasDerivAt Complex.Gamma γ ((1 : ℂ) - 0) := by rw [sub_zero]; exact hd.hasDerivAt
    exact HasDerivAt.comp (0 : ℂ) hg hi
  have h2 : HasDerivAt (fun ε : ℂ => Complex.Gamma (1 - 2 * ε)) (γ * -2) 0 := by
    have hi : HasDerivAt (fun ε : ℂ => 1 - 2 * ε) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 1
    have hg : HasDerivAt Complex.Gamma γ ((1 : ℂ) - 2 * 0) := by
      rw [mul_zero, sub_zero]; exact hd.hasDerivAt
    exact HasDerivAt.comp (0 : ℂ) hg hi
  have h := (h1.mul h1).div h2 (by simp)
  have he : gammaRatio = fun ε : ℂ =>
      Complex.Gamma (1 - ε) * Complex.Gamma (1 - ε) / Complex.Gamma (1 - 2 * ε) := rfl
  rw [he]
  convert h using 1
  simp
  ring

/-- **[P4.h14.d7]** `realB2` is differentiable at `0` with value `1`. -/
theorem realB2_zero : DifferentiableAt ℂ PartonicR.realB2 0 ∧ PartonicR.realB2 0 = 1 := by
  have h1 := differentiableAt_gamma_affine 1 1 (by simp)
  have h2 := differentiableAt_gamma_affine 2 2 (by simp)
  have G2 : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
  refine ⟨?_, by simp [PartonicR.realB2, G2]⟩
  have := (h1.mul h1).div h2 (by simp [G2])
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)
  simp only [PartonicR.realB2, Pi.mul_apply, Pi.div_apply, one_mul]

/-- **[P4.h14.d8]** `realB3` is differentiable at `0` with value `1/2`. -/
theorem realB3_zero : DifferentiableAt ℂ PartonicR.realB3 0 ∧ PartonicR.realB3 0 = 1 / 2 := by
  have h0 := differentiableAt_gamma_affine 2 1 (by simp)
  have h1 := differentiableAt_gamma_affine 1 1 (by simp)
  have h2 := differentiableAt_gamma_affine 3 2 (by simp)
  have G2 : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one]
  have G3 : Complex.Gamma 3 = 2 := by
    rw [show (3 : ℂ) = 2 + 1 by norm_num, Complex.Gamma_add_one 2 two_ne_zero, G2, mul_one]
  refine ⟨?_, by simp [PartonicR.realB3, G2, G3]⟩
  have := (h0.mul h1).div h2 (by simp [G3])
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)
  simp only [PartonicR.realB3, Pi.mul_apply, Pi.div_apply, one_mul]

/-- **[P4.h14.d9]** `ε Y(ε)` has derivative `Y(0)` at `0`. -/
theorem hasDerivAt_mul_self {Y : ℂ → ℂ} (hY : DifferentiableAt ℂ Y 0) :
    HasDerivAt (fun ε => ε * Y ε) (Y 0) 0 := by
  refine HasDerivAt.congr_deriv (f := fun ε => ε * Y ε)
    ((hasDerivAt_id (0 : ℂ)).mul hY.hasDerivAt) ?_
  simp

/-- **[P4.h14.d10]** The regular coefficients at `0`: values [P4.h14.d3], derivatives [P4.h14.d4]. -/
theorem hasDerivAt_coefReg (k : Fin 3) :
    HasDerivAt (fun ε => coefReg ε k) (coefDeriv k) 0 ∧ coefReg 0 k = coefZero k := by
  obtain ⟨hB2, eB2⟩ := realB2_zero
  obtain ⟨hB3, eB3⟩ := realB3_zero
  have hR := hasDerivAt_gammaRatio
  have eR : gammaRatio 0 = 1 := by simp [gammaRatio]
  have hsq : HasDerivAt (fun ε : ℂ => -4 * (ε - 1) ^ 2) 8 0 := by
    have := (((hasDerivAt_id (0 : ℂ)).sub_const 1).pow 2).const_mul (-4)
    convert this using 1
    simp
    norm_num
  have hden : HasDerivAt (fun ε : ℂ => 2 - 2 * ε) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 2
  have hd0 : (2 : ℂ) - 2 * 0 ≠ 0 := by norm_num
  have hdR := hR.differentiableAt
  fin_cases k
  · have hY : DifferentiableAt ℂ (fun ε => -4 * (ε ^ 2 - 1) * PartonicR.realB2 ε -
        4 * (ε - 1) ^ 2 * PartonicR.realB3 ε) 0 := by fun_prop
    have h := ((hsq.mul hR).add (hasDerivAt_mul_self hY)).div hden hd0
    refine ⟨?_, ?_⟩
    · change HasDerivAt (fun ε => (-4 * (ε - 1) ^ 2 * gammaRatio ε + ε * (-4 * (ε ^ 2 - 1) *
        PartonicR.realB2 ε - 4 * (ε - 1) ^ 2 * PartonicR.realB3 ε)) / (2 - 2 * ε)) 3 0
      convert h using 1
      simp [eR, eB2, eB3]
      norm_num
    · simp [coefReg, coefZero, eR]; norm_num
  · have hY : DifferentiableAt ℂ (fun ε => 8 * (ε - 1) * gammaRatio ε + 8 * (ε ^ 2 - 1) *
        PartonicR.realB2 ε - 8 * (3 - 2 * ε) * (ε - 1) * PartonicR.realB3 ε) 0 := by fun_prop
    have h := (hasDerivAt_mul_self hY).div hden hd0
    refine ⟨?_, ?_⟩
    · change HasDerivAt (fun ε => (ε * (8 * (ε - 1) * gammaRatio ε + 8 * (ε ^ 2 - 1) *
        PartonicR.realB2 ε - 8 * (3 - 2 * ε) * (ε - 1) * PartonicR.realB3 ε)) / (2 - 2 * ε)) (-2) 0
      convert h using 1
      simp [eR, eB2, eB3]
      norm_num
    · simp [coefReg, coefZero]
  · have hY : DifferentiableAt ℂ (fun ε => 8 * (3 - 2 * ε) * (ε - 1) * PartonicR.realB3 ε) 0 := by
      fun_prop
    have h := ((hsq.mul hR).add (hasDerivAt_mul_self hY)).div hden hd0
    refine ⟨?_, ?_⟩
    · change HasDerivAt (fun ε => (-4 * (ε - 1) ^ 2 * gammaRatio ε + ε * (8 * (3 - 2 * ε) *
        (ε - 1) * PartonicR.realB3 ε)) / (2 - 2 * ε)) (-4) 0
      convert h using 1
      simp [eR, eB3]
      norm_num
    · simp [coefReg, coefZero, eR]; norm_num

/-- **[P4.h14.d11]** `realCoef/(d − 2)` is the regular coefficient over `ε`, for `ε ≠ 0`. -/
theorem realCoef_div (k : Fin 3) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    PartonicR.realCoef ε k / FR.transverseDim ε = coefReg ε k / ε := by
  have hne : (2 : ℂ) - 2 * ε ≠ 0 := by
    intro h
    have : ε = 1 := by linear_combination -h / 2
    rw [this] at h1; simp at h1
  have hB : PartonicR.realB1 ε = -gammaRatio ε / ε := by
    have g1 : Complex.Gamma (1 - ε) = -ε * Complex.Gamma (-ε) := by
      rw [show (1 : ℂ) - ε = -ε + 1 by ring, Complex.Gamma_add_one _ (neg_ne_zero.mpr h0)]
    have g2 : Complex.Gamma (-ε) = -Complex.Gamma (1 - ε) / ε := by rw [g1]; field_simp
    unfold PartonicR.realB1 gammaRatio
    rw [g2]
    ring
  fin_cases k <;>
    simp only [PartonicR.realCoef, coefReg, FR.transverseDim, hB] <;> field_simp <;> ring

/-- **[P4.h14.d12] The logarithm of the kernel**, `L = ln(μ_r² z/(Q²(1 − z)))`. -/
noncomputable def kernelLog (μr Q2 z : ℝ) : ℝ :=
  2 * Real.log μr - Real.log Q2 + Real.log z - Real.log (1 - z)

/-- **[P4.h14.d13]** The powers of [G.37.R12] combine to `exp(ε L)`. -/
theorem powers_eq_exp {μr Q2 z : ℝ} (hμ : 0 < μr) (hQ : 0 < Q2) (hz : z ∈ Ioo (0 : ℝ) 1) (ε : ℂ) :
    (μr : ℂ) ^ (2 * ε) * (Q2 : ℂ) ^ (-ε) * ((z : ℂ) ^ ε * (1 - (z : ℂ)) ^ (-ε)) =
      Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) := by
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have e1 : (1 : ℂ) - z = ((1 - z : ℝ) : ℂ) := by push_cast; ring
  have hc : ∀ {a : ℝ}, 0 < a → ∀ w : ℂ, (a : ℂ) ^ w = Complex.exp ((Real.log a : ℝ) * w) := by
    intro a ha w
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), Complex.ofReal_log ha.le]
  rw [e1, hc hμ, hc hQ, hc hz.1, hc h1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [kernelLog]
  push_cast
  ring

/-- **[P4.h14.d14]** Weights of the splitting function `1 + z²`. -/
def splitCoef : Fin 3 → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => 1

/-- **[P4.h14.d] The one-loop quark kernel of `F₂/x` at finite `ε`** (order `a_s`, divided by `e_f²`): real
emission plus both vertex graphs minus `ρ^{−2ε} Z¹` with [H.P2]. Used only in proofs. -/
noncomputable def quarkKernel (μr μf Q2 : ℝ) (ε : ℂ) : CoeffFn where
  delta := PartonicR.realC2Delta μr Q2 ε + 2 * PartonicV.vertexFormFactor radialDimReg μr Q2 ε -
    ((μf / μr : ℝ) : ℂ) ^ (-2 * ε) * (FR.expectedZ1qq ε).delta
  plus z := PartonicR.realC2 μr Q2 ε z - ((μf / μr : ℝ) : ℂ) ^ (-2 * ε) * (FR.expectedZ1qq ε).plus z
  reg _ := 0

/-- **[P4.h14.d15]** The limit of the kernel: a pure plus distribution, equal on `(0, 1)` to `C_F` times the sum
of the plus and the regular function of the textbook coefficient [P4.h14.c2] (its `δ` coefficient is then `0`
by the quark-number sum rule [G.37.R17]). -/
noncomputable def quarkLimit (lf : ℝ) : CoeffFn where
  delta := 0
  plus z := FR.CF * ((nloQuarkF2 lf).plus z + (nloQuarkF2 lf).reg z)
  reg _ := 0

/-- **[P4.h14.d16]** The `δ` coefficient of the kernel vanishes for `0 < ‖ε‖ < 1/2` ([G.37.R17]). -/
theorem quarkKernel_delta (μr μf : ℝ) {Q2 : ℝ} (hQ : 0 < Q2) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1 / 2) :
    (quarkKernel μr μf Q2 ε).delta = 0 := by
  simp [quarkKernel, PartonicR.realC2Delta_add_two_vertexFormFactor μr hQ h0 h1, FR.expectedZ1qq, FR.P0qq]

/-- **[P4.h14.d17] The kernel with the pole cancelled:** for `0 < ‖ε‖ < 1`,
`C_F S_ε/(1 − z) Σ_k z^k [ (e^{εL} − 1)/ε · c_k(ε) + (c_k(ε) − c_k(0))/ε + 2 b_k (e^{−2ε ln ρ} − 1)/ε ]`. -/
theorem quarkKernel_plus_eq {μr μf Q2 z : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2)
    (hz : z ∈ Ioo (0 : ℝ) 1) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    (quarkKernel μr μf Q2 ε).plus z = FR.CF * msbarFactor ε / (1 - (z : ℂ)) *
      ∑ k : Fin 3, (z : ℂ) ^ (k : ℕ) *
        ((Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) - 1) / ε * coefReg ε k +
          dslope (fun e => coefReg e k) 0 ε +
          2 * splitCoef k * dslope (fun e : ℂ => Complex.exp (e * (-2 * Real.log (μf / μr) : ℝ))) 0 ε) := by
  have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz.1.ne'
  have h1z : (1 : ℂ) - z ≠ 0 := by
    rw [show (1 : ℂ) - z = ((1 - z : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast (sub_pos.2 hz.2).ne'
  have hρ : ((μf / μr : ℝ) : ℂ) ^ (-2 * ε) =
      Complex.exp (ε * (-2 * Real.log (μf / μr) : ℝ)) := by
    have hr : 0 < μf / μr := div_pos hμf hμ
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le]
    congr 1
    push_cast
    ring
  have hpow := powers_eq_exp hμ hQ hz ε
  have hd : ∀ k, dslope (fun e => coefReg e k) 0 ε = (coefReg ε k - coefZero k) / ε := fun k => by
    rw [dslope_of_ne _ h0, slope_def_field, (hasDerivAt_coefReg k).2, sub_zero]
  have hE : dslope (fun e : ℂ => Complex.exp (e * (-2 * Real.log (μf / μr) : ℝ))) 0 ε =
      (Complex.exp (ε * (-2 * Real.log (μf / μr) : ℝ)) - 1) / ε := by
    rw [dslope_of_ne _ h0, slope_def_field]
    simp
  have hreal : PartonicR.realC2 μr Q2 ε z = FR.CF * msbarFactor ε / (1 - (z : ℂ)) *
      (Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) *
        ((PartonicR.realCoef ε 0 / FR.transverseDim ε) + z * (PartonicR.realCoef ε 1 / FR.transverseDim ε) +
          z ^ 2 * (PartonicR.realCoef ε 2 / FR.transverseDim ε))) := by
    rw [PartonicR.realC2_eq hQ h0 h1 hz, ← hpow]
    simp only [PartonicR.realPref, DR.betaGen, DR.affExp]
    rw [show (1 : ℂ) + 1 * ε - 1 = ε by ring, show (2 : ℂ) + 1 * ε - 1 = ε + 1 by ring,
      show (3 : ℂ) + 1 * ε - 1 = ε + 2 by ring, show (0 : ℂ) + -1 * ε - 1 = -ε + -1 by ring,
      Complex.cpow_add _ _ hzc, Complex.cpow_add _ _ hzc, Complex.cpow_add _ _ h1z, Complex.cpow_neg_one,
      Complex.cpow_one, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    ring
  simp only [quarkKernel]
  rw [hreal, realCoef_div 0 h0 h1, realCoef_div 1 h0 h1, realCoef_div 2 h0 h1, hρ, Fin.sum_univ_three]
  simp only [hd, hE, FR.expectedZ1qq, FR.P0qq, coefZero, splitCoef, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one]
  field_simp
  ring

/-- **[P4.h14.d18]** Pointwise limit of the kernel on `(0, 1)`, with `lf = ln(Q²/μ_f²)`. -/
theorem tendsto_quarkKernel_plus {μr μf Q2 z : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => (quarkKernel μr μf Q2 ε).plus z) (𝓝[≠] 0)
      (𝓝 ((quarkLimit (Real.log (Q2 / μf ^ 2))).plus z)) := by
  have hexp : ∀ a : ℝ, HasDerivAt (fun e : ℂ => Complex.exp (e * (a : ℝ))) (a : ℂ) 0 := fun a => by
    have h := ((hasDerivAt_id (0 : ℂ)).mul_const (a : ℂ)).cexp
    simpa using h
  have hds : ∀ {g : ℂ → ℂ} {g' : ℂ}, HasDerivAt g g' 0 → Tendsto (dslope g 0) (𝓝[≠] 0) (𝓝 g') := by
    intro g g' hg
    have h := (continuousAt_dslope_same.2 hg.differentiableAt).tendsto
    rw [dslope_same, hg.deriv] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hS : Tendsto msbarFactor (𝓝[≠] 0) (𝓝 1) := tendsto_msbarFactor_zero.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun ε : ℂ => (Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) - 1) / ε) (𝓝[≠] 0)
      (𝓝 (kernelLog μr Q2 z : ℂ)) := by
    refine (hds (hexp (kernelLog μr Q2 z))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [dslope_of_ne _ hε, slope_def_field]
    simp
  have hc : ∀ k, Tendsto (fun ε => coefReg ε k) (𝓝[≠] 0) (𝓝 (coefZero k)) := fun k => by
    have h := (hasDerivAt_coefReg k).1.continuousAt.tendsto
    simp only [(hasDerivAt_coefReg k).2] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsum := ((tendsto_const_nhds (x := FR.CF)).mul hS).div_const (1 - (z : ℂ)) |>.mul
    (tendsto_finsetSum Finset.univ fun (k : Fin 3) _ => (tendsto_const_nhds (x := (z : ℂ) ^ (k : ℕ))).mul
      (((hL.mul (hc k)).add (hds (hasDerivAt_coefReg k).1)).add
        ((tendsto_const_nhds (x := 2 * splitCoef k)).mul (hds (hexp (-2 * Real.log (μf / μr)))))))
  have hlim : (quarkLimit (Real.log (Q2 / μf ^ 2))).plus z = FR.CF * 1 / (1 - (z : ℂ)) *
      ∑ k : Fin 3, (z : ℂ) ^ (k : ℕ) * ((kernelLog μr Q2 z : ℂ) * coefZero k + coefDeriv k +
        2 * splitCoef k * ((-2 * Real.log (μf / μr) : ℝ) : ℂ)) := by
    have h1z : (1 : ℂ) - z ≠ 0 := by
      rw [show (1 : ℂ) - z = ((1 - z : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (sub_pos.2 hz.2).ne'
    have e1 : Real.log (Q2 / μf ^ 2) = Real.log Q2 - 2 * Real.log μf := by
      rw [Real.log_div hQ.ne' (by positivity), Real.log_pow]; push_cast; ring
    have e2 : Real.log (μf / μr) = Real.log μf - Real.log μr := Real.log_div hμf.ne' hμ.ne'
    rw [Fin.sum_univ_three]
    simp only [quarkLimit, nloQuarkF2, kernelLog, coefZero, coefDeriv, splitCoef, e1, e2, Fin.val_zero,
      Fin.val_one, Fin.val_two, pow_zero, pow_one]
    push_cast
    field_simp
    ring
  rw [hlim]
  refine hsum.congr' ?_
  have hball : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < 1 :=
    eventually_norm_lt one_pos
  filter_upwards [self_mem_nhdsWithin, hball] with ε hε h1
  exact (quarkKernel_plus_eq hμ hμf hQ hz hε h1).symm

/-- **[P4.h14.d19]** `‖(e^{εL} − 1)/ε‖ ≤ e^{2σ|L|}/σ` for `0 < ‖ε‖ ≤ σ`. -/
theorem norm_exp_sub_one_div_le {ε : ℂ} (h0 : ε ≠ 0) {σ : ℝ} (hσ : 0 < σ) (h1 : ‖ε‖ ≤ σ) (L : ℝ) :
    ‖(Complex.exp (ε * (L : ℝ)) - 1) / ε‖ ≤ Real.exp (2 * σ * |L|) / σ := by
  have hε : 0 < ‖ε‖ := norm_pos_iff.2 h0
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (ε * (L : ℝ)) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
  rw [norm_div, div_le_iff₀ hε]
  have ha := abs_nonneg L
  have h2 : ‖ε‖ * |L| ≤ σ * |L| := mul_le_mul_of_nonneg_right h1 ha
  have h3 : σ * |L| ≤ Real.exp (σ * |L|) := by linarith [Real.add_one_le_exp (σ * |L|)]
  calc _ ≤ ‖ε‖ * |L| * Real.exp (‖ε‖ * |L|) := h
    _ ≤ ‖ε‖ * |L| * Real.exp (σ * |L|) := by gcongr
    _ = (σ * |L|) * Real.exp (σ * |L|) / σ * ‖ε‖ := by field_simp
    _ ≤ Real.exp (σ * |L|) * Real.exp (σ * |L|) / σ * ‖ε‖ := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **[P4.h14.d20]** The exponential of the logarithm [P4.h14.d12]:
`e^{s|L|} ≤ e^{s|2 ln μ_r − ln Q²|} z^{−s}(1 − z)^{−s}`. -/
theorem exp_abs_kernelLog_le {μr Q2 z s : ℝ} (hs : 0 ≤ s) (hz : z ∈ Ioo (0 : ℝ) 1) :
    Real.exp (s * |kernelLog μr Q2 z|) ≤
      Real.exp (s * |2 * Real.log μr - Real.log Q2|) * (z ^ (-s) * (1 - z) ^ (-s)) := by
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have l1 : Real.log z ≤ 0 := Real.log_nonpos hz.1.le hz.2.le
  have l2 : Real.log (1 - z) ≤ 0 := Real.log_nonpos h1.le (by linarith [hz.1])
  rw [Real.rpow_def_of_pos hz.1, Real.rpow_def_of_pos h1, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hb : |kernelLog μr Q2 z| ≤ |2 * Real.log μr - Real.log Q2| - Real.log z - Real.log (1 - z) := by
    unfold kernelLog
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (2 * Real.log μr - Real.log Q2), le_abs_self (2 * Real.log μr - Real.log Q2)]
  nlinarith [mul_le_mul_of_nonneg_left hb hs]

/-- **[P4.h14.d21] Majorant of the kernel:** for every `s ∈ (0, 1)` there is `M` with
`‖K_ε(z)‖ ≤ M z^{−s} (1 − z)^{−1−s}` on `(0, 1)`, for `ε` near `0`. -/
theorem exists_quarkKernel_bound {μr μf Q2 : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2) {s : ℝ}
    (hs : 0 < s) (hs1 : s < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ∀ z ∈ Ioo (0 : ℝ) 1,
      ‖(quarkKernel μr μf Q2 ε).plus z‖ ≤ M * (z ^ (-s) * (1 - z) ^ (-1 - s)) := by
  have hev : ∀ {g : ℂ → ℂ}, ContinuousAt g 0 → ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖g ε‖ ≤ ‖g 0‖ + 1 := fun hg =>
    nhdsWithin_le_nhds ((hg.norm.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h)
  set E : ℂ → ℂ := fun e => Complex.exp (e * (-2 * Real.log (μf / μr) : ℝ)) with hE
  have hEd : DifferentiableAt ℂ E 0 := by rw [hE]; fun_prop
  have hS : ContinuousAt msbarFactor 0 := by
    have h1 : msbarFactor 0 = 1 := by simp [msbarFactor]
    rw [ContinuousAt, h1]; exact tendsto_msbarFactor_zero
  set A : ℝ := Real.exp (s * |2 * Real.log μr - Real.log Q2|) with hA
  set c : Fin 3 → ℝ := fun k => ‖coefReg 0 k‖ + 1 with hc
  set d : Fin 3 → ℝ := fun k => ‖dslope (fun e => coefReg e k) 0 0‖ + 1 with hd
  set b : Fin 3 → ℝ := fun k => ‖2 * splitCoef k‖ * (‖dslope E 0 0‖ + 1) with hb
  set N : ℝ := ‖FR.CF‖ * (‖msbarFactor 0‖ + 1) with hN
  refine ⟨N * ∑ k : Fin 3, (A / (s / 2) * c k + d k + b k), by positivity, ?_⟩
  have hball : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < s / 2 :=
    eventually_norm_lt (half_pos hs)
  filter_upwards [self_mem_nhdsWithin, hball, hev hS,
    eventually_all.2 fun k => hev (hasDerivAt_coefReg k).1.continuousAt,
    eventually_all.2 fun k => hev (continuousAt_dslope_same.2 (hasDerivAt_coefReg k).1.differentiableAt),
    hev (continuousAt_dslope_same.2 hEd)] with ε h0 h1 hSε hcε hdε hEε z hz
  have hz1 : 0 < 1 - z := sub_pos.2 hz.2
  set W : ℝ := z ^ (-s) * (1 - z) ^ (-s) with hW
  have hW1 : 1 ≤ W := by
    have a1 : 1 ≤ z ^ (-s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz.1 hz.2.le (by linarith)
    have a2 : 1 ≤ (1 - z) ^ (-s) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz1 (by linarith [hz.1]) (by linarith)
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hexp : ‖(Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) - 1) / ε‖ ≤ A / (s / 2) * W := by
    refine (norm_exp_sub_one_div_le h0 (half_pos hs) h1.le _).trans ?_
    rw [show 2 * (s / 2) * |kernelLog μr Q2 z| = s * |kernelLog μr Q2 z| by ring, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (exp_abs_kernelLog_le hs.le hz) (half_pos hs).le
  rw [quarkKernel_plus_eq hμ hμf hQ hz h0 (h1.trans (by linarith))]
  have hterm : ∀ k : Fin 3, ‖(z : ℂ) ^ (k : ℕ) *
      ((Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) - 1) / ε * coefReg ε k +
        dslope (fun e => coefReg e k) 0 ε + 2 * splitCoef k * dslope E 0 ε)‖ ≤
        (A / (s / 2) * c k + d k + b k) * W := by
    intro k
    have hzk : ‖(z : ℂ) ^ (k : ℕ)‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hz.1.le]
      exact pow_le_one₀ hz.1.le hz.2.le
    have hdk : 0 ≤ d k := by positivity
    have hbk : 0 ≤ b k := by positivity
    have hck : 0 ≤ c k := by positivity
    have hAp : 0 ≤ A / (s / 2) := by positivity
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hzk).trans ?_
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul (2 * splitCoef k)]
    have t1 := mul_le_mul hexp (hcε k) (norm_nonneg _) (mul_nonneg hAp hW0)
    have t2 : ‖dslope (fun e => coefReg e k) 0 ε‖ ≤ d k * W :=
      (hdε k).trans (le_mul_of_one_le_right hdk hW1)
    have t3 : ‖2 * splitCoef k‖ * ‖dslope E 0 ε‖ ≤ b k * W :=
      (mul_le_mul_of_nonneg_left hEε (norm_nonneg _)).trans (le_mul_of_one_le_right hbk hW1)
    calc _ ≤ A / (s / 2) * W * c k + d k * W + b k * W := add_le_add (add_le_add t1 t2) t3
      _ = _ := by ring
  have hnz : ‖(1 : ℂ) - z‖ = 1 - z := by
    rw [show (1 : ℂ) - z = ((1 - z : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hz1.le]
  have hpow : (1 - z) ^ (-1 - s) = (1 - z) ^ (-s) / (1 - z) := by
    rw [show -1 - s = -s - 1 by ring, Real.rpow_sub_one hz1.ne']
  rw [norm_mul, norm_div, norm_mul, hnz]
  have hsum := (norm_sum_le_of_le Finset.univ fun k _ => hterm k)
  rw [← Finset.sum_mul] at hsum
  have hNε : ‖FR.CF‖ * ‖msbarFactor ε‖ / (1 - z) ≤ N / (1 - z) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSε (norm_nonneg _)) hz1.le
  calc _ ≤ N / (1 - z) * ((∑ k : Fin 3, (A / (s / 2) * c k + d k + b k)) * W) :=
        mul_le_mul hNε hsum (norm_nonneg _) (by positivity)
    _ = _ := by rw [hpow, hW]; ring

/-- **[P4.h14.d22]** The majorant [P4.h14.d21] is integrable on `(0, x]`, and with a factor `(1 − z)^α`,
`s < α`, on `(x, 1]`. -/
theorem integrableOn_majorant {x s α : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hs1 : s < 1)
    (hα : s < α) (M : ℝ) :
    IntegrableOn (fun z => M * (z ^ (-s) * (1 - z) ^ (-1 - s))) (Ioc 0 x) ∧
      IntegrableOn (fun z => M * (z ^ (-s) * (1 - z) ^ (-1 - s)) * (1 - z) ^ α) (Ioc x 1) := by
  constructor
  · have h1 : IntegrableOn (fun z : ℝ => z ^ (-s)) (Icc 0 x) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hc : ContinuousOn (fun z : ℝ => (1 - z) ^ (-1 - s)) (Icc 0 x) :=
      ContinuousOn.rpow_const (by fun_prop) fun z hz => Or.inl (by linarith [hz.2, hx.2])
    have h3 : IntegrableOn (fun z : ℝ => M * (z ^ (-s) * (1 - z) ^ (-1 - s))) (Icc 0 x) :=
      (h1.mul_continuousOn hc isCompact_Icc).const_mul M
    exact h3.mono_set Ioc_subset_Icc_self
  · have h1 : IntegrableOn (fun z : ℝ => (1 - z) ^ (α - 1 - s)) (Icc x 1) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2.le]
      have h := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - x) (b := 0)
        (r := α - 1 - s) (by linarith)).comp_sub_left 1
      simpa using h
    have hc : ContinuousOn (fun z : ℝ => z ^ (-s)) (Icc x 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun z hz => Or.inl (by linarith [hz.1, hx.1])
    have h3 : IntegrableOn (fun z : ℝ => M * (z ^ (-s) * (1 - z) ^ (α - 1 - s))) (Icc x 1) :=
      (h1.continuousOn_mul hc isCompact_Icc).const_mul M
    have h2 := h3.mono_set (Ioc_subset_Icc_self (a := x) (b := 1))
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at h2 ⊢
    refine h2.congr_fun (fun z hz => ?_) measurableSet_Ioo
    have hz1 : 0 < 1 - z := sub_pos.2 hz.2
    have : (1 - z) ^ (α - 1 - s) = (1 - z) ^ (-1 - s) * (1 - z) ^ α := by
      rw [← Real.rpow_add hz1]; congr 1; ring
    simp only [this]
    ring

/-- **[P4.h14.d23]** The kernel's plus function is measurable near `ε = 0`. -/
theorem aestronglyMeasurable_quarkKernel_plus {μr μf Q2 : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
      AEStronglyMeasurable (quarkKernel μr μf Q2 ε).plus (volume.restrict (Ioc 0 1)) := by
  have hball : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < 1 :=
    eventually_norm_lt one_pos
  filter_upwards [self_mem_nhdsWithin, hball] with ε h0 h1
  rw [← restrict_Ioo_eq_restrict_Ioc]
  have hm : Measurable fun z : ℝ => FR.CF * msbarFactor ε / (1 - (z : ℂ)) *
      ∑ k : Fin 3, (z : ℂ) ^ (k : ℕ) *
        ((Complex.exp (ε * (kernelLog μr Q2 z : ℝ)) - 1) / ε * coefReg ε k +
          dslope (fun e => coefReg e k) 0 ε +
          2 * splitCoef k * dslope (fun e : ℂ => Complex.exp (e * (-2 * Real.log (μf / μr) : ℝ))) 0 ε) := by
    have hl : Measurable fun z : ℝ => kernelLog μr Q2 z := by unfold kernelLog; fun_prop
    fun_prop
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact (quarkKernel_plus_eq hμ hμf hQ hz h0 h1).symm

/-- **[P4.h14.d24]** The limit coefficient is regular ([R.5a]): it inherits the majorant. -/
theorem quarkLimit_regular {μf Q2 : ℝ} (hμf : 0 < μf) (hQ : 0 < Q2) :
    (quarkLimit (Real.log (Q2 / μf ^ 2))).Regular := by
  obtain ⟨M, hM, hb⟩ := exists_quarkKernel_bound (μr := 1) one_pos hμf hQ (s := 1 / 2) (by norm_num)
    (by norm_num)
  set C := quarkLimit (Real.log (Q2 / μf ^ 2)) with hC
  have hle : ∀ z ∈ Ioo (0 : ℝ) 1, ‖C.plus z‖ ≤ M * (z ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (-1 - (1 / 2 : ℝ))) :=
    fun z hz => le_of_tendsto (tendsto_quarkKernel_plus one_pos hμf hQ hz).norm (hb.mono fun _ h => h z hz)
  have hm : Measurable C.plus := by
    simp only [hC, quarkLimit, nloQuarkF2]
    fun_prop
  refine ⟨fun δ hδ => ?_, ?_, fun _ _ => integrableOn_zero⟩
  · have hi := (integrableOn_majorant (x := 1 - δ) (s := 1 / 2) (α := 1)
      ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ (by norm_num) (by norm_num) (by norm_num) M).1
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hle z ⟨hz.1, by linarith [hz.2, hδ.1]⟩
  · obtain ⟨h1, h2⟩ := integrableOn_majorant (x := 1 / 2) (s := 1 / 2) (α := 1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) M
    have hmw : Measurable fun z : ℝ => ((1 - z : ℝ) : ℂ) * C.plus z := by fun_prop
    rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
    refine IntegrableOn.union (h1.mono' hmw.aestronglyMeasurable ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hz1 : z < 1 := by linarith [hz.2]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hz.1])).trans (hle z ⟨hz.1, hz1⟩)
    · refine h2.mono' hmw.aestronglyMeasurable ?_
      have hne : ∀ᵐ z : ℝ ∂volume.restrict (Ioc (1 / 2 : ℝ) 1), z ≠ 1 :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with z hz hz1
      have hz2 : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], lt_of_le_of_ne hz.2 hz1⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hz2.2]), Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hle z hz2) (by linarith [hz2.2])

/-- **[P4.h14.d25] The limit predicate for the quark kernel:** the pairing with the finite-`ε` kernel satisfies
[A.1f] with the textbook coefficient [P4.h14.d15], `lf = ln(Q²/μ_f²)`. -/
theorem isCoeffLimit_quarkKernel {μr μf Q2 : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2) :
    IsCoeffLimit (fun ε φ x => conv (quarkKernel μr μf Q2 ε) φ x)
      (quarkLimit (Real.log (Q2 / μf ^ 2))) := by
  obtain ⟨M, hM, hb⟩ := exists_quarkKernel_bound hμ hμf hQ (s := 1 / 2) (by norm_num) (by norm_num)
  have hhalf : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < 1 / 2 :=
    eventually_norm_lt (half_pos one_pos)
  refine isCoeffLimit_of_dominated (K := quarkKernel μr μf Q2) (br := fun _ => 0)
    (bp := fun z => M * (z ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (-1 - (1 / 2 : ℝ))))
    (quarkLimit_regular hμf hQ) (fun φ _ x _ => Eventually.of_forall fun ε => rfl) ?_
    (aestronglyMeasurable_quarkKernel_plus hμ hμf hQ) (fun z hz => tendsto_quarkKernel_plus hμ hμf hQ hz) hb
    (fun x hx => (integrableOn_majorant hx (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) M).1)
    (fun x hx => (integrableOn_majorant hx (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) M).2)
    (Eventually.of_forall fun ε => aestronglyMeasurable_const) (fun z _ => tendsto_const_nhds)
    (Eventually.of_forall fun ε z _ => by simp [quarkKernel]) (fun _ _ => integrableOn_zero)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hhalf] with ε h0 h1
  exact (quarkKernel_delta μr μf hQ h0 h1).symm

/-- **[P4.h14.d26] The kernel against the tree PDF:** for a target obeying H3, a quark or antiquark flavour and
`x ∈ (0, 1)`, `(K_ε ⊗ f⁰)(x)` tends to the textbook coefficient convolved with `f⁰`. This is the
`C¹ ⊗ f⁰` part of [P4] at `k = 2` for `F₂`, once the region terms are identified with the kernel [P4.h13]. -/
theorem tendsto_conv_quarkKernel_treePdf {th : QCDTheory} {D : DimReg} (ren : MSbarScheme th D)
    (hren : ren.Valid) (T : TargetSubgraph th.nf) (hT : T.CollinearScaling) (f : Fin th.nf) (anti : Bool)
    {μr μf Q2 x : ℝ} (hμ : 0 < μr) (hμf : 0 < μf) (hQ : 0 < Q2) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => conv (quarkKernel μr μf Q2 ε)
        (pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr) x) (𝓝[≠] 0)
      (𝓝 (conv (quarkLimit (Real.log (Q2 / μf ^ 2)))
        (pdf ren T 0 (if anti then .antiquark f else .quark f) μf μr) x)) := by
  obtain ⟨α, hα, hα1, hf⟩ := exists_treePdf_holderAt ren hren T hT
  obtain ⟨F, L, hL, hF, hH, hc⟩ := hf f anti μf μr x hx
  have hs : 0 < α / 2 := half_pos hα
  obtain ⟨M, hM, hb⟩ := exists_quarkKernel_bound hμ hμf hQ hs (by linarith)
  obtain ⟨i1, i2⟩ := integrableOn_majorant hx hs (by linarith) (by linarith : α / 2 < α) M
  have hhalf : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ‖ε‖ < 1 / 2 :=
    eventually_norm_lt (half_pos one_pos)
  refine tendsto_conv_of_dominated (br := fun _ => 0) hx hα hα1 hL hc hF hH ?_
    (aestronglyMeasurable_quarkKernel_plus hμ hμf hQ) (fun z hz => tendsto_quarkKernel_plus hμ hμf hQ hz)
    hb i1 i2 (Eventually.of_forall fun ε => aestronglyMeasurable_const) (fun z _ => tendsto_const_nhds)
    (Eventually.of_forall fun ε z _ => by simp [quarkKernel]) integrableOn_zero
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hhalf] with ε h0 h1
  exact (quarkKernel_delta μr μf hQ h0 h1).symm

end HardKernel

end DISFact
