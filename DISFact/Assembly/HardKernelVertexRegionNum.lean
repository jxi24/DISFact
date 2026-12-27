import DISFact.Assembly.HardKernelVertexRegionKin
import DISFact.Assembly.HardKernelVertexEtaPerp

/-!
# [P4.h13.reg.e11] The pre-integrand of the region term of the vertex graph

At the region momenta [P4.h13.reg.e10] the projected trace of the crossed line is the numerator
[P4.h13.u6] of the partonic vertex, with `l²` in `d` dimensions, divided by `2 k̂⁺`; the target gives the
Collins density [H3.d4]. The regulated direction is the gluon loop, so the lines `2`, `5` carry `l̸_T`.
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex _root_.DISFact.GE _root_.DISFact.PartonicEval _root_.DISFact.CtGraphs

variable {th : QCDTheory}

/-- **[P4.h13.reg.e11.h1]** `tr(a̸ b̸)`. -/
theorem trace2 (a b : Fin 4 → ℂ) :
    (DiracModel4.γ a * DiracModel4.γ b).trace = 4 * DiracModel4.g a b :=
  (DiracModelD.rules 4).tr_two a b

/-- **[P4.h13.reg.e11.h2]** `γ(p⁺, 0, 0) = p⁺ γ(1, 0, 0)`. -/
theorem gamma_plus (pp : ℝ) :
    DiracModel4.γ (cvec ⟨pp, 0, 0⟩) = (pp : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩) := by
  rw [← map_smul]
  congr 1
  funext i
  fin_cases i <;> simp [cvec, LC.toMink] <;> ring

/-- **[P4.h13.reg.e11.a] The projected trace of the crossed line**, metric photon mode. The `l_reg²` part
completes `l²` to `d` dimensions. -/
theorem trace_crossMat {pp Q α β lam : ℝ} {l r s K : LC} (hk : VertexKinAt ⟨pp, 0, 0⟩ Q α β lam l r s K)
    (hp : pp ≠ 0) (ε : ℂ) (lsq : ℝ) :
    Matrix.trace (crossMat (4 - 2 * ε) lsq (cvec K) (cvec s) (cvec r) *
      ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) =
      8 * (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * α + 2 * Q ^ 2 * β + ε * Q ^ 2 * ((lam + lsq : ℝ) : ℂ) - 4 * α * β) /
        (2 * pp) := by
  have hpC : (pp : ℂ) ≠ 0 := by exact_mod_cast hp
  have hn : D4.γ (cvec ⟨1, 0, 0⟩) = (pp : ℂ)⁻¹ • DiracModel4.γ (cvec ⟨pp, 0, 0⟩) := by
    rw [gamma_plus, smul_smul, inv_mul_cancel₀ hpC, one_smul]
    rfl
  rw [hn, crossMat]
  simp only [Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, mul_assoc, trace4, trace2, g_cvec, smul_eq_mul,
    dot_symm s r, dot_symm K r, dot_symm K s, dot_symm r ⟨pp, 0, 0⟩, dot_symm s ⟨pp, 0, 0⟩,
    dot_symm K ⟨pp, 0, 0⟩, hk.pr, hk.ps, hk.pK, hk.rs, hk.rK, hk.sK]
  push_cast
  field_simp
  ring

/-- **[P4.h13.reg.e11.b]** The momenta photon mode vanishes under the collinear projection. -/
theorem trace_crossMatP (pp : ℝ) (d t : ℂ) (a b c : Fin 4 → ℂ) :
    Matrix.trace (crossMatP d t (cvec ⟨pp, 0, 0⟩) c b a * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) = 0 := by
  have h0 : DiracModel4.γ (cvec ⟨1, 0, 0⟩) * DiracModel4.γ (cvec ⟨pp, 0, 0⟩) = 0 := by
    rw [gamma_plus pp, mul_smul_comm, slash_sq_zero (by rw [g_cvec]; simp [LC.dot]), smul_zero]
  have hD : D4.γ (cvec ⟨1, 0, 0⟩) = DiracModel4.γ (cvec ⟨1, 0, 0⟩) := rfl
  rw [hD, Matrix.trace_mul_comm, smul_mul_assoc, Matrix.trace_smul, crossMatP, mul_add, mul_smul_comm]
  simp only [← mul_assoc, h0, zero_mul, add_zero, smul_zero, Matrix.trace_zero]

/-- **[P4.h13.reg.e11.h3]** A linear denominator grows linearly. -/
theorem linear_denom_bound {a : ℝ} (ha : a ≠ 0) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℝ, c * (1 + |m|) ≤ ‖Model.SM.feynmanDenom true ((a * m + b : ℝ) : ℂ) η‖ := by
  have ha' : 0 < |a| := abs_pos.2 ha
  have hd : 0 < |a| + |b| + η := by positivity
  refine ⟨|a| * η / (|a| + |b| + η) / 2, by positivity, fun m => ?_⟩
  have e : Model.SM.feynmanDenom true ((a * m + b : ℝ) : ℂ) η = ((a * m + b : ℝ) : ℂ) + (η : ℝ) * I := by
    simp [Model.SM.feynmanDenom, Chain.i0Sign]
  have h1 : |a * m + b| ≤ ‖Model.SM.feynmanDenom true ((a * m + b : ℝ) : ℂ) η‖ := by
    rw [e]; have := Complex.abs_re_le_norm (((a * m + b : ℝ) : ℂ) + (η : ℝ) * I); simpa using this
  have h2 : η ≤ ‖Model.SM.feynmanDenom true ((a * m + b : ℝ) : ℂ) η‖ := by
    rw [e]; have := Complex.abs_im_le_norm (((a * m + b : ℝ) : ℂ) + (η : ℝ) * I)
    simpa [abs_of_pos hη] using this
  generalize ‖Model.SM.feynmanDenom true ((a * m + b : ℝ) : ℂ) η‖ = N at h1 h2 ⊢
  have h3 : |a| * |m| ≤ N + |b| := by
    have : |a * m| ≤ |a * m + b| + |b| := by
      have := abs_sub (a * m + b) b; rwa [add_sub_cancel_right] at this
    rw [abs_mul] at this; linarith
  rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 : η * (|a| * |m|) ≤ η * (N + |b|) := mul_le_mul_of_nonneg_left h3 hη.le
  have h5 : |b| * η ≤ |b| * N := mul_le_mul_of_nonneg_left h2 (abs_nonneg b)
  have h6 : |a| * η ≤ |a| * N := mul_le_mul_of_nonneg_left h2 ha'.le
  have h7 : 0 ≤ |a| * N := mul_nonneg ha'.le (hη.le.trans h2)
  have h8 : 0 ≤ |b| * N := mul_nonneg (abs_nonneg b) (hη.le.trans h2)
  have h9 : 0 ≤ η * N := mul_nonneg hη.le (hη.le.trans h2)
  nlinarith

/-- **[P4.h13.reg.e11.c]** The `l⁻` integrand of the vertex is integrable at finite `i0`, for `X ≠ 0, 1`. -/
theorem integrable_vertexMinus {Q x : ℝ} (R : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (ε : ℂ) {η : ℝ} (hη : 0 < η) :
    Integrable (vertexMinus Q x R ε η) := by
  obtain ⟨c1, p1, b1⟩ := linear_denom_bound (a := 2 * x) (by simpa) (-R) hη
  obtain ⟨c2, p2, b2⟩ := linear_denom_bound (a := 2 * x - 2) (by
    intro h; exact hx1 (by linarith)) (-R) hη
  obtain ⟨c3, p3, b3⟩ := linear_denom_bound (a := 2 * x) (by simpa) (-R - x * Q ^ 2) hη
  have e1 : ∀ m : ℝ, 2 * x * m + -R = 2 * x * m - R := fun m => by ring
  have e2 : ∀ m : ℝ, (2 * x - 2) * m + -R = 2 * x * m - R - 2 * m := fun m => by ring
  have e3 : ∀ m : ℝ, 2 * x * m + (-R - x * Q ^ 2) = 2 * x * m - R - x * Q ^ 2 := fun m => by ring
  simp only [e1] at b1
  simp only [e2] at b2
  simp only [e3] at b3
  set A1 : ℂ := 8 * (1 - ε) * (2 * Q ^ 2 + ε * Q ^ 2 * (2 * x) - 2 * x * Q ^ 2) with hA1
  set A0 : ℂ := 8 * (1 - ε) * (-Q ^ 4 + Q ^ 4 * x - ε * Q ^ 2 * R) with hA0
  refine Integrable.mono' (g := fun m => (‖A1‖ + ‖A0‖) / (c1 * c2 * c3) * (1 + m ^ 2)⁻¹)
    (integrable_inv_one_add_sq.const_mul _) ?_ (Filter.Eventually.of_forall fun m => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    unfold vertexMinus Model.SM.feynmanDenom
    fun_prop
  have hN : vertexMinus Q x R ε η m = (A1 * m + A0) /
      (Model.SM.feynmanDenom true ((2 * x * m - R : ℝ) : ℂ) η *
        Model.SM.feynmanDenom true ((2 * x * m - R - 2 * m : ℝ) : ℂ) η *
          Model.SM.feynmanDenom true ((2 * x * m - R - x * Q ^ 2 : ℝ) : ℂ) η) := by
    rw [vertexMinus, hA1, hA0]
    congr 1
    ring
  have hm : 0 < 1 + |m| := by positivity
  rw [hN, norm_div, norm_mul, norm_mul]
  have hD : c1 * (1 + |m|) * (c2 * (1 + |m|)) * (c3 * (1 + |m|)) ≤
      ‖Model.SM.feynmanDenom true ((2 * x * m - R : ℝ) : ℂ) η‖ *
        ‖Model.SM.feynmanDenom true ((2 * x * m - R - 2 * m : ℝ) : ℂ) η‖ *
          ‖Model.SM.feynmanDenom true ((2 * x * m - R - x * Q ^ 2 : ℝ) : ℂ) η‖ := by
    have := b1 m
    have := b2 m
    have := b3 m
    gcongr <;> assumption
  have hnum : ‖A1 * m + A0‖ ≤ (‖A1‖ + ‖A0‖) * (1 + |m|) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg A1, norm_nonneg A0, abs_nonneg m, mul_nonneg (norm_nonneg A0) (abs_nonneg m)]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hD).trans ?_
  have hsq : 1 + m ^ 2 ≤ (1 + |m|) ^ 2 := by nlinarith [abs_nonneg m, sq_abs m]
  rw [show (‖A1‖ + ‖A0‖) * (1 + |m|) / (c1 * (1 + |m|) * (c2 * (1 + |m|)) * (c3 * (1 + |m|))) =
    (‖A1‖ + ‖A0‖) / (c1 * c2 * c3) * ((1 + |m|) ^ 2)⁻¹ by field_simp]
  gcongr

end DISFact.HardKernelReal
