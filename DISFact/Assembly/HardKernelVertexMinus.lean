import DISFact.Assembly.HardKernelVertex
import DISFact.Graphs.LightFrontLoop

/-!
# The `l⁻` integral of the virtual vertex (P4.h13, towards [G.37.V6.check])

`tendsto_vertex_minus`: with the numerator [P4.h13.u6] at `l = (x, l⁻, ρ)`, `0 < x < 1`, `R = ρ² > 0`, the `l⁻` integral at
finite `i0 = η` [LF.20] tends for `η → 0⁺` to `−8πi Q² (1−ε)` times the integrand of [G.37.V2],
`A/(R + Δ) + B/(R (R + Δ))`, `A = −(1 − x + ε)`, `B = −Q² (1 − x)²`, `Δ = x (1 − x) Q²`.
-/

namespace DISFact.HardKernelReal

open Complex Filter Topology MeasureTheory Polynomial

/-- **[P4.h13.u7]** The integrand of the `l⁻` integral: numerator [P4.h13.u6] over the three denominators, at `α = l⁻`,
`β = x Q²/2`, `λ = 2 x l⁻ − R`. -/
noncomputable def vertexMinus (Q x R : ℝ) (ε : ℂ) (η lm : ℝ) : ℂ :=
  (8 * (1 - ε) * (-Q ^ 4 + 2 * Q ^ 2 * lm + Q ^ 4 * x + ε * Q ^ 2 * (2 * x * lm - R) - 2 * lm * x * Q ^ 2)) /
    (Model.SM.feynmanDenom true ((2 * x * lm - R : ℝ) : ℂ) η *
      Model.SM.feynmanDenom true ((2 * x * lm - R - 2 * lm : ℝ) : ℂ) η *
        Model.SM.feynmanDenom true ((2 * x * lm - R - x * Q ^ 2 : ℝ) : ℂ) η)

/-- **[P4.h13.u8]** The value at finite `η`: the residue at `(p − l)² + iη = 0`. -/
noncomputable def vertexResidue (Q x R : ℝ) (ε : ℂ) (η : ℝ) : ℂ :=
  (2 * (x : ℂ) * (2 * ((x - 1 : ℝ) : ℂ)) * (2 * (x : ℂ)))⁻¹ * (2 * Real.pi * I *
    ((8 * (1 - ε) * (2 * Q ^ 2 + ε * Q ^ 2 * (2 * x) - 2 * x * Q ^ 2) *
        (((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ))) +
        8 * (1 - ε) * (-Q ^ 4 + Q ^ 4 * x - ε * Q ^ 2 * R)) /
      ((((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) - ((R : ℂ) - η * I) / (2 * x)) *
        (((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) - (((R + x * Q ^ 2 : ℝ) : ℂ) - η * I) / (2 * x)))))

/-- **[P4.h13.u9] The `l⁻` integral at finite `η`** by [LF.20]. -/
theorem integral_vertexMinus {Q x R : ℝ} (hQ : 0 < Q) (hx0 : 0 < x) (hx1 : x < 1) (ε : ℂ) {η : ℝ}
    (hη : 0 < η) : ∫ lm : ℝ, vertexMinus Q x R ε η lm = vertexResidue Q x R ε η := by
  let X : Fin 3 → ℝ := ![x, x - 1, x]
  let r : Fin 3 → ℝ := ![0, 0, 0]
  let E : Fin 3 → ℝ := ![R, R, R + x * Q ^ 2]
  have hx' : x - 1 < 0 := by linarith
  have hX : ∀ j, X j ≠ 0 := by
    intro j; fin_cases j
    exacts [hx0.ne', hx'.ne, hx0.ne']
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have i0 : 0 > (LF.lfPole (X 0) (r 0) (E 0) η).im := by
    rw [LF.lfPole_im]; exact div_neg_of_neg_of_pos (by linarith) (by change 0 < 2 * x; linarith)
  have i1 : 0 < (LF.lfPole (X 1) (r 1) (E 1) η).im := by
    rw [LF.lfPole_im]; exact div_pos_of_neg_of_neg (by linarith) (by change 2 * (x - 1) < 0; linarith)
  have i2 : 0 > (LF.lfPole (X 2) (r 2) (E 2) η).im := by
    rw [LF.lfPole_im]; exact div_neg_of_neg_of_pos (by linarith) (by change 0 < 2 * x; linarith)
  have h02 : LF.lfPole (X 0) (r 0) (E 0) η ≠ LF.lfPole (X 2) (r 2) (E 2) η := by
    intro h
    have h' : -((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * x) =
        -((0 : ℝ) : ℂ) + (((R + x * Q ^ 2 : ℝ) : ℂ) - η * I) / (2 * x) := h
    have h2 := add_left_cancel h'
    rw [div_left_inj' (mul_ne_zero two_ne_zero hxC)] at h2
    have h3 : R = R + x * Q ^ 2 := ofReal_injective (sub_left_injective h2)
    have h4 := mul_pos hx0 (pow_pos hQ 2)
    linarith
  have hinj : Function.Injective fun j => LF.lfPole (X j) (r j) (E j) η := by
    intro i j h
    dsimp only at h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Complex.im h) (i0.trans i1).ne
    · exact absurd h h02
    · exact absurd (congrArg Complex.im h) (i0.trans i1).ne'
    · rfl
    · exact absurd (congrArg Complex.im h) (i2.trans i1).ne'
    · exact absurd h.symm h02
    · exact absurd (congrArg Complex.im h) (i2.trans i1).ne
    · rfl
  let A1 : ℂ := 8 * (1 - ε) * (2 * Q ^ 2 + ε * Q ^ 2 * (2 * x) - 2 * x * Q ^ 2)
  let A0 : ℂ := 8 * (1 - ε) * (-Q ^ 4 + Q ^ 4 * x - ε * Q ^ 2 * R)
  have hdeg : (C A1 * Polynomial.X + C A0 : ℂ[X]).natDegree + 2 ≤ 3 := by
    have := natDegree_linear_le (a := A1) (b := A0)
    omega
  have key := LF.integral_lfLoop X r E η hη hX hinj (C A1 * Polynomial.X + C A0) hdeg
  have hf : (Finset.univ.filter fun j => X j < 0) = {1} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    fin_cases j
    · exact iff_of_false (fun h => absurd h.2 (not_lt.2 hx0.le)) (by decide)
    · exact iff_of_true ⟨Finset.mem_univ _, hx'⟩ rfl
    · exact iff_of_false (fun h => absurd h.2 (not_lt.2 hx0.le)) (by decide)
  have he : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  rw [hf, Finset.sum_singleton, LF.residue, he, Finset.prod_pair (by decide), Fin.prod_univ_three] at key
  have hl : (fun lm : ℝ => vertexMinus Q x R ε η lm) = fun t : ℝ =>
      (C A1 * Polynomial.X + C A0 : ℂ[X]).eval (t : ℂ) /
        ∏ j, (2 * (X j : ℂ) * ((t : ℂ) + r j) - E j + η * I) := by
    funext t
    rw [Fin.prod_univ_three]
    simp only [vertexMinus, Model.SM.feynmanDenom, Chain.i0Sign, eval_add, eval_mul, eval_C, eval_X, ite_true]
    refine congrArg₂ (· / ·) ?_ ?_
    · simp only [A1, A0]; ring
    · change _ = (2 * (x : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - R + η * I) *
        (2 * ((x - 1 : ℝ) : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - R + η * I) *
        (2 * (x : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - ((R + x * Q ^ 2 : ℝ) : ℂ) + η * I)
      push_cast; ring
  rw [hl, key]
  simp only [eval_add, eval_mul, eval_C, eval_X, LF.lfPole]
  change (2 * (x : ℂ) * (2 * ((x - 1 : ℝ) : ℂ)) * (2 * (x : ℂ)))⁻¹ * (2 * Real.pi * I *
    ((A1 * (-((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ))) + A0) /
      ((-((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
          (-((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * (x : ℂ)))) *
        (-((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
          (-((0 : ℝ) : ℂ) + (((R + x * Q ^ 2 : ℝ) : ℂ) - η * I) / (2 * (x : ℂ))))))) = _
  simp only [ofReal_zero, neg_zero, zero_add, vertexResidue, A1, A0]

set_option maxHeartbeats 1600000 in
/-- **[P4.h13.u10] The limit `η → 0⁺`** of the `l⁻` integral: the integrand of [G.37.V2]. -/
theorem tendsto_vertex_minus {Q x R : ℝ} (hQ : 0 < Q) (hx0 : 0 < x) (hx1 : x < 1) (hR : 0 < R) (ε : ℂ) :
    Tendsto (fun η : ℝ => ∫ lm : ℝ, vertexMinus Q x R ε η lm) (𝓝[>] 0)
      (𝓝 (-8 * Real.pi * I * Q ^ 2 * (1 - ε) *
        (-(1 - x + ε) / (R + x * (1 - x) * Q ^ 2) -
          Q ^ 2 * (1 - x) ^ 2 / (R * (R + x * (1 - x) * Q ^ 2))))) := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hx1C : (x - 1 : ℂ) ≠ 0 := by
    rw [show (x - 1 : ℂ) = ((x - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast (sub_neg.2 hx1).ne
  have hD : (R + x * (1 - x) * Q ^ 2 : ℂ) ≠ 0 := by
    have : 0 < R + x * (1 - x) * Q ^ 2 := by
      have := mul_pos (mul_pos hx0 (sub_pos.2 hx1)) (pow_pos hQ 2); linarith
    rw [show (R + x * (1 - x) * Q ^ 2 : ℂ) = ((R + x * (1 - x) * Q ^ 2 : ℝ) : ℂ) by push_cast; rfl]
    exact_mod_cast this.ne'
  have d1 : ((R : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * ((x - 1 : ℝ) : ℂ)) - ((R : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * x) =
      R / (2 * x * (x - 1)) := by
    push_cast; field_simp; ring
  have d2 : ((R : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
      (((R + x * Q ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * x) =
      (R + x * (1 - x) * Q ^ 2) / (2 * x * (x - 1)) := by
    push_cast; field_simp; ring
  have hden : (((R : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * ((x - 1 : ℝ) : ℂ)) - ((R : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * x)) *
      (((R : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
        (((R + x * Q ^ 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ) * I) / (2 * x)) ≠ 0 := by
    rw [d1, d2]
    have h2 : (2 * x * (x - 1) : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hxC) hx1C
    exact mul_ne_zero (div_ne_zero hRC h2) (div_ne_zero hD h2)
  have hn : Continuous fun η : ℝ =>
      8 * (1 - ε) * (2 * Q ^ 2 + ε * Q ^ 2 * (2 * x) - 2 * x * Q ^ 2) *
        (((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ))) +
        8 * (1 - ε) * (-Q ^ 4 + Q ^ 4 * x - ε * Q ^ 2 * R) := by
    simp only [div_eq_mul_inv]; fun_prop
  have hd : Continuous fun η : ℝ =>
      (((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) - ((R : ℂ) - η * I) / (2 * x)) *
        (((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) - (((R + x * Q ^ 2 : ℝ) : ℂ) - η * I) / (2 * x)) := by
    simp only [div_eq_mul_inv]; fun_prop
  have hcont : ContinuousAt (vertexResidue Q x R ε) 0 :=
    continuousAt_const.mul (continuousAt_const.mul (hn.continuousAt.div hd.continuousAt hden))
  have hval : vertexResidue Q x R ε 0 = -8 * Real.pi * I * Q ^ 2 * (1 - ε) *
      (-(1 - x + ε) / (R + x * (1 - x) * Q ^ 2) -
        Q ^ 2 * (1 - x) ^ 2 / (R * (R + x * (1 - x) * Q ^ 2))) := by
    unfold vertexResidue
    rw [d1, d2]
    push_cast
    field_simp
    ring
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (integral_vertexMinus hQ hx0 hx1 ε hη).symm

end DISFact.HardKernelReal
