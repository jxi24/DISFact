import DISFact.Graphs.LightFrontMinus
import Mathlib.LinearAlgebra.Lagrange

/-!
# [R.15a.3.E.h2y16] The `l⁻` value of a light-front loop closed on a lone pole (N1c-η, rung e1)

[LF.27j] gives the damped `l⁻` value for numerator degree `≤ n − 1` as the residue sum over the
lines with `xⱼ < 0`. When one line `r` is alone on its side, that sum is a single residue, up to the
arc constant (the coefficient of `(l⁻)^{n−1}`). At N1 (`n = 3`) every sign region is of this kind or
has all `xⱼ` of one sign (B103). Then only the pole differences `z_r − z_j` of opposite-sign lines
occur; their real parts do not depend on `η`, and their imaginary parts have a fixed sign.
-/

namespace DISFact.LF

open Complex Polynomial Finset Filter Topology

/-- **[R.15a.3.E.h2y16a]** For `deg P ≤ n − 1` the residues sum to the coefficient of `X^{n−1}`
(extends [LF.14]). -/
theorem sum_residue_eq_coeff {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) (P : ℂ[X])
    (hdeg : P.natDegree + 1 ≤ n) : ∑ j, residue z P j = P.coeff (n - 1) := by
  have hd : P.degree < ((univ : Finset (Fin n)).card : ℕ) := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hdeg)
  have h := Lagrange.coeff_eq_sum (s := (univ : Finset (Fin n))) (v := z) hz.injOn hd
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

/-- **[R.15a.3.E.h2y16b]** Lines with distinct plus components have distinct poles (`η ≠ 0`). -/
theorem lfPole_injective {n : ℕ} {x : Fin n → ℝ} (r E : Fin n → ℝ) {η : ℝ} (hη : η ≠ 0)
    (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x) :
    Function.Injective fun j => lfPole (x j) (r j) (E j) η := by
  intro i j h
  have h1 := congrArg Complex.im h
  simp only [lfPole_im] at h1
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero (hx i)) (mul_ne_zero two_ne_zero (hx j))] at h1
  exact hinj (mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 hη) two_ne_zero)
    (by linear_combination -h1))

/-- **[R.15a.3.E.h2y16c]** One line `r` with `x_r < 0`, all others `> 0`: the single residue at `r`. -/
theorem sum_residue_lone_neg {n : ℕ} {x : Fin n → ℝ} (z : Fin n → ℂ) (P : ℂ[X]) {r : Fin n}
    (hr : x r < 0) (ho : ∀ j, j ≠ r → 0 < x j) :
    ∑ j ∈ univ.filter (fun j => x j < 0), residue z P j = residue z P r := by
  have h : univ.filter (fun j => x j < 0) = {r} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj => by_contra fun hne => (ho j hne).not_gt hj, fun hj => hj ▸ hr⟩
  rw [h, sum_singleton]

/-- **[R.15a.3.E.h2y16d]** One line `r` with `x_r > 0`, all others `< 0`: the coefficient of
`X^{n−1}` (arc) minus the residue at `r`. -/
theorem sum_residue_lone_pos {n : ℕ} {x : Fin n → ℝ} {z : Fin n → ℂ} (hz : Function.Injective z)
    (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) {r : Fin n} (hr : 0 < x r)
    (ho : ∀ j, j ≠ r → x j < 0) :
    ∑ j ∈ univ.filter (fun j => x j < 0), residue z P j = P.coeff (n - 1) - residue z P r := by
  have h : univ.filter (fun j => x j < 0) = univ.erase r := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun hj hne => hr.not_gt (hne ▸ hj), ho j⟩
  rw [h, ← sum_residue_eq_coeff hz P hdeg, ← add_sum_erase _ _ (mem_univ r), add_sub_cancel_left]

/-- **[R.15a.3.E.h2y16e]** All `xⱼ < 0`: the coefficient of `X^{n−1}` only (no pole). -/
theorem sum_residue_all_neg {n : ℕ} {x : Fin n → ℝ} {z : Fin n → ℂ} (hz : Function.Injective z)
    (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) (ho : ∀ j, x j < 0) :
    ∑ j ∈ univ.filter (fun j => x j < 0), residue z P j = P.coeff (n - 1) := by
  rw [filter_true_of_mem fun j _ => ho j, sum_residue_eq_coeff hz P hdeg]

/-- **[R.15a.3.E.h2y16f]** All `xⱼ > 0`: zero. -/
theorem sum_residue_all_pos {n : ℕ} {x : Fin n → ℝ} (z : Fin n → ℂ) (P : ℂ[X])
    (ho : ∀ j, 0 < x j) : ∑ j ∈ univ.filter (fun j => x j < 0), residue z P j = 0 := by
  rw [filter_false_of_mem fun j _ => (ho j).not_gt, sum_empty]

/-- **[R.15a.3.E.h2y16g] Pole difference:** real part (independent of `η`) and imaginary part of
`z_i − z_j`. -/
theorem lfPole_sub {x y r s E F η : ℝ} :
    lfPole x r E η - lfPole y s F η =
      ((s - r + E / (2 * x) - F / (2 * y) : ℝ) : ℂ) + ((η * (1 / (2 * y) - 1 / (2 * x)) : ℝ) : ℂ) * I := by
  simp only [lfPole]
  push_cast
  ring

/-- **[R.15a.3.E.h2y16h]** For `x < 0 < y` the coefficient of `iη` in h2y16g is positive. -/
theorem lfPole_sub_im_pos {x y : ℝ} (hx : x < 0) (hy : 0 < y) :
    0 < 1 / (2 * y) - 1 / (2 * x) := by
  have h1 : 0 < 1 / (2 * y) := by positivity
  have h2 : 1 / (2 * x) < 0 := one_div_neg.2 (by linarith)
  linarith

/-- **[R.15a.3.E.h2y16i]** Lower bound of the pole difference, uniform in `η`. -/
theorem abs_le_norm_lfPole_sub (x y r s E F η : ℝ) :
    |s - r + E / (2 * x) - F / (2 * y)| ≤ ‖lfPole x r E η - lfPole y s F η‖ := by
  rw [lfPole_sub]
  refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
  rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- **[R.15a.3.E.h2y16j] The `l⁻` value on a lone pole, `x_r < 0`** ([LF.27j] with h2y16c). -/
theorem tendsto_lfLoop_lone_neg {n : ℕ} (x r E : Fin n → ℝ) {η : ℝ} (hη : 0 < η)
    (hx : Function.Injective x) (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) {i : Fin n}
    (hi : x i < 0) (ho : ∀ j, j ≠ i → 0 < x j) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ *
        (P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I))) (𝓝[>] 0)
      (𝓝 ((∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
        residue (fun j => lfPole (x j) (r j) (E j) η) P i))) := by
  have h0 : ∀ j, x j ≠ 0 := fun j => by
    by_cases hj : j = i
    · exact hj ▸ hi.ne
    · exact (ho j hj).ne'
  have h := tendsto_lfLoop_damped x r E η hη h0 (lfPole_injective r E hη.ne' h0 hx) P hdeg
  rwa [sum_residue_lone_neg _ P hi ho] at h

/-- **[R.15a.3.E.h2y16k] The `l⁻` value on a lone pole, `x_r > 0`** ([LF.27j] with h2y16d). -/
theorem tendsto_lfLoop_lone_pos {n : ℕ} (x r E : Fin n → ℝ) {η : ℝ} (hη : 0 < η)
    (hx : Function.Injective x) (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) {i : Fin n}
    (hi : 0 < x i) (ho : ∀ j, j ≠ i → x j < 0) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, (1 - ((ε * t : ℝ) : ℂ) * I)⁻¹ *
        (P.eval (t : ℂ) / ∏ j, (2 * (x j : ℂ) * ((t : ℂ) + r j) - E j + η * I))) (𝓝[>] 0)
      (𝓝 ((∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I * (P.coeff (n - 1) -
        residue (fun j => lfPole (x j) (r j) (E j) η) P i)))) := by
  have h0 : ∀ j, x j ≠ 0 := fun j => by
    by_cases hj : j = i
    · exact hj ▸ hi.ne'
    · exact (ho j hj).ne
  have hz := lfPole_injective r E hη.ne' h0 hx
  have h := tendsto_lfLoop_damped x r E η hη h0 hz P hdeg
  rwa [sum_residue_lone_pos hz P hdeg hi ho] at h

end DISFact.LF
