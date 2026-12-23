import DISFact.Assembly.LinePolesShell
import DISFact.Assembly.ThreeLineLoopIntegral

/-!
# Three lines in a loop: from the residue sum of linear denominators to the closed form of `A₀` (B62 V9.3 a, c)

`LF.lineSum` ([R.15a.3.p2.v93b]) and `LF.loneValue` ([R.15a.3.E.h2y19f]) agree at `η = 0`, so N1c-tt
[R.15a.3.E.h2y34c] gives `A₀` of a shell sum with a quadratic numerator. The case of two lines with the same minus
component (`Mₙ` not distinct), which N1e [R.15a.3.E.h2y35h] excludes. No Feynman graphs.
-/

namespace DISFact.LF

open Polynomial MeasureTheory Filter Finset Complex
open scoped Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **[R.15a.3.p2.v106a]** Relabelling the poles. -/
theorem residue_comp_perm {n : ℕ} (z : Fin n → ℂ) (P : ℂ[X]) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    residue (fun i => z (e i)) P j = residue z P (e j) := by
  unfold residue
  congr 1
  exact Finset.prod_equiv e (fun i => by simp) (fun i _ => rfl)

/-- **[R.15a.3.p2.v106a]** The residue sum does not depend on the order of the lines. -/
theorem lineSum_comp_perm {n : ℕ} (σ : ℝ) (a b : Fin n → ℝ) (P : ℂ[X]) (η : ℝ) (e : Equiv.Perm (Fin n)) :
    lineSum σ (fun j => a (e j)) (fun j => b (e j)) P η = lineSum σ a b P η := by
  unfold lineSum
  rw [Equiv.prod_comp e (fun j => (a j : ℂ))]
  have h : (∑ j ∈ univ.filter (fun j => σ * a (e j) < 0), residue (fun j => linePole σ (a (e j)) (b (e j)) η) P j) =
      ∑ j ∈ univ.filter (fun j => σ * a j < 0), residue (fun j => linePole σ (a j) (b j) η) P j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Eq.trans ?_ (Equiv.sum_comp e _)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [residue_comp_perm (fun j => linePole σ (a j) (b j) η) P e j]
  rw [h]

/-- **[R.15a.3.p2.v106b]** All residues of a quadratic numerator over three distinct poles add up to its top
coefficient (Lagrange interpolation). -/
theorem sum_residue_three {z : Fin 3 → ℂ} (hz : Function.Injective z) (c : Fin 3 → ℂ) :
    ∑ j, residue z (numPoly c) j = (numPoly c).coeff 2 := by
  have hd : (numPoly c).degree < (univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_natDegree).trans_lt (by
      exact_mod_cast natDegree_numPoly (by norm_num) c)
  have := Lagrange.coeff_eq_sum (s := univ) (v := z) hz.injOn hd
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  rfl

open Classical in
/-- **[R.15a.3.p2.v106] V9.3 a: `lineSum` = `loneValue`** at `η = 0`, for distinct poles; `σ = ±1` is the side of the
cut. -/
theorem lineSum_eq_loneValue {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : Fin 3 → ℝ} (hy : ∀ n, y n ≠ 0)
    (r q : Fin 3 → ℝ) (c : Fin 3 → ℂ)
    (hab : ∀ i j, i ≠ j → 2 * y i * (2 * y j * r j - q j) ≠ 2 * y j * (2 * y i * r i - q i)) :
    lineSum σ (fun n => 2 * y n) (fun n => 2 * y n * r n - q n) (numPoly c) 0 =
      σ * loneValue (fun n => σ * y n) r (fun n => σ * q n) c 0 := by
  have hσσ : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : (σ : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hσσ
  have hy' : ∀ n, (y n : ℂ) ≠ 0 := fun n => by exact_mod_cast hy n
  have hp : (fun j => lfPole (σ * y j) (r j) (σ * q j) 0) =
      fun j => linePole σ (2 * y j) (2 * y j * r j - q j) 0 := by
    funext j
    have := hy' j
    simp only [lfPole, linePole]
    push_cast
    field_simp
    ring
  have hinj := linePole_injective (σ := σ) (a := fun n => 2 * y n) (b := fun n => 2 * y n * r n - q n)
    (fun j => mul_ne_zero two_ne_zero (hy j)) hab 0
  have hf : (univ.filter fun j => σ * (2 * y j) < 0) = univ.filter fun j => σ * y j < 0 := by
    refine Finset.filter_congr fun j _ => ?_
    constructor <;> intro h <;> nlinarith
  have hprod : (∏ j, (2 * ((σ * y j : ℝ) : ℂ))) = σ * ∏ j, ((2 * y j : ℝ) : ℂ) := by
    simp only [Fin.prod_univ_three]
    push_cast
    linear_combination (8 * σ * y 0 * y 1 * y 2 : ℂ) * hσσ
  have hP0 : (∏ j, ((2 * y j : ℝ) : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    push_cast; exact mul_ne_zero two_ne_zero (hy' j)
  have hX : ∀ A X : ℂ, σ * ((σ : ℂ)⁻¹ * A * X) = A * X := fun A X => by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hσ0, one_mul]
  rw [lineSum, loneValue, hp, hf, hprod, mul_inv, hX]
  congr 2
  split_ifs with h
  · rfl
  · rw [← sum_residue_three hinj c, ← Finset.sum_filter_add_sum_filter_not univ fun j => σ * y j < 0]
    simp only [add_sub_cancel_right]

/-- **[R.15a.3.p2.v106c]** A polynomial is known from its values at real points. -/
theorem eq_of_eval_real {N M : ℂ[X]} (h : ∀ y : ℝ, N.eval (y : ℂ) = M.eval (y : ℂ)) : N = M :=
  Polynomial.eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective Complex.ofReal_injective).mono
    (by rintro _ ⟨y, rfl⟩; exact h y))

/-- **[R.15a.3.p2.v106d] V9.3 a: the shell sum of a bilinear numerator** `−2 Σ P_μ Q_ν m_{μν}`: it tends to a constant and
its `1/tt` coefficient is `σ A₀`, `A₀` the closed form [R.15a.3.E.h2y31f]. Only `yₙ ≠ 0` and poles apart are needed; `e`
puts the lone gluon line last. -/
theorem tendsto_shellSum_quad {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {y : Fin 3 → ℝ} (hy : ∀ n, y n ≠ 0)
    (r : Fin 3 → ℝ) (ρ : Fin 3 → Fin 2 → ℝ) (m : Fin 4 → Fin 4 → ℂ) {a B c : Fin 3 → ℝ} {w : Fin 3 → E2}
    {N : E2 → ℂ[X]} (e : Equiv.Perm (Fin 3)) (ha : ∀ n, a (e n) = 2 * y n)
    (hB : ∀ v n, circleB B c w v (e n) = 2 * y n * r n - ((v 0 + ρ n 0) ^ 2 + (v 1 + ρ n 1) ^ 2))
    (hN : ∀ v, N v = numPoly (quadCoeff (fun μ ν => -2 * m μ ν) (lineVec (r 0) (y 0) fun i => v i + ρ 0 i)
      (lineVec (r 1) (y 1) fun i => v i + ρ 1 i))) (hP : PolesApart a B c w) :
    ∃ G₀ : ℂ, Tendsto (fun tt => shellSum σ a (circleB B c w) N tt) atTop (𝓝 G₀) ∧
      Tendsto (fun tt : ℝ => (tt : ℂ) * (shellSum σ a (circleB B c w) N tt - G₀)) atTop
        (𝓝 (σ * loopA0 y r ρ m)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, r ∈ rBox R := ⟨∑ n, |r n|, fun n =>
    Finset.single_le_sum (f := fun n => |r n|) (fun i _ => abs_nonneg _) (mem_univ n)⟩
  obtain ⟨G, hG⟩ := avgExp_loneValue hy ρ m hσ R
  obtain ⟨-, -, C, T, hC, hT, hE⟩ := hG.const_mul (σ : ℂ)
  have hF : ∀ᶠ tt : ℝ in atTop, ‖shellSum σ a (circleB B c w) N tt - σ * G - σ * loopA0 y r ρ m / tt‖ ≤ C / tt ^ 2 := by
    filter_upwards [eventually_ge_atTop T, hP.eventually] with tt ht hap
    have h0 : 0 ≤ tt := zero_le_one.trans (hT.trans ht)
    suffices key : shellSum σ a (circleB B c w) N tt = (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (σ : ℂ) * loneValue (fun n => σ * y n) r
          (fun n => σ * ((![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 0 + ρ n 0) ^ 2 +
            (![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] 1 + ρ n 1) ^ 2))
          (quadCoeff (fun μ ν => -2 * m μ ν)
            (lineVec (r 0) (y 0) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 0 i)
            (lineVec (r 1) (y 1) fun i => ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ 1 i)) 0 by
      rw [key]; exact (hE tt ht r hR).2
    rw [shellSum]
    refine congrArg _ ?_
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have c0 : circlePt tt φ 0 = Real.sqrt tt * Real.cos φ := by simp [circlePt]
    have c1 : circlePt tt φ 1 = Real.sqrt tt * Real.sin φ := by simp [circlePt]
    have hv := hap _ (norm_circlePt h0 φ)
    have hi : ∀ (n : Fin 3), (fun i => circlePt tt φ i + ρ n i) = fun i =>
        ![Real.sqrt tt * Real.cos φ, Real.sqrt tt * Real.sin φ] i + ρ n i := fun n => by
      funext i; fin_cases i
      · simp [c0]
      · simp [c1]
    have hbe : (fun n => circleB B c w (circlePt tt φ) (e n)) = fun n => 2 * y n * r n -
        ((circlePt tt φ 0 + ρ n 0) ^ 2 + (circlePt tt φ 1 + ρ n 1) ^ 2) := funext fun n => hB _ n
    have hl := lineSum_comp_perm σ a (circleB B c w (circlePt tt φ)) (N (circlePt tt φ)) 0 e
    rw [funext ha, hbe, hN, lineSum_eq_loneValue hσ hy] at hl
    · refine (hN _ ▸ hl.symm).trans ?_
      simp only [hi, c0, c1, Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro i j hij
      have := hv (e i) (e j) fun h => hij (e.injective h)
      rwa [ha, ha, hB, hB] at this
  have ht0 := tendsto_ofReal_inv_atTop
  have h2 : Tendsto (fun tt : ℝ => (tt : ℂ) * (shellSum σ a (circleB B c w) N tt - σ * G)) atTop
      (𝓝 (σ * loopA0 y r ρ m)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun tt : ℝ => C * tt⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [hF, eventually_gt_atTop 0] with tt h ht
    have hc : (tt : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e1 : (tt : ℂ) * (shellSum σ a (circleB B c w) N tt - σ * G) - σ * loopA0 y r ρ m =
        tt * (shellSum σ a (circleB B c w) N tt - σ * G - σ * loopA0 y r ρ m / tt) := by
      field_simp
    rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left h ht.le).trans (le_of_eq ?_)
    field_simp
  refine ⟨σ * G, ?_, h2⟩
  simpa using (tendsto_zero_of_mul h2).add_const (σ * G : ℂ)

/-! ### Two lines with the same minus component -/

/-- **[R.15a.3.p2.v107a]** A linear function on an interval. -/
theorem integral_indicator_linear {p q : ℝ} (h : p ≤ q) (α β : ℂ) :
    Integrable ((Set.Ioo p q).indicator fun s : ℝ => α + β * s) ∧
      ∫ s, (Set.Ioo p q).indicator (fun s : ℝ => α + β * s) s = α * (q - p) + β * ((q ^ 2 - p ^ 2) / 2) := by
  have hc : Continuous fun s : ℝ => α + β * s := by fun_prop
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).2
    ((hc.integrableOn_Icc (a := p) (b := q)).mono_set Set.Ioo_subset_Icc_self), ?_⟩
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_add (by simp) ((by fun_prop : Continuous fun s : ℝ => β * (s : ℂ)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_id]
  simp only [intervalIntegral.integral_const, Complex.real_smul]
  push_cast
  ring

/-- **[R.15a.3.p2.v107b]** `A₀` for `y = (s + e, s, s)` and equal transverse momenta: only line `0` can be alone. -/
theorem loopA0_degenerate {e : ℝ} (he : e ≠ 0) (s : ℝ) (r : Fin 3 → ℝ) (m : Fin 4 → Fin 4 → ℂ) :
    loopA0 (fun n => s + ![e, 0, 0] n) r 0 m = if s * (s + e) < 0 then
      Real.pi * I * ((if s + e < 0 then -1 else 1) / (e * e) *
        ((r 1 - r 0 + s * (r 1 + r 2 - 2 * r 0) / e) * m 0 0 + s * m 0 1 + (s + e) * (m 1 0 + m 2 2 + m 3 3)))
      else 0 := by
  have l0 : Lone (fun n => s + ![e, 0, 0] n) 0 ↔ s * (s + e) < 0 := by simp [Lone]
  have l1 : ¬ Lone (fun n => s + ![e, 0, 0] n) 1 := by
    simp only [Lone, not_and_or, not_lt]; left; simp; exact mul_self_nonneg s
  have l2 : ¬ Lone (fun n => s + ![e, 0, 0] n) 2 := by
    simp only [Lone, not_and_or, not_lt]; right; simp; exact mul_self_nonneg s
  rw [loopA0, Fin.sum_univ_three, ite_eq_right l1, ite_eq_right l2, add_zero, add_zero]
  by_cases h : s * (s + e) < 0
  swap
  · rw [ite_eq_right (mt l0.1 h), ite_eq_right h]
  rw [ite_eq_left (l0.2 h), ite_eq_left h]
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have hd : s - (s + e) = -e := by ring
  simp only [lonePref, loneBracket, zero_add, Fin.isValue, show (0 : Fin 3) + 2 = 2 from rfl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, add_zero, Pi.zero_apply, sub_self, zero_div, mul_zero, hd]
  by_cases h3 : s + e < 0 <;> simp only [h3, ite_true, ite_false] <;> push_cast <;> field_simp <;> ring

/-- **[R.15a.3.p2.v107] The case `M_a = M_g` of N1e:** two of the three lines have the same minus component and all have
the same transverse momentum. Compared with [R.15a.3.E.h2y35h] the sign of `m₁₀` is reversed and `m₀₀` enters. -/
theorem integral_loopA0_degenerate {e : ℝ} (he : e ≠ 0) (r : Fin 3 → ℝ) (m : Fin 4 → Fin 4 → ℂ) :
    Integrable (fun s : ℝ => loopA0 (fun n => s + ![e, 0, 0] n) r 0 m) ∧
      ∫ s : ℝ, loopA0 (fun n => s + ![e, 0, 0] n) r 0 m =
        Real.pi * I * ((r 1 - r 2) / (2 * e) * m 0 0 + (m 1 0 - m 0 1 + m 2 2 + m 3 3) / 2) := by
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he
  let α : ℂ := (r 1 - r 0) * m 0 0 + e * (m 1 0 + m 2 2 + m 3 3)
  let β : ℂ := (r 1 + r 2 - 2 * r 0) / e * m 0 0 + m 0 1 + (m 1 0 + m 2 2 + m 3 3)
  rcases lt_or_gt_of_ne he with h | h
  · have hf : (fun s : ℝ => loopA0 (fun n => s + ![e, 0, 0] n) r 0 m) = fun s => (Real.pi * I * (-1 / (e * e))) *
        (Set.Ioo 0 (-e)).indicator (fun s : ℝ => α + β * s) s := by
      funext s
      rw [loopA0_degenerate he, Set.indicator_apply]
      by_cases hs : s ∈ Set.Ioo 0 (-e)
      · have h2 : s + e < 0 := by linarith [hs.2]
        rw [ite_eq_left hs, ite_eq_left (mul_neg_of_pos_of_neg hs.1 h2), ite_eq_left h2]
        simp only [α, β]; ring
      · rw [ite_eq_right hs, ite_eq_right, mul_zero]
        intro h3
        rcases mul_neg_iff.1 h3 with h4 | h4
        · exact hs ⟨h4.1, by linarith [h4.2]⟩
        · linarith [h4.1, h4.2]
    obtain ⟨i1, i2⟩ := integral_indicator_linear (p := 0) (q := -e) (by linarith) α β
    rw [hf]
    refine ⟨i1.const_mul _, ?_⟩
    rw [integral_const_mul, i2]
    simp only [α, β]; push_cast; field_simp; ring
  · have hf : (fun s : ℝ => loopA0 (fun n => s + ![e, 0, 0] n) r 0 m) = fun s => (Real.pi * I * (1 / (e * e))) *
        (Set.Ioo (-e) 0).indicator (fun s : ℝ => α + β * s) s := by
      funext s
      rw [loopA0_degenerate he, Set.indicator_apply]
      by_cases hs : s ∈ Set.Ioo (-e) 0
      · have h2 : 0 < s + e := by linarith [hs.1]
        rw [ite_eq_left hs, ite_eq_left (mul_neg_of_neg_of_pos hs.2 h2), ite_eq_right (not_lt.2 h2.le)]
        simp only [α, β]; ring
      · rw [ite_eq_right hs, ite_eq_right, mul_zero]
        intro h3
        rcases mul_neg_iff.1 h3 with h4 | h4
        · linarith [h4.1, h4.2]
        · exact hs ⟨by linarith [h4.2], h4.1⟩
    obtain ⟨i1, i2⟩ := integral_indicator_linear (p := -e) (q := 0) (by linarith) α β
    rw [hf]
    refine ⟨i1.const_mul _, ?_⟩
    rw [integral_const_mul, i2]
    simp only [α, β]; push_cast; field_simp; ring

end DISFact.LF
