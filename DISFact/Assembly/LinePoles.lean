import DISFact.Graphs.LightFrontMinus
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One free light-cone component: rational integrands with linear denominators (B62 V9.2, items 2–3)

No graphs here. The integrand is `P(y)/∏ⱼ (aⱼ y + bⱼ + σ i η)`, `σ = 1` left and `σ = −1` right of the cut
(`Model.SM.feynmanDenom`), `deg P ≤ n − 1`. The value [LF.27a] over `y` is a residue sum without
arc term ([LF.27j]); at pairwise distinct poles it has the obvious limit for `η → 0⁺`.
-/

open MeasureTheory Filter Polynomial Finset Complex
open scoped Topology

namespace DISFact

namespace LF

variable {n : ℕ}

/-- **[R.15a.3.p2.v93a]** The zero of the denominator `a y + b + σ i η`. -/
noncomputable def linePole (σ a b η : ℝ) : ℂ := -((b : ℂ) + σ * η * I) / a

/-- **[R.15a.3.p2.v93b]** The residue sum of `P(y)/∏ⱼ (aⱼ y + bⱼ + σ i η)` over the poles in the upper half
plane (`σ aⱼ < 0`), times `2πi`. -/
noncomputable def lineSum (σ : ℝ) (a b : Fin n → ℝ) (P : ℂ[X]) (η : ℝ) : ℂ :=
  (∏ j, (a j : ℂ))⁻¹ * (2 * Real.pi * I *
    ∑ j ∈ univ.filter (fun j => σ * a j < 0), residue (fun j => linePole σ (a j) (b j) η) P j)

/-- **[R.15a.3.p2.v93c]** The poles are distinct for every `η` if they are at `η = 0`. -/
theorem linePole_injective {σ : ℝ} {a b : Fin n → ℝ} (ha : ∀ j, a j ≠ 0)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) (η : ℝ) :
    Function.Injective fun j => linePole σ (a j) (b j) η := by
  intro i j h
  by_contra hij
  have hi : (a i : ℂ) ≠ 0 := by exact_mod_cast ha i
  have hj : (a j : ℂ) ≠ 0 := by exact_mod_cast ha j
  simp only [linePole] at h
  rw [div_eq_div_iff hi hj] at h
  have hre := congrArg Complex.re h
  simp at hre
  exact hab i j hij (by linarith)

/-- **[R.15a.3.p2.v93d] The value for `η > 0`** ([LF.27j] for linear denominators, both sides of the cut). -/
theorem tendsto_line_damped {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b : Fin n → ℝ} (ha : ∀ j, a j ≠ 0)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) {η : ℝ}
    (hη : 0 < η) :
    Tendsto (fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * I)⁻¹ *
        (P.eval (y : ℂ) / ∏ j, ((a j : ℂ) * y + b j + (σ * η : ℝ) * I))) (𝓝[>] 0)
      (𝓝 (lineSum σ a b P η)) := by
  have hs : (σ : ℂ) * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hs0 : (σ : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have hσ0 : σ ≠ 0 := by exact_mod_cast hs0
  have hp : ∀ j, lfPole (σ * a j / 2) 0 (-(σ * b j)) η = linePole σ (a j) (b j) η := by
    intro j
    have hj : (a j : ℂ) ≠ 0 := by exact_mod_cast ha j
    simp only [lfPole, linePole]
    push_cast
    field_simp
    linear_combination ((η : ℂ) * I) * hs
  have hx : ∀ j, σ * a j / 2 ≠ 0 := fun j => div_ne_zero (mul_ne_zero hσ0 (ha j)) two_ne_zero
  have h := (tendsto_lfLoop_damped (fun j => σ * a j / 2) (fun _ => 0) (fun j => -(σ * b j)) η hη hx
    (by simpa only [hp] using linePole_injective ha hab η) P hdeg).const_mul ((σ : ℂ) ^ n)
  have hd : ∀ y : ℝ, ∏ j, (2 * ((σ * a j / 2 : ℝ) : ℂ) * ((y : ℂ) + (0 : ℝ)) - (-(σ * b j) : ℝ) + η * I) =
      (σ : ℂ) ^ n * ∏ j, ((a j : ℂ) * y + b j + (σ * η : ℝ) * I) := by
    intro y
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    linear_combination (-(η : ℂ) * I) * hs
  have hpw : (σ : ℂ) ^ n * (σ : ℂ) ^ n = 1 := by rw [← mul_pow, hs, one_pow]
  have hpi : (σ : ℂ) ^ n * ((σ : ℂ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hs0)
  have hval : (σ : ℂ) ^ n * ((∏ j, (2 * ((σ * a j / 2 : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * I *
      ∑ j ∈ univ.filter (fun j => σ * a j / 2 < 0),
        residue (fun j => lfPole (σ * a j / 2) 0 (-(σ * b j)) η) P j)) = lineSum σ a b P η := by
    have h1 : ∏ j, (2 * ((σ * a j / 2 : ℝ) : ℂ)) = (σ : ℂ) ^ n * ∏ j, (a j : ℂ) := by
      rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring
    have h2 : univ.filter (fun j => σ * a j / 2 < 0) = univ.filter (fun j => σ * a j < 0) := by
      refine Finset.filter_congr fun j _ => ?_
      constructor <;> intro h <;> linarith
    simp only [hp, h1, h2, lineSum, mul_inv]
    linear_combination ((∏ j, (a j : ℂ))⁻¹ * (2 * Real.pi * I *
      ∑ j ∈ univ.filter (fun j => σ * a j < 0),
        residue (fun j => linePole σ (a j) (b j) η) P j)) * hpi
  rw [hval] at h
  refine h.congr fun δ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [hd y, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination ((1 - ((δ * y : ℝ) : ℂ) * I)⁻¹ * (P.eval (y : ℂ) *
    (∏ j, ((a j : ℂ) * y + b j + (σ * η : ℝ) * I))⁻¹)) * hpi

/-- **[R.15a.3.p2.v93e]** The poles are continuous in `η`. -/
theorem tendsto_linePole (σ a b : ℝ) :
    Tendsto (fun η : ℝ => linePole σ a b η) (𝓝[>] 0) (𝓝 (linePole σ a b 0)) := by
  have hc : Continuous fun η : ℝ => linePole σ a b η := by
    unfold linePole
    fun_prop
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **[R.15a.3.p2.v93f] The limit `η → 0⁺`** of [R.15a.3.p2.v93b] at distinct poles. -/
theorem tendsto_lineSum {σ : ℝ} {a b : Fin n → ℝ} (ha : ∀ j, a j ≠ 0)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) (P : ℂ[X]) :
    Tendsto (lineSum σ a b P) (𝓝[>] 0) (𝓝 (lineSum σ a b P 0)) := by
  refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_)).const_mul _
  refine ((P.continuous.tendsto _).comp (tendsto_linePole σ (a j) (b j))).div
    (tendsto_finsetProd _ fun i _ => (tendsto_linePole σ (a j) (b j)).sub
      (tendsto_linePole σ (a i) (b i))) (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
  exact sub_ne_zero.mpr ((linePole_injective ha hab 0).ne (Finset.ne_of_mem_erase hi).symm)

/-- **[R.15a.3.p2.v93g]** The iterated limit: first [LF.27a], then `η → 0⁺`. -/
theorem tendsto_limUnder_line {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b : Fin n → ℝ} (ha : ∀ j, a j ≠ 0)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) :
    Tendsto (fun η : ℝ => limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ =>
        ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * I)⁻¹ *
          (P.eval (y : ℂ) / ∏ j, ((a j : ℂ) * y + b j + (σ * η : ℝ) * I)))
      (𝓝[>] 0) (𝓝 (lineSum σ a b P 0)) := by
  refine (tendsto_lineSum ha hab P).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (tendsto_line_damped hσ ha hab P hdeg hη).limUnder_eq.symm

/-- **[R.15a.3.p2.v93h]** All poles below the real axis: the value is `0`. -/
theorem lineSum_of_pos {σ : ℝ} {a : Fin n → ℝ} (h : ∀ j, 0 < σ * a j) (b : Fin n → ℝ) (P : ℂ[X])
    (η : ℝ) : lineSum σ a b P η = 0 := by
  rw [lineSum, Finset.filter_false_of_mem fun j _ => not_lt.mpr (h j).le]
  simp

/-- **[R.15a.3.p2.v93i]** All poles above the real axis: the value is `2πi` times the top coefficient of
the numerator over `∏ aⱼ` (Lagrange interpolation). -/
theorem lineSum_of_neg {σ : ℝ} {a b : Fin n → ℝ} (h : ∀ j, σ * a j < 0)
    (hab : ∀ i j, i ≠ j → a i * b j ≠ a j * b i) (P : ℂ[X]) (hdeg : P.natDegree + 1 ≤ n) (η : ℝ) :
    lineSum σ a b P η = 2 * Real.pi * I * P.coeff (n - 1) / ∏ j, (a j : ℂ) := by
  have ha : ∀ j, a j ≠ 0 := fun j => right_ne_zero_of_mul (h j).ne
  have hP : P.degree < (univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hdeg)
  have := Lagrange.coeff_eq_sum (s := univ) (v := fun j => linePole σ (a j) (b j) η)
    ((linePole_injective ha hab η).injOn) hP
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [lineSum, Finset.filter_true_of_mem fun j _ => h j, this]
  simp only [residue]
  ring

/-- **[R.15a.3.p2.v93j]** The zero set of `α ‖v‖² + ⟪w, v⟫ + c` is a null set unless the function is `0`:
the exceptional set of the transverse momenta where two poles meet. -/
theorem ae_quadratic_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {α c : ℝ} {w : E} (h : α ≠ 0 ∨ w ≠ 0 ∨ c ≠ 0) :
    ∀ᵐ v ∂μ, α * ‖v‖ ^ 2 + inner ℝ w v + c ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  by_cases hα : α = 0
  · subst hα
    by_cases hw : w = 0
    · have hc : c ≠ 0 := by simpa [hw] using h
      simp [hw, hc]
    · by_cases hne : ∃ v₀ : E, inner ℝ w v₀ + c = 0
      · obtain ⟨v₀, hv₀⟩ := hne
        let S : AffineSubspace ℝ E := AffineSubspace.mk' v₀ (LinearMap.ker (innerSL ℝ w).toLinearMap)
        have hS : S ≠ ⊤ := by
          intro hT
          have h1 : v₀ + w ∈ S := hT ▸ AffineSubspace.mem_top ℝ E _
          have h2 : inner ℝ w w = (0 : ℝ) := by
            simpa [S, AffineSubspace.mem_mk'] using h1
          exact hw (inner_self_eq_zero.mp h2)
        refine measure_mono_null (fun v hv => ?_) (Measure.addHaar_affineSubspace μ S hS)
        have hv' : inner ℝ w v + c = 0 := by simpa using hv
        have : inner ℝ w (v - v₀) = (0 : ℝ) := by rw [inner_sub_right]; linarith
        simpa [S, AffineSubspace.mem_mk'] using this
      · push Not at hne
        have he : {v : E | (0 : ℝ) * ‖v‖ ^ 2 + inner ℝ w v + c = 0} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun v hv => hne v (by simpa using hv)
        rw [he, measure_empty]
  · refine measure_mono_null (fun v hv => ?_)
      (Measure.addHaar_sphere μ (-(1 / (2 * α)) • w) (√(‖w‖ ^ 2 / (4 * α ^ 2) - c / α)))
    have hv' : α * ‖v‖ ^ 2 + inner ℝ w v + c = 0 := hv
    have hs : ‖v - -(1 / (2 * α)) • w‖ ^ 2 = ‖w‖ ^ 2 / (4 * α ^ 2) - c / α := by
      rw [neg_smul, sub_neg_eq_add, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
        real_inner_comm, Real.norm_eq_abs, sq_abs]
      have h1 : ‖v‖ ^ 2 = -(inner ℝ w v + c) / α := by
        rw [eq_div_iff hα]
        linarith
      rw [h1]
      field_simp
      ring
    rw [mem_sphere_iff_norm, ← hs, Real.sqrt_sq (norm_nonneg _)]

/-- **[R.15a.3.p2.v93k]** For `α ≠ 0`, `α ‖v‖² + ⟪w, v⟫ + c` is bounded away from `0` on every sphere
`‖v‖² = t` with `t` large, uniformly in the direction: on the shells of [GE.E30c] two poles with different
slopes stay apart. -/
theorem eventually_one_le_abs_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α c : ℝ} {w : E} (hα : α ≠ 0) :
    ∀ᶠ t : ℝ in atTop, ∀ v : E, ‖v‖ ^ 2 = t → 1 ≤ |α * ‖v‖ ^ 2 + inner ℝ w v + c| := by
  have hα' : 0 < |α| := abs_pos.mpr hα
  set K : ℝ := ‖w‖ + |c| + 1 with hK
  have hK1 : 1 ≤ K := by have := norm_nonneg w; have := abs_nonneg c; linarith
  filter_upwards [eventually_ge_atTop ((K / |α| + 1) ^ 2)] with t ht v hv
  have hB : 0 ≤ K / |α| := by positivity
  have hr : K / |α| + 1 ≤ ‖v‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg v)
    rw [hv]; exact ht
  have h1 : K ≤ |α| * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left (show K / |α| ≤ ‖v‖ by linarith) hα'.le
    rwa [mul_div_cancel₀ _ hα'.ne'] at this
  have hr1 : 1 ≤ ‖v‖ := by linarith
  have h2 : K * ‖v‖ ≤ |α| * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h3 : ‖w‖ * ‖v‖ + |c| + 1 ≤ K * ‖v‖ := by
    rw [hK]; nlinarith [abs_nonneg c]
  have h4 : |inner ℝ w v| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
  have h5 : |α| * ‖v‖ ^ 2 = |α * ‖v‖ ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
  have h6 : |α * ‖v‖ ^ 2| ≤ |α * ‖v‖ ^ 2 + inner ℝ w v + c| + |inner ℝ w v| + |c| := by
    calc |α * ‖v‖ ^ 2| = |(α * ‖v‖ ^ 2 + inner ℝ w v + c) - inner ℝ w v - c| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  linarith

end LF

end DISFact
