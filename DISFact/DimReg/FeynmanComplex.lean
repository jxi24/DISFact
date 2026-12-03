import DISFact.DimReg.RadialProduct

/-!
# Chapter 2 — Dimensional regularization: Feynman parametrization with complex masses (P0.FP)

[P0.FP.7]: the two-factor formula [P0.FP.2] for complex `A, B` with `Re A, Re B > 0`, by the
identity theorem in `A` and then in `B` from the real case. [P0.FP.8]: the `n + 1`-factor formula
[P0.FP.1] for complex `Aᵢ` with `Re Aᵢ > 0`, by the same induction.

A common half plane other than `Re > 0` (for example E1 masses with `Im μ < 0`, where `ρ² + μ` can
have negative real part) is not covered: rotating the masses changes principal branches.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[P0.FP.7d] Right half plane** `Re z > 0`. -/
def rightHalfPlane : Set ℂ := {z | 0 < z.re}

/-- **[P0.FP.7a]** The right half plane is open and convex (hence preconnected). -/
theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane := isOpen_lt continuous_const continuous_re

/-- **[P0.FP.7b]** The right half plane is preconnected. -/
theorem isPreconnected_rightHalfPlane : IsPreconnected rightHalfPlane :=
  (convex_halfSpace_re_gt 0).isPreconnected

/-- **[P0.FP.7c]** Positive reals accumulate at `1` from `ℂ ∖ {1}`. -/
theorem frequently_ofReal_pos_nhdsNE_one (P : ℂ → Prop) (hP : ∀ x : ℝ, 0 < x → P x) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), P z := by
  set δ : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hδ : Tendsto δ atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := (continuous_ofReal.tendsto _).comp (h.const_add 1)
      simpa [δ, Function.comp_def] using this
    · simp only [δ, mem_compl_iff, mem_singleton_iff]
      intro h
      have h' : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact hδ.frequently (Frequently.of_forall fun n => hP _ (by positivity))

/-- **[P0.FP.7e] Complex two-factor integrand** `t^{a−1}(1 − t)^{b−1}(tA + (1 − t)B)^{−c}`. -/
noncomputable def feynTwoIntegrandC (A B : ℂ) (a b c : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (b - 1) * ((t : ℂ) * A + (1 - (t : ℂ)) * B) ^ (-c)

/-- **[P0.FP.7f]** The convex combination `α z + (1 − α) C` has real part at least
`min(Re z, Re C)` for `α ∈ [0, 1]`. -/
theorem min_le_re_convex {z C : ℂ} {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    min z.re C.re ≤ ((α : ℂ) * z + (1 - (α : ℂ)) * C).re := by
  have e : ((α : ℂ) * z + (1 - (α : ℂ)) * C).re = α * z.re + (1 - α) * C.re := by simp
  rw [e]
  have h1 := min_le_left z.re C.re
  have h2 := min_le_right z.re C.re
  nlinarith [hα.1, hα.2]

/-- **[P0.FP.7g] Holomorphy of the two-factor integral in one mass.** For `Re C > 0`,
`Re a, Re b > 0`, `Re c ≥ 0` and a measurable weight `α : ℝ → [0, 1]`,
`z ↦ ∫₀¹ t^{a−1}(1 − t)^{b−1}(α(t) z + (1 − α(t)) C)^{−c} dt` is differentiable on `Re z > 0`. -/
theorem differentiableOn_feynTwo {C a b c : ℂ} (hC : 0 < C.re) (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 ≤ c.re) {α : ℝ → ℝ} (hαm : Measurable α)
    (hα : ∀ t ∈ Ioo (0 : ℝ) 1, α t ∈ Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (a - 1) *
      ((1 - t : ℝ) : ℂ) ^ (b - 1) * ((α t : ℂ) * z + (1 - (α t : ℂ)) * C) ^ (-c))
      rightHalfPlane := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  set k := min (z₀.re / 2) C.re
  have hk : 0 < k := lt_min (by linarith) hC
  have hbeta : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1))
      (Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (betaIntegral_convergent ha hb)
  set K := k ^ (-c.re) * Real.exp (Real.pi * |c.im|)
  have hre : ∀ z ∈ Metric.ball z₀ (z₀.re / 2), ∀ t ∈ Ioo (0 : ℝ) 1,
      k ≤ ((α t : ℂ) * z + (1 - (α t : ℂ)) * C).re := by
    intro z hz t ht
    have hzr : z₀.re / 2 < z.re := by
      have h1 := abs_re_le_norm (z - z₀)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have : |(z - z₀).re| < z₀.re / 2 := h1.trans_lt hz
      rw [sub_re] at this
      linarith [(abs_lt.mp this).1]
    exact (min_le_min hzr.le le_rfl).trans (min_le_re_convex (hα t ht))
  refine (differentiableAt_integral_of_holo (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun z (t : ℝ) => (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (b - 1) *
      ((α t : ℂ) * z + (1 - (α t : ℂ)) * C) ^ (-c)) (R := z₀.re / 2) (by linarith)
    (bound := fun t : ℝ => ‖(t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1)‖ * K)
    (hbeta.norm.mul_const K)
    (fun z _ => by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop) ?_ ?_).differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
    have hsl : (α t : ℂ) * z + (1 - (α t : ℂ)) * C ∈ slitPlane :=
      Or.inl (hk.trans_le (hre z hz t ht))
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul (differentiableAt_const _) ?_
    exact (((differentiableAt_const _).mul differentiableAt_id).add
      (differentiableAt_const _)).cpow_const hsl
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
    have hw := hre z hz t ht
    rw [norm_mul, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    refine (norm_cpow_neg_le _ c).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos hk (hw.trans (re_le_norm _)) (by linarith)

/-- **[P0.FP.7h]** `z ↦ z^{−a}` is differentiable on the right half plane. -/
theorem differentiableOn_cpow_neg (a : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => z ^ (-a)) rightHalfPlane := fun _ hz =>
  (differentiableAt_id.cpow_const (Or.inl hz)).differentiableWithinAt

/-- **[P0.FP.7] Two-factor Feynman parametrization with complex masses.** For `Re A, Re B > 0`
and `Re a, Re b > 0`:
`∫₀¹ t^{a−1}(1 − t)^{b−1}(tA + (1 − t)B)^{−(a+b)} dt = Γ(a)Γ(b)/Γ(a + b) · A^{−a} B^{−b}`
(principal branches). Proof: [P0.FP.2] for real masses, then the identity theorem on the right
half plane, first in `A` ([P0.FP.7g]) and then in `B`. -/
theorem feynman_two_powC {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) {a b : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) :
    ∫ t in Ioo (0 : ℝ) 1, feynTwoIntegrandC A B a b (a + b) t =
      Gamma a * Gamma b / Gamma (a + b) * (A ^ (-a) * B ^ (-b)) := by
  have hc : 0 ≤ (a + b).re := by rw [add_re]; linarith
  -- real masses
  have hreal : ∀ x y : ℝ, 0 < x → 0 < y →
      ∫ t in Ioo (0 : ℝ) 1, feynTwoIntegrandC x y a b (a + b) t =
        Gamma a * Gamma b / Gamma (a + b) * ((x : ℂ) ^ (-a) * (y : ℂ) ^ (-b)) := by
    intro x y hx hy
    rw [← (feynman_two_pow hx hy ha hb).2]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    simp only [feynTwoIntegrandC, feynTwoIntegrand]
    push_cast
    ring_nf
  -- complex `A`, real `B`
  have hA' : ∀ y : ℝ, 0 < y →
      EqOn (fun z => ∫ t in Ioo (0 : ℝ) 1, feynTwoIntegrandC z y a b (a + b) t)
      (fun z => Gamma a * Gamma b / Gamma (a + b) * (z ^ (-a) * (y : ℂ) ^ (-b)))
      rightHalfPlane := by
    intro y hy
    have hF := differentiableOn_feynTwo (C := y) (by simpa using hy) ha hb hc measurable_id
      (fun t ht => ⟨ht.1.le, ht.2.le⟩)
    have hG : DifferentiableOn ℂ
        (fun z => Gamma a * Gamma b / Gamma (a + b) * (z ^ (-a) * (y : ℂ) ^ (-b)))
        rightHalfPlane :=
      ((differentiableOn_cpow_neg a).mul_const _).const_mul _
    refine (hF.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
      (hG.analyticOnNhd isOpen_rightHalfPlane) isPreconnected_rightHalfPlane
      (show (1 : ℂ) ∈ rightHalfPlane by simp [rightHalfPlane]) ?_
    exact frequently_ofReal_pos_nhdsNE_one _ fun x hx => by
      simp only [id]
      exact hreal x y hx hy
  -- complex `A` and `B`
  have hcg : ∀ z : ℂ, (∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (b - 1) *
      (((1 - t : ℝ) : ℂ) * z + (1 - ((1 - t : ℝ) : ℂ)) * A) ^ (-(a + b))) =
      ∫ t in Ioo (0 : ℝ) 1, feynTwoIntegrandC A z a b (a + b) t := by
    intro z
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [feynTwoIntegrandC]
    congr 2
    push_cast
    ring
  have hF := differentiableOn_feynTwo (C := A) hA ha hb hc (α := fun t => 1 - t)
    (by fun_prop) (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hG : DifferentiableOn ℂ
      (fun z => Gamma a * Gamma b / Gamma (a + b) * (A ^ (-a) * z ^ (-b))) rightHalfPlane :=
    ((differentiableOn_cpow_neg b).const_mul _).const_mul _
  have hB' := (hF.analyticOnNhd isOpen_rightHalfPlane).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd isOpen_rightHalfPlane) isPreconnected_rightHalfPlane
    (show (1 : ℂ) ∈ rightHalfPlane by simp [rightHalfPlane])
    (frequently_ofReal_pos_nhdsNE_one _ fun y hy => by
      rw [hcg]
      exact hA' y hy (show 0 < A.re from hA))
  have := hB' (show 0 < B.re from hB)
  simp only at this
  rw [← hcg, this]

/-! ### `n + 1` factors with complex masses -/

/-- **[P0.FP.8d1] Feynman-parameter integrand with complex masses**
`∏ xᵢ^{bᵢ−1} (Σ xᵢ Aᵢ)^{−Σb}`. -/
noncomputable def feynIntegrandC {n : ℕ} (A : Fin (n + 1) → ℂ) (b : Fin (n + 1) → ℂ)
    (x : Fin (n + 1) → ℝ) : ℂ :=
  feynWeight b x * (∑ i, (x i : ℂ) * A i) ^ (-(∑ i, b i))

/-- **[P0.FP.8d2]** Merging the last two complex masses: `(A₀, …, t A_n + (1 − t) A_{n+1})`. -/
noncomputable def mergeLastAC (n : ℕ) (A : Fin (n + 2) → ℂ) (t : ℝ) : Fin (n + 1) → ℂ :=
  Fin.snoc (fun k : Fin n => A k.castSucc.castSucc)
    ((t : ℂ) * A (Fin.last n).castSucc + (1 - (t : ℂ)) * A (Fin.last (n + 1)))

/-- **[P0.FP.8a]** For `Re Aᵢ > 0` and `Re bᵢ > 0` the complex-mass integrand is integrable on
the simplex. -/
theorem integrable_feynIntegrandC {n : ℕ} {A : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hA : ∀ i, 0 < (A i).re) (hb : ∀ i, 0 < (b i).re) :
    Integrable (feynIntegrandC A b) (simplexMeasure n) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => (A i).re)
    ⟨0, Finset.mem_univ _⟩
  set m := (A i₀).re
  have hm : 0 < m := hA i₀
  set B := ∑ i, b i
  have hBre : 0 ≤ B.re := by
    simp only [B, re_sum]; exact Finset.sum_nonneg fun i _ => (hb i).le
  refine ((integrable_feynWeight hb).norm.mul_const
    (m ^ (-B.re) * Real.exp (Real.pi * |B.im|))).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold feynIntegrandC feynWeight
    fun_prop
  · filter_upwards [ae_simplexMeasure n] with x hx
    have hS : m ≤ (∑ i, (x i : ℂ) * A i).re := by
      rw [re_sum]
      calc m = ∑ i, x i * m := by rw [← Finset.sum_mul, hx.2, one_mul]
        _ ≤ ∑ i, ((x i : ℂ) * A i).re := Finset.sum_le_sum fun i _ => by
            rw [re_ofReal_mul]
            exact mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ _)) (hx.1 i).le
    rw [feynIntegrandC, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_cpow_neg_le _ _).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos hm (hS.trans (re_le_norm _)) (by linarith)

/-- **[P0.FP.8b]** `Σ xᵢ Aᵢ` after splitting equals `Σ yⱼ A′ⱼ` with merged complex masses. -/
theorem sum_split_mulC (n : ℕ) (A : Fin (n + 2) → ℂ) (y : Fin (n + 1) → ℝ) (t : ℝ) :
    ∑ i, (simplexSplit n y t i : ℂ) * A i = ∑ j, (y j : ℂ) * mergeLastAC n A t j := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc (f := fun j => (y j : ℂ) * _)]
  simp only [simplexSplit_castSucc_castSucc, simplexSplit_last_castSucc, simplexSplit_last,
    mergeLastAC, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  ring

/-- **[P0.FP.8c]** The product of propagators with merged complex masses. -/
theorem prod_mergeLastAC_cpow (n : ℕ) (A : Fin (n + 2) → ℂ) (b : Fin (n + 2) → ℂ) (t : ℝ) :
    ∏ j, (mergeLastAC n A t j) ^ (-mergeLast n b j) =
      (∏ k : Fin n, (A k.castSucc.castSucc) ^ (-b k.castSucc.castSucc)) *
        ((t : ℂ) * A (Fin.last n).castSucc + (1 - (t : ℂ)) * A (Fin.last (n + 1))) ^
          (-(b (Fin.last n).castSucc + b (Fin.last (n + 1)))) := by
  rw [Fin.prod_univ_castSucc]
  simp only [mergeLastAC, mergeLast, Fin.snoc_castSucc, Fin.snoc_last]

/-- **[P0.FP.8] General Feynman parametrization with complex masses** (`n + 1` factors). For
`Re Aᵢ > 0` and `Re bᵢ > 0`:
`∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Aᵢ)^{−Σb} = ∏Γ(bᵢ)/Γ(Σb) · ∏ Aᵢ^{−bᵢ}` (principal branches).
Same induction as [P0.FP.1], with [P0.FP.7] for the merge step. -/
theorem integral_feynIntegrandC (n : ℕ) {A : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hA : ∀ i, 0 < (A i).re) (hb : ∀ i, 0 < (b i).re) :
    ∫ x, feynIntegrandC A b x ∂simplexMeasure n =
      (∏ i, Gamma (b i)) / Gamma (∑ i, b i) * ∏ i, (A i) ^ (-b i) := by
  induction n with
  | zero =>
    simp only [simplexMeasure]
    rw [integral_dirac]
    simp only [feynIntegrandC, feynWeight, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, ofReal_one, one_cpow, Finset.prod_const_one, one_mul, Finset.sum_singleton,
      Finset.prod_singleton]
    rw [div_self (Gamma_ne_zero_of_re_pos (hb 0)), one_mul]
  | succ n ih =>
    rw [integral_simplexMeasure_succ n (integrable_feynIntegrandC hA hb)]
    set c := b (Fin.last n).castSucc
    set d := b (Fin.last (n + 1))
    have hb' : ∀ j, 0 < (mergeLast n b j).re := by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [mergeLast, Fin.snoc_last, add_re]
        linarith [hb (Fin.last n).castSucc, hb (Fin.last (n + 1))]
      · simp only [mergeLast, Fin.snoc_castSucc]; exact hb _
    have hA' : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, 0 < (mergeLastAC n A t j).re := by
      intro t ⟨h0, h1⟩ j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [mergeLastAC, Fin.snoc_last, add_re, re_ofReal_mul]
        have e : ((1 - (t : ℂ)) * A (Fin.last (n + 1))).re =
            (1 - t) * (A (Fin.last (n + 1))).re := by
          rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
        rw [e]
        nlinarith [hA (Fin.last n).castSucc, hA (Fin.last (n + 1))]
      · simp only [mergeLastAC, Fin.snoc_castSucc]; exact hA _
    set K := (∏ j, Gamma (mergeLast n b j)) / Gamma (∑ j, mergeLast n b j) *
      ∏ k : Fin n, (A k.castSucc.castSucc) ^ (-b k.castSucc.castSucc)
    have key : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫ y, (y (Fin.last n) : ℂ) * feynIntegrandC A b (simplexSplit n y t) ∂simplexMeasure n =
          K * feynTwoIntegrandC (A (Fin.last n).castSucc) (A (Fin.last (n + 1))) c d (c + d) t := by
      intro t ht
      have h := ih (hA' t ht) hb'
      have e : ∫ y, (y (Fin.last n) : ℂ) * feynIntegrandC A b (simplexSplit n y t)
            ∂simplexMeasure n =
          ((t : ℂ) ^ (c - 1) * ((1 - t : ℝ) : ℂ) ^ (d - 1)) *
            ∫ y, feynIntegrandC (mergeLastAC n A t) (mergeLast n b) y ∂simplexMeasure n := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_simplexMeasure n] with y hy
        simp only [feynIntegrandC]
        rw [← mul_assoc, feyn_pointwise n b hy.1 ht, sum_split_mulC, sum_mergeLast]
        ring
      rw [e, h, prod_mergeLastAC_cpow, sum_mergeLast]
      simp only [K, feynTwoIntegrandC, sum_mergeLast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo key, integral_const_mul,
      feynman_two_powC (hA _) (hA _) (hb _) (hb _)]
    have hcd : Gamma (c + d) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      rw [add_re]; linarith [hb (Fin.last n).castSucc, hb (Fin.last (n + 1))])
    simp only [K, sum_mergeLast]
    rw [Fin.prod_univ_castSucc (f := fun j => Gamma (mergeLast n b j))]
    simp only [mergeLast, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_castSucc (f := fun i => Gamma (b i)),
      Fin.prod_univ_castSucc (f := fun i => Gamma (b (Fin.castSucc i))),
      Fin.prod_univ_castSucc (f := fun i => (A i) ^ (-b i)),
      Fin.prod_univ_castSucc (f := fun i => (A (Fin.castSucc i)) ^ (-b (Fin.castSucc i)))]
    have hcd' : Gamma (b (Fin.last n).castSucc + b (Fin.last (n + 1))) ≠ 0 := hcd
    field_simp

/-- **[P0.FP.8e] Standard form with complex masses.** For `Re Aᵢ > 0`, `Re bᵢ > 0`:
`∏ Aᵢ^{−bᵢ} = Γ(Σb)/∏Γ(bᵢ) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Aᵢ)^{−Σb}`. -/
theorem feynman_simplexC (n : ℕ) {A : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hA : ∀ i, 0 < (A i).re) (hb : ∀ i, 0 < (b i).re) :
    ∏ i, (A i) ^ (-b i) =
      Gamma (∑ i, b i) / (∏ i, Gamma (b i)) * ∫ x, feynIntegrandC A b x ∂simplexMeasure n := by
  have hB : Gamma (∑ i, b i) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [re_sum]
    exact Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty)
  have hP : ∏ i, Gamma (b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero_of_re_pos (hb i)
  rw [integral_feynIntegrandC n hA hb]
  field_simp

end DISFact.DR
