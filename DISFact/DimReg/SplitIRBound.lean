import DISFact.DimReg.SplitUVFamily

/-!
# Chapter 2 — The IR bound near a massless singular point (P0.G4 helpers)

Near a point where one propagator is massless, `J_b(z; μ(v))` is bounded by
`K (1 + |v|^{−λ})` for every `λ ≥ 0` with `λ > 2 Re b₀ − Re z`, uniformly for `z` near `z₀`.
The proof uses the marginal of the first barycentric coordinate of the simplex measure (a Beta
density), obtained by peeling off the last coordinates ([P0.G4], issue #46).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology
open scoped ENNReal

/-- **[P0.G4.h50]** `Σ mergeLast β = Σ β` for real exponents. -/
theorem sum_mergeLast_real (n : ℕ) (β : Fin (n + 2) → ℝ) : ∑ j, mergeLast n β j = ∑ i, β i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := β),
    Fin.sum_univ_castSucc (f := fun i => β (Fin.castSucc i))]
  simp only [mergeLast, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- **[P0.G4.h51] Marginal of the first barycentric coordinate.** For `βᵢ > 0` there is a finite
constant `C` with `∫_{Δ_{n+1}} ∏ xᵢ^{βᵢ−1} G(x₀) = C ∫₀¹ t^{β₀−1} (1−t)^{Σβ − β₀ − 1} G(t) dt` for
every measurable `G ≥ 0`. -/
theorem lintegral_simplex_marginal (n : ℕ) (β : Fin (n + 2) → ℝ) (hβ : ∀ i, 0 < β i) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ G : ℝ → ℝ≥0∞, Measurable G →
      ∫⁻ x, (∏ i, ENNReal.ofReal (x i ^ (β i - 1))) * G (x 0) ∂simplexMeasure (n + 1) =
        C * ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (β 0 - 1) * (1 - t) ^ ((∑ i, β i) - β 0 - 1)) * G t := by
  induction n with
  | zero =>
    refine ⟨1, ENNReal.one_lt_top, fun G hG => ?_⟩
    rw [one_mul, lintegral_simplexMeasure_succ 0 (by
      exact (measurable_prod_rpow 1 β).mul (hG.comp (measurable_pi_apply 0)))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [simplexMeasure]
    have hm1 : Measurable fun y : Fin 1 → ℝ => simplexSplit 0 y t := by
      unfold simplexSplit; fun_prop
    have hm2 : Measurable fun y : Fin 1 → ℝ => ENNReal.ofReal (y (Fin.last 0)) *
        ((∏ i, ENNReal.ofReal (simplexSplit 0 y t i ^ (β i - 1))) * G (simplexSplit 0 y t 0)) :=
      (measurable_pi_apply _).ennreal_ofReal.mul
        (((measurable_prod_rpow 1 β).comp hm1).mul (hG.comp ((measurable_pi_apply 0).comp hm1)))
    rw [lintegral_dirac' _ hm2]
    have h0 : simplexSplit 0 (fun _ => 1) t 0 = t := by
      simpa using simplexSplit_last_castSucc 0 (fun _ => (1 : ℝ)) t
    have h1 : simplexSplit 0 (fun _ => 1) t 1 = 1 - t := by
      simpa using simplexSplit_last 0 (fun _ => (1 : ℝ)) t
    have hp : ∀ g : Fin 2 → ℝ≥0∞, ∏ i, g i = g 0 * g 1 := fun g => Fin.prod_univ_two g
    have hsum : ∑ i, β i = β 0 + β 1 := Fin.sum_univ_two β
    rw [hp, hsum, h0, h1]
    simp only [ENNReal.ofReal_one, one_mul]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
      show β 0 + β 1 - β 0 - 1 = β 1 - 1 by ring]
  | succ n ih =>
    set β' := mergeLast (n + 1) β
    have hβ' : ∀ j, 0 < β' j := by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [β', mergeLast, Fin.snoc_last]
        linarith [hβ (Fin.last (n + 1)).castSucc, hβ (Fin.last (n + 2))]
      · simp only [β', mergeLast, Fin.snoc_castSucc]; exact hβ _
    obtain ⟨C', hC', hIH⟩ := ih β' hβ'
    have hβ'0 : β' 0 = β 0 := by
      simp only [β', mergeLast]
      exact Fin.snoc_castSucc (α := fun _ => ℝ) (p := fun k : Fin (n + 1) => β k.castSucc.castSucc)
        (x := _) (i := 0)
    have hβ'sum : ∑ j, β' j = ∑ i, β i := sum_mergeLast_real (n + 1) β
    set Bt := ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (β (Fin.last (n + 1)).castSucc - 1) *
      (1 - t) ^ (β (Fin.last (n + 2)) - 1))
    refine ⟨Bt * C', ENNReal.mul_lt_top (beta_lintegral_lt_top (hβ _) (hβ _)) hC', fun G hG => ?_⟩
    have hmeasF : Measurable fun x : Fin (n + 3) → ℝ =>
        (∏ i, ENNReal.ofReal (x i ^ (β i - 1))) * G (x 0) :=
      (measurable_prod_rpow _ β).mul (hG.comp (measurable_pi_apply 0))
    rw [lintegral_simplexMeasure_succ (n + 1) hmeasF]
    have key : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫⁻ y, ENNReal.ofReal (y (Fin.last (n + 1))) *
          ((∏ i, ENNReal.ofReal (simplexSplit (n + 1) y t i ^ (β i - 1))) *
            G (simplexSplit (n + 1) y t 0)) ∂simplexMeasure (n + 1) =
        ENNReal.ofReal (t ^ (β (Fin.last (n + 1)).castSucc - 1) *
          (1 - t) ^ (β (Fin.last (n + 2)) - 1)) *
          ∫⁻ y, (∏ j, ENNReal.ofReal (y j ^ (β' j - 1))) * G (y 0) ∂simplexMeasure (n + 1) := by
      intro t ht
      have hm : Measurable fun y : Fin (n + 2) → ℝ =>
          (∏ j, ENNReal.ofReal (y j ^ (β' j - 1))) * G (y 0) :=
        (measurable_prod_rpow _ _).mul (hG.comp (measurable_pi_apply 0))
      rw [← lintegral_const_mul _ hm]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_simplexMeasure (n + 1)] with y hy
      have hs := simplexSplit_pos hy.1 ht
      have hy0 : simplexSplit (n + 1) y t 0 = y 0 :=
        simplexSplit_castSucc_castSucc (n + 1) y t 0
      rw [hy0, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.rpow_pos_of_pos (hs i) _).le),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.rpow_pos_of_pos (hy.1 i) _).le),
        ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (hy.1 _).le, ← ENNReal.ofReal_mul (by
          have := ht.1; have := ht.2
          exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)),
        dirichlet_pointwise_real (n + 1) β hy.1 ht]
    rw [setLIntegral_congr_fun measurableSet_Ioo key, hIH G hG, hβ'0, hβ'sum,
      lintegral_mul_const _ (by fun_prop)]
    simp only [Bt]
    ring

/-- **[P0.G4.h52] Pointwise IR inequality.** For `σ < 0`, `θ ∈ [0, 1]`, `m, t > 0`, `x ∈ (0, 1)`:
`(x t² + (1 − x) m)^σ ≤ (m/2)^σ + (t²/2)^{θσ} ((1 − x) m)^{(1−θ)σ}`. -/
theorem ir_pointwise {σ θ m t x : ℝ} (hσ : σ < 0) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm : 0 < m)
    (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x * t ^ 2 + (1 - x) * m) ^ σ ≤
      (m / 2) ^ σ + (t ^ 2 / 2) ^ (θ * σ) * ((1 - x) * m) ^ ((1 - θ) * σ) := by
  obtain ⟨hx0, hx1⟩ := hx
  have hB : 0 < (1 - x) * m := mul_pos (by linarith) hm
  have hA : 0 < t ^ 2 / 2 := by positivity
  have hX : 0 < x * t ^ 2 + (1 - x) * m := by positivity
  have hnn1 : 0 ≤ (m / 2) ^ σ := Real.rpow_nonneg (by positivity) _
  have hnn2 : 0 ≤ (t ^ 2 / 2) ^ (θ * σ) * ((1 - x) * m) ^ ((1 - θ) * σ) :=
    mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _)
  rcases lt_or_ge x (1 / 2) with h | h
  · have : m / 2 ≤ x * t ^ 2 + (1 - x) * m := by nlinarith [sq_nonneg t]
    have := Real.rpow_le_rpow_of_nonpos (by positivity) this hσ.le
    linarith
  · have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0 (by linarith : 0 ≤ 1 - θ) hA.le hB.le
      (by ring)
    have hle : (t ^ 2 / 2) ^ θ * ((1 - x) * m) ^ (1 - θ) ≤ x * t ^ 2 + (1 - x) * m := by
      refine hgm.trans ?_
      nlinarith [sq_nonneg t]
    have hpos : 0 < (t ^ 2 / 2) ^ θ * ((1 - x) * m) ^ (1 - θ) :=
      mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
    have := Real.rpow_le_rpow_of_nonpos hpos hle hσ.le
    rw [Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le] at this
    linarith

/-- **[P0.G4.h53] One-dimensional IR integral.** For `β, γ > 0`, `σ < 0`, `θ ∈ [0, 1]` with
`γ + (1 − θ)σ > 0` and `m > 0`, there are `K₁, K₂ ≥ 0` with
`∫₀¹ x^{β−1} (1−x)^{γ−1} [(m/2)^σ + (t²/2)^{θσ} ((1−x)m)^{(1−θ)σ}] dx ≤ K₁ + K₂ t^{2θσ}`
for all `t > 0`. -/
theorem ir_lintegral_bound {β γ σ θ m : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hγ' : 0 < γ + (1 - θ) * σ) (hm : 0 < m) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ t : ℝ, 0 < t →
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (β - 1) * (1 - x) ^ (γ - 1)) *
        ENNReal.ofReal ((m / 2) ^ σ + (t ^ 2 / 2) ^ (θ * σ) * ((1 - x) * m) ^ ((1 - θ) * σ)) ≤
        ENNReal.ofReal (K₁ + K₂ * t ^ (2 * θ * σ)) := by
  set I₁ := ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (β - 1) * (1 - x) ^ (γ - 1))
  set I₂ := ∫⁻ x in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (x ^ (β - 1) * (1 - x) ^ (γ + (1 - θ) * σ - 1))
  have hI₁ : I₁ < ⊤ := beta_lintegral_lt_top hβ hγ
  have hI₂ : I₂ < ⊤ := beta_lintegral_lt_top hβ hγ'
  refine ⟨(m / 2) ^ σ * I₁.toReal, (1 / 2) ^ (θ * σ) * m ^ ((1 - θ) * σ) * I₂.toReal,
    by positivity, by positivity, fun t ht => ?_⟩
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (x ^ (β - 1) * (1 - x) ^ (γ - 1)) *
        ENNReal.ofReal ((m / 2) ^ σ + (t ^ 2 / 2) ^ (θ * σ) * ((1 - x) * m) ^ ((1 - θ) * σ)) =
      ENNReal.ofReal ((m / 2) ^ σ) * ENNReal.ofReal (x ^ (β - 1) * (1 - x) ^ (γ - 1)) +
        ENNReal.ofReal ((1 / 2) ^ (θ * σ) * m ^ ((1 - θ) * σ) * t ^ (2 * θ * σ)) *
          ENNReal.ofReal (x ^ (β - 1) * (1 - x) ^ (γ + (1 - θ) * σ - 1)) := by
    intro x ⟨hx0, hx1⟩
    have h1x : 0 < 1 - x := by linarith
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [Real.mul_rpow h1x.le hm.le, Real.div_rpow (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 2),
      show (t ^ 2) ^ (θ * σ) = t ^ (2 * θ * σ) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; push_cast; ring_nf,
      show (1 - x) ^ (γ + (1 - θ) * σ - 1) = (1 - x) ^ (γ - 1) * (1 - x) ^ ((1 - θ) * σ) by
        rw [← Real.rpow_add h1x]; ring_nf,
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2), Real.one_rpow]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hI₁.ne]
  · rw [show (1 / 2) ^ (θ * σ) * m ^ ((1 - θ) * σ) * I₂.toReal * t ^ (2 * θ * σ) =
        (1 / 2) ^ (θ * σ) * m ^ ((1 - θ) * σ) * t ^ (2 * θ * σ) * I₂.toReal by ring,
      ENNReal.ofReal_mul (p := (1 / 2) ^ (θ * σ) * m ^ ((1 - θ) * σ) * t ^ (2 * θ * σ))
        (q := I₂.toReal) (by positivity), ENNReal.ofReal_toReal hI₂.ne,
      ENNReal.ofReal_mul (p := (1 / 2) ^ (θ * σ) * m ^ ((1 - θ) * σ)) (by positivity)]

end DISFact.DR
