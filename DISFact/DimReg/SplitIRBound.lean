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

/-- **[P0.G4.h54] Norm of the Feynman weight** on the open simplex. -/
theorem norm_feynWeight {n : ℕ} (b : Fin (n + 1) → ℂ) {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i) :
    ‖feynWeight b x‖ = ∏ i, x i ^ ((b i).re - 1) := by
  unfold feynWeight
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_cpow_eq_rpow_re_of_pos (hx i), sub_re, one_re]

/-- **[P0.G4.h55] The IR bound for `J`.** Masses `M₀ = t²` (the massless line at the centre) and
`Re(ω Mⱼ) ≥ m > 0` for `j ≠ 0`, all `‖Mⱼ‖ ≤ C`. For `σ₁ < 0`, `θ ∈ [0, 1]` with
`Σ_{j≠0} Re bⱼ + (1 − θ)σ₁ > 0`, there is `K` with `‖J_b(z; M)‖ ≤ K (1 + t^{2θσ₁})` whenever
`Re(z/2 − Σb) ∈ [σ₁, σ₂]` and `|Im(z/2 − Σb)| ≤ T`. -/
theorem norm_feynMassIntegralC_le_ir {n : ℕ} {b : Fin (n + 2) → ℂ} (hb : ∀ i, 0 < (b i).re)
    {ω' : ℂ} (hω'r : ω'.re = 1) {m Cm : ℝ} (hm : 0 < m) {σ₁ σ₂ T θ : ℝ} (hσ₁ : σ₁ < 0)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hγ : 0 < (∑ i, (b i).re - (b 0).re) + (1 - θ) * σ₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → ∀ M : Fin (n + 2) → ℂ, M 0 = ((t ^ 2 : ℝ) : ℂ) →
      (∀ j, j ≠ 0 → m ≤ (ω' * M j).re) → (∀ j, ‖M j‖ ≤ Cm) → ∀ z : ℂ,
        (z / 2 - ∑ i, b i).re ∈ Icc σ₁ σ₂ → |(z / 2 - ∑ i, b i).im| ≤ T →
          ‖feynMassIntegralC z M b‖ ≤ K * (1 + t ^ (2 * θ * σ₁)) := by
  set β : Fin (n + 2) → ℝ := fun i => (b i).re
  have hβ : ∀ i, 0 < β i := hb
  set γ := ∑ i, β i - β 0
  have hγ0 : 0 < γ := by
    simp only [γ]
    rw [Fin.sum_univ_succ, add_sub_cancel_left]
    exact Finset.sum_pos (fun i _ => hβ _) Finset.univ_nonempty
  obtain ⟨C, hC, hmarg⟩ := lintegral_simplex_marginal n β hβ
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := ir_lintegral_bound (hβ 0) hγ0 hγ hm
  have hω : 0 < ‖ω'‖ := norm_pos_iff.mpr fun h => by simp [h] at hω'r
  set Cst := Real.exp (Real.pi * T) * (max 1 Cm) ^ (σ₂ - σ₁) * ‖ω'‖ ^ (-σ₁)
  have hCst : 0 ≤ Cst := by positivity
  refine ⟨Cst * C.toReal * max K₁ K₂, by positivity, fun t ht M hM0 hMj hMC z hw hT => ?_⟩
  set w := z / 2 - ∑ i, b i
  set G : ℝ → ℝ := fun x => (m / 2) ^ σ₁ + (t ^ 2 / 2) ^ (θ * σ₁) * ((1 - x) * m) ^ ((1 - θ) * σ₁)
  have hGm : Measurable G := by fun_prop
  -- pointwise bound
  have hpt : ∀ᵐ x ∂simplexMeasure (n + 1),
      ENNReal.ofReal ‖feynWeight b x * feynMassC M x ^ w‖ ≤
        ENNReal.ofReal Cst * ((∏ i, ENNReal.ofReal (x i ^ (β i - 1))) * ENNReal.ofReal (G (x 0))) := by
    filter_upwards [ae_simplexMeasure (n + 1)] with x hx
    have hx0 : x 0 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hx.1 0, ?_⟩
      have h := hx.2
      rw [Fin.sum_univ_succ] at h
      have : 0 < ∑ i : Fin (n + 1), x i.succ := Finset.sum_pos (fun i _ => hx.1 _)
        Finset.univ_nonempty
      linarith
    set Q := feynMassC M x
    -- real part lower bound
    have hre : x 0 * t ^ 2 + (1 - x 0) * m ≤ (ω' * Q).re := by
      have e : (ω' * Q).re = ∑ i, x i * (ω' * M i).re := by
        simp only [Q, feynMassC, Finset.mul_sum, re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, re_ofReal_mul]
      rw [e, Fin.sum_univ_succ, hM0, mul_comm ω', re_ofReal_mul, hω'r, mul_one]
      have hs : 1 - x 0 = ∑ i : Fin (n + 1), x i.succ := by
        have h := hx.2; rw [Fin.sum_univ_succ] at h; linarith
      rw [hs, Finset.sum_mul]
      have := Finset.sum_le_sum fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hMj i.succ (Fin.succ_ne_zero i)) (hx.1 i.succ).le
      linarith
    have hX : 0 < x 0 * t ^ 2 + (1 - x 0) * m := by
      have := hx0.1; have := hx0.2; positivity
    have hQlow : (x 0 * t ^ 2 + (1 - x 0) * m) / ‖ω'‖ ≤ ‖Q‖ := by
      rw [div_le_iff₀ hω]
      have := re_mul_le_norm_mul ω' Q
      linarith
    have hQ0 : 0 < ‖Q‖ := lt_of_lt_of_le (div_pos hX hω) hQlow
    have hQhi : ‖Q‖ ≤ max 1 Cm := by
      refine le_trans ?_ (le_max_right _ _)
      calc ‖Q‖ ≤ ∑ i, ‖(x i : ℂ) * M i‖ := norm_sum_le _ _
        _ ≤ ∑ i, x i * Cm := Finset.sum_le_sum fun i _ => by
            rw [norm_mul, norm_real, Real.norm_of_nonneg (hx.1 i).le]
            exact mul_le_mul_of_nonneg_left (hMC i) (hx.1 i).le
        _ = Cm := by rw [← Finset.sum_mul, hx.2, one_mul]
    -- the power
    have hpow : ‖Q ^ w‖ ≤ Cst * G (x 0) := by
      have h1 := norm_cpow_neg_le Q (-w)
      simp only [neg_neg, neg_re, neg_im, abs_neg] at h1
      have h2 : ‖Q‖ ^ w.re ≤ ‖Q‖ ^ σ₁ * (max 1 Cm) ^ (σ₂ - σ₁) := by
        rw [show w.re = σ₁ + (w.re - σ₁) by ring, Real.rpow_add hQ0]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hQ0.le _)
        refine (Real.rpow_le_rpow hQ0.le hQhi (by linarith [hw.1])).trans ?_
        exact Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) (by linarith [hw.2])
      have h3 : ‖Q‖ ^ σ₁ ≤ (x 0 * t ^ 2 + (1 - x 0) * m) ^ σ₁ * ‖ω'‖ ^ (-σ₁) := by
        refine (Real.rpow_le_rpow_of_nonpos (div_pos hX hω) hQlow hσ₁.le).trans (le_of_eq ?_)
        rw [Real.div_rpow hX.le hω.le, Real.rpow_neg hω.le, div_eq_mul_inv]
      have h4 := ir_pointwise hσ₁ hθ0 hθ1 hm ht hx0
      have hexp : Real.exp (Real.pi * |w.im|) ≤ Real.exp (Real.pi * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT Real.pi_pos.le)
      have hX0 : 0 ≤ (x 0 * t ^ 2 + (1 - x 0) * m) ^ σ₁ := Real.rpow_nonneg hX.le _
      calc ‖Q ^ w‖ ≤ ‖Q‖ ^ w.re * Real.exp (Real.pi * |w.im|) := h1
        _ ≤ ((x 0 * t ^ 2 + (1 - x 0) * m) ^ σ₁ * ‖ω'‖ ^ (-σ₁) * (max 1 Cm) ^ (σ₂ - σ₁)) *
            Real.exp (Real.pi * T) := by
          refine mul_le_mul (h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))) hexp
            (Real.exp_pos _).le (by positivity)
        _ ≤ (G (x 0) * ‖ω'‖ ^ (-σ₁) * (max 1 Cm) ^ (σ₂ - σ₁)) * Real.exp (Real.pi * T) := by
          gcongr
        _ = Cst * G (x 0) := by simp only [Cst]; ring
    rw [norm_mul, norm_feynWeight b hx.1]
    have hG0 : 0 ≤ G (x 0) := by
      have := hx0.2
      simp only [G]; positivity
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.rpow_pos_of_pos (hx.1 i) _).le),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hx.1 i) _).le),
      ← ENNReal.ofReal_mul hCst]
    refine ENNReal.ofReal_le_ofReal ?_
    have hP : 0 ≤ ∏ i, x i ^ (β i - 1) :=
      Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hx.1 i) _).le
    calc (∏ i, x i ^ ((b i).re - 1)) * ‖Q ^ w‖ ≤ (∏ i, x i ^ (β i - 1)) * (Cst * G (x 0)) :=
          mul_le_mul_of_nonneg_left hpow hP
      _ = _ := by ring
  have hmeas : Measurable fun x : Fin (n + 2) → ℝ =>
      (∏ i, ENNReal.ofReal (x i ^ (β i - 1))) * ENNReal.ofReal (G (x 0)) :=
    (measurable_prod_rpow _ β).mul (hGm.ennreal_ofReal.comp (measurable_pi_apply 0))
  have hlint : ∫⁻ x, ENNReal.ofReal ‖feynWeight b x * feynMassC M x ^ w‖ ∂simplexMeasure (n + 1) ≤
      ENNReal.ofReal (Cst * C.toReal * (K₁ + K₂ * t ^ (2 * θ * σ₁))) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_const_mul _ hmeas, hmarg _ hGm.ennreal_ofReal]
    have hK' := hK t ht
    calc ENNReal.ofReal Cst * (C * ∫⁻ t in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (t ^ (β 0 - 1) * (1 - t) ^ ((∑ i, β i) - β 0 - 1)) *
            ENNReal.ofReal (G t))
        ≤ ENNReal.ofReal Cst * (C * ENNReal.ofReal (K₁ + K₂ * t ^ (2 * θ * σ₁))) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
          ring_nf
  have hJ : ‖feynMassIntegralC z M b‖ ≤ Cst * C.toReal * (K₁ + K₂ * t ^ (2 * θ * σ₁)) := by
    rw [feynMassIntegralC]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
  refine hJ.trans ?_
  have ht' : 0 ≤ t ^ (2 * θ * σ₁) := Real.rpow_nonneg ht.le _
  have hm1 : K₁ ≤ max K₁ K₂ := le_max_left _ _
  have hm2 : K₂ ≤ max K₁ K₂ := le_max_right _ _
  have hA : 0 ≤ Cst * C.toReal := by positivity
  calc Cst * C.toReal * (K₁ + K₂ * t ^ (2 * θ * σ₁))
      ≤ Cst * C.toReal * (max K₁ K₂ + max K₁ K₂ * t ^ (2 * θ * σ₁)) := by gcongr
    _ = _ := by ring

/-- **[P0.G4.h56]** With a single line, `J_b(z; M) = M₀^{z/2 − b₀}`. -/
theorem feynMassIntegralC_fin_one (z : ℂ) (M b : Fin 1 → ℂ) :
    feynMassIntegralC z M b = M 0 ^ (z / 2 - ∑ i, b i) := by
  simp only [feynMassIntegralC, simplexMeasure]
  rw [integral_dirac]
  simp [feynWeight, feynMassC]

/-- **[P0.G4.h57]** For `t ∈ (0, δ]`, `e ∈ [e₁, e₂]`, `λ ≥ max(0, −e₁)`:
`t^e ≤ max(1, δ)^{|e₂|} (1 + t^{−λ})`. -/
theorem rpow_le_ir {t δ e e₁ e₂ lam : ℝ} (ht : 0 < t) (htδ : t ≤ δ) (he : e ∈ Icc e₁ e₂)
    (hl : -e₁ ≤ lam) :
    t ^ e ≤ (max 1 δ) ^ |e₂| * (1 + t ^ (-lam)) := by
  have hD : 1 ≤ (max 1 δ) ^ |e₂| := Real.one_le_rpow (le_max_left _ _) (abs_nonneg _)
  have htl : 0 ≤ t ^ (-lam) := Real.rpow_nonneg ht.le _
  rcases le_or_gt t 1 with h1 | h1
  · have : t ^ e ≤ t ^ (-lam) := Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith [he.1])
    nlinarith
  · have h2 : t ^ e ≤ t ^ e₂ := Real.rpow_le_rpow_of_exponent_le h1.le he.2
    have h3 : t ^ e₂ ≤ (max 1 δ) ^ |e₂| := by
      rcases le_or_gt e₂ 0 with h | h
      · exact (Real.rpow_le_one_of_one_le_of_nonpos h1.le h).trans hD
      · rw [abs_of_pos h]
        exact Real.rpow_le_rpow ht.le (htδ.trans (le_max_right _ _)) h.le
    nlinarith

/-- **[P0.G4.h58] Local IR bound, uniform near `z₀`.** In the IR setting (`M₀ = t²`,
`Re(ω Mⱼ) ≥ m` for `j ≠ 0`, `‖Mⱼ‖ ≤ C`, `0 < t ≤ δ`), if `Re z₀ − 2 Re b₀ + N > 0` with `N > 0`,
there are `ε > 0`, `K` and `0 ≤ λ < N` with `‖J_b(z; M)‖ ≤ K (1 + t^{−λ})` for `|z − z₀| < ε`. -/
theorem ir_J_local_bound {n : ℕ} {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) {ω' : ℂ}
    (hω'r : ω'.re = 1) {m Cm δ : ℝ} (hm : 0 < m) {N : ℝ} (hN : 0 < N) {z₀ : ℂ}
    (hz₀ : 0 < z₀.re - 2 * (b 0).re + N) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K lam : ℝ, 0 ≤ lam ∧ lam < N ∧ ∀ z ∈ Metric.ball z₀ ε, ∀ t : ℝ, 0 < t →
      t ≤ δ → ∀ M : Fin (n + 1) → ℂ, M 0 = ((t ^ 2 : ℝ) : ℂ) →
        (∀ j, j ≠ 0 → m ≤ (ω' * M j).re) → (∀ j, ‖M j‖ ≤ Cm) →
          ‖feynMassIntegralC z M b‖ ≤ K * (1 + t ^ (-lam)) := by
  set η := z₀.re - 2 * (b 0).re + N
  set ε := min 1 (η / 2)
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ η / 2 := min_le_right _ _
  set w₀ := z₀ / 2 - ∑ i, b i
  set σ₁ := w₀.re - ε / 2
  set σ₂ := w₀.re + ε / 2
  set T := |w₀.im| + 1
  have hloc : ∀ z ∈ Metric.ball z₀ ε, (z / 2 - ∑ i, b i).re ∈ Icc σ₁ σ₂ ∧
      |(z / 2 - ∑ i, b i).im| ≤ T := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hd : z / 2 - ∑ i, b i - w₀ = (z - z₀) / 2 := by simp only [w₀]; ring
    have h1 : |(z / 2 - ∑ i, b i).re - w₀.re| ≤ ε / 2 := by
      rw [← sub_re, hd]
      refine (abs_re_le_norm _).trans ?_
      rw [norm_div]; simp; linarith
    have h2 : |(z / 2 - ∑ i, b i).im - w₀.im| ≤ 1 := by
      rw [← sub_im, hd]
      refine (abs_im_le_norm _).trans ?_
      rw [norm_div]; simp; linarith
    refine ⟨⟨by simp only [σ₁]; linarith [(abs_le.mp h1).1], by simp only [σ₂]; linarith [(abs_le.mp h1).2]⟩, ?_⟩
    have := abs_sub_abs_le_abs_sub (z / 2 - ∑ i, b i).im w₀.im
    simp only [T]; linarith
  have hw₀re : w₀.re = z₀.re / 2 - ∑ i, (b i).re := by simp [w₀, re_sum]
  cases n with
  | zero =>
    -- a single (massless) line: `J = (t²)^w`
    refine ⟨ε, hε, (max 1 δ) ^ |2 * σ₂| * Real.exp (Real.pi * T), max 0 (-(2 * σ₁)),
      le_max_left _ _, ?_, fun z hz t ht htδ M hM0 _ _ => ?_⟩
    · refine max_lt hN ?_
      have hs : ∑ i : Fin (0 + 1), (b i).re = (b 0).re := Fin.sum_univ_one _
      have : η = z₀.re - 2 * (b 0).re + N := rfl
      simp only [σ₁, hw₀re, hs]; linarith
    · obtain ⟨hre, him⟩ := hloc z hz
      rw [feynMassIntegralC_fin_one, hM0]
      have h1 := norm_cpow_neg_le ((t ^ 2 : ℝ) : ℂ) (-(z / 2 - ∑ i, b i))
      simp only [neg_neg, neg_re, neg_im, abs_neg] at h1
      have he : (t ^ 2) ^ (z / 2 - ∑ i, b i).re = t ^ ((2 : ℕ) * (z / 2 - ∑ i, b i).re) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      rw [norm_real, Real.norm_of_nonneg (sq_nonneg t), he] at h1
      have h2 := rpow_le_ir ht htδ (e := (2 : ℕ) * (z / 2 - ∑ i, b i).re) (e₁ := 2 * σ₁)
        (e₂ := 2 * σ₂) ⟨by push_cast; linarith [hre.1], by push_cast; linarith [hre.2]⟩
        (le_max_right 0 _)
      have hexp : Real.exp (Real.pi * |(z / 2 - ∑ i, b i).im|) ≤ Real.exp (Real.pi * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him Real.pi_pos.le)
      refine h1.trans ((mul_le_mul h2 hexp (Real.exp_pos _).le (by positivity)).trans
        (le_of_eq (by ring)))
  | succ n =>
    obtain ⟨γ, hγdef⟩ : ∃ γ, γ = ∑ i, (b i).re - (b 0).re := ⟨_, rfl⟩
    have hγ0 : 0 < γ := by
      rw [hγdef, Fin.sum_univ_succ, add_sub_cancel_left]
      exact Finset.sum_pos (fun i _ => hb _) Finset.univ_nonempty
    have hσ₁def : σ₁ = w₀.re - ε / 2 := rfl
    have hsum : ∑ i, (b i).re = γ + (b 0).re := by rw [hγdef]; ring
    obtain ⟨u, hudef⟩ : ∃ u, u = max (-σ₁) (γ / 2) := ⟨_, rfl⟩
    have hu : 0 < u := hudef ▸ lt_max_of_lt_right (by linarith)
    have hu1 : -σ₁ ≤ u := hudef ▸ le_max_left _ _
    have hu2 : u < γ + N / 2 := by
      rw [hudef]
      refine max_lt ?_ (by linarith)
      rw [hσ₁def, hw₀re, hsum]
      have : η = z₀.re - 2 * (b 0).re + N := rfl
      linarith
    obtain ⟨L, hL⟩ : ∃ L, L = max 0 (1 - γ / u) := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U, U = min 1 (N / (2 * u)) := ⟨_, rfl⟩
    have hgu : 0 < γ / u := div_pos hγ0 hu
    have hkey : 1 - γ / u < N / (2 * u) := by
      have e1 : (1 - γ / u) * u = u - γ := by field_simp
      have e2 : N / (2 * u) * u = N / 2 := by field_simp
      exact lt_of_mul_lt_mul_right (by rw [e1, e2]; linarith) hu.le
    have hLU : L < U := by
      rw [hL, hU]
      refine max_lt (lt_min one_pos (by positivity)) (lt_min (by linarith) hkey)
    have hL0 : 0 ≤ L := hL ▸ le_max_left _ _
    have hL1 : 1 - γ / u ≤ L := hL ▸ le_max_right _ _
    have hU1 : U ≤ 1 := hU ▸ min_le_left _ _
    have hU2 : U ≤ N / (2 * u) := hU ▸ min_le_right _ _
    set θ := (L + U) / 2
    have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
    have hθ1 : θ ≤ 1 := by simp only [θ]; linarith
    have hθL : 1 - γ / u < θ := by simp only [θ]; linarith
    have hθU : θ < N / (2 * u) := by simp only [θ]; linarith
    have hγ' : 0 < (∑ i, (b i).re - (b 0).re) + (1 - θ) * (-u) := by
      rw [← hγdef]
      have : (1 - θ) * u < γ / u * u := mul_lt_mul_of_pos_right (by linarith) hu
      rw [div_mul_cancel₀ _ hu.ne'] at this
      linarith
    obtain ⟨K, hK0, hK⟩ := norm_feynMassIntegralC_le_ir hb hω'r hm (σ₂ := σ₂) (T := T)
      (neg_neg_of_pos hu) hθ0 hθ1 hγ'
    refine ⟨ε, hε, K, 2 * θ * u, by positivity, ?_, fun z hz t ht _ M hM0 hMj hMC => ?_⟩
    · have : θ * (2 * u) < N / (2 * u) * (2 * u) := mul_lt_mul_of_pos_right hθU (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    · obtain ⟨hre, him⟩ := hloc z hz
      have h := hK t ht M hM0 hMj hMC z ⟨by linarith [hre.1], hre.2⟩ him
      rwa [show 2 * θ * -u = -(2 * θ * u) by ring] at h

end DISFact.DR
