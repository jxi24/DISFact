import DISFact.DimReg.SplitRecurrence

/-!
# Chapter 2 — Feynman-parameter identities for the massless hard loop (P0.G4 helpers)

Identities and bounds for the simplex integral
`J_b(z; M) = ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Mᵢ)^{z/2 − Σb}` ([P0.FP.Ed4]) used by the Euler-operator
recurrences of [P0.G4] (issue #46). Raising one power `bᵢ ↦ bᵢ + 1` multiplies the weight by `xᵢ`,
so
* `Σᵢ Mᵢ J_{b+eᵢ}(z) = J_b(z)` ([P0.G4.h24]) and `Σᵢ J_{b+eᵢ}(z + 2) = J_b(z)` ([P0.G4.h25]);
* the derivative along a family of masses is `(z/2 − Σb) Σᵢ Mᵢ' J_{b+eᵢ}(z)` ([P0.G4.h27]).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {n : ℕ}

/-- **[P0.G4.h22]** Raising the power `bᵢ` by one multiplies the Feynman weight by `xᵢ`
(for `xᵢ > 0`). -/
theorem feynWeight_add_single (b : Fin (n + 1) → ℂ) (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ}
    (hx : 0 < x i) : feynWeight (b + Pi.single i 1) x = (x i : ℂ) * feynWeight b x := by
  unfold feynWeight
  calc ∏ j, (x j : ℂ) ^ ((b + Pi.single i 1 : Fin (n + 1) → ℂ) j - 1)
      = ∏ j, ((if j = i then (x i : ℂ) else 1) * (x j : ℂ) ^ (b j - 1)) :=
        Finset.prod_congr rfl fun j _ => by
          by_cases h : j = i
          · subst h
            simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
            rw [show b j + 1 - 1 = (b j - 1) + 1 by ring,
              cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one]
            ring
          · simp [h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]; simp

/-- **[P0.G4.h23]** `Σ (b + eᵢ) = Σ b + 1`, and raised powers keep `Re > 0`. -/
theorem sum_add_single (b : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∑ j, (b + Pi.single i 1 : Fin (n + 1) → ℂ) j = ∑ j, b j + 1 := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ite_true]

/-- **[P0.G4.h23a]** Raised powers keep `Re > 0`. -/
theorem re_add_single_pos {b : Fin (n + 1) → ℂ} (hb : ∀ j, 0 < (b j).re) (i : Fin (n + 1)) :
    ∀ j, 0 < ((b + Pi.single i 1 : Fin (n + 1) → ℂ) j).re := by
  intro j
  by_cases h : j = i
  · subst h; simp only [Pi.add_apply, Pi.single_eq_same, add_re, one_re]; linarith [hb j]
  · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]; exact hb j

/-- **[P0.G4.h23b]** Annulus bounds for the Feynman mass when every `Mᵢ ∈ lowerSlit`. -/
theorem exists_feynMassC_bounds {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ᵐ x ∂simplexMeasure n,
      feynMassC M x ≠ 0 ∧ ‖feynMassC M x‖ ∈ Icc lo hi := by
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hM
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  refine ⟨m / ‖ω‖, ∑ i, ‖M i‖, div_pos hm hω, ?_⟩
  filter_upwards [ae_simplexMeasure n] with x hx
  exact ⟨ne_zero_of_mem_lowerSlit (sum_mem_lowerSlit hM hx.1),
    norm_feynMassC_mem_Icc hωr hmμ hx⟩

/-- **[P0.G4.h23c]** The Feynman integrand is integrable when every `Mᵢ ∈ lowerSlit`. -/
theorem integrable_feynMassIntegrandC {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (w : ℂ) :
    Integrable (fun x => feynWeight b x * feynMassC M x ^ w) (simplexMeasure n) := by
  obtain ⟨lo, hi, hlo, hB⟩ := exists_feynMassC_bounds hM
  have h := integrable_simplexPow hb (φ := fun _ => 1) (M := feynMassC M) measurable_const
    (by unfold feynMassC; fun_prop) hlo (Cφ := 1) (Eventually.of_forall fun _ => by simp) hB w
  simpa using h

/-- **[P0.G4.h24] Mass identity:** `Σᵢ Mᵢ J_{b+eᵢ}(z) = J_b(z)`. -/
theorem sum_mass_mul_feynMassIntegralC {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (z : ℂ) :
    ∑ i, M i * feynMassIntegralC z M (b + Pi.single i 1) = feynMassIntegralC z M b := by
  simp only [feynMassIntegralC, sum_add_single]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => ((integrable_feynMassIntegrandC hM
      (re_add_single_pos hb i) _).const_mul (M i))]
  refine integral_congr_ae ?_
  obtain ⟨lo, hi, -, hB⟩ := exists_feynMassC_bounds hM (n := n)
  filter_upwards [ae_simplexMeasure n, hB] with x hx hQ
  simp only [feynWeight_add_single b _ (hx.1 _)]
  have e : ∀ i, M i * ((x i : ℂ) * feynWeight b x *
      feynMassC M x ^ (z / 2 - (∑ j, b j + 1))) =
      feynWeight b x * feynMassC M x ^ (z / 2 - (∑ j, b j + 1)) * ((x i : ℂ) * M i) :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
  change _ * feynMassC M x = _
  rw [mul_assoc, show z / 2 - (∑ j, b j + 1) = z / 2 - ∑ j, b j - 1 by ring,
    cpow_sub _ _ hQ.1, cpow_one, div_mul_cancel₀ _ hQ.1]

/-- **[P0.G4.h25] Shift identity:** `Σᵢ J_{b+eᵢ}(z + 2) = J_b(z)` (since `Σ xᵢ = 1`). -/
theorem sum_feynMassIntegralC_add_two {M : Fin (n + 1) → ℂ} (hM : ∀ i, M i ∈ lowerSlit)
    {b : Fin (n + 1) → ℂ} (hb : ∀ i, 0 < (b i).re) (z : ℂ) :
    ∑ i, feynMassIntegralC (z + 2) M (b + Pi.single i 1) = feynMassIntegralC z M b := by
  simp only [feynMassIntegralC, sum_add_single]
  rw [← integral_finsetSum _ fun i _ => integrable_feynMassIntegrandC hM
      (re_add_single_pos hb i) _]
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexMeasure n] with x hx
  simp only [feynWeight_add_single b _ (hx.1 _)]
  rw [show (z + 2) / 2 - (∑ j, b j + 1) = z / 2 - ∑ j, b j by ring, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have : ∑ i, (x i : ℂ) = 1 := by exact_mod_cast hx.2
  rw [this, one_mul]

end DISFact.DR
