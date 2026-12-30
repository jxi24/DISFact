import DISFact.Assembly.NonVacuityVertexVirtParam

/-!
# [P5.V.1.X10] The parameter integrals of the vertex in closed form

`J_n = ∫₀¹ uⁿ (u Q² + (1-u) κ)^{-1-ε} du`. Partial integration gives `J_n` in terms of the powers `Q^{-2ε}`, `κ^{-ε}` and of `1/(Q² - κ)`,
for `ε` on both sides of `Re ε = 0`. The first power is the hard region, the second one the region of the PDF.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X10.d1]** `J_n(ε) = ∫₀¹ uⁿ (u Q² + (1-u) κ)^{-1-ε} du`. -/
noncomputable def vJ (κ Q2 : ℝ) (n : ℕ) (ε : ℂ) : ℂ := ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ n * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε)

section
variable {κ Q2 : ℝ}

/-- **[P5.V.1.X10.h1]** The mass function is positive on `[0, 1]`. -/
theorem virtM_pos (hκ : 0 < κ) (hQ : 0 < Q2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < virtM κ Q2 u :=
  (lt_min hκ hQ).trans_le (virtM_ge κ Q2 hu)

/-- **[P5.V.1.X10.h2]** Powers of the mass function are continuous on `[0, 1]`. -/
theorem virtM_cont (hκ : 0 < κ) (hQ : 0 < Q2) (n : ℕ) (s : ℂ) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ n * ((virtM κ Q2 u : ℝ) : ℂ) ^ s) (Icc 0 1) := by
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.cpow ?_ continuousOn_const fun u hu => ofReal_mem_slitPlane.2 (virtM_pos hκ hQ hu))
  unfold virtM; fun_prop

/-- **[P5.V.1.X10.h3]** They are integrable. -/
theorem virtM_int (hκ : 0 < κ) (hQ : 0 < Q2) (n : ℕ) (s : ℂ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ n * ((virtM κ Q2 u : ℝ) : ℂ) ^ s) (Ioo 0 1) :=
  ((virtM_cont hκ hQ n s).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- **[P5.V.1.X10.h4]** The derivative of the power of the mass function. -/
theorem virtM_deriv (hκ : 0 < κ) (hQ : 0 < Q2) (ε : ℂ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => ((virtM κ Q2 u : ℝ) : ℂ) ^ (-ε)) (-ε * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε) * ((Q2 - κ : ℝ) : ℂ)) u := by
  have e : ∀ u : ℝ, ((virtM κ Q2 u : ℝ) : ℂ) = (u : ℂ) * Q2 + (1 - u) * κ := fun u => by unfold virtM; push_cast; ring
  have h1 : HasDerivAt (fun z : ℂ => z * Q2 + (1 - z) * κ) (1 * (Q2 : ℂ) + (-1) * κ) (u : ℂ) :=
    ((hasDerivAt_id (u : ℂ)).mul_const (Q2 : ℂ)).add (((hasDerivAt_id (u : ℂ)).const_sub 1).mul_const (κ : ℂ))
  have h2 := (h1.cpow_const (c := -ε) (by rw [← e]; exact ofReal_mem_slitPlane.2 (virtM_pos hκ hQ hu))).comp_ofReal
  simp only [e]
  refine h2.congr_deriv ?_
  rw [show -ε - 1 = -1 - ε by ring]
  push_cast
  ring

/-- **[P5.V.1.X10.1] The integrals `J_n` in closed form:** `-ε (Q² - κ) J₀ = Q^{-2ε} - κ^{-ε}`. -/
theorem vJ_zero (hκ : 0 < κ) (hQ : 0 < Q2) (ε : ℂ) :
    -ε * ((Q2 - κ : ℝ) : ℂ) * vJ κ Q2 0 ε = (Q2 : ℂ) ^ (-ε) - (κ : ℂ) ^ (-ε) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun u : ℝ => ((virtM κ Q2 u : ℝ) : ℂ) ^ (-ε))
    (f' := fun u => -ε * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε) * ((Q2 - κ : ℝ) : ℂ))
    (fun u hu => virtM_deriv hκ hQ ε (by rwa [uIcc_of_le zero_le_one] at hu)) (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have := virtM_cont hκ hQ 0 (-1 - ε)
      simp only [pow_zero, one_mul] at this
      exact (this.const_smul (-ε)).mul continuousOn_const)
  have e0 : virtM κ Q2 0 = κ := by unfold virtM; ring
  have e1 : virtM κ Q2 1 = Q2 := by unfold virtM; ring
  rw [e0, e1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  rw [← h, integral_mul_const, integral_const_mul]
  unfold vJ
  simp only [pow_zero, one_mul]
  ring

/-- **[P5.V.1.X10.2]** The recursion `(n + 1 - ε) (Q² - κ) J_{n+1} + (n + 1) κ J_n = Q^{-2ε}`. -/
theorem vJ_succ (hκ : 0 < κ) (hQ : 0 < Q2) (n : ℕ) (ε : ℂ) :
    (n + 1 - ε) * ((Q2 - κ : ℝ) : ℂ) * vJ κ Q2 (n + 1) ε + (n + 1) * κ * vJ κ Q2 n ε = (Q2 : ℂ) ^ (-ε) := by
  have hc : ∀ k : ℕ, ContinuousOn (fun u : ℝ => (u : ℂ) ^ k * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε)) (Icc 0 1) :=
    fun k => virtM_cont hκ hQ k _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun u : ℝ => (u : ℂ) ^ (n + 1) * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-ε))
    (f' := fun u => (n + 1 - ε) * ((Q2 - κ : ℝ) : ℂ) * ((u : ℂ) ^ (n + 1) * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε)) +
      (n + 1) * κ * ((u : ℂ) ^ n * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε)))
    (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      have hM : ((virtM κ Q2 u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (virtM_pos hκ hQ hu).ne'
      have hp := (hasDerivAt_pow (n + 1) (u : ℂ)).comp_ofReal
      refine (hp.mul (virtM_deriv hκ hQ ε hu)).congr_deriv ?_
      have e : ((virtM κ Q2 u : ℝ) : ℂ) ^ (-ε) = ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε) * (u * Q2 + (1 - u) * κ) := by
        rw [show -ε = -1 - ε + 1 by ring, cpow_add _ _ hM, cpow_one]
        congr 1
        unfold virtM; push_cast; ring
      rw [e]
      push_cast
      ring) (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact ((hc (n + 1)).const_smul ((n + 1 - ε) * ((Q2 - κ : ℝ) : ℂ))).add ((hc n).const_smul ((n + 1) * (κ : ℂ))))
  have e1 : virtM κ Q2 1 = Q2 := by unfold virtM; ring
  rw [e1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_add ((virtM_int hκ hQ _ _).const_mul _) ((virtM_int hκ hQ _ _).const_mul _), integral_const_mul, integral_const_mul] at h
  simpa [vJ] using h

/-- **[P5.V.1.X10.3]** The integral with one power more: `∫ (u Q² + (1-u) κ)^{-ε} = Q² J₁ + κ (J₀ - J₁)`. -/
theorem vJ_up (hκ : 0 < κ) (hQ : 0 < Q2) (ε : ℂ) :
    ∫ u in Ioo (0 : ℝ) 1, ((virtM κ Q2 u : ℝ) : ℂ) ^ (-ε) = Q2 * vJ κ Q2 1 ε + κ * (vJ κ Q2 0 ε - vJ κ Q2 1 ε) := by
  have i0 := virtM_int hκ hQ 0 (-1 - ε)
  have i1 := virtM_int hκ hQ 1 (-1 - ε)
  have e : ∀ u ∈ Ioo (0 : ℝ) 1, ((virtM κ Q2 u : ℝ) : ℂ) ^ (-ε) = ((Q2 : ℂ) - κ) * ((u : ℂ) ^ 1 * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε)) +
      κ * ((u : ℂ) ^ 0 * ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε)) := fun u hu => by
    have hM : ((virtM κ Q2 u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (virtM_pos hκ hQ ⟨hu.1.le, hu.2.le⟩).ne'
    have e : ((virtM κ Q2 u : ℝ) : ℂ) ^ (-ε) = ((virtM κ Q2 u : ℝ) : ℂ) ^ (-1 - ε) * (u * Q2 + (1 - u) * κ) := by
      rw [show -ε = -1 - ε + 1 by ring, cpow_add _ _ hM, cpow_one]
      congr 1
      unfold virtM; push_cast; ring
    rw [e]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo e, integral_add (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul]
  unfold vJ
  ring

/-- **[P5.V.1.X10.h5]** `J_n` is entire in `ε`. -/
theorem differentiable_vJ (hκ : 0 < κ) (hQ : 0 < Q2) (n : ℕ) : Differentiable ℂ (vJ κ Q2 n) := fun ε => by
  have h := (analyticAt_paramInner hκ hQ (g := fun v : ℝ => (v : ℂ) ^ n) (by fun_prop) (-1 - ε)).differentiableAt
  exact h.comp ε (f := fun ε : ℂ => -1 - ε) (by fun_prop)

end

end DISFact.NonVac
