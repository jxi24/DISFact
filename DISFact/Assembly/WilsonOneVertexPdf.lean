import DISFact.Assembly.WilsonOneVertexKernel

/-!
# [P4.h12.a3.e] The endpoint integral of the virtual quark–Wilson line PDF graph

[GE.E29d] integrates the `l⁺` of the virtual PDF graph by the continued endpoint integral [P0.E2.d9] at fixed `k_T`, with the integral over
`k⁻` inside. For `η > 0`, `Re ε < 0` that integral is a Lebesgue integral, and the outer integral over `k_T` gives the common integral
[P4.h12.a3.k.d6] over `(y, (k⁻, k_T))`.
-/

namespace DISFact.WilsonOne

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.RegionReal

/-- **[P4.h12.a3.e.h1]** The endpoint integral [P0.E2.d4] of a continuous function below `C x^m`, `−1 < m ≤ 0`, is the Lebesgue
integral. -/
theorem endpointRegAny_eq_integral_of_bound {g : ℝ → ℂ} {L C m : ℝ} (hL : 0 < L) (hc : ContinuousOn g (Ioo 0 L)) (hm : -1 < m)
    (hm0 : m ≤ 0) (hb : ∀ x ∈ Ioo 0 L, ‖g x‖ ≤ C * x ^ m) : endpointRegAny g L = ∫ x in (0 : ℝ)..L, g x := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb (L / 2) ⟨by linarith, by linarith⟩)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos (half_pos hL) _)
  let D : EndpointData g L :=
    { L_pos := hL
      cont := hc
      lo := ⟨[], m, isBigO_of_bound_Ioc hL (g := fun x => g x - powerSum [] x) (C := C) fun x hx => by
        simpa [powerSum] using hb x ⟨hx.1, by linarith [hx.2]⟩⟩
      lo_order := hm
      hi := ⟨[], m, isBigO_of_bound_Ioc hL (g := fun x => g (L - x) - powerSum [] x) (C := C) fun x hx => by
        have h1 := hb (L - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have h2 : (L - x) ^ m ≤ x ^ m := Real.rpow_le_rpow_of_nonpos hx.1 (by linarith [hx.2]) hm0
        simpa [powerSum] using h1.trans (mul_le_mul_of_nonneg_left h2 hC)⟩
      hi_order := hm }
  have hint : IntervalIntegrable g volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    refine Integrable.mono' (((intervalIntegral.integrableOn_Ioo_rpow_iff hL).2 hm).const_mul C)
      (hc.aestronglyMeasurable measurableSet_Ioo) ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hb)
  rw [endpointRegAny_eq D, endpointReg_eq_integral D ⟨half_pos hL, half_lt_self hL⟩ hint]

variable {b : Bool} {X η κ : ℝ} {B : LF.Momentum → ℂ}

/-- **[P4.h12.a3.e.h2]** The majorant in the leg variables at fixed `k_T`. -/
theorem integrable_legDom_minus (kT : EuclideanSpace ℝ (Fin 2)) : Integrable fun m : ℝ => legDom (m, kT) := by
  unfold legDom
  dsimp only
  exact integrable_inv_one_add_sq.mul_const _

/-- **[P4.h12.a3.e.h3]** The `l⁺` integrand at fixed `k_T`: continuous, and below `C y^{−1−Re ε}`. -/
theorem virPhi_minus_facts (hX : 0 < X) (hη : 0 < η) (hB : LegAmp B) (hκ : 0 < κ) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1)
    (kT : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun y => ∫ m : ℝ, virPhi b X η (κ * η) ε B y (m, kT)) (Ioo 0 1) ∧
      ∃ C : ℝ, ∀ y ∈ Ioo (0 : ℝ) 1, ‖∫ m : ℝ, virPhi b X η (κ * η) ε B y (m, kT)‖ ≤ C * y ^ (-ε.re - 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_virPhi_bound b hX hB hκ hre hε1
  have hσ : -ε.re - 1 ≤ 0 := by have := (abs_le.1 (abs_re_le_norm ε)).1; linarith
  have hc := continuousOn_virPhi (b := b) (η' := κ * η) hX hη hB ε
  have hc1 : ∀ y ∈ Ioo (0 : ℝ) 1, Continuous fun m : ℝ => virPhi b X η (κ * η) ε B y (m, kT) := fun y hy =>
    hc.comp_continuous (f := fun m : ℝ => ((y, (m, kT)) : ℝ × LF.Momentum)) (by fun_prop) fun m => ⟨hy, mem_univ _⟩
  constructor
  · intro y₀ hy₀
    refine ContinuousAt.continuousWithinAt ?_
    have hn : ∀ᶠ y in 𝓝 y₀, y ∈ Ioo (y₀ / 2) 1 := Ioo_mem_nhds (half_lt_self hy₀.1) hy₀.2
    refine continuousAt_of_dominated (bound := fun m => C * ((y₀ / 2) ^ (-ε.re - 1) * legDom (m, kT))) ?_ ?_
      (((integrable_legDom_minus kT).const_mul _).const_mul C) (.of_forall fun m => ?_)
    · filter_upwards [hn] with y hy
      exact (hc1 y ⟨(half_pos hy₀.1).trans hy.1, hy.2⟩).aestronglyMeasurable
    · filter_upwards [hn] with y hy
      refine .of_forall fun m => (hC η hη.le y ⟨(half_pos hy₀.1).trans hy.1, hy.2⟩ (m, kT)).trans ?_
      have h1 : y ^ (-ε.re - 1) ≤ (y₀ / 2) ^ (-ε.re - 1) := Real.rpow_le_rpow_of_nonpos (half_pos hy₀.1) hy.1.le hσ
      have h2 : 0 ≤ legDom (m, kT) := by unfold legDom; positivity
      gcongr
    · have h1 : ContinuousAt (fun z : ℝ × LF.Momentum => virPhi b X η (κ * η) ε B z.1 z.2) (y₀, (m, kT)) :=
        hc.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hy₀, mem_univ _⟩)
      exact ContinuousAt.comp (f := fun y : ℝ => ((y, (m, kT)) : ℝ × LF.Momentum)) h1 (by fun_prop)
  · refine ⟨C * ∫ m : ℝ, legDom (m, kT), fun y hy => ?_⟩
    refine (norm_integral_le_of_norm_le (((integrable_legDom_minus kT).const_mul (y ^ (-ε.re - 1))).const_mul C)
      (.of_forall fun m => hC η hη.le y hy (m, kT))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_const_mul]
    ring

/-- **[P4.h12.a3.e.h4]** The endpoint integral over `l⁺ = y X` between the breakpoints `0` and `X`, in either direction, is the
Lebesgue integral over `y`. -/
theorem endpoint_virPhi (hX : 0 < X) (hη : 0 < η) (hB : LegAmp B) (hκ : 0 < κ) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1)
    (kT : EuclideanSpace ℝ (Fin 2)) :
    endpointRegAny (fun y => ∫ m : ℝ, virPhi b X η (κ * η) ε B y (m, kT)) 1 =
      ∫ y : ℝ, ∫ m : ℝ, virInt b X η (κ * η) ε B (y, (m, kT)) := by
  obtain ⟨hc, C, hC⟩ := virPhi_minus_facts (b := b) hX hη hB hκ hre hε1 kT
  have hσ : -ε.re - 1 ≤ 0 := by have := (abs_le.1 (abs_re_le_norm ε)).1; linarith
  rw [endpointRegAny_eq_integral_of_bound one_pos hc (by linarith) hσ hC, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun y => ?_)
  unfold virInt
  dsimp only
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hy]
  · simp only [indicator_of_notMem hy, integral_zero]

/-- **[P4.h12.a3.e] The outer integral of the PDF side:** the integral over `k_T` of the endpoint integrals is the common integral. -/
theorem integral_endpoint_virPhi (hX : 0 < X) (hη : 0 < η) (hB : LegAmp B) (hκ : 0 < κ) {ε : ℂ} (hre : ε.re < 0)
    (hε1 : ‖ε‖ < 1) :
    ∫ kT : EuclideanSpace ℝ (Fin 2), endpointRegAny (fun y => ∫ m : ℝ, virPhi b X η (κ * η) ε B y (m, kT)) 1 =
      ∫ z, virInt b X η (κ * η) ε B z := by
  simp only [endpoint_virPhi hX hη hB hκ hre hε1]
  have hF := integrable_virInt (b := b) hX hη hB hκ hre hε1
  have h1 : MeasurePreserving (fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (z.1.1, (z.2, z.1.2)))
      ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (ν := (volume : Measure ℝ)))).comp (measurePreserving_prodAssoc volume volume volume)
  have h2 : Integrable (fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => virInt b X η (κ * η) ε B (z.1.1, (z.2, z.1.2)))
      ((volume.prod volume).prod volume) := h1.integrable_comp_of_integrable hF
  exact (integral_prod_symm _ h2.integral_prod_left).symm.trans (wilPhi_fubini hF).1

end DISFact.WilsonOne
