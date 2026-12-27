import DISFact.Assembly.OrderTwoLadderExchange

/-!
# [P4.h11.c3.g] Fubini in the target leg of the ladder

The integrated ladder `ladPhi` is integrable in `(p⁺, p⁻, p_T)` for `Re ε ≤ 0`, and the two orders of
integration of the DIS and the PDF ladder agree.
-/

namespace DISFact

namespace OrderTwo

open Complex MeasureTheory Set Filter Topology DR

variable {X P η : ℝ} {B₀ B₂ : ℝ → LF.Momentum → ℂ} {B₁ : Fin 2 → ℝ → LF.Momentum → ℂ}

/-- **[P4.h11.c3.g.d11]** Majorant in the leg variables. -/
noncomputable def legDom (y : LF.Momentum) : ℝ :=
  (1 + y.1 ^ 2)⁻¹ * (1 + ‖y.2‖ ^ 2) ^ (-(4 : ℝ) / 2)

/-- **[P4.h11.c3.g.h13]** The majorant is integrable. -/
theorem integrable_legDom : Integrable legDom :=
  integrable_inv_one_add_sq.mul_prod (integrable_rpow_neg_one_add_norm_sq (by simp; norm_num))

/-- **[P4.h11.c3.g.h14]** A quantity with four powers of decay is below the majorant. -/
theorem le_legDom {a C : ℝ} (y : LF.Momentum) (ha : 0 ≤ a) (h : a * legSize y ^ 4 ≤ C) :
    a ≤ C * legDom y := by
  have h1 : 0 < 1 + y.1 ^ 2 := by positivity
  have h2 : 0 < 1 + ‖y.2‖ ^ 2 := by positivity
  have e : legDom y = ((1 + y.1 ^ 2) * (1 + ‖y.2‖ ^ 2) ^ 2)⁻¹ := by
    unfold legDom
    rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2.le, Real.rpow_natCast, mul_inv]
  have h3 : 1 + y.1 ^ 2 ≤ legSize y ^ 2 := by
    have : |y.1| + 1 ≤ legSize y := by unfold legSize; nlinarith [sq_nonneg ‖y.2‖]
    nlinarith [abs_nonneg y.1, sq_abs y.1]
  have h4 : 1 + ‖y.2‖ ^ 2 ≤ legSize y := by unfold legSize; linarith [abs_nonneg y.1]
  rw [e, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left ?_ ha
  calc (1 + y.1 ^ 2) * (1 + ‖y.2‖ ^ 2) ^ 2 ≤ legSize y ^ 2 * legSize y ^ 2 := by gcongr
    _ = _ := by ring

/-- **[P4.h11.c3.g.h15] Bound of the integrated ladder** for `Re ε ≤ 0`: no singularity at `z → 1`. -/
theorem exists_ladPhi_bound (hX : 0 < X) (hη : 0 < η) (h₀ : LadderAmp X P B₀)
    (h₂ : LadderAmp X P B₂) (h₁ : ∀ j, LadderAmp X P (B₁ j)) {ε : ℂ} (hre : ε.re ≤ 0)
    (hε1 : ‖ε‖ < 1) :
    ∃ C : ℝ, ∀ p, X < p → ∀ y, ‖ladPhi X η ε B₀ B₂ B₁ p y‖ ≤ C * legDom y := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := h₀.decay 6
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₂.decay 6
  obtain ⟨C₃, hC₃0, hC₃⟩ := (h₁ 0).decay 6
  obtain ⟨C₄, hC₄0, hC₄⟩ := (h₁ 1).decay 6
  set K := 1 + 2 * X + η with hKdef
  have hK : 1 ≤ K := by rw [hKdef]; linarith
  set E := Real.exp (Real.pi * |ε.im|)
  set G := ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖
  set D := Real.pi / (2 * η * X)
  have hD : 0 ≤ D := by positivity
  refine ⟨G * (D * (2 * ((1 + K) * K * E))) * (C₀ + C₂ + C₃ + C₄), fun p hp y => ?_⟩
  have hp0 : 0 < p := hX.trans hp
  have hz0 : 0 < X / p := div_pos hX hp0
  have hz1 : X / p < 1 := (div_lt_one hp0).2 hp
  have ht : 0 < 1 - X / p := by linarith
  obtain ⟨l1, l2, l3, l4⟩ := legSize_bounds y
  set L := legSize y
  have hL : 0 < L := zero_lt_one.trans_le l1
  set b := ‖B₀ p y‖ + ‖B₂ p y‖ + ‖B₁ 0 p y‖ + ‖B₁ 1 p y‖ with hb
  have hb0 : 0 ≤ b := by positivity
  set c := LF.cutFactor (p - X) * (1 - X / p) ^ 2 with hc
  have hc0 : 0 ≤ c := mul_nonneg (LF.cutFactor_nonneg _) (sq_nonneg _)
  have hcn : ‖((c : ℝ) : ℂ)‖ = c := by rw [norm_real, Real.norm_of_nonneg hc0]
  have hcD : ‖(2 * η * I * ((1 - X / p : ℝ) : ℂ))⁻¹‖ * c ≤ D := by
    have e1 : ‖(2 * η * I * ((1 - X / p : ℝ) : ℂ))⁻¹‖ = (2 * η * (1 - X / p))⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_of_nonneg hη.le,
        Real.norm_of_nonneg ht.le]
      simp
    have e2 : LF.cutFactor (p - X) = Real.pi / (p - X) := ite_eq_left (by linarith)
    have hl : p - X ≠ 0 := sub_ne_zero.2 hp.ne'
    have e3 : (2 * η * (1 - X / p))⁻¹ * c = Real.pi / (2 * η * p) := by
      rw [hc, e2]
      have : 1 - X / p = (p - X) / p := by field_simp
      rw [this]
      field_simp
    rw [e1, e3]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by gcongr)
  have key : ∀ s : ℝ, |s| = 1 →
      ‖(ladA0 X B₀ B₂ B₁ p y - ladA2 X B₂ p y * ladMass X η s p y) * ladMass X η s p y ^ (-ε)‖ ≤
        c * ((1 + K) * K * E * (L ^ 2 * b)) := by
    intro s hs
    have hμ : ‖ladMass X η s p y‖ ≤ K * L := norm_ladMass_le hX hp hη hs y
    have hKL : 1 ≤ K * L := one_le_mul_of_one_le_of_one_le hK l1
    have hpow : ‖ladMass X η s p y ^ (-ε)‖ ≤ K * L * E := by
      refine (norm_cpow_neg_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have hr1 : -ε.re ≤ 1 := by
        have := (abs_le.1 (abs_re_le_norm ε)).1; linarith
      calc ‖ladMass X η s p y‖ ^ (-ε.re) ≤ (K * L) ^ (-ε.re) :=
            Real.rpow_le_rpow (norm_nonneg _) hμ (by linarith)
        _ ≤ (K * L) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hKL hr1
        _ = _ := Real.rpow_one _
    have hw : ∀ j, ‖((X / p * y.2 j : ℝ) : ℂ)‖ ≤ L := fun j => by
      rw [norm_real, norm_mul, Real.norm_of_nonneg hz0.le]
      have h5 : ‖y.2 j‖ ≤ ‖y.2‖ := PiLp.norm_apply_le y.2 j
      nlinarith [norm_nonneg (y.2 j)]
    have hq : ‖(((X / p) ^ 2 * ‖y.2‖ ^ 2 : ℝ) : ℂ)‖ ≤ L := by
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
      have : (X / p) ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz1.le
      nlinarith [sq_nonneg ‖y.2‖]
    have hnum : ‖ladA0 X B₀ B₂ B₁ p y - ladA2 X B₂ p y * ladMass X η s p y‖ ≤ c * ((1 + K) * (L * b)) := by
      have e : ladA0 X B₀ B₂ B₁ p y - ladA2 X B₂ p y * ladMass X η s p y = ((c : ℝ) : ℂ) *
          (B₀ p y + (((X / p) ^ 2 * ‖y.2‖ ^ 2 : ℝ) : ℂ) * B₂ p y + (((X / p * y.2 0 : ℝ) : ℂ) * B₁ 0 p y +
            ((X / p * y.2 1 : ℝ) : ℂ) * B₁ 1 p y) - B₂ p y * ladMass X η s p y) := by
        unfold ladA0 ladA2
        rw [Fin.sum_univ_two]
        ring
      rw [e, norm_mul, hcn]
      refine mul_le_mul_of_nonneg_left ?_ hc0
      refine (norm_sub_le _ _).trans ?_
      have t1 := norm_add₃_le (a := B₀ p y) (b := (((X / p) ^ 2 * ‖y.2‖ ^ 2 : ℝ) : ℂ) * B₂ p y)
        (c := ((X / p * y.2 0 : ℝ) : ℂ) * B₁ 0 p y + ((X / p * y.2 1 : ℝ) : ℂ) * B₁ 1 p y)
      have t2 := norm_add_le (((X / p * y.2 0 : ℝ) : ℂ) * B₁ 0 p y) (((X / p * y.2 1 : ℝ) : ℂ) * B₁ 1 p y)
      rw [norm_mul, norm_mul] at t2
      rw [norm_mul] at t1
      rw [norm_mul]
      have u0 := mul_le_mul_of_nonneg_right l1 (norm_nonneg (B₀ p y))
      have u1 := mul_le_mul_of_nonneg_right hq (norm_nonneg (B₂ p y))
      have u2 := mul_le_mul_of_nonneg_right (hw 0) (norm_nonneg (B₁ 0 p y))
      have u3 := mul_le_mul_of_nonneg_right (hw 1) (norm_nonneg (B₁ 1 p y))
      have u4 := mul_le_mul_of_nonneg_left hμ (norm_nonneg (B₂ p y))
      have u5 : ‖B₂ p y‖ * (K * L) ≤ K * (L * b) := by
        have : ‖B₂ p y‖ ≤ b := by
          have n0 := norm_nonneg (B₀ p y)
          have n1 := norm_nonneg (B₁ 0 p y)
          have n2 := norm_nonneg (B₁ 1 p y)
          rw [hb]; linarith
        calc _ ≤ b * (K * L) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring
      have u6 : L * b = L * ‖B₀ p y‖ + L * ‖B₂ p y‖ + L * ‖B₁ 0 p y‖ + L * ‖B₁ 1 p y‖ := by rw [hb]; ring
      rw [add_mul 1 K]
      linarith
    rw [norm_mul]
    calc _ ≤ c * ((1 + K) * (L * b)) * (K * L * E) := mul_le_mul hnum hpow (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hbL : L ^ 2 * b * L ^ 4 ≤ C₀ + C₂ + C₃ + C₄ := by
    have := hC₀ p hp y; have := hC₂ p hp y; have := hC₃ p hp y; have := hC₄ p hp y
    calc L ^ 2 * b * L ^ 4 = ‖B₀ p y‖ * L ^ 6 + ‖B₂ p y‖ * L ^ 6 + ‖B₁ 0 p y‖ * L ^ 6 +
          ‖B₁ 1 p y‖ * L ^ 6 := by rw [hb]; ring
      _ ≤ _ := by linarith
  have hfin := le_legDom y (by positivity) hbL
  unfold ladPhi
  rw [norm_mul, norm_mul (2 * (η : ℂ) * I * ((1 - X / p : ℝ) : ℂ))⁻¹]
  calc G * (‖(2 * η * I * ((1 - X / p : ℝ) : ℂ))⁻¹‖ * _)
      ≤ G * (‖(2 * η * I * ((1 - X / p : ℝ) : ℂ))⁻¹‖ *
          (c * ((1 + K) * K * E * (L ^ 2 * b)) + c * ((1 + K) * K * E * (L ^ 2 * b)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add (key 1 abs_one) (key (-1) (by simp)))) (norm_nonneg _)) (norm_nonneg _)
    _ = G * ((‖(2 * η * I * ((1 - X / p : ℝ) : ℂ))⁻¹‖ * c) * (2 * ((1 + K) * K * E)) * (L ^ 2 * b)) := by
        ring
    _ ≤ G * (D * (2 * ((1 + K) * K * E)) * ((C₀ + C₂ + C₃ + C₄) * legDom y)) := by gcongr
    _ = _ := by ring

/-- **[P4.h11.c3.g.h16]** The integrated ladder is integrable in the target leg. -/
theorem integrable_ladPhi (hX : 0 < X) (hη : 0 < η) (h₀ : LadderAmp X P B₀)
    (h₂ : LadderAmp X P B₂) (h₁ : ∀ j, LadderAmp X P (B₁ j)) {ε : ℂ} (hre : ε.re ≤ 0)
    (hε1 : ‖ε‖ < 1) :
    Integrable fun y : LF.Momentum × ℝ => ladPhi X η ε B₀ B₂ B₁ y.2 y.1 := by
  obtain ⟨C, hC⟩ := exists_ladPhi_bound hX hη h₀ h₂ h₁ hre hε1
  have hS : MeasurableSet (univ ×ˢ Ioo X P : Set (LF.Momentum × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioo
  have hm : ∀ {B : ℝ → LF.Momentum → ℂ}, LadderAmp X P B → AEStronglyMeasurable
      (fun y : LF.Momentum × ℝ => B y.2 y.1) (volume.restrict (univ ×ˢ Ioo X P)) :=
    fun h => h.cont.aestronglyMeasurable hS
  have hcut : Measurable LF.cutFactor := by
    unfold LF.cutFactor
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hc : Measurable fun y : LF.Momentum × ℝ =>
      ((LF.cutFactor (y.2 - X) * (1 - X / y.2) ^ 2 : ℝ) : ℂ) := by
    have := hcut.comp (measurable_snd.sub_const X : Measurable fun y : LF.Momentum × ℝ => y.2 - X)
    exact measurable_ofReal.comp (this.mul (by fun_prop))
  have hmass : ∀ s : ℝ, Measurable fun y : LF.Momentum × ℝ => ladMass X η s y.2 y.1 := fun s => by
    unfold ladMass; fun_prop
  have hA2 : AEStronglyMeasurable (fun y : LF.Momentum × ℝ => ladA2 X B₂ y.2 y.1)
      (volume.restrict (univ ×ˢ Ioo X P)) := hc.aestronglyMeasurable.mul (hm h₂)
  have hA0 : AEStronglyMeasurable (fun y : LF.Momentum × ℝ => ladA0 X B₀ B₂ B₁ y.2 y.1)
      (volume.restrict (univ ×ˢ Ioo X P)) := by
    unfold ladA0
    simp only [Fin.sum_univ_two]
    have m1 : Measurable fun y : LF.Momentum × ℝ => (((X / y.2) ^ 2 * ‖y.1.2‖ ^ 2 : ℝ) : ℂ) := by fun_prop
    have m2 : ∀ j, Measurable fun y : LF.Momentum × ℝ => ((X / y.2 * y.1.2 j : ℝ) : ℂ) := fun j => by
      fun_prop
    exact hc.aestronglyMeasurable.mul (((hm h₀).add (m1.aestronglyMeasurable.mul (hm h₂))).add
      (((m2 0).aestronglyMeasurable.mul (hm (h₁ 0))).add ((m2 1).aestronglyMeasurable.mul (hm (h₁ 1)))))
  have hmeas : AEStronglyMeasurable (fun y : LF.Momentum × ℝ => ladPhi X η ε B₀ B₂ B₁ y.2 y.1)
      (volume.restrict (univ ×ˢ Ioo X P)) := by
    have m3 : Measurable fun y : LF.Momentum × ℝ => (2 * (η : ℂ) * I * ((1 - X / y.2 : ℝ) : ℂ))⁻¹ := by
      fun_prop
    have m4 : ∀ s : ℝ, AEStronglyMeasurable (fun y : LF.Momentum × ℝ =>
        (ladA0 X B₀ B₂ B₁ y.2 y.1 - ladA2 X B₂ y.2 y.1 * ladMass X η s y.2 y.1) *
          ladMass X η s y.2 y.1 ^ (-ε)) (volume.restrict (univ ×ˢ Ioo X P)) := fun s =>
      (hA0.sub (hA2.mul (hmass s).aestronglyMeasurable)).mul ((hmass s).pow_const _).aestronglyMeasurable
    exact (m3.aestronglyMeasurable.mul ((m4 1).sub (m4 (-1)))).const_mul _
  have hdom : Integrable fun y : LF.Momentum × ℝ => (C * legDom y.1) * (Ioo X P).indicator (fun _ => (1 : ℝ)) y.2 :=
    (integrable_legDom.const_mul C).mul_prod
      ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp)))
  have hind : Integrable ((univ ×ˢ Ioo X P).indicator
      fun y : LF.Momentum × ℝ => ladPhi X η ε B₀ B₂ B₁ y.2 y.1) := by
    refine hdom.mono' ((aestronglyMeasurable_indicator_iff hS).2 hmeas) (Eventually.of_forall fun y => ?_)
    by_cases hy : y.2 ∈ Ioo X P
    · rw [indicator_of_mem (⟨mem_univ _, hy⟩ : y ∈ univ ×ˢ Ioo X P), indicator_of_mem hy, mul_one]
      exact hC _ hy.1 _
    · rw [indicator_of_notMem (show y ∉ univ ×ˢ Ioo X P from fun h => hy h.2), indicator_of_notMem hy, mul_zero, norm_zero]
  refine hind.congr ?_
  have hae : ∀ᵐ y : LF.Momentum × ℝ, y.2 ≠ P :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume P)
  filter_upwards [hae] with y hy
  by_cases h : y.2 ∈ Ioo X P
  · exact indicator_of_mem (⟨mem_univ _, h⟩ : y ∈ univ ×ˢ Ioo X P) _
  · rw [indicator_of_notMem (show y ∉ univ ×ˢ Ioo X P from fun h' => h h'.2)]
    rcases le_or_gt y.2 X with h1 | h1
    · exact (lad_of_le h1 0 0 0 0 ε y.1).2.symm
    · have h2 : P < y.2 := lt_of_le_of_ne (not_lt.1 fun h' => h ⟨h1, h'⟩) hy.symm
      simp [ladPhi, ladA0, ladA2, h₀.supp _ h2, h₂.supp _ h2, (h₁ _).supp _ h2]

/-- **[P4.h11.c3.g] The exchange of the integrations in the ladder:** `(p⁻, p_T)` outside and `l⁺, l_T`
inside (DIS) against `(p⁺, p_T)` outside and `k⁻` inside the continued transverse integral (PDF). -/
theorem integral_ladKer_exchange (hX : 0 < X) (hη : 0 < η) (h₀ : LadderAmp X P B₀)
    (h₂ : LadderAmp X P B₂) (h₁ : ∀ j, LadderAmp X P (B₁ j)) {ε : ℂ} (hre : ε.re < 0)
    (hε1 : ‖ε‖ < 1) :
    (∫ y : LF.Momentum, ∫ lp : ℝ, splitDR 2
        (fun v ρ => ladKer X η B₀ B₂ B₁ (lp + X) y.1 y.2 (y.2 - v) ρ) (2 - 2 * ε)) =
      ∫ q : LF.Momentum, splitDR 2 (fun v ρ => ∫ m : ℝ,
        ladKer X η B₀ B₂ B₁ q.1 (m + pdfGluonMinus X q v ρ) q.2 v ρ) (2 - 2 * ε) := by
  have hε : ε ≠ 0 := fun h => by rw [h] at hre; exact lt_irrefl _ hre
  have hI := integrable_ladPhi hX hη h₀ h₂ h₁ hre.le hε1
  have hL : ∀ y : LF.Momentum, (∫ lp : ℝ, splitDR 2
      (fun v ρ => ladKer X η B₀ B₂ B₁ (lp + X) y.1 y.2 (y.2 - v) ρ) (2 - 2 * ε)) =
        ∫ p : ℝ, ladPhi X η ε B₀ B₂ B₁ p y := fun y => by
    simp only [splitDR_ladKer hX hη hε hε1]
    exact integral_add_right_eq_self (fun p : ℝ => ladPhi X η ε B₀ B₂ B₁ p y) X
  simp only [hL]
  have hR : ∀ᵐ q : LF.Momentum, splitDR 2 (fun v ρ => ∫ m : ℝ,
      ladKer X η B₀ B₂ B₁ q.1 (m + pdfGluonMinus X q v ρ) q.2 v ρ) (2 - 2 * ε) =
        ∫ m : ℝ, ladPhi X η ε B₀ B₂ B₁ q.1 (m, q.2) := by
    have hae : ∀ᵐ q : LF.Momentum, q.1 ≠ P :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume P)
    filter_upwards [hae] with q hq
    exact splitDR_integral_ladKer hX hη h₀ h₂ h₁ hε hε1 hq q.2
  rw [integral_congr_ae hR, ← integral_prod (fun y : LF.Momentum × ℝ => ladPhi X η ε B₀ B₂ B₁ y.2 y.1) hI]
  have e1 : MeasurePreserving (fun q : LF.Momentum × ℝ => (((q.2, q.1.2), q.1.1) : LF.Momentum × ℝ)) := by
    have a1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ ≃ᵐ _)
        volume volume := volume_preserving_prodAssoc
    have a2 : MeasurePreserving (Prod.swap : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) → _) volume volume :=
      Measure.measurePreserving_swap
    have a3 : MeasurePreserving (Prod.map (Prod.swap : EuclideanSpace ℝ (Fin 2) × ℝ → _) (id : ℝ → ℝ))
        volume volume := Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
    exact a3.comp (a2.comp a1)
  have e2 : MeasurableEmbedding (fun q : LF.Momentum × ℝ => (((q.2, q.1.2), q.1.1) : LF.Momentum × ℝ)) := by
    have hm : Measurable (fun q : LF.Momentum × ℝ => (((q.2, q.1.2), q.1.1) : LF.Momentum × ℝ)) := by
      fun_prop
    let E : LF.Momentum × ℝ ≃ᵐ LF.Momentum × ℝ :=
      { toFun := fun q => ((q.2, q.1.2), q.1.1)
        invFun := fun q => ((q.2, q.1.2), q.1.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := hm
        measurable_invFun := hm }
    exact E.measurableEmbedding
  have h3 := e1.integral_comp e2 fun z : LF.Momentum × ℝ => ladPhi X η ε B₀ B₂ B₁ z.2 z.1
  exact h3.symm.trans (integral_prod _ ((e1.integrable_comp_emb e2).2 hI))

end OrderTwo

end DISFact
