import DISFact.Assembly.NonVacuityVertexBoundOneDim

/-!
# [P5.V.1.X10] The two regions of the virtual vertex cut on one simplex

The regions `0 < l⁺ < K⁺` and `K⁺ < l⁺ < k⁺` with their Feynman parameter are the two parts of the simplex `x₁, x₂ > 0`, `x₁ + x₂ < 1` below and
above the line `x₁ = (K⁺/k⁺) (1 - x₂)`.
-/

namespace DISFact.NonVac

open Set MeasureTheory

/-- **[P5.V.1.X10.d2]** The unit square. -/
def vSq : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- **[P5.V.1.X10.h6]** The unit square is measurable. -/
theorem measurableSet_vSq : MeasurableSet vSq := measurableSet_Ioo.prod measurableSet_Ioo

/-- **[P5.V.1.X10.h7]** The determinant of a linear map of the plane. -/
theorem det_plane (a b c d : ℝ) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- **[P5.V.1.X10.h8]** Change of variables from the unit square with a positive Jacobian. -/
theorem vSq_map {φ : ℝ × ℝ → ℝ × ℝ} {a b c d J : ℝ × ℝ → ℝ} (hd : ∀ r ∈ vSq, HasFDerivAt φ
      ((a r • ContinuousLinearMap.fst ℝ ℝ ℝ + b r • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c r • ContinuousLinearMap.fst ℝ ℝ ℝ + d r • ContinuousLinearMap.snd ℝ ℝ ℝ)) r) (hi : InjOn φ vSq)
    (hJ : ∀ r ∈ vSq, |a r * d r - b r * c r| = J r) (F : ℝ × ℝ → ℂ) :
    (IntegrableOn F (φ '' vSq) ↔ IntegrableOn (fun r => (J r : ℂ) * F (φ r)) vSq) ∧
      ∫ x in φ '' vSq, F x = ∫ r in vSq, (J r : ℂ) * F (φ r) := by
  have hd' := fun r hr => (hd r hr).hasFDerivWithinAt (s := vSq)
  have e : EqOn (fun r => |((a r • ContinuousLinearMap.fst ℝ ℝ ℝ + b r • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c r • ContinuousLinearMap.fst ℝ ℝ ℝ + d r • ContinuousLinearMap.snd ℝ ℝ ℝ)).det| • F (φ r)) (fun r => (J r : ℂ) * F (φ r)) vSq :=
    fun r hr => by beta_reduce; rw [det_plane, hJ r hr, Complex.real_smul]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_vSq hd' hi F).trans
    (integrableOn_congr_fun e measurableSet_vSq),
    (integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_vSq hd' hi F).trans (setIntegral_congr_fun measurableSet_vSq e)⟩

/-- **[P5.V.1.X10.4] The two regions add up to the simplex.** `(y, τ)` are the variables of the two regions, `(a, u)` those in which
the bracket factorizes. -/
theorem simplex_regions {g w : ℝ} (hg : 0 < g) (hw : 0 < w) (hgw : g + w = 1) {F : ℝ × ℝ → ℂ}
    (hF : IntegrableOn (fun r : ℝ × ℝ => ((1 - r.1 : ℝ) : ℂ) * F (r.1, (1 - r.1) * r.2)) vSq) :
    IntegrableOn (fun r : ℝ × ℝ => ((g * r.1 : ℝ) : ℂ) * F (g * r.1 * r.2, r.1 * (1 - r.2))) vSq ∧
    IntegrableOn (fun r : ℝ × ℝ => ((w * r.1 : ℝ) : ℂ) * F (1 - r.1 * (1 - r.2) - w * r.1 * r.2, r.1 * (1 - r.2))) vSq ∧
    (∫ r in vSq, ((g * r.1 : ℝ) : ℂ) * F (g * r.1 * r.2, r.1 * (1 - r.2))) +
      ∫ r in vSq, ((w * r.1 : ℝ) : ℂ) * F (1 - r.1 * (1 - r.2) - w * r.1 * r.2, r.1 * (1 - r.2)) =
      ∫ r in vSq, ((1 - r.1 : ℝ) : ℂ) * F (r.1, (1 - r.1) * r.2) := by
  have f1 : ∀ r : ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) r := fun r => hasFDerivAt_fst
  have f2 : ∀ r : ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ => r.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) r := fun r => hasFDerivAt_snd
  have f12 := fun r => (f1 r).mul (f2 r)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ × ℝ → ℝ × ℝ, φ = fun r => (g * r.1 * r.2, r.1 * (1 - r.2)) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ = fun r => (1 - r.1 * (1 - r.2) - w * r.1 * r.2, r.1 * (1 - r.2)) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ × ℝ → ℝ × ℝ, χ = fun r => (r.1, (1 - r.1) * r.2) := ⟨_, rfl⟩
  have inj : ∀ {y τ y' τ' : ℝ}, 0 < y → y * τ = y' * τ' → y * (1 - τ) = y' * (1 - τ') → y = y' ∧ τ = τ' := fun {y τ y' τ'} h0 h1 h2 => by
    have h3 : y = y' := by linear_combination h1 + h2
    subst h3
    exact ⟨rfl, mul_left_cancel₀ h0.ne' h1⟩
  have m1 := vSq_map (φ := φ) (a := fun r => g * r.2) (b := fun r => g * r.1) (c := fun r => 1 - r.2) (d := fun r => -r.1)
    (J := fun r => g * r.1) (fun r _ => by
      rw [hφ]
      refine HasFDerivAt.prodMk ?_ ?_
      · refine (((f12 r).const_mul g).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_fderiv ?_
        · simp only [Pi.mul_apply]; ring
        · ext <;> simp
      · refine (((f1 r).sub (f12 r)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_fderiv ?_
        · simp only [Pi.mul_apply, Pi.sub_apply]; ring
        · ext <;> simp) (fun r hr r' hr' h => by
      rw [hφ] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨a1, a2⟩ := inj hr.1.1 (mul_left_cancel₀ hg.ne' (by linear_combination h1)) h2
      exact Prod.ext a1 a2) (fun r hr => by
      rw [show g * r.2 * -r.1 - g * r.1 * (1 - r.2) = -(g * r.1) by ring, abs_neg, abs_of_pos (mul_pos hg hr.1.1)]) F
  have m2 := vSq_map (φ := ψ) (a := fun r => -(1 - r.2) - w * r.2) (b := fun r => r.1 - w * r.1) (c := fun r => 1 - r.2) (d := fun r => -r.1)
    (J := fun r => w * r.1) (fun r _ => by
      rw [hψ]
      refine HasFDerivAt.prodMk ?_ ?_
      · refine ((((f12 r).const_mul (1 - w)).sub (f1 r)).const_add 1 |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r => ?_)).congr_fderiv ?_
        · simp only [Pi.mul_apply, Pi.sub_apply]; ring
        · ext <;> simp <;> ring
      · refine (((f1 r).sub (f12 r)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_fderiv ?_
        · simp only [Pi.mul_apply, Pi.sub_apply]; ring
        · ext <;> simp) (fun r hr r' hr' h => by
      rw [hψ] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨a1, a2⟩ := inj hr.1.1 (mul_left_cancel₀ hw.ne' (by linear_combination -h1 - h2)) h2
      exact Prod.ext a1 a2) (fun r hr => by
      rw [show (-(1 - r.2) - w * r.2) * -r.1 - (r.1 - w * r.1) * (1 - r.2) = w * r.1 by ring, abs_of_pos (mul_pos hw hr.1.1)]) F
  have m3 := vSq_map (φ := χ) (a := fun _ => 1) (b := fun _ => 0) (c := fun r => -r.2) (d := fun r => 1 - r.1)
    (J := fun r => 1 - r.1) (fun r _ => by
      rw [hχ]
      refine HasFDerivAt.prodMk ?_ ?_
      · exact (f1 r).congr_fderiv (by ext <;> simp)
      · refine (((f2 r).sub (f12 r)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)).congr_fderiv ?_
        · simp only [Pi.mul_apply, Pi.sub_apply]; ring
        · ext <;> simp) (fun r hr r' hr' h => by
      rw [hχ] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← h1] at h2
      exact Prod.ext h1 (mul_left_cancel₀ (sub_pos.2 hr.1.2).ne' h2)) (fun r hr => by
      rw [show (1 : ℝ) * (1 - r.1) - 0 * -r.2 = 1 - r.1 by ring, abs_of_pos (sub_pos.2 hr.1.2)]) F
  have i1 : φ '' vSq = {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 < g * (1 - x.2)} := by
    ext ⟨a, b⟩
    simp only [hφ, mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨y, τ, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩
      dsimp only at *
      refine ⟨by positivity, mul_pos h1 (sub_pos.2 h4), ?_⟩
      nlinarith [mul_pos hg (sub_pos.2 h2)]
    · rintro ⟨h1, h2, h3⟩
      have h5 : a / g < 1 - b := by rw [div_lt_iff₀ hg]; linarith
      have h6 : 0 < a / g := by positivity
      have h7 : 0 < a / g + b := by positivity
      refine ⟨a / g + b, a / g / (a / g + b), ⟨⟨h7, by linarith⟩, div_pos h6 h7, (div_lt_one h7).2 (by linarith)⟩, ?_, ?_⟩
      · rw [mul_assoc, mul_div_cancel₀ _ h7.ne', mul_div_cancel₀ _ hg.ne']
      · rw [mul_sub, mul_div_cancel₀ _ h7.ne']; ring
  have i2 : ψ '' vSq = {x | x.1 + x.2 < 1 ∧ 0 < x.2 ∧ g * (1 - x.2) < x.1} := by
    ext ⟨a, b⟩
    simp only [hψ, mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨y, τ, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩
      dsimp only at *
      refine ⟨by nlinarith [mul_pos (mul_pos hw h1) h3], mul_pos h1 (sub_pos.2 h4), ?_⟩
      have : g = 1 - w := by linarith
      subst this
      nlinarith [mul_pos hw (sub_pos.2 h2)]
    · rintro ⟨h1, h2, h3⟩
      have hb : 0 < 1 - b - a := by linarith
      have h5 : (1 - b - a) / w < 1 - b := by
        rw [div_lt_iff₀ hw, show w = 1 - g by linarith]; nlinarith
      have h6 : 0 < (1 - b - a) / w := by positivity
      have h7 : 0 < (1 - b - a) / w + b := by positivity
      have e1 : ((1 - b - a) / w + b) * (1 - (1 - b - a) / w / ((1 - b - a) / w + b)) = b := by
        rw [mul_sub, mul_div_cancel₀ _ h7.ne']; ring
      refine ⟨(1 - b - a) / w + b, (1 - b - a) / w / ((1 - b - a) / w + b), ⟨⟨h7, by linarith⟩, div_pos h6 h7,
        (div_lt_one h7).2 (by linarith)⟩, ?_, e1⟩
      rw [e1, mul_assoc, mul_div_cancel₀ _ h7.ne', mul_div_cancel₀ _ hw.ne']; ring
  have i3 : χ '' vSq = {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1} := by
    ext ⟨a, b⟩
    simp only [hχ, mem_image, mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨y, τ, ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl⟩
      dsimp only at *
      exact ⟨h1, mul_pos (sub_pos.2 h2) h3, by nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h4)]⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : 0 < 1 - a := by linarith
      exact ⟨a, b / (1 - a), ⟨⟨h1, by linarith⟩, div_pos h2 h4, (div_lt_one h4).2 (by linarith)⟩, rfl, mul_div_cancel₀ _ h4.ne'⟩
  have hnull : volume {x : ℝ × ℝ | x.1 = g * (1 - x.2)} = 0 := by
    have hm : MeasurableSet {x : ℝ × ℝ | x.1 = g * (1 - x.2)} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun a => ?_
    refine measure_mono_null (t := {1 - a / g}) (fun b hb => ?_) (measure_singleton _)
    have hb' : a = g * (1 - b) := hb
    rw [mem_singleton_iff, hb', mul_div_cancel_left₀ _ hg.ne']; ring
  have hg1 : g < 1 := by linarith
  have hU : (χ '' vSq : Set (ℝ × ℝ)) =ᵐ[volume] (φ '' vSq ∪ ψ '' vSq : Set (ℝ × ℝ)) := by
    have h0 : ∀ᵐ x : ℝ × ℝ, x ∉ {x : ℝ × ℝ | x.1 = g * (1 - x.2)} := measure_eq_zero_iff_ae_notMem.1 hnull
    filter_upwards [h0] with x hx
    change x ∈ χ '' vSq ↔ x ∈ φ '' vSq ∪ ψ '' vSq
    rw [i1, i2, i3]
    simp only [mem_union, mem_ofPred_eq] at hx ⊢
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases lt_or_gt_of_ne hx with h | h
      exacts [Or.inl ⟨h1, h2, h⟩, Or.inr ⟨h3, h2, h⟩]
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · have : 0 < g * (1 - x.2) := h1.trans h3
        have h4 : 0 < 1 - x.2 := pos_of_mul_pos_right this hg.le
        exact ⟨h1, h2, by nlinarith⟩
      · exact ⟨lt_trans (mul_pos hg (by nlinarith)) h3, h2, h1⟩
  have hdis : Disjoint (φ '' vSq) (ψ '' vSq) := by
    rw [i1, i2, Set.disjoint_left]
    rintro x ⟨-, -, h⟩ ⟨-, -, h'⟩
    exact lt_asymm h h'
  have hmeas : MeasurableSet (ψ '' vSq) := by
    rw [i2]
    have k1 : MeasurableSet {x : ℝ × ℝ | x.1 + x.2 < 1} := measurableSet_lt (by fun_prop) (by fun_prop)
    have k2 : MeasurableSet {x : ℝ × ℝ | 0 < x.2} := measurableSet_lt (by fun_prop) (by fun_prop)
    have k3 : MeasurableSet {x : ℝ × ℝ | g * (1 - x.2) < x.1} := measurableSet_lt (by fun_prop) (by fun_prop)
    exact k1.inter (k2.inter k3)
  have hS : IntegrableOn F (φ '' vSq ∪ ψ '' vSq) := (integrableOn_congr_set_ae hU).1 (m3.1.2 (by rw [hχ]; exact hF))
  have j1 := hS.mono_set subset_union_left
  have j2 := hS.mono_set subset_union_right
  have tot := setIntegral_union hdis hmeas j1 j2
  rw [← setIntegral_congr_set hU, m1.2, m2.2, m3.2] at tot
  have k1 := m1.1.1 j1
  have k2 := m2.1.1 j2
  rw [hφ] at k1 tot
  rw [hψ] at k2 tot
  rw [hχ] at tot
  exact ⟨k1, k2, tot.symm⟩

end DISFact.NonVac
