import DISFact.Assembly.NonVacuityStruckRadial
import DISFact.Assembly.HardKernelRegionRealForm

/-!
# [P5.V.1.S1] The `l_T` and `l⁺` integrals of an exact self-energy cut

At fixed target leg the final state has the momentum `(X, K⁻, K_T)`, `X > 0`, with virtuality `K = 2 X K⁻ - K_T²`. The
gluon has `l⁺ = y X`, and `K = (w² + ρ²)/(y (1 - y))`, `w = l_T - y K_T`. The numerator is `α l⁻ + β l⁺`. After both
integrals one radial integral over `K` is left, with the beta function `B(2 - ε, 1 - ε)`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.DR

/-- **[P5.V.1.S1.d2]** The two propagators and the numerator factor `K` of the self-energy, at `i0 = η`: `K/(K² + η²)`. -/
noncomputable def virtKer (η K : ℝ) : ℂ := ((K / (K ^ 2 + η ^ 2) : ℝ) : ℂ)

/-- **[P5.V.1.S1.d3]** Regularity of the target density in `k⁻`: continuous, bounded, `0` for `k⁻ ≥ 0`, and analytic
from the right at every point. Kinks are allowed. -/
structure SliceReg (g : ℝ → ℂ) : Prop where
  cont : Continuous g
  bdd : ∃ M, ∀ u, ‖g u‖ ≤ M
  zero : ∀ u, 0 ≤ u → g u = 0
  right : ∀ u₀, ∃ g₀ : ℝ → ℂ, AnalyticAt ℝ g₀ u₀ ∧ g =ᶠ[𝓝[>] u₀] g₀

/-- **[P5.V.1.S1.d4]** Propagators times the density at `k⁻ = (K + κ)/(2X) - q⁻`, `κ = K_T²`. -/
noncomputable def virtDens (g : ℝ → ℂ) (X κ qm η K : ℝ) : ℂ := virtKer η K * g ((K + κ) / (2 * X) - qm)

variable {g : ℝ → ℂ} {X κ qm η : ℝ}

/-- **[P5.V.1.S1.b1]** The propagator factor is continuous for `η > 0`. -/
theorem continuous_virtKer (hη : 0 < η) : Continuous (virtKer η) := by
  unfold virtKer
  have h (K : ℝ) : K ^ 2 + η ^ 2 ≠ 0 := by positivity
  exact continuous_ofReal.comp (continuous_id.div ((continuous_pow 2).add continuous_const) h)

/-- **[P5.V.1.S1.b2]** The propagator factor is analytic for `η > 0`. -/
theorem analyticAt_virtKer (hη : 0 < η) (K : ℝ) : AnalyticAt ℝ (virtKer η) K := by
  unfold virtKer
  have h0 : K ^ 2 + η ^ 2 ≠ 0 := by positivity
  have h : AnalyticAt ℝ (fun K : ℝ => K / (K ^ 2 + η ^ 2)) K :=
    analyticAt_id.div ((analyticAt_id.pow 2).add analyticAt_const) h0
  exact (ofRealCLM.analyticAt _).comp h

/-- **[P5.V.1.S1.b3]** [P5.V.1.S1.d4] is continuous. -/
theorem continuous_virtDens (hg : SliceReg g) (hη : 0 < η) : Continuous (virtDens g X κ qm η) := by
  unfold virtDens
  exact (continuous_virtKer hη).mul (hg.cont.comp (by fun_prop))

/-- **[P5.V.1.S1.b4]** [P5.V.1.S1.d4] has bounded support in `K`. -/
theorem virtDens_zero (hg : SliceReg g) (hX : 0 < X) (hκ : 0 ≤ κ) {K : ℝ} (hK : 2 * X * |qm| ≤ K) :
    virtDens g X κ qm η K = 0 := by
  unfold virtDens
  rw [hg.zero, mul_zero]
  have : |qm| ≤ (K + κ) / (2 * X) := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith [le_abs_self qm]

/-- **[P5.V.1.S1.b5]** [P5.V.1.S1.d4] is analytic from the right along an increasing affine map. -/
theorem virtDens_right (hg : SliceReg g) (hη : 0 < η) (hX : 0 < X) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∃ h₀ : ℝ → ℂ, AnalyticAt ℝ h₀ 0 ∧ (fun t => virtDens g X κ qm η ((b + t) / c)) =ᶠ[𝓝[>] 0] h₀ := by
  set m : ℝ → ℝ := fun t => ((b + t) / c + κ) / (2 * X) - qm with hm
  obtain ⟨g₀, h1, h2⟩ := hg.right (m 0)
  have ha : AnalyticAt ℝ m 0 := by
    have : m = fun t => t * (c⁻¹ * (2 * X)⁻¹) + ((b / c + κ) / (2 * X) - qm) := by
      funext t; simp only [hm]; field_simp; ring
    rw [this]
    exact (analyticAt_id.mul analyticAt_const).add analyticAt_const
  have hb : AnalyticAt ℝ (fun t : ℝ => (b + t) / c) 0 := (analyticAt_const.add analyticAt_id).div_const
  have ht : Tendsto m (𝓝[>] 0) (𝓝[>] (m 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simp only [hm, mem_Ioi]
    gcongr
  refine ⟨fun t => virtKer η ((b + t) / c) * g₀ (m t),
    ((analyticAt_virtKer hη _).comp hb).mul (h1.comp ha), ?_⟩
  filter_upwards [ht.eventually h2] with t ht
  simp only [virtDens]
  exact congrArg _ ht

/-- **[P5.V.1.S1.d5]** The isotropic part of the transverse integrand, `C` the prefactor. -/
noncomputable def isoPart (g : ℝ → ℂ) (X κ qm η y : ℝ) (C α β : ℂ) (τ : ℝ) : ℂ :=
  C * virtDens g X κ qm η (τ / (y * (1 - y))) * (α * ((τ + y ^ 2 * κ) / (2 * (y * X)) : ℝ) + β * (y * X : ℝ))

/-- **[P5.V.1.S1.d6]** The part linear in `w`. -/
noncomputable def linPart (g : ℝ → ℂ) (X κ qm η y : ℝ) (C α : ℂ) (τ : ℝ) : ℂ :=
  C * virtDens g X κ qm η (τ / (y * (1 - y))) * (α * (X⁻¹ : ℝ))

/-- **[P5.V.1.S1.d7]** The radial integral over the virtuality, weight `K^{-ε}` and numerator `α K⁻ + β K⁺` at the total
momentum. -/
noncomputable def radInt (g : ℝ → ℂ) (X κ qm η : ℝ) (α β ε : ℂ) : ℂ :=
  ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * virtDens g X κ qm η K * (α * ((K + κ) / (2 * X) : ℝ) + β * X)

/-- **[P5.V.1.S1.b6]** A continuous function with bounded support, times `K^{-ε}`, is integrable for `Re ε < 0`. -/
theorem integrableOn_cpow_mul {F : ℝ → ℂ} (hF : Continuous F) {B : ℝ} (hB : ∀ t, B ≤ t → F t = 0) {ε : ℂ}
    (hε : ε.re < 0) : IntegrableOn (fun K : ℝ => (K : ℂ) ^ (-ε) * F K) (Ioi 0) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := |B|)).exists_bound_of_continuousOn hF.continuousOn
  have h := integrableOn_cpow_mul_of_support (F := F) (B := B) (M := max M 0) (σ := 1 - ε) (b := 0) hB (fun t ht => by
    by_cases h : t ≤ |B|
    · exact (hM t ⟨ht.le, h⟩).trans (le_max_left _ _)
    · rw [hB t (by linarith [le_abs_self B, not_le.1 h]), norm_zero]; exact le_max_right _ _) hF.measurable
    (by simp; linarith) le_rfl
  simpa only [zero_add, show (1 - ε - 1 : ℂ) = -ε by ring] using h

section Transverse

variable {y : ℝ} {C α β ε : ℂ}

/-- **[P5.V.1.S1.b7] The transverse integral** at `Re ε < 0`: `w = l_T − y K_T` may be shifted, the linear part drops
out, and `τ = y (1 - y) K` leaves two radial integrals. -/
theorem splitDR_exact (hg : SliceReg g) (hη : 0 < η) (hX : 0 < X) (hκ : 0 ≤ κ) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hε : ε.re < 0) (a p : EuclideanSpace ℝ (Fin 2)) :
    splitDR 2 (linInt a p (isoPart g X κ qm η y C α β) (linPart g X κ qm η y C α)) (FR.transverseDim ε) =
      (Real.pi : ℂ) ^ (1 - ε) / Gamma (1 - ε) * (C * ((y * (1 - y) : ℝ) : ℂ) ^ (1 - ε) *
        ((1 - y : ℝ) * (α * ((2 * X)⁻¹ : ℝ) * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * (K * virtDens g X κ qm η K)) +
          (y : ℝ) * ((α * (κ / (2 * X) : ℝ) + β * X) * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * virtDens g X κ qm η K))) := by
  have hy1 : 0 < 1 - y := sub_pos.2 hy.2
  have hc : 0 < y * (1 - y) := mul_pos hy.1 hy1
  have hVc := continuous_virtDens (X := X) (κ := κ) (qm := qm) hg hη
  have c1 : Continuous (isoPart g X κ qm η y C α β) := by
    unfold isoPart
    exact (continuous_const.mul (hVc.comp (by fun_prop))).mul (by fun_prop)
  have c2 : Continuous (linPart g X κ qm η y C α) := by
    unfold linPart
    exact (continuous_const.mul (hVc.comp (by fun_prop))).mul (by fun_prop)
  set B := y * (1 - y) * (2 * X * |qm|) with hB
  have hz : ∀ t, B ≤ t → virtDens g X κ qm η (t / (y * (1 - y))) = 0 := fun t ht =>
    virtDens_zero hg hX hκ (by rw [le_div_iff₀ hc]; linarith)
  have z1 : ∀ t, B ≤ t → isoPart g X κ qm η y C α β t = 0 := fun t ht => by unfold isoPart; rw [hz t ht]; ring
  have z2 : ∀ t, B ≤ t → linPart g X κ qm η y C α t = 0 := fun t ht => by unfold linPart; rw [hz t ht]; ring
  have hbd : ∀ {F : ℝ → ℂ}, Continuous F → (∀ t, B ≤ t → F t = 0) → ∃ M, 0 ≤ M ∧ ∀ t, 0 < t → ‖F t‖ ≤ M := by
    intro F hF hz
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn hF.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
    by_cases h : t ≤ B
    · exact (hM t ⟨ht.le, h⟩).trans (le_max_left _ _)
    · rw [hz t (not_le.1 h).le, norm_zero]; exact le_max_right _ _
  obtain ⟨M1, -, b1⟩ := hbd c1 z1
  obtain ⟨M2, -, b2⟩ := hbd c2 z2
  have hadm : ∀ v, Nonempty (RadialAdmissible (linInt a p (isoPart g X κ qm η y C α β) (linPart g X κ qm η y C α) v)) := by
    intro v
    obtain ⟨h₀, e1, e2⟩ := virtDens_right (κ := κ) (qm := qm) hg hη hX hc (‖v - a‖ ^ 2)
    refine radialAdmissible_of_sq (h := fun t => isoPart g X κ qm η y C α β (‖v - a‖ ^ 2 + t) +
        (inner ℝ (v - a) p : ℝ) * linPart g X κ qm η y C α (‖v - a‖ ^ 2 + t))
      (h₀ := fun t => C * h₀ t * (α * (((‖v - a‖ ^ 2 + t) + y ^ 2 * κ) / (2 * (y * X)) : ℝ) + β * (y * X : ℝ)) +
        (inner ℝ (v - a) p : ℝ) * (C * h₀ t * (α * (X⁻¹ : ℝ)))) (B := B) (fun ρ _ => rfl) ?_ (fun t ht => ?_) ?_ ?_
    · exact ((c1.comp (by fun_prop)).add (continuous_const.mul (c2.comp (by fun_prop)))).continuousOn
    · rw [z1 _ (by nlinarith [sq_nonneg ‖v - a‖]), z2 _ (by nlinarith [sq_nonneg ‖v - a‖])]; ring
    · have e3 : AnalyticAt ℝ (fun t : ℝ => (((‖v - a‖ ^ 2 + t) + y ^ 2 * κ) / (2 * (y * X)) : ℝ)) 0 :=
        ((analyticAt_const.add analyticAt_id).add analyticAt_const).div_const
      have e4 : AnalyticAt ℝ (fun t : ℝ => ((((‖v - a‖ ^ 2 + t) + y ^ 2 * κ) / (2 * (y * X)) : ℝ) : ℂ)) 0 :=
        (ofRealCLM.analyticAt _).comp e3
      exact ((analyticAt_const.mul e1).mul ((analyticAt_const.mul e4).add analyticAt_const)).add
        (analyticAt_const.mul ((analyticAt_const.mul e1).mul analyticAt_const))
    · filter_upwards [e2] with t ht
      simp only [isoPart, linPart]
      rw [ht]
  have hs : 2 < (FR.transverseDim ε).re := by
    unfold FR.transverseDim
    simp; linarith
  rw [splitDR_linInt a p (B := B) (M := max M1 M2) z1 z2 (fun t ht => (b1 t ht).trans (le_max_left _ _))
    (fun t ht => (b2 t ht).trans (le_max_right _ _)) c1.measurable c2.measurable hadm hs]
  unfold isoValue
  rw [show FR.transverseDim ε / 2 = 1 - ε by unfold FR.transverseDim; ring, show (1 - ε - 1 : ℂ) = -ε by ring]
  congr 1
  have hsub := integral_comp_mul_left_Ioi (fun t : ℝ => (t : ℂ) ^ (-ε) * isoPart g X κ qm η y C α β t) 0 hc
  rw [mul_zero] at hsub
  have hcC : ((y * (1 - y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hsub' : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-ε) * isoPart g X κ qm η y C α β t = ((y * (1 - y) : ℝ) : ℂ) *
      ∫ K in Ioi (0 : ℝ), ((y * (1 - y) * K : ℝ) : ℂ) ^ (-ε) * isoPart g X κ qm η y C α β (y * (1 - y) * K) := by
    rw [hsub, real_smul, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ hcC, one_mul]
  rw [hsub', show (1 - ε : ℂ) = 1 + -ε by ring, cpow_add _ _ hcC, cpow_one]
  have i0 := integrableOn_cpow_mul hVc (fun t ht => virtDens_zero hg hX hκ ht) hε
  have i1 := integrableOn_cpow_mul (F := fun K : ℝ => (K : ℂ) * virtDens g X κ qm η K)
    (continuous_ofReal.mul hVc) (fun t ht => by rw [virtDens_zero hg hX hκ ht, mul_zero]) hε
  have e : ∀ K ∈ Ioi (0 : ℝ), ((y * (1 - y) * K : ℝ) : ℂ) ^ (-ε) * isoPart g X κ qm η y C α β (y * (1 - y) * K) =
      C * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * (1 - y : ℝ) * (α * ((2 * X)⁻¹ : ℝ)) *
        ((K : ℂ) ^ (-ε) * (K * virtDens g X κ qm η K)) +
      C * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) * (y : ℝ) * (α * (κ / (2 * X) : ℝ) + β * X) *
        ((K : ℂ) ^ (-ε) * virtDens g X κ qm η K) := by
    intro K hK
    have hK0 : (0 : ℝ) < K := hK
    rw [show ((y * (1 - y) * K : ℝ) : ℂ) = ((y * (1 - y) : ℝ) : ℂ) * (K : ℂ) by push_cast; ring,
      mul_cpow_ofReal_nonneg hc.le hK0.le]
    unfold isoPart
    rw [mul_div_cancel_left₀ _ hc.ne']
    have h1 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
    have h2 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    push_cast
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_add (i1.const_mul _) (i0.const_mul _), integral_const_mul,
    integral_const_mul]
  push_cast
  ring

/-- **[P5.V.1.S1.b8] The `l⁺` integral** `l⁺ = y X`: both parts give `B(2 - ε, 1 - ε)`. -/
theorem integral_plus (hg : SliceReg g) (hη : 0 < η) (hX : 0 < X) (hκ : 0 ≤ κ) (hε : ε.re < 0) (D : ℂ) :
    (∫ lp in (0 : ℝ)..X, D * ((lp / X * (1 - lp / X) : ℝ) : ℂ) ^ (-ε) *
      ((1 - lp / X : ℝ) * (α * ((2 * X)⁻¹ : ℝ) * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * (K * virtDens g X κ qm η K)) +
        (lp / X : ℝ) * ((α * (κ / (2 * X) : ℝ) + β * X) * ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * virtDens g X κ qm η K))) =
      X * D * betaIntegral (2 - ε) (1 - ε) * radInt g X κ qm η α β ε := by
  have hVc := continuous_virtDens (X := X) (κ := κ) (qm := qm) hg hη
  have i0 := integrableOn_cpow_mul hVc (fun t ht => virtDens_zero hg hX hκ ht) hε
  have i1 := integrableOn_cpow_mul (F := fun K : ℝ => (K : ℂ) * virtDens g X κ qm η K)
    (continuous_ofReal.mul hVc) (fun t ht => by rw [virtDens_zero hg hX hκ ht, mul_zero]) hε
  set I₁ := ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * (K * virtDens g X κ qm η K) with hI₁
  set I₀ := ∫ K in Ioi (0 : ℝ), (K : ℂ) ^ (-ε) * virtDens g X κ qm η K with hI₀
  have hR : radInt g X κ qm η α β ε = α * ((2 * X)⁻¹ : ℝ) * I₁ + (α * (κ / (2 * X) : ℝ) + β * X) * I₀ := by
    unfold radInt
    rw [hI₁, hI₀, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i0.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun K _ => ?_
    have h2 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
    push_cast
    field_simp
    ring
  have hr1 : 0 < (2 - ε).re := by simp; linarith
  have hr2 : 0 < (1 - ε).re := by simp; linarith
  have j1 := (betaIntegral_convergent hr1 hr2)
  have j2 := (betaIntegral_convergent hr2 hr1)
  have hcv := intervalIntegral.integral_comp_div (a := 0) (b := X) (c := X)
    (fun y : ℝ => D * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) *
      ((1 - y : ℝ) * (α * ((2 * X)⁻¹ : ℝ) * I₁) + (y : ℝ) * ((α * (κ / (2 * X) : ℝ) + β * X) * I₀))) hX.ne'
  rw [zero_div, div_self hX.ne', real_smul] at hcv
  refine hcv.trans ?_
  have e : ∀ y ∈ Ioo (0 : ℝ) 1, D * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) *
      ((1 - y : ℝ) * (α * ((2 * X)⁻¹ : ℝ) * I₁) + (y : ℝ) * ((α * (κ / (2 * X) : ℝ) + β * X) * I₀)) =
      D * (α * ((2 * X)⁻¹ : ℝ) * I₁) * ((y : ℂ) ^ (1 - ε - 1) * (1 - (y : ℂ)) ^ (2 - ε - 1)) +
      D * ((α * (κ / (2 * X) : ℝ) + β * X) * I₀) * ((y : ℂ) ^ (2 - ε - 1) * (1 - (y : ℂ)) ^ (1 - ε - 1)) := by
    intro y hy
    have h1 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
    have h3 : (1 - y : ℂ) ≠ 0 := by
      rw [show (1 - y : ℂ) = ((1 - y : ℝ) : ℂ) by push_cast; rfl]; exact_mod_cast (sub_pos.2 hy.2).ne'
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hy.1.le (sub_pos.2 hy.2).le, show (2 - ε - 1 : ℂ) = -ε + 1 by ring,
      show (1 - ε - 1 : ℂ) = -ε by ring, cpow_add _ _ h1, cpow_add _ _ h3, cpow_one, cpow_one]
    push_cast
    ring
  have e' : (∫ y in (0 : ℝ)..1, D * ((y * (1 - y) : ℝ) : ℂ) ^ (-ε) *
      ((1 - y : ℝ) * (α * ((2 * X)⁻¹ : ℝ) * I₁) + (y : ℝ) * ((α * (κ / (2 * X) : ℝ) + β * X) * I₀))) =
      ∫ y in (0 : ℝ)..1, (D * (α * ((2 * X)⁻¹ : ℝ) * I₁) * ((y : ℂ) ^ (1 - ε - 1) * (1 - (y : ℂ)) ^ (2 - ε - 1)) +
      D * ((α * (κ / (2 * X) : ℝ) + β * X) * I₀) * ((y : ℂ) ^ (2 - ε - 1) * (1 - (y : ℂ)) ^ (1 - ε - 1))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo e
  rw [e', intervalIntegral.integral_add (j2.const_mul _) (j1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hs := betaIntegral_symm (2 - ε) (1 - ε)
  unfold betaIntegral at hs ⊢
  rw [hs, hR]
  ring

end Transverse

end DISFact.NonVac
