import DISFact.Assembly.WitnessStruckIntegrable

/-!
# Ray subtractions of the struck virtual cuts at general `P_T` [P5.V.d2]

* `uvSubtractionRay_of_shifted`: the ray subtraction [G.35s.d9] of a virtual cut with its collinear point at `l_T = s`.
* `sub_uvSubtractionRay_const`: an `l_T`-independent virtual cut (outside `0 < l⁻ < P⁻`) is removed up to the compensator.
-/

namespace DISFact

namespace LF

open Complex MeasureTheory Set Filter Topology

/-- **[P5.V.d2]** The ray subtraction [G.35s.d9] of `F(v) = c + (A + B(v))/|v − s|²`: the shift adds `2 (v̂·s) B(v̂)` to the
`1/v²` coefficient. At `s = 0` it is `uvSubtractionRay_of_form`. -/
theorem uvSubtractionRay_of_shifted {F : EuclideanSpace ℝ (Fin 2) → ℂ} {c A : ℂ}
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (s : EuclideanSpace ℝ (Fin 2))
    (hF : ∀ v ≠ s, F v = c + (A + B v) / ((‖v - s‖ : ℂ) ^ 2)) (Fbar : ℂ → ℝ → ℂ) (μ : ℝ)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    uvSubtractionRay F Fbar μ v = c + B v / ((‖v‖ : ℂ) ^ 2) +
      (A + B (‖v‖⁻¹ • v) * (2 * (inner ℝ (‖v‖⁻¹ • v) s : ℝ) : ℂ)) / ((‖v‖ : ℂ) ^ 2 + (μ : ℂ) ^ 2) -
        (Real.pi : ℂ) * uvCompensator Fbar * uvBump μ (‖v‖ ^ 2) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  set w := ‖v‖⁻¹ • v with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = inner ℝ w s := ⟨_, rfl⟩
  obtain ⟨n, hns⟩ : ∃ n : ℝ, n = ‖s‖ ^ 2 := ⟨_, rfl⟩
  rw [← hσ]
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, ∀ lam, d lam = 1 - lam⁻¹ * (2 * σ) + lam⁻¹ ^ 2 * n := ⟨_, fun _ => rfl⟩
  have hd1 : Tendsto d atTop (𝓝 1) := by
    have h : Tendsto (fun lam : ℝ => 1 - lam⁻¹ * (2 * σ) + lam⁻¹ ^ 2 * n) atTop
        (𝓝 (1 - 0 * (2 * σ) + 0 ^ 2 * n)) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul_const _)).add
        ((tendsto_inv_atTop_zero.pow 2).mul_const _)
    rw [show (1 - 0 * (2 * σ) + 0 ^ 2 * n : ℝ) = 1 by ring] at h
    exact h.congr fun lam => (hd lam).symm
  have hev : ∀ᶠ lam : ℝ in atTop, 0 < lam ∧ d lam ≠ 0 :=
    (eventually_gt_atTop 0).and (hd1.eventually_ne one_ne_zero)
  have hN : ∀ lam : ℝ, 0 < lam → ‖lam • w - s‖ ^ 2 = lam ^ 2 * d lam := by
    intro lam hl
    rw [norm_sub_sq_real, norm_smul, hw1, mul_one, Real.norm_of_nonneg hl.le, real_inner_smul_left, ← hσ, ← hns, hd]
    field_simp
  have hray : ∀ lam : ℝ, 0 < lam → d lam ≠ 0 → F (lam • w) =
      c + (A + lam * B w) / ((lam : ℂ) ^ 2 * (d lam : ℂ)) := by
    intro lam hl h0
    have hne : lam • w ≠ s := by
      intro e
      have h := hN lam hl
      rw [e, sub_self, norm_zero, zero_pow two_ne_zero] at h
      exact mul_ne_zero (pow_ne_zero 2 hl.ne') h0 h.symm
    have hc : ((‖lam • w - s‖ : ℂ) ^ 2) = (lam : ℂ) ^ 2 * (d lam : ℂ) := by
      rw [← ofReal_pow, hN lam hl, ofReal_mul, ofReal_pow]
    rw [hF _ hne, hc, map_smul, real_smul]
  have hdC : Tendsto (fun lam : ℝ => (d lam : ℂ)) atTop (𝓝 1) := by
    have h := (continuous_ofReal.tendsto (1 : ℝ)).comp hd1
    rwa [ofReal_one] at h
  have hinv : Tendsto (fun lam : ℝ => ((lam⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    rwa [ofReal_zero] at h
  have h1 : rayLead F w = c := by
    refine Tendsto.limUnder_eq ?_
    have h : Tendsto (fun lam : ℝ => c + (A * ((lam⁻¹ : ℝ) : ℂ) ^ 2 + B w * ((lam⁻¹ : ℝ) : ℂ)) / (d lam : ℂ))
        atTop (𝓝 (c + (A * 0 ^ 2 + B w * 0) / 1)) :=
      tendsto_const_nhds.add (((tendsto_const_nhds.mul (hinv.pow 2)).add
        (tendsto_const_nhds.mul hinv)).div hdC one_ne_zero)
    rw [show c + (A * 0 ^ 2 + B w * 0) / 1 = c by ring] at h
    refine h.congr' ?_
    filter_upwards [hev] with lam hl
    have a1 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.1.ne'
    have a2 : (d lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.2
    rw [hray lam hl.1 hl.2, ofReal_inv]
    field_simp
  have h2 : rayLin F w = B w := by
    refine Tendsto.limUnder_eq ?_
    have h : Tendsto (fun lam : ℝ => (A * ((lam⁻¹ : ℝ) : ℂ) + B w) / (d lam : ℂ))
        atTop (𝓝 ((A * 0 + B w) / 1)) :=
      ((tendsto_const_nhds.mul hinv).add tendsto_const_nhds).div hdC one_ne_zero
    rw [show (A * 0 + B w) / 1 = B w by ring] at h
    refine h.congr' ?_
    filter_upwards [hev] with lam hl
    have a1 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.1.ne'
    have a2 : (d lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.2
    rw [hray lam hl.1 hl.2, h1, ofReal_inv, add_sub_cancel_left]
    field_simp
  have h3 : rayLog F w = A + B w * (2 * (σ : ℂ)) := by
    refine Tendsto.limUnder_eq ?_
    have h : Tendsto (fun lam : ℝ => (A + B w * (2 * (σ : ℂ) - ((lam⁻¹ : ℝ) : ℂ) * (n : ℂ))) / (d lam : ℂ))
        atTop (𝓝 ((A + B w * (2 * (σ : ℂ) - 0 * (n : ℂ))) / 1)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (hinv.mul_const _)))).div hdC one_ne_zero
    rw [show (A + B w * (2 * (σ : ℂ) - 0 * (n : ℂ))) / 1 = A + B w * (2 * (σ : ℂ)) by ring] at h
    refine h.congr' ?_
    filter_upwards [hev] with lam hl
    have a1 : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.1.ne'
    have a2 : (d lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hl.2
    have a3 : (lam : ℂ) * (1 - (d lam : ℂ)) = 2 * (σ : ℂ) - ((lam⁻¹ : ℝ) : ℂ) * (n : ℂ) := by
      have hl0 := hl.1.ne'
      have r : lam * (1 - d lam) = 2 * σ - lam⁻¹ * n := by
        rw [hd]; field_simp; ring
      exact_mod_cast congrArg (fun z : ℝ => (z : ℂ)) r
    rw [← a3, hray lam hl.1 hl.2, h1, h2, add_sub_cancel_left]
    field_simp
    ring
  have hB : B w / (‖v‖ : ℂ) = B v / ((‖v‖ : ℂ) ^ 2) := by
    have hnc : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hn
    rw [hw, map_smul, real_smul]
    push_cast
    field_simp
  rw [uvSubtractionRay, ← hw, h1, h2, h3, hB]

/-- **[P5.V.d2] An `l_T`-independent virtual cut** (`StruckRoute.termEvalAt_outside`: outside `0 < l⁻ < P⁻`) is removed by its
ray subtraction; only the compensator of its own `Fbar` is left, which is integrable over `l_T`. -/
theorem sub_uvSubtractionRay_const {F : EuclideanSpace ℝ (Fin 2) → ℂ} {c : ℂ} (hF : ∀ v, F v = c)
    (Fbar : ℂ → ℝ → ℂ) (μ : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    F v - uvSubtractionRay F Fbar μ v = (Real.pi : ℂ) * uvCompensator Fbar * uvBump μ (‖v‖ ^ 2) := by
  have h := uvSubtractionRay_of_form (F := F) (c := c) (A := 0) 0 (fun w _ => by rw [hF]; simp) Fbar μ hv
  rw [h, hF]
  simp

end LF

end DISFact
