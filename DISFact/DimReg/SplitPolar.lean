import DISFact.DimReg.SplitHardLoopJ

/-!
# Chapter 2 — Polar coordinates and radial integration by parts (P0.G4 helpers)

Integrals over radial regions `{v : ‖v‖ ∈ A}` of `ℝʳ` as iterated integrals over the unit sphere
(Mathlib's surface measure `Measure.toSphere`) and the radius, and the Euler-operator identities
`∫_{|v|<δ} H = ∫_S (t^r F(tω))|_{t=δ}` and `∫_{|v|≥R} H = −∫_S (t^r F(tω))|_{t=R}` when
`d/dt (t^r F(tω)) = t^{r−1} H(tω)` along every ray ([P0.G4], issue #46).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {r : ℕ}

/-- **[P0.G4.d4]** The surface measure on the unit sphere of `ℝʳ`. -/
noncomputable abbrev sphereMeas (r : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere

/-- **[P0.G4.h29] Polar coordinates on a radial region.** If `F` is integrable on
`{v : ‖v‖ ∈ A}`, then for a.e. direction `ω` the ray function `t ↦ t^{r−1} F(tω)` is integrable on
`(0, ∞) ∩ A`, and `∫_{‖v‖ ∈ A} F = ∫_S ∫_{(0,∞) ∩ A} t^{r−1} F(tω) dt dσ(ω)`. -/
theorem integral_polar (hr : 1 ≤ r) {F : (EuclideanSpace ℝ (Fin r)) → ℂ} {A : Set ℝ}
    (hA : MeasurableSet A) (hF : IntegrableOn F {v | ‖v‖ ∈ A}) :
    (∀ᵐ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) ∂(sphereMeas r), IntegrableOn
      (fun t : ℝ => ((t ^ (r - 1) : ℝ) : ℂ) * F (t • (ω : EuclideanSpace ℝ (Fin r)))) (Ioi 0 ∩ A)) ∧
    ∫ v in {v | ‖v‖ ∈ A}, F v = ∫ ω, (∫ t in Ioi 0 ∩ A,
      ((t ^ (r - 1) : ℝ) : ℂ) * F (t • (ω : EuclideanSpace ℝ (Fin r)))) ∂(sphereMeas r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  set S : Set (EuclideanSpace ℝ (Fin r)) := {v | ‖v‖ ∈ A}
  have hS : MeasurableSet S := measurable_norm hA
  set F' := S.indicator F
  have hF' : Integrable F' := (integrable_indicator_iff hS).mpr hF
  set Φ := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin r))
  have hΦ := Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℝ (Fin r)))
  set G : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 × Ioi (0 : ℝ) → ℂ := fun q =>
    F' ((Φ.symm q : EuclideanSpace ℝ (Fin r)))
  have hGcomp : (G ∘ Φ) = fun x => F' x.1 := by
    funext x; simp [G]
  have hc : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin r))) :=
    (measurableSet_singleton _).compl
  have hF'c : Integrable (fun x : ({(0 : EuclideanSpace ℝ (Fin r))}ᶜ : Set _) => F' x.1)
      ((volume : Measure (EuclideanSpace ℝ (Fin r))).comap Subtype.val) := by
    have := (integrableOn_iff_comap_subtypeVal hc).mp hF'.integrableOn
    exact this
  have hGint : Integrable G ((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1))) := by
    rw [← hΦ.integrable_comp_emb (Homeomorph.measurableEmbedding _), hGcomp]
    exact hF'c
  have hGeq : ∀ q, G q = F' ((q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin r))) := fun q => by
    simp [G, Φ, homeomorphUnitSphereProd_symm_apply_coe]
  -- slices
  have hslice : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      Integrable (fun t : Ioi (0 : ℝ) => G (ω, t))
        (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1)) →
      IntegrableOn (fun t : ℝ => ((t ^ (r - 1) : ℝ) : ℂ) * F (t • (ω : EuclideanSpace ℝ (Fin r))))
        (Ioi 0 ∩ A) ∧
      ∫ t, G (ω, t) ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1)) =
        ∫ t in Ioi 0 ∩ A, ((t ^ (r - 1) : ℝ) : ℂ) * F (t • (ω : EuclideanSpace ℝ (Fin r))) := by
    intro ω hω
    have hnorm : ∀ t : ℝ, 0 < t → ‖t • (ω : EuclideanSpace ℝ (Fin r))‖ = t := fun t ht => by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; simp
    set g : ℝ → ℂ := fun t => F' (t • (ω : EuclideanSpace ℝ (Fin r)))
    have hgeq : ∀ t : Ioi (0 : ℝ), G (ω, t) = g t := fun t => hGeq _
    simp only [hgeq] at hω ⊢
    have hint := hω
    simp only [Measure.volumeIoiPow, hdim] at hint
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hint
    have hint2 : IntegrableOn (fun t : ℝ => (t ^ (r - 1) : ℝ) • g t) (Ioi 0) := by
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
      refine hint.congr (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt t.2) _)]
    have heqOn : EqOn (fun t : ℝ => (t ^ (r - 1) : ℝ) • g t)
        (indicator A fun t : ℝ => ((t ^ (r - 1) : ℝ) : ℂ) * F (t • (ω : EuclideanSpace ℝ (Fin r))))
        (Ioi 0) := by
      intro t ht
      simp only [g, F', S, real_smul]
      by_cases htA : t ∈ A
      · rw [indicator_of_mem htA, indicator_of_mem (by simp [hnorm t ht, htA])]
      · rw [indicator_of_notMem htA, indicator_of_notMem (by simp [hnorm t ht, htA]), mul_zero]
    refine ⟨?_, ?_⟩
    · rw [integrableOn_congr_fun heqOn measurableSet_Ioi] at hint2
      have h := (integrableOn_indicator_iff hA.nullMeasurableSet).mp hint2
      rwa [inter_comm] at h
    · rw [integral_volumeIoiPow, hdim, setIntegral_congr_fun measurableSet_Ioi heqOn,
        integral_indicator hA, Measure.restrict_restrict hA, inter_comm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hGint.prod_right_ae] with ω hω
    exact (hslice ω hω).1
  · calc ∫ v in S, F v = ∫ v, F' v := (integral_indicator hS).symm
      _ = ∫ x : ({(0 : EuclideanSpace ℝ (Fin r))}ᶜ : Set (EuclideanSpace ℝ (Fin r))), F' x.1
          ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).comap Subtype.val) := by
        rw [integral_subtype_comap hc fun x => F' x, restrict_compl_singleton]
      _ = ∫ q, G q ∂((volume : Measure (EuclideanSpace ℝ (Fin r))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1))) := by
        rw [← hΦ.integral_comp (Homeomorph.measurableEmbedding _) G]
        congr 1; exact hGcomp.symm
      _ = ∫ ω, ∫ t, G (ω, t) ∂(Measure.volumeIoiPow
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) - 1)) ∂(sphereMeas r) :=
        integral_prod G hGint
      _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [hGint.prod_right_ae] with ω hω
        exact (hslice ω hω).2

/-- **[P0.G4.h30] Euler-operator identity on a ball.** If along every ray
`d/dt (t^r F(tω)) = t^{r−1} H(tω)` on `(0, δ)`, with `t ↦ t^r F(tω)` continuous on `[0, δ]`, and `H`
is integrable on the ball, then `∫_{|v|<δ} H = δ^r ∫_S F(δω) dσ`. -/
theorem integral_ball_euler (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    {Fn H : EuclideanSpace ℝ (Fin r) → ℂ} (hH : IntegrableOn H (Metric.ball 0 δ))
    (hderiv : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, ∀ t ∈ Ioo 0 δ,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ r * Fn (t • (ω : EuclideanSpace ℝ (Fin r))))
        ((t : ℂ) ^ (r - 1) * H (t • (ω : EuclideanSpace ℝ (Fin r)))) t)
    (hcont : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      ContinuousOn (fun t : ℝ => (t : ℂ) ^ r * Fn (t • (ω : EuclideanSpace ℝ (Fin r)))) (Icc 0 δ)) :
    ∫ v in Metric.ball 0 δ, H v =
      (δ : ℂ) ^ r * ∫ ω, Fn (δ • (ω : EuclideanSpace ℝ (Fin r))) ∂(sphereMeas r) := by
  have hset : Metric.ball (0 : EuclideanSpace ℝ (Fin r)) δ = {v | ‖v‖ ∈ Iio δ} := by
    ext v; simp
  rw [hset] at hH ⊢
  obtain ⟨hae, heq⟩ := integral_polar hr measurableSet_Iio hH
  rw [heq, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [Ioi_inter_Iio] at hω ⊢
  set g := fun t : ℝ => (t : ℂ) ^ r * Fn (t • (ω : EuclideanSpace ℝ (Fin r)))
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (r - 1) * H (t • (ω : EuclideanSpace ℝ (Fin r))))
      volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le]
    refine hω.congr_fun (fun t _ => by push_cast; ring) measurableSet_Ioo
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le (hcont ω) (hderiv ω) hint
  rw [intervalIntegral.integral_of_le hδ.le, integral_Ioc_eq_integral_Ioo] at hftc
  rw [ofReal_zero, zero_pow (show r ≠ 0 by omega), zero_mul, sub_zero] at hftc
  rw [show (fun t : ℝ => ((t ^ (r - 1) : ℝ) : ℂ) * H (t • (ω : EuclideanSpace ℝ (Fin r)))) =
      fun t : ℝ => (t : ℂ) ^ (r - 1) * H (t • (ω : EuclideanSpace ℝ (Fin r))) from
    funext fun t => by push_cast; ring, hftc]

/-- **[P0.G4.h31] Euler-operator identity outside a ball.** If along every ray
`d/dt (t^r F(tω)) = t^{r−1} H(tω)` on `(R, ∞)`, with `t^r F(tω)` continuous at `R` from the right
and tending to `0` at infinity, and `H` is integrable on `|v| ≥ R`, then
`∫_{|v|≥R} H = −R^r ∫_S F(Rω) dσ`. -/
theorem integral_compl_ball_euler (hr : 1 ≤ r) {R : ℝ} (hR : 0 < R)
    {Fn H : EuclideanSpace ℝ (Fin r) → ℂ} (hH : IntegrableOn H (Metric.ball 0 R)ᶜ)
    (hderiv : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1, ∀ t ∈ Ioi R,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ r * Fn (t • (ω : EuclideanSpace ℝ (Fin r))))
        ((t : ℂ) ^ (r - 1) * H (t • (ω : EuclideanSpace ℝ (Fin r)))) t)
    (hcont : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      ContinuousWithinAt (fun t : ℝ => (t : ℂ) ^ r * Fn (t • (ω : EuclideanSpace ℝ (Fin r))))
        (Ici R) R)
    (hlim : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      Tendsto (fun t : ℝ => (t : ℂ) ^ r * Fn (t • (ω : EuclideanSpace ℝ (Fin r)))) atTop (𝓝 0)) :
    ∫ v in (Metric.ball 0 R)ᶜ, H v =
      -((R : ℂ) ^ r * ∫ ω, Fn (R • (ω : EuclideanSpace ℝ (Fin r))) ∂(sphereMeas r)) := by
  have hset : (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)ᶜ = {v | ‖v‖ ∈ Ici R} := by
    ext v; simp
  rw [hset] at hH ⊢
  obtain ⟨hae, heq⟩ := integral_polar hr measurableSet_Ici hH
  rw [heq, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  have hII : Ioi (0 : ℝ) ∩ Ici R = Ici R :=
    inter_eq_right.mpr fun t (ht : R ≤ t) => (show (0 : ℝ) < t by linarith)
  rw [hII] at hω ⊢
  rw [integral_Ici_eq_integral_Ioi]
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (r - 1) * H (t • (ω : EuclideanSpace ℝ (Fin r))))
      (Ioi R) :=
    (hω.mono_set Ioi_subset_Ici_self).congr_fun (fun t _ => by push_cast; ring) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (hcont ω) (hderiv ω) hint (hlim ω)
  rw [show (fun t : ℝ => ((t ^ (r - 1) : ℝ) : ℂ) * H (t • (ω : EuclideanSpace ℝ (Fin r)))) =
      fun t : ℝ => (t : ℂ) ^ (r - 1) * H (t • (ω : EuclideanSpace ℝ (Fin r))) from
    funext fun t => by push_cast; ring, hftc, zero_sub]

end DISFact.DR
