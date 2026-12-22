import DISFact.DimReg.LebesgueProof

/-!
# P0a.4: the margin rung (M)

Lemma ladder: `NOTES/blockers/B98.md` (rungs 10.x). The weighted lift at `σ = r + m + τ` is the
lift of `|k|^τ f(v, |k|)` to `ℝʳ × ℝᵐ` ([P0a.4.27]), so the margin [P0a.4.10] is a statement in
the lift space: `|k|^{±δ} f(v, |k|)` integrable for some `δ > 0` ([P0a.4.28]). The analytic core of
the cancellation argument is the one-dimensional fact that a trigonometric polynomial with distinct
frequencies is integrable on a half-line only if all coefficients vanish ([P0a.4.29]): this kills
the critical homogeneous terms `|x|^{−(r+m) + i t_j} h_j(x/|x|)` of the combined expansion.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0a.4.27] Weighted lift at `r + m + τ` from the weighted lift to `ℝʳ × ℝᵐ`.** If
`(v, ρ) ↦ f(v, ρ)` is measurable and `(v, k) ↦ |k|^τ f(v, |k|)` is integrable on `ℝʳ × ℝᵐ`
(`m ≥ 1`), the weighted lift at `σ = r + m + τ` is integrable on `ℝʳ × (0, ∞)` ([P0a.4.3] applied
to `ρ^τ f`). -/
theorem integrableOn_weightedLift_of_lift_cpow {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2) (τ : ℝ)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      (‖x.2‖ : ℂ) ^ (τ : ℂ) * f x.1 ‖x.2‖) :
    IntegrableOn (weightedLift r f ((((r + m : ℕ) : ℝ) + τ : ℝ) : ℂ)) (univ ×ˢ Ioi 0) := by
  have hg : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => (x.2 : ℂ) ^ (τ : ℂ) * f x.1 x.2 :=
    ((Complex.measurable_ofReal.comp measurable_snd).pow_const _).mul hmeas
  have h := integrableOn_weightedLift_natCast (f := fun v ρ => (ρ : ℂ) ^ (τ : ℂ) * f v ρ) hm
    hg.aestronglyMeasurable hint
  refine h.congr_fun (fun x hx => ?_) (MeasurableSet.univ.prod measurableSet_Ioi)
  have hx2 : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx.2)
  simp only [weightedLift, ← mul_assoc, ← cpow_add _ _ hx2]
  congr 2
  push_cast
  ring

/-- **[P0a.4.28] (TODO) Margin in the lift space.** For admissible `f` with integrable lift,
`|k|^{±δ} f(v, |k|)` is integrable on `ℝʳ × ℝᵐ` for some `δ > 0`. Route (B98, rungs 10.x):
homogeneous expansions of the combined integrand at each singular point `(p, 0)` and at infinity;
integrability kills every critical term ([P0a.4.29]); finitely many exponents give `δ`. -/
theorem exists_lift_margin {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    ∃ δ : ℝ, 0 < δ ∧
      (Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
        (‖x.2‖ : ℂ) ^ (δ : ℂ) * f x.1 ‖x.2‖) ∧
      Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
        (‖x.2‖ : ℂ) ^ ((-δ : ℝ) : ℂ) * f x.1 ‖x.2‖ := by
  sorry

/-- **[P0a.4.29a] Oscillating exponentials have bounded primitives.** For `a ≠ 0`,
`|∫ₓʸ e^{i a u} du| ≤ 2 / |a|`. -/
theorem norm_intervalIntegral_exp_mul_I_le {a : ℝ} (ha : a ≠ 0) (x y : ℝ) :
    ‖∫ u in x..y, exp (((a * u : ℝ) : ℂ) * I)‖ ≤ 2 / |a| := by
  have hc : (a : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ha) I_ne_zero
  have hfun : (fun u : ℝ => exp (((a * u : ℝ) : ℂ) * I)) = fun u : ℝ => exp ((a * I) * u) := by
    funext u; push_cast; ring_nf
  rw [hfun, integral_exp_mul_complex hc, norm_div]
  have hnum : ‖exp ((a : ℂ) * I * y) - exp ((a : ℂ) * I * x)‖ ≤ 2 := by
    have h1 : ∀ z : ℝ, (a : ℂ) * I * z = ((a * z : ℝ) : ℂ) * I := fun z => by push_cast; ring
    rw [h1, h1]
    calc _ ≤ ‖exp (((a * y : ℝ) : ℂ) * I)‖ + ‖exp (((a * x : ℝ) : ℂ) * I)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; norm_num
  have hden : ‖(a : ℂ) * I‖ = |a| := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  rw [hden]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg a)

/-- **[P0a.4.29] A trigonometric polynomial integrable on a half-line vanishes.** If
`u ↦ ∑ⱼ cⱼ e^{i tⱼ u}` (distinct frequencies `tⱼ`) is integrable on `(u₀, ∞)`, every coefficient
is zero: `∫_{u₀}^{u₀+T} P(u) e^{−i t_{j₀} u} du = c_{j₀} T + O(1)` is bounded by `∫ |P|`. -/
theorem coeff_eq_zero_of_integrableOn_trigPoly {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (t : ι → ℝ) (ht : Set.InjOn t s) {u₀ : ℝ}
    (hP : IntegrableOn (fun u : ℝ => ∑ j ∈ s, c j * exp (((t j * u : ℝ) : ℂ) * I)) (Ioi u₀)) :
    ∀ j ∈ s, c j = 0 := by
  classical
  intro j₀ hj₀
  by_contra hne
  set P : ℝ → ℂ := fun u => ∑ j ∈ s, c j * exp (((t j * u : ℝ) : ℂ) * I) with hPdef
  set L : ℝ := ∫ u in Ioi u₀, ‖P u‖
  set B : ℝ := ∑ j ∈ s.erase j₀, ‖c j‖ * (2 / |t j - t j₀|)
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have key : ∀ T : ℝ, 0 ≤ T → ‖c j₀‖ * T ≤ L + B := by
    intro T hT
    set F : ι → ℂ := fun j => c j * ∫ u in u₀..u₀ + T, exp ((((t j - t j₀) * u : ℝ) : ℂ) * I)
    have hcont : ∀ a : ℝ, Continuous fun u : ℝ => exp (((a * u : ℝ) : ℂ) * I) := fun a => by
      fun_prop
    have hI : ∫ u in u₀..u₀ + T, P u * exp (((-t j₀ * u : ℝ) : ℂ) * I) = ∑ j ∈ s, F j := by
      have hpt : (fun u => P u * exp (((-t j₀ * u : ℝ) : ℂ) * I)) =
          fun u => ∑ j ∈ s, c j * exp ((((t j - t j₀) * u : ℝ) : ℂ) * I) := by
        funext u
        rw [hPdef, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hpt, intervalIntegral.integral_finsetSum fun j _ =>
        ((hcont _).const_mul (c j)).intervalIntegrable u₀ (u₀ + T)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    have hFj₀ : F j₀ = c j₀ * T := by simp [F, add_sub_cancel_left]
    have hrest : ‖∑ j ∈ s.erase j₀, F j‖ ≤ B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul]
      have hne' : t j - t j₀ ≠ 0 := sub_ne_zero.mpr
        (ht.ne (Finset.mem_of_mem_erase hj) hj₀ (Finset.ne_of_mem_erase hj))
      exact mul_le_mul_of_nonneg_left (norm_intervalIntegral_exp_mul_I_le hne' _ _) (norm_nonneg _)
    have hIle : ‖∫ u in u₀..u₀ + T, P u * exp (((-t j₀ * u : ℝ) : ℂ) * I)‖ ≤ L := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hP.norm (ae_of_all _ fun _ => norm_nonneg _)
        (ae_of_all _ fun x hx => Ioc_subset_Ioi_self hx)
    have hsplit := Finset.add_sum_erase s F hj₀
    rw [hFj₀] at hsplit
    have heq : c j₀ * T = (∑ j ∈ s, F j) - ∑ j ∈ s.erase j₀, F j := by
      rw [← hsplit]; ring
    calc ‖c j₀‖ * T = ‖c j₀ * (T : ℂ)‖ := by
          rw [norm_mul, norm_real, Real.norm_of_nonneg hT]
      _ ≤ ‖∑ j ∈ s, F j‖ + ‖∑ j ∈ s.erase j₀, F j‖ := by rw [heq]; exact norm_sub_le _ _
      _ ≤ L + B := by rw [← hI]; exact add_le_add hIle hrest
  have hpos : 0 < ‖c j₀‖ := norm_pos_iff.mpr hne
  have h := key ((L + B + 1) / ‖c j₀‖) (by positivity)
  rw [mul_div_cancel₀ _ hpos.ne'] at h
  linarith

/-- **[P0a.4.30] One-dimensional margin (rung 10.2, exponential variable).** If
`ψ(u) = ∑ⱼ cⱼ e^{−eⱼ u} + O(e^{−κ u})` on `(u₀, ∞)` (`κ > 0`, distinct exponents `eⱼ`) and `ψ` is
integrable on `(u₀, ∞)`, then `cⱼ = 0` whenever `Re eⱼ ≤ 0`. (Take the minimal such `Re eⱼ = a`;
`e^{a u} ψ` is integrable, and up to integrable terms it is a trigonometric polynomial, [P0a.4.29].)
With `t = e^{−u}` this is: `t^{D−1} φ(t)` integrable at `0⁺` kills every term `t^{d}` of `φ` with
`Re d ≤ −D`. -/
theorem coeff_eq_zero_of_integrableOn_expPoly {ι : Type*} (s : Finset ι) (c e : ι → ℂ)
    (he : Set.InjOn e s) {u₀ κ C : ℝ} (hκ : 0 < κ) {ψ : ℝ → ℂ} (hψ : IntegrableOn ψ (Ioi u₀))
    (hR : ∀ u ∈ Ioi u₀, ‖ψ u - ∑ j ∈ s, c j * exp (-(e j * u))‖ ≤ C * Real.exp (-κ * u)) :
    ∀ j ∈ s, (e j).re ≤ 0 → c j = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨j₁, hj₁, hre₁, hc₁⟩ := hcon
  set S' := s.filter fun j => c j ≠ 0 ∧ (e j).re ≤ 0 with hS'def
  have hS' : S'.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁, hc₁, hre₁⟩⟩
  obtain ⟨j₀, hj₀, hmin⟩ := S'.exists_min_image (fun j => (e j).re) hS'
  obtain ⟨hj₀s, hcj₀, ha⟩ : j₀ ∈ s ∧ c j₀ ≠ 0 ∧ (e j₀).re ≤ 0 := Finset.mem_filter.mp hj₀
  set a : ℝ := (e j₀).re with hadef
  have hlow : ∀ j ∈ s, (e j).re < a → c j = 0 := by
    intro j hj hlt
    by_contra hc
    have := hmin j (Finset.mem_filter.mpr ⟨hj, hc, by linarith⟩)
    linarith
  set s₀ := s.filter fun j => (e j).re = a with hs₀
  set s₁ := (s.filter fun j => ¬ (e j).re = a).filter fun j => a < (e j).re with hs₁
  set g : ι → ℝ → ℂ := fun j u => c j * exp (-((e j - a) * u)) with hgdef
  set T : ℝ → ℂ := fun u => ∑ j ∈ s₀, c j * exp (((-(e j).im * u : ℝ) : ℂ) * I) with hTdef
  set G : ℝ → ℂ := fun u => (Real.exp (a * u) : ℂ) * (ψ u - ∑ j ∈ s, c j * exp (-(e j * u)))
    with hGdef
  clear_value G T g s₁ s₀
  have hcontE : Continuous fun u : ℝ => (Real.exp (a * u) : ℂ) := by fun_prop
  have hmeasψ := hψ.aestronglyMeasurable
  -- `e^{a u} ψ` is integrable on `(u₀, ∞)`
  have hmul : IntegrableOn (fun u => (Real.exp (a * u) : ℂ) * ψ u) (Ioi u₀) := by
    refine Integrable.bdd_mul (c := Real.exp (a * u₀)) hψ hcontE.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_lt hu) ha)
  -- the remainder term is integrable
  have hG : IntegrableOn G (Ioi u₀) := by
    have hb : 0 < κ - a := by linarith
    rw [hGdef]
    refine ((exp_neg_integrableOn_Ioi u₀ hb).const_mul C).mono' ?_ ?_
    · refine hcontE.aestronglyMeasurable.mul (hmeasψ.sub ?_)
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      simp only [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (a * u) * ‖ψ u - ∑ j ∈ s, c j * exp (-(e j * u))‖
          ≤ Real.exp (a * u) * (C * Real.exp (-κ * u)) :=
            mul_le_mul_of_nonneg_left (hR u hu) (Real.exp_pos _).le
        _ = C * Real.exp (-(κ - a) * u) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
  -- the decaying terms are integrable
  have hg₁ : IntegrableOn (fun u => ∑ j ∈ s₁, g j u) (Ioi u₀) := by
    refine integrable_finsetSum _ fun j hj => ?_
    rw [hs₁] at hj
    have hj' : a < (e j).re := (Finset.mem_filter.mp hj).2
    rw [hgdef]
    refine ((exp_neg_integrableOn_Ioi u₀ (sub_pos.mpr hj')).const_mul ‖c j‖).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => ?_)
    simp only [norm_mul, Complex.norm_exp]
    refine le_of_eq (congrArg _ (congrArg Real.exp ?_))
    simp [Complex.mul_re]; ring
  -- the pointwise decomposition `e^{a u} ψ = T + ∑_{s₁} g + G`
  have hdec : ∀ u : ℝ, T u = (Real.exp (a * u) : ℂ) * ψ u - (∑ j ∈ s₁, g j u) - G u := by
    intro u
    have hsum : (Real.exp (a * u) : ℂ) * ∑ j ∈ s, c j * exp (-(e j * u)) =
        ∑ j ∈ s, g j u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hgdef]
      rw [mul_left_comm, ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have hsplit : ∑ j ∈ s, g j u = T u + ∑ j ∈ s₁, g j u := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => (e j).re = a),
        ← Finset.sum_filter_add_sum_filter_not (s.filter fun j => ¬ (e j).re = a)
          (fun j => a < (e j).re)]
      have h0 : ∑ j ∈ (s.filter fun j => ¬ (e j).re = a).filter (fun j => ¬ a < (e j).re),
          g j u = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        obtain ⟨hjs, hne⟩ := Finset.mem_filter.mp hj1
        simp only [hgdef, hlow j hjs (lt_of_le_of_ne (not_lt.mp hj2) hne), zero_mul]
      rw [h0, add_zero, hs₁, hTdef]
      congr 1
      rw [hs₀]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hre : (e j).re = a := (Finset.mem_filter.mp hj).2
      simp only [hgdef]
      congr 2
      apply Complex.ext <;> simp [hre]
    rw [hGdef]
    dsimp only
    rw [mul_sub, hsum, hsplit]
    ring
  have hT : IntegrableOn T (Ioi u₀) := by
    have := (hmul.sub hg₁).sub hG
    refine this.congr_fun (fun u _ => (hdec u).symm) measurableSet_Ioi
  have hinj : Set.InjOn (fun j => -(e j).im) s₀ := by
    intro i hi j hj hij
    rw [hs₀, Finset.coe_filter] at hi hj
    have hi' := hi
    have hj' := hj
    refine he hi'.1 hj'.1 (Complex.ext (hi'.2.trans hj'.2.symm) ?_)
    simpa using hij
  rw [hTdef] at hT
  exact hcj₀ (coeff_eq_zero_of_integrableOn_trigPoly s₀ c (fun j => -(e j).im) hinj hT j₀
    (hs₀ ▸ Finset.mem_filter.mpr ⟨hj₀s, rfl⟩))

open scoped ENNReal in
/-- **[P0a.4.31] Polar coordinates for non-radial functions (rung 10.1).** For an add-Haar measure
`μ` on a nontrivial finite-dimensional normed space `E` (any norm) and measurable `G ≥ 0`,
`∫⁻ G dμ = ∫_{S} ∫₀^∞ t^{dim E − 1} G(t ω) dt dσ(ω)` with `σ = μ.toSphere` (Mathlib's
`measurePreserving_homeomorphUnitSphereProd` and Tonelli). -/
theorem lintegral_eq_lintegral_toSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G y ∂μ = ∫⁻ ω : Metric.sphere (0 : E) 1, (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * G (t • (ω : E))) ∂μ.toSphere := by
  have h0 : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hcomp := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun p => G ((homeomorphUnitSphereProd E).symm p : E))
  simp only [Homeomorph.symm_apply_apply] at hcomp
  have hsymm : Continuous fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      ((homeomorphUnitSphereProd E).symm p : E) :=
    continuous_subtype_val.comp (homeomorphUnitSphereProd E).symm.continuous
  have hae : AEMeasurable (fun p => G ((homeomorphUnitSphereProd E).symm p : E))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
    (hG.comp hsymm.measurable).aemeasurable
  conv_lhs => rw [← restrict_compl_singleton (μ := μ) (0 : E)]
  rw [← lintegral_subtype_comap h0, hcomp, lintegral_prod _ hae]
  refine lintegral_congr fun ω => ?_
  have hm : Measurable fun t : Ioi (0 : ℝ) => G ((homeomorphUnitSphereProd E).symm (ω, t) : E) :=
    hG.comp (hsymm.comp (continuous_const.prodMk continuous_id)).measurable
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    (measurable_subtype_coe.pow_const _).ennreal_ofReal hm]
  simp only [Pi.mul_apply, homeomorphUnitSphereProd_symm_apply_coe]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun t => ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * G (t • (ω : E)))

end DR

end DISFact
