import DISFact.Assembly.OrderOneWardH3

/-! # Loop integrals of the order-one Ward step

The cut map `κ⁺ ↦ K⁻` as a measure-preserving map, the common three-leg integral of the DIS and the
Wilson side, and the existence of its `η → 0⁺` limit. Used for [P4.h8.m15]. -/

namespace DISFact

namespace OrderOne

open MeasureTheory Filter Topology Set ENNReal

/-- **[P4.h8.w.d12]** Slope of the cut map at the light-front momentum `κ`. -/
noncomputable def cutSlopeAbs (κ : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |‖κ.2‖ ^ 2 / 2 * (-(κ.1 ^ 2)⁻¹)|

/-- **[P4.h8.w.d13]** Cut map: minus component of the on-shell line of light-front momentum `κ`,
shifted by `c`. -/
noncomputable def cutMinusMap (c : ℝ) (κ : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) := (‖κ.2‖ ^ 2 / 2 * κ.1⁻¹ + c, κ.2)

/-- **[P4.h8.w.h21]** Change of variables `κ⁺ → K⁻` at fixed transverse momentum, for nonnegative
functions ([P4.h7.h12] in this form). -/
theorem lintegral_cutMinus (w c : ℝ) (hw : w ≠ 0) (g : ℝ → ℝ≥0∞) :
    (∫⁻ p : ℝ, ENNReal.ofReal |w * (-(p ^ 2)⁻¹)| * g (w * p⁻¹ + c)) = ∫⁻ m : ℝ, g m := by
  let f (p : ℝ) := w * p⁻¹ + c
  have himage : f '' ({0}ᶜ : Set ℝ) = ({c}ᶜ : Set ℝ) := by
    ext m
    simp only [mem_image, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩ he
      exact mul_ne_zero hw (inv_ne_zero hp) (add_left_injective c (by simpa [f] using he))
    · intro hm
      have hmc : m - c ≠ 0 := sub_ne_zero.mpr hm
      refine ⟨w / (m - c), div_ne_zero hw hmc, ?_⟩
      dsimp [f]
      rw [inv_div]
      field_simp
      ring
  have hjac := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := f) (f' := fun p => w * (-(p ^ 2)⁻¹))
    (measurableSet_singleton (0 : ℝ)).compl
    (fun p hp => (((hasDerivAt_inv (by simpa using hp)).const_mul w).add_const c).hasDerivWithinAt)
    (fun p _ r _ he => inv_injective (mul_left_cancel₀ hw (add_right_cancel he))) g
  have hae (m : ℝ) : ({m}ᶜ : Set ℝ) =ᵐ[(volume : Measure ℝ)] univ := by
    rw [ae_eq_univ, compl_compl, measure_singleton]
  rwa [himage, setLIntegral_congr (hae c), setLIntegral_congr (hae 0),
    setLIntegral_univ, setLIntegral_univ, eq_comm] at hjac

/-- **[P4.h8.w.h22]** The cut map sends the measure weighted with its slope to Lebesgue measure. -/
theorem measurePreserving_cutMinusMap (c : ℝ) :
    MeasurePreserving (cutMinusMap c)
      ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).withDensity
        fun κ => ENNReal.ofReal (cutSlopeAbs κ)) volume := by
  have hm : Measurable (cutMinusMap c) := by unfold cutMinusMap; fun_prop
  have hs : Measurable fun κ => ENNReal.ofReal (cutSlopeAbs κ) := by
    unfold cutSlopeAbs; fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
  rw [lintegral_map hφ hm]
  refine (lintegral_withDensity_eq_lintegral_mul volume hs (hφ.comp hm)).trans ?_
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ ((hs.mul (hφ.comp hm)).aemeasurable),
    lintegral_prod_symm _ hφ.aemeasurable]
  refine lintegral_congr_ae ?_
  have hv : ∀ᵐ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hv] with v hv
  exact lintegral_cutMinus _ c (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))
    two_ne_zero) (fun m => φ (m, v))

/-- **[P4.h8.w.h23]** Rearrangement of the components of the gluon momentum. -/
theorem measurePreserving_rearrange {X E : Type*} [MeasureSpace X] [MeasureSpace E]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure E)] :
    MeasurePreserving (fun q : (X × (ℝ × E)) × ℝ => (((q.1.1, (q.2, q.1.2.2)), q.1.2.1) :
      (X × (ℝ × E)) × ℝ)) volume volume := by
  have a1 : MeasurePreserving (fun q : (X × (ℝ × E)) × ℝ => (q.1.1, (q.1.2, q.2))) volume volume :=
    measurePreserving_prodAssoc (volume : Measure X) (volume : Measure (ℝ × E))
      (volume : Measure ℝ)
  have a2 : MeasurePreserving (fun q : X × ((ℝ × E) × ℝ) => ((q.1, q.2.1), q.2.2))
      volume volume :=
    (measurePreserving_prodAssoc (volume : Measure X) (volume : Measure (ℝ × E))
      (volume : Measure ℝ)).symm
  have s1 : MeasurePreserving (fun q : (ℝ × E) × ℝ => (q.1.1, (q.1.2, q.2))) volume volume :=
    measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) (volume : Measure ℝ)
  have s2 : MeasurePreserving (fun q : ℝ × (E × ℝ) => (q.1, (q.2.2, q.2.1))) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure ℝ)))
  have s3 : MeasurePreserving (fun q : ℝ × (ℝ × E) => (q.2, q.1)) volume volume :=
    Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × E)))
  have s : MeasurePreserving (fun q : X × ((ℝ × E) × ℝ) => (q.1, ((q.2.2, q.2.1.2), q.2.1.1)))
      volume volume :=
    (MeasurePreserving.id (volume : Measure X)).prod (s3.comp (s2.comp s1))
  exact a2.comp (s.comp a1)

/-- **[P4.h8.w.h23a]** Exchange of the two middle factors of a product of four. -/
theorem measurePreserving_prodComm4 {X Y Z W : Type*} [MeasureSpace X] [MeasureSpace Y]
    [MeasureSpace Z] [MeasureSpace W] [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    [SFinite (volume : Measure Z)] [SFinite (volume : Measure W)] :
    MeasurePreserving (fun q : (X × Y) × (Z × W) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      volume volume := by
  have a1 : MeasurePreserving (fun q : (X × Y) × (Z × W) => (q.1.1, (q.1.2, q.2))) volume volume :=
    measurePreserving_prodAssoc (volume : Measure X) (volume : Measure Y) (volume : Measure (Z × W))
  have b1 : MeasurePreserving (fun q : Y × (Z × W) => ((q.1, q.2.1), q.2.2)) volume volume :=
    (measurePreserving_prodAssoc (volume : Measure Y) (volume : Measure Z)
      (volume : Measure W)).symm
  have b2 : MeasurePreserving (fun q : (Y × Z) × W => ((q.1.2, q.1.1), q.2)) volume volume :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Y)) (ν := (volume : Measure Z))).prod
      (MeasurePreserving.id (volume : Measure W))
  have b3 : MeasurePreserving (fun q : (Z × Y) × W => (q.1.1, (q.1.2, q.2))) volume volume :=
    measurePreserving_prodAssoc (volume : Measure Z) (volume : Measure Y) (volume : Measure W)
  have a2 : MeasurePreserving (fun q : X × (Y × (Z × W)) => (q.1, (q.2.2.1, (q.2.1, q.2.2.2))))
      volume volume :=
    (MeasurePreserving.id (volume : Measure X)).prod (b3.comp (b2.comp b1))
  have a3 : MeasurePreserving (fun q : X × (Z × (Y × W)) => ((q.1, q.2.1), q.2.2)) volume volume :=
    (measurePreserving_prodAssoc (volume : Measure X) (volume : Measure Z)
      (volume : Measure (Y × W))).symm
  exact a3.comp (a2.comp a1)

/-- **[P4.h8.w.h24] DIS side of the loop integral.** The cut weight and the change of variables
`κ⁺ → K⁻` turn the integral over the light-front variables and the free minus component into the
integral over the slice variables. No integrability in `κ` is needed: the cut map preserves the
weighted measure ([P4.h8.w.h22]). -/
theorem integral_cut_slice (c : ℝ) {F : WardVar × ℝ → ℂ} (hF : Integrable F) :
    ∫ p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2)), ∫ y : ℝ,
        (cutSlopeAbs p.1 : ℂ) * F ((cutMinusMap c p.1, (y, p.2.2)), p.2.1) = ∫ q, F q := by
  have hr := measurePreserving_rearrange (X := ℝ × EuclideanSpace ℝ (Fin 2))
    (E := EuclideanSpace ℝ (Fin 2))
  have hFr : Integrable (fun q : WardVar × ℝ => F ((q.1.1, (q.2, q.1.2.2)), q.1.2.1)) :=
    hr.integrable_comp_of_integrable hF
  let J : WardVar → ℂ := fun p => ∫ y : ℝ, F ((p.1, (y, p.2.2)), p.2.1)
  have hJ : AEStronglyMeasurable J volume := hFr.1.integral_prod_right'
  have hs : Measurable fun κ => ENNReal.ofReal (cutSlopeAbs κ) := by
    unfold cutSlopeAbs; fun_prop
  have hmp := (measurePreserving_cutMinusMap c).prod
    (MeasurePreserving.id (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))))
  have h1 : ∫ p, J p = ∫ p : WardVar, (cutSlopeAbs p.1 : ℂ) * J (cutMinusMap c p.1, p.2) := by
    have e1 := integral_map (μ := (((volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).withDensity
        fun κ => ENNReal.ofReal (cutSlopeAbs κ)).prod
        (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))))) hmp.measurable.aemeasurable
      (f := J) (by rw [hmp.map_eq]; exact hJ)
    rw [hmp.map_eq] at e1
    refine e1.trans ?_
    rw [prod_withDensity_left hs]
    refine (integral_withDensity_eq_integral_toReal_smul
      (f := fun z : WardVar => ENNReal.ofReal (cutSlopeAbs z.1)) (hs.comp measurable_fst)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _).trans ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Complex.real_smul, ENNReal.toReal_ofReal (abs_nonneg _), cutSlopeAbs]
    rfl
  calc _ = ∫ p : WardVar, (cutSlopeAbs p.1 : ℂ) * J (cutMinusMap c p.1, p.2) :=
        integral_congr_ae (ae_of_all _ fun p => integral_const_mul _ _)
    _ = ∫ p, J p := h1.symm
    _ = ∫ q : WardVar × ℝ, F ((q.1.1, (q.2, q.1.2.2)), q.1.2.1) := (integral_prod _ hFr).symm
    _ = ∫ q, F q := by
        have := integral_map (μ := (volume : Measure (WardVar × ℝ))) hr.measurable.aemeasurable
          (f := F) (by rw [hr.map_eq]; exact hF.1)
        rw [hr.map_eq] at this
        exact this.symm

/-- **[P4.h8.w.h25] Wilson side of the loop integral**: pinned plus component of the total momentum,
both minus components free. -/
theorem integral_pinned_slice (A : ℝ) (G : ℝ → WardVar × ℝ → ℂ) (hF : Integrable (G A)) :
    ∫ p : (ℝ × EuclideanSpace ℝ (Fin 2)) × (ℝ × EuclideanSpace ℝ (Fin 2)), (∫ x : Fin 2 → ℝ,
        G p.1.1 (((x 0, p.1.2), (x 1, p.2.2)), p.2.1))
          ∂(((Measure.dirac A).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
            (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2)))) = ∫ q, G A q := by
  let E := EuclideanSpace ℝ (Fin 2)
  have h2 : ∀ p : (ℝ × E) × (ℝ × E), ∫ x : Fin 2 → ℝ, G p.1.1 (((x 0, p.1.2), (x 1, p.2.2)), p.2.1) =
      ∫ x : ℝ × ℝ, G p.1.1 (((x.1, p.1.2), (x.2, p.2.2)), p.2.1) := fun p =>
    (volume_preserving_finTwoArrow ℝ).integral_comp'
      (g := fun x : ℝ × ℝ => G p.1.1 (((x.1, p.1.2), (x.2, p.2.2)), p.2.1))
  simp only [h2]
  have hd : ((Measure.dirac A).prod (volume : Measure E)).prod (volume : Measure (ℝ × E)) =
      Measure.map (fun q : E × (ℝ × E) => ((A, q.1), q.2)) volume := by
    have h := Measure.map_prod_map (volume : Measure E) (volume : Measure (ℝ × E))
      (measurable_prodMk_left (x := A)) measurable_id
    rw [Measure.map_id] at h
    rw [Measure.dirac_prod]
    exact h
  -- rearrangement `((v, (s, z)), (m, y)) ↦ (((m, v), (y, z)), s)`
  have r1 : MeasurePreserving (fun q : (E × (ℝ × E)) × (ℝ × ℝ) =>
      ((((q.2.1, q.1.1), (q.2.2, q.1.2.2)), q.1.2.1) : WardVar × ℝ)) volume volume := by
    have b1 : MeasurePreserving (fun q : (E × (ℝ × E)) × (ℝ × ℝ) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2))) volume volume := by
      exact measurePreserving_prodComm4
    have b2 : MeasurePreserving (fun q : (E × ℝ) × ((ℝ × E) × ℝ) =>
        (((q.1.2, q.1.1), q.2.1), q.2.2)) volume volume := by
      have c1 : MeasurePreserving (fun q : (E × ℝ) × ((ℝ × E) × ℝ) => ((q.1.2, q.1.1), q.2))
          volume volume :=
        (Measure.measurePreserving_swap (μ := (volume : Measure E))
          (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure ((ℝ × E) × ℝ)))
      have c2 : MeasurePreserving (fun q : (ℝ × E) × ((ℝ × E) × ℝ) => ((q.1, q.2.1), q.2.2))
          volume volume :=
        (measurePreserving_prodAssoc (volume : Measure (ℝ × E)) (volume : Measure (ℝ × E))
          (volume : Measure ℝ)).symm
      exact c2.comp c1
    exact (measurePreserving_rearrange (X := ℝ × E) (E := E)).comp (b2.comp b1)
  have hFr : Integrable (fun q : (E × (ℝ × E)) × (ℝ × ℝ) =>
      G A (((q.2.1, q.1.1), (q.2.2, q.1.2.2)), q.1.2.1)) :=
    r1.integrable_comp_of_integrable hF
  have hemb : MeasurableEmbedding (fun q : E × (ℝ × E) => ((A, q.1), q.2)) := by
    have e1 : MeasurableEmbedding (fun v : E => (A, v)) := measurableEmbedding_prodMk_left A
    exact e1.prodMap MeasurableEmbedding.id
  rw [hd, hemb.integral_map]
  refine (integral_prod _ hFr).symm.trans ?_
  have := integral_map (μ := (volume : Measure ((E × (ℝ × E)) × (ℝ × ℝ)))) r1.measurable.aemeasurable
    (f := G A) (by rw [r1.map_eq]; exact hF.1)
  rw [r1.map_eq] at this
  exact this.symm

/-! ### The common pole integral -/

/-- **[P4.h8.w.d14]** Pole of the struck line and of the Wilson line in the gluon plus momentum:
`1/(s − iη)` for an emission left of the cut, `1/(s + iη)` right of it. -/
noncomputable def wardKernel (left : Bool) (η s : ℝ) : ℂ :=
  ((s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I)⁻¹

/-- **[P4.h8.w.h26]** The pole times an integrable function is integrable at `η > 0`. -/
theorem integrable_mul_wardKernel {F : WardVar × ℝ → ℂ} (hF : Integrable F) (left : Bool) {η : ℝ}
    (hη : 0 < η) : Integrable (fun q : WardVar × ℝ => wardKernel left η q.2 * F q) := by
  have him : ∀ s : ℝ, ((s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I).im =
      -(Chain.i0Sign left * η) := fun s => by simp
  have habs : |-(Chain.i0Sign left * η)| = η := by
    cases left <;> simp [Chain.i0Sign, abs_of_pos hη]
  have hle : ∀ s : ℝ, η ≤ ‖(s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I‖ := fun s => by
    have := Complex.abs_im_le_norm ((s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I)
    rwa [him, habs] at this
  have hne : ∀ s : ℝ, (s : ℂ) - ((Chain.i0Sign left * η : ℝ) : ℂ) * Complex.I ≠ 0 := fun s =>
    norm_pos_iff.1 (hη.trans_le (hle s))
  have hc : Continuous fun q : WardVar × ℝ => wardKernel left η q.2 := by
    unfold wardKernel
    exact Continuous.inv₀ (by fun_prop) fun q => hne q.2
  refine hF.bdd_mul (c := η⁻¹) hc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [wardKernel, norm_inv]
  exact inv_anti₀ hη (hle q.2)

/-- **[P4.h8.w.h27]** The common pole integral has a limit at `η → 0⁺` ([P4.h8.w17], and its
reflection for an emission right of the cut). -/
theorem exists_tendsto_wardKernel {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {F : WardVar → ℝ → ℂ}
    (hF : PoleRegular a α F) (left : Bool) :
    ∃ l : ℂ, Tendsto (fun η : ℝ => ∫ q : WardVar × ℝ, wardKernel left η q.2 * F q.1 q.2)
      (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨h1, h2, C, hC, hC'⟩ := hF
  have hprod : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      ∫ q : WardVar × ℝ, wardKernel left η q.2 * F q.1 q.2 =
        ∫ y : WardVar, ∫ s : ℝ, wardKernel left η s * F y s := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact integral_prod _ (integrable_mul_wardKernel h1 left hη)
  cases left
  · let F' : WardVar → ℝ → ℂ := fun y s => F y (-s)
    have hmp : MeasurePreserving (fun q : WardVar × ℝ => (q.1, -q.2)) volume volume :=
      (MeasurePreserving.id (volume : Measure WardVar)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hF1 : Integrable (Function.uncurry F') := hmp.integrable_comp_of_integrable h1
    have ht := tendsto_integral_wilsonPole_param (F := F') (μ := (volume : Measure WardVar)) hF1
      (by simpa [F'] using h2) hC ha hα (fun y t ht => by
        have := hC' y (-t) (by rwa [abs_neg])
        simpa [F', abs_neg] using this)
    refine ⟨_, (ht.neg).congr' ?_⟩
    filter_upwards [hprod] with η hη
    rw [hη, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [← integral_neg_eq_self (fun s : ℝ => wardKernel false η s * F y s), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [wardKernel, F', Chain.i0Sign, Bool.false_eq_true, ite_false]
    rw [div_eq_mul_inv, mul_comm, ← neg_mul, ← inv_neg]
    congr 2
    push_cast
    ring
  · have ht := tendsto_integral_wilsonPole_param (F := F) (μ := (volume : Measure WardVar)) h1 h2
      hC ha hα hC'
    refine ⟨_, ht.congr' ?_⟩
    filter_upwards [hprod] with η hη
    rw [hη]
    refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun s => ?_))
    simp only [wardKernel, Chain.i0Sign, ite_true, one_mul]
    rw [div_eq_mul_inv, mul_comm]

/-- **[P4.h8.w.h28]** The common pole integral at a rescaled regulator, with a constant factor taken
out of the limit: the limit does not depend on the positive scale of `η` ([P4.h8.h15]). -/
theorem limUnder_wardKernel {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {F : WardVar → ℝ → ℂ}
    (hF : PoleRegular a α F) (left : Bool) (c : ℂ) {r : ℝ} (hr : 0 < r) {V : ℝ → ℂ}
    (hV : ∀ η : ℝ, 0 < η →
      V η = c * ∫ q : WardVar × ℝ, wardKernel left (η / r) q.2 * F q.1 q.2) :
    limUnder (𝓝[>] (0 : ℝ)) V = c * limUnder (𝓝[>] (0 : ℝ))
      fun η : ℝ => ∫ q : WardVar × ℝ, wardKernel left η q.2 * F q.1 q.2 := by
  obtain ⟨l, hl⟩ := exists_tendsto_wardKernel ha hα hF left
  have hs : Tendsto (fun η : ℝ => η / r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ => η / r) (𝓝 0) (𝓝 (0 / r)) := tendsto_id.div_const r
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact div_pos hη hr
  have h2 : Tendsto V (𝓝[>] 0) (𝓝 (c * l)) := by
    refine ((hl.comp hs).const_mul c).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hV η hη).symm
  rw [h2.limUnder_eq, hl.limUnder_eq]

end OrderOne

end DISFact
