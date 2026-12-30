import DISFact.Assembly.NonVacuityLadderBoundPt

/-!
# [P5.V.1.L10.6] The exact cut and the region terms as integrals over the same variables

`exact_split`: the exact cut is `α E₁ + β E₂` with real integrals over `(k⁻, k_T, X, y, θ)`. `exact_metric`: `E₁` after the angular
integrals. `region_metric`: the logarithmic region term over the same variables `(k⁻, k_T, X)`.
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory NonVacuityPdf

/-- **[P5.V.1.L10.6.d1]** The measure of `(k⁻, k_T)` and `X > 0`. -/
noncomputable def ladMu1 : Measure (LF.Momentum × ℝ) := (volume : Measure LF.Momentum).prod (volume.restrict (Ioi (0 : ℝ)))

/-- **[P5.V.1.L10.6.d1a]** It is s-finite. -/
instance sFinite_ladMu1 : SFinite ladMu1 := by unfold ladMu1; infer_instance

/-- **[P5.V.1.L10.6.d2]** The integrand of the metric mode. -/
noncomputable def lF1 (x q : ℝ) (t : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℝ :=
  gk (x + t.2.1) * bW t.1 * (q ^ 2 * t.2.1 / 2 * ((1 - t.2.2.1) * (lT x q t.2.1 t.1.1 ‖t.1.2‖ t.2.2 ^ 2)⁻¹))

/-- **[P5.V.1.L10.6.d3]** The integrand of the momentum mode. -/
noncomputable def lF2 (x q : ℝ) (t : LF.Momentum × (ℝ × (ℝ × ℝ))) : ℝ :=
  gk (x + t.2.1) * bW t.1 * (lkN2 1 (1 / 2) x q ((1 - t.2.2.1) * t.2.1) (lCm q t.2.1 t.1.1 ‖t.1.2‖ t.2.2) /
    (4 * lT x q t.2.1 t.1.1 ‖t.1.2‖ t.2.2 ^ 2))

/-- **[P5.V.1.L10.6.a1]** Almost every transverse momentum is not `0`. -/
theorem ae_kT : ∀ᵐ z : LF.Momentum, 0 < ‖z.2‖ := by
  have h : ∀ᵐ k : EuclideanSpace ℝ (Fin 2), 0 < ‖k‖ := by
    have h0 : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∈ ae volume := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [h0] with k hk
    exact norm_pos_iff.2 hk
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- **[P5.V.1.L10.6.a2]** The ranges of the new variables. -/
theorem ladNu_ae : ∀ᵐ t ∂ladNu, 0 < ‖t.1.2‖ ∧ 0 < t.2.1 ∧ t.2.2.1 ∈ Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᵐ t ∂ladNu, 0 < ‖t.1.2‖ := Measure.quasiMeasurePreserving_fst.ae ae_kT
  have h2 : ∀ᵐ t ∂ladNu, 0 < t.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  have h3 : ∀ᵐ t ∂ladNu, t.2.2.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)))
  filter_upwards [h1, h2, h3] with t a b c using ⟨a, b, c⟩

/-- **[P5.V.1.L10.6.a3]** The witness density in terms of the profiles. -/
theorem edgeDens_weight (nf : ℕ) (f : Fin nf) (p u : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    edgeDens nf f p u k = ((gk p * bW (u, k) : ℝ) : ℂ) := by
  rw [edgeDens_eq]
  unfold gk bW
  push_cast
  ring

/-- **[P5.V.1.L10.6.a4]** The integrand of the exact cut in the new variables. -/
theorem ladH_phi (nf : ℕ) (f : Fin nf) (α β : ℂ) {x q : ℝ} (hx : 0 < x) {t : LF.Momentum × (ℝ × (ℝ × ℝ))} (ht : t ∈ ladSet q)
    (hm : 0 < ‖t.1.2‖) (hX : 0 < t.2.1) :
    ladH (edgeDens nf f) α β 1 (1 / 2) x q 0 (ladPhi x q t).1 (ladPhi x q t).2.1 (ladPhi x q t).2.2.1 (ladPhi x q t).2.2.2 =
      α * (lF1 x q t : ℂ) + β * (lF2 x q t : ℂ) := by
  obtain ⟨⟨u, k⟩, X, y, θ⟩ := t
  have ht' : ‖k‖ ^ 2 < 2 * X * (u + q) := ht
  simp only at hm hX
  have hs : 0 ≤ 2 * X * (u + q) - ‖k‖ ^ 2 := by linarith
  simp only [ladPhi, ladH, add_sub_cancel_left]
  have e1 : (Real.sqrt (2 * X * (u + q) - ‖k‖ ^ 2) * Real.cos θ) ^ 2 + (Real.sqrt (2 * X * (u + q) - ‖k‖ ^ 2) * Real.sin θ) ^ 2 =
      2 * X * (u + q) - ‖k‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hs, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have e2 : (2 * X * (u + q) - ‖k‖ ^ 2 + ‖k‖ ^ 2) / (2 * X) - q = u := by field_simp; ring
  rw [e1, e2, edgeDens_weight]
  have h := lker_eq α β x q X y (lT x q X u ‖k‖ (y, θ)) (lCm q X u ‖k‖ (y, θ)) (lT_eq hx hX hm ht' (y, θ))
  have e3 : lcm' X ‖k‖ y (2 * X * (u + q) - ‖k‖ ^ 2) (Real.sqrt (2 * X * (u + q) - ‖k‖ ^ 2) * Real.cos θ) =
      lCm q X u ‖k‖ (y, θ) := rfl
  rw [e3, h]
  simp only [lF1, lF2]
  push_cast
  ring

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.L10.6.a] The exact cut as two real integrals** in the new variables. -/
theorem exact_split (nf : ℕ) (f : Fin nf) {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    IntegrableOn (lF1 x q) (ladSet q) ladNu ∧ IntegrableOn (lF2 x q) (ladSet q) ladNu ∧
      ∀ α β : ℂ, ∫ v, ladF (edgeDens nf f) α β 1 (1 / 2) x q 0 0 v ∂ladMu =
        α * ((∫ t in ladSet q, lF1 x q t ∂ladNu : ℝ) : ℂ) + β * ((∫ t in ladSet q, lF2 x q t ∂ladNu : ℝ) : ℂ) := by
  have hG := struckDens_edge nf f
  have hF : ∀ α β : ℂ, ladF (edgeDens nf f) α β 1 (1 / 2) x q 0 0 = fun v => (if 0 < v.1.1 - x then (((v.1.1 - x)⁻¹ : ℝ) : ℂ) else 0) *
      ladH (edgeDens nf f) α β 1 (1 / 2) x q 0 v.1 v.2.1 v.2.2.1 v.2.2.2 := fun α β => by
    funext v
    simp only [ladF, neg_zero, mul_zero, cpow_zero, one_mul]
  have hae : ∀ α β : ℂ, (fun t => ladH (edgeDens nf f) α β 1 (1 / 2) x q 0 (ladPhi x q t).1 (ladPhi x q t).2.1 (ladPhi x q t).2.2.1
      (ladPhi x q t).2.2.2) =ᵐ[ladNu.restrict (ladSet q)] fun t => α * (lF1 x q t : ℂ) + β * (lF2 x q t : ℂ) := fun α β => by
    filter_upwards [ae_restrict_of_ae ladNu_ae, ae_restrict_mem (measurableSet_ladSet q)] with t h1 h2
    exact ladH_phi nf f α β hx h2 h1.1 h1.2.1
  have hI : ∀ α β : ℂ, IntegrableOn (fun t => α * (lF1 x q t : ℂ) + β * (lF2 x q t : ℂ)) (ladSet q) ladNu := fun α β => by
    obtain ⟨B, hB, hb⟩ := ladF_dom hG (by norm_num) hx hq α β 1 (1 / 2)
    have h1 : Integrable (ladF (edgeDens nf f) α β 1 (1 / 2) x q 0 0) ladMu :=
      hB.mono' (measurable_ladF hG 0 0).aestronglyMeasurable (hb.mono fun q h => h 0 0 (by simp))
    rw [hF] at h1
    exact ((integral_ladPhi x q (measurable_ladH hG 0)).2 h1).congr (hae α β)
  have i1 : IntegrableOn (lF1 x q) (ladSet q) ladNu := by
    have h := (hI 1 0).re
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp
  have i2 : IntegrableOn (lF2 x q) (ladSet q) ladNu := by
    have h := (hI 0 1).re
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp
  refine ⟨i1, i2, fun α β => ?_⟩
  have j1 : Integrable (fun t => α * ((lF1 x q t : ℝ) : ℂ)) (ladNu.restrict (ladSet q)) := i1.ofReal.const_mul α
  have j2 : Integrable (fun t => β * ((lF2 x q t : ℝ) : ℂ)) (ladNu.restrict (ladSet q)) := i2.ofReal.const_mul β
  rw [hF, (integral_ladPhi x q (measurable_ladH hG 0)).1, integral_congr_ae (hae α β),
    integral_add j1 j2, integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

/-- **[P5.V.1.L10.6.b1]** The weight vanishes for `k⁻ ≥ 0`. -/
theorem bW_zero {z : LF.Momentum} (hz : 0 ≤ z.1) : bW z = 0 := by
  unfold bW; rw [edgeProf_props.2.2.1 _ hz, mul_zero]

set_option maxHeartbeats 800000 in
/-- **[P5.V.1.L10.6.b] The metric mode after the angular integrals.** -/
theorem exact_metric (nf : ℕ) (f : Fin nf) {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    Integrable (fun w : LF.Momentum × ℝ => gk (x + w.2) * bW w.1 *
        (if ‖w.1.2‖ ^ 2 < 2 * w.2 * (w.1.1 + q) then lK x q w.2 w.1.1 ‖w.1.2‖ else 0)) ladMu1 ∧
      2 / Real.pi * ∫ t in ladSet q, lF1 x q t ∂ladNu = ∫ w, gk (x + w.2) * bW w.1 *
        (if ‖w.1.2‖ ^ 2 < 2 * w.2 * (w.1.1 + q) then lK x q w.2 w.1.1 ‖w.1.2‖ else 0) ∂ladMu1 := by
  obtain ⟨i1, -, -⟩ := exact_split nf f hx hq
  set A : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) Real.pi)) with hA
  have hA' : A = volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) Real.pi) := by
    rw [hA, Measure.volume_eq_prod, Measure.prod_restrict]
  have hmp : MeasurePreserving (MeasurableEquiv.prodAssoc : (LF.Momentum × ℝ) × (ℝ × ℝ) ≃ᵐ _) (ladMu1.prod A) ladNu :=
    measurePreserving_prodAssoc _ _ _
  rw [← integrable_indicator_iff (measurableSet_ladSet q)] at i1
  have j1 : Integrable (fun s : (LF.Momentum × ℝ) × (ℝ × ℝ) => (ladSet q).indicator (lF1 x q) (s.1.1, (s.1.2, s.2))) (ladMu1.prod A) :=
    (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 i1
  have e1 : ∫ t in ladSet q, lF1 x q t ∂ladNu =
      ∫ s : (LF.Momentum × ℝ) × (ℝ × ℝ), (ladSet q).indicator (lF1 x q) (s.1.1, (s.1.2, s.2)) ∂(ladMu1.prod A) := by
    rw [← integral_indicator (measurableSet_ladSet q)]
    exact (hmp.integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding _).symm
  have ae1 : ∀ᵐ w ∂ladMu1, 0 < ‖w.1.2‖ ∧ 0 < w.2 := by
    have h1 : ∀ᵐ w ∂ladMu1, 0 < ‖w.1.2‖ := Measure.quasiMeasurePreserving_fst.ae ae_kT
    have h2 : ∀ᵐ w ∂ladMu1, 0 < w.2 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [h1, h2] with w a b using ⟨a, b⟩
  have key : (fun w : LF.Momentum × ℝ => ∫ a, (ladSet q).indicator (lF1 x q) (w.1, (w.2, a)) ∂A) =ᵐ[ladMu1]
      fun w => Real.pi / 2 * (gk (x + w.2) * bW w.1 *
        (if ‖w.1.2‖ ^ 2 < 2 * w.2 * (w.1.1 + q) then lK x q w.2 w.1.1 ‖w.1.2‖ else 0)) := by
    filter_upwards [ae1] with w hw
    obtain ⟨⟨u, k⟩, X⟩ := w
    simp only at hw ⊢
    split_ifs with hs
    · have : ∀ a : ℝ × ℝ, (ladSet q).indicator (lF1 x q) ((u, k), (X, a)) =
          gk (x + X) * bW (u, k) * (q ^ 2 * X / 2 * ((1 - a.1) * (lT x q X u ‖k‖ a ^ 2)⁻¹)) := fun a => by
        rw [indicator_of_mem (by exact hs)]; rfl
      simp only [this]
      rw [integral_const_mul]
      by_cases hu : u < 0
      · rw [hA', lK_integral hx hw.2 hu hw.1 hs]; ring
      · rw [bW_zero (z := (u, k)) (not_lt.1 hu)]; ring
    · have : ∀ a : ℝ × ℝ, (ladSet q).indicator (lF1 x q) ((u, k), (X, a)) = 0 := fun a =>
        indicator_of_notMem (by exact hs) _
      simp only [this, integral_zero, mul_zero]
  constructor
  · have h := (j1.integral_prod_left.congr key).const_mul (2 / Real.pi)
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp only
    field_simp
  · rw [e1, integral_prod _ j1, integral_congr_ae key, integral_const_mul]
    field_simp

/-- **[P5.V.1.L10.6.c1]** The integrand of the region terms is `gk · bW · lH`. -/
theorem ladL_eq {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) (z : LF.Momentum) (X : ℝ) :
    ladL x Q (x + X, z) = (((Ioi (0 : ℝ)).indicator (fun X => gk (x + X) * bW z * lH Q x X z.1 ‖z.2‖) X : ℝ) : ℂ) := by
  have hw : wG z = 6 * bW z := by
    unfold wG bW edgeProf
    rw [show -2 * (|z.1| + ‖z.2‖ ^ 2) = -2 * ‖z.2‖ ^ 2 + -2 * |z.1| by ring, Real.exp_add]; ring
  unfold ladL ladF'
  by_cases hX : 0 < X
  swap
  · have h1 : x + X ∉ Ioo x 1 := fun h => hX (by linarith [h.1])
    rw [indicator_of_notMem h1, indicator_of_notMem h1, indicator_of_notMem (by simpa using hX)]; simp
  rw [indicator_of_mem (mem_Ioi.2 hX)]
  by_cases h1 : x + X < 1
  swap
  · have h2 : x + X ∉ Ioo x 1 := fun h => h1 h.2
    have h3 : gk (x + X) = 0 := by
      unfold gk
      split_ifs with h
      · rw [show x + X = 1 from le_antisymm h.2 (not_lt.1 h1)]; norm_num
      · rfl
    rw [indicator_of_notMem h2, indicator_of_notMem h2, h3]; simp
  have h2 : x + X ∈ Ioo x 1 := ⟨by linarith, h1⟩
  rw [indicator_of_mem h2, indicator_of_mem h2]
  by_cases hu : z.1 < 0
  swap
  · rw [hw, bW_zero (not_lt.1 hu)]; simp
  have hp : 0 < x + X := by linarith
  have he : 0 < lE x X z.1 ‖z.2‖ := by
    unfold lE; nlinarith [sq_nonneg ‖z.2‖, mul_pos hp (neg_pos.2 hu)]
  have hV : wV x (x / (x + X)) z = x / (x + X) * lE x X z.1 ‖z.2‖ := by unfold wV lE; field_simp
  have hz : 1 - x / (x + X) = X / (x + X) := by field_simp; ring
  have hgk : gk (x + X) = 6 * (1 - (x + X)) ^ 2 := by unfold gk; rw [ite_eq_left ⟨hp, h1.le⟩]
  unfold ladS' lH
  rw [hw, hV, hz, hgk, add_sub_cancel_left]
  set e := lE x X z.1 ‖z.2‖
  have hl : Real.log (Q ^ 2 * (x + X) ^ 2 / (x ^ 2 * e)) =
      Real.log (Q ^ 2 * X / x) - Real.log (X / (x + X)) - Real.log (x / (x + X) * e) := by
    rw [← Real.log_div (by positivity) (by positivity), ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hl]
  norm_cast
  field_simp
  ring

/-- **[P5.V.1.L10.6.c] The logarithmic region term** in the variables of the exact cut. -/
theorem region_metric {x Q : ℝ} (hx : 0 < x) (hQ : 0 < Q) :
    ∫ y, ladL x Q y = ((∫ w, gk (x + w.2) * bW w.1 * lH Q x w.2 w.1.1 ‖w.1.2‖ ∂ladMu1 : ℝ) : ℂ) := by
  have hv : (volume : Measure LF.Momentum) = (volume : Measure ℝ).prod volume := rfl
  have i1 : (volume : Measure LF.Momentum).IsAddLeftInvariant := by rw [hv]; infer_instance
  have i2 : (volume : Measure (ℝ × LF.Momentum)).IsAddLeftInvariant := by
    rw [show (volume : Measure (ℝ × LF.Momentum)) = (volume : Measure ℝ).prod volume from rfl]; infer_instance
  have h1 : ∫ y, ladL x Q y = ∫ y : ℝ × LF.Momentum, ladL x Q (x + y.1, y.2) := by
    rw [← integral_add_left_eq_self (μ := (volume : Measure (ℝ × LF.Momentum))) (ladL x Q) (x, 0)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    congr 1
    ext <;> simp
  have h2 : ∫ y : ℝ × LF.Momentum, ladL x Q (x + y.1, y.2) =
      ∫ w : LF.Momentum × ℝ, ladL x Q (x + w.2, w.1) ∂((volume : Measure LF.Momentum).prod volume) := by
    rw [Measure.volume_eq_prod]
    exact (integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure LF.Momentum))
      (fun y : ℝ × LF.Momentum => ladL x Q (x + y.1, y.2))).symm
  have h3 : ladMu1 = ((volume : Measure LF.Momentum).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]; rfl
  rw [h1, h2, h3, ← integral_indicator (MeasurableSet.univ.prod measurableSet_Ioi), ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [ladL_eq hx hQ]
  congr 1
  by_cases h : 0 < w.2 <;> simp [indicator, h]

end DISFact.NonVac
