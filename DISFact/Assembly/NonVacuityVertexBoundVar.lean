import DISFact.Assembly.NonVacuityVertexBoundReal
import DISFact.Assembly.NonVacuityLadderBoundInt

/-!
# [P5.V.1.X9] The metric mode of the real vertex cut in the variables `(k⁻, k_T)` and `K⁺`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory

/-- **[P5.V.1.X9.d20]** The weight in `s = K²`. -/
noncomputable def metS (ε : ℂ) (s : ℝ) : ℂ := if 0 < s then (s : ℂ) ^ (-ε - 1) else 0

/-- **[P5.V.1.X9.d21]** The integral of [P5.V.1.X9.d19] over `y`, with its weight. -/
noncomputable def metY (x q : ℝ) (A ε : ℂ) (K M s : ℝ) : ℂ :=
  ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) * metG x q A ε K M s (1 - 2 * y)

/-- **[P5.V.1.X9.d22]** The integrand in `z = (k⁻, k_T)` and `K = K⁺`, with `K⁻ = k⁻ + q`, `s = 2 K⁺ K⁻ - k_T²`. -/
noncomputable def metI (x q : ℝ) (A ε : ℂ) (z : ℝ × EuclideanSpace ℝ (Fin 2)) (K : ℝ) : ℂ :=
  if 0 < K then (bW z * gk (x + K) : ℝ) * (metS ε (2 * K * (z.1 + q) - ‖z.2‖ ^ 2) * metY x q A ε K (z.1 + q) (2 * K * (z.1 + q) - ‖z.2‖ ^ 2))
    else 0

/-- **[P5.V.1.X9.h16]** Integrability of a partial integral, order `(p, σ)`, `(y, θ)`. -/
theorem integrable_partial {α : Type*} [MeasurableSpace α] {κ : Measure α} {μ ν ρ : Measure ℝ} [SFinite κ] [SFinite μ] [SFinite ν] [SFinite ρ]
    {F : α × (ℝ × (ℝ × ℝ)) → ℂ} (hF : Integrable F (κ.prod (μ.prod (ν.prod ρ)))) :
    Integrable (fun w : α × ℝ => ∫ y, ∫ θ, F (w.1, (y, (w.2, θ))) ∂ρ ∂μ) (κ.prod ν) := by
  -- `(y, (σ, θ)) ↦ (σ, (y, θ))`
  have h1 := measurePreserving_prodAssoc μ ν ρ
  have h2 : MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => (z.1.swap, z.2)) ((ν.prod μ).prod ρ) ((μ.prod ν).prod ρ) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)
  have h3 := (measurePreserving_prodAssoc ν μ ρ).symm
  have h4 : MeasurePreserving (fun z : α × (ℝ × (ℝ × ℝ)) => (z.1, (z.2.2.1, (z.2.1, z.2.2.2)))) (κ.prod (ν.prod (μ.prod ρ)))
      (κ.prod (μ.prod (ν.prod ρ))) := (MeasurePreserving.id κ).prod (h1.comp (h2.comp h3))
  have h5 := (measurePreserving_prodAssoc κ ν (μ.prod ρ))
  have h6 : Integrable (fun z : (α × ℝ) × (ℝ × ℝ) => F (z.1.1, (z.2.1, (z.1.2, z.2.2)))) ((κ.prod ν).prod (μ.prod ρ)) :=
    (h4.comp h5).integrable_comp_of_integrable hF
  refine h6.integral_prod_left.congr (h6.prod_right_ae.mono fun w hw => ?_)
  exact integral_prod _ hw

/-- **[P5.V.1.X9.h18]** The integrand of [P5.V.1.X9.29] in the new variables. -/
theorem metI_eq (nf : ℕ) (f : Fin nf) {x q : ℝ} (A ε : ℂ) (p : LF.Momentum) (σ : ℝ) (hσ : 0 < σ) :
    polX x ε p * polS q ε σ * edgeDens nf f p.1 (polU x q p σ) p.2 * ∫ y in Ioo (0 : ℝ) 1, ((4 * (y * (1 - y)) : ℝ) : ℂ) ^ (-ε) *
      metG x q A ε (p.1 - x) (polU x q p σ + q) (2 * (p.1 - x) * σ) (1 - 2 * y) = metI x q A ε (polU x q p σ, p.2) (p.1 - x) := by
  unfold metI
  by_cases hK : 0 < p.1 - x
  swap
  · unfold polX; rw [ite_eq_right hK, ite_eq_right hK]; simp
  have hs : 2 * (p.1 - x) * (polU x q p σ + q) - ‖p.2‖ ^ 2 = 2 * (p.1 - x) * σ := by unfold polU; field_simp; ring
  rw [ite_eq_left hK, edgeDens_weight, add_sub_cancel]
  dsimp only
  rw [hs]
  by_cases hu : polU x q p σ < 0
  swap
  · have h0 : bW (polU x q p σ, p.2) = 0 := by
      have h := (struckDens_edge nf f).minus (1 / 2) (polU x q p σ) p.2 (not_lt.1 hu)
      rw [edgeDens_weight] at h
      have h1 : gk (1 / 2) ≠ 0 := by unfold gk; norm_num
      exact (mul_eq_zero.1 (ofReal_eq_zero.1 h)).resolve_left h1
    rw [h0]; simp
  have hσq : σ < q := by
    have h1 : polU x q p σ = σ + ‖p.2‖ ^ 2 / (2 * (p.1 - x)) - q := by unfold polU; field_simp
    have h2 : 0 ≤ ‖p.2‖ ^ 2 / (2 * (p.1 - x)) := by positivity
    linarith
  have hS : metS ε (2 * (p.1 - x) * σ) = polX x ε p * polS q ε σ := by
    unfold metS polX polS
    rw [ite_eq_left (by positivity), ite_eq_left hK, indicator_of_mem (show σ ∈ Ioo (0 : ℝ) q from ⟨hσ, hσq⟩), ofReal_mul (2 * (p.1 - x)),
      mul_cpow_ofReal_nonneg (by positivity) hσ.le]
  rw [hS]
  unfold metY
  push_cast
  ring

/-- **[P5.V.1.X9.30] The metric mode of the real cut at `Re ε < 0` in the variables `z = (k⁻, k_T)` and `K⁺`.** -/
theorem real_metric_var (nf : ℕ) (f : Fin nf) {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (Pp Pm : ℝ) (A : ℂ) {ε : ℂ} (hε : ε.re < 0)
    (hε' : |ε.re| < 1 / 8) :
    Integrable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => (4 : ℂ) ^ ε * sinInt ε * metI x q A ε w.1 w.2) ∧
    -((q : ℂ) ^ (-ε) / ε) * sinInt ε * realRes (edgeDens nf f) (realNum Pp Pm x q A 0 ε) x q ε +
        realRest (edgeDens nf f) (realNum Pp Pm x q A 0 ε) x q ε =
      (4 : ℂ) ^ ε * sinInt ε * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), ∫ K : ℝ, metI x q A ε z K := by
  have hG := struckDens_edge nf f
  obtain ⟨i1, -⟩ := real_unsub hG (by norm_num) hx hq (contDiff_realNum (Pp := Pp) (Pm := Pm) (x := x) (qm := q) A 0 ε).continuous hε hε'
  obtain ⟨c, hc⟩ : ∃ c, c = (4 : ℂ) ^ ε * sinInt ε := ⟨_, rfl⟩
  let J : LF.Momentum × ℝ → ℂ := fun w => c * metI x q A ε (polU x q w.1 w.2, w.1.2) (w.1.1 - x)
  have hJ0 : ∀ w : LF.Momentum × ℝ, ¬ 0 < w.2 → J w = 0 := fun w hw => by
    simp only [J]
    unfold metI
    split_ifs with hK
    · have hs : 2 * (w.1.1 - x) * (polU x q w.1 w.2 + q) - ‖w.1.2‖ ^ 2 = 2 * (w.1.1 - x) * w.2 := by unfold polU; field_simp; ring
      have h2 : ¬ 0 < 2 * (w.1.1 - x) * w.2 := fun h => hw ((mul_pos_iff_of_pos_left (by positivity)).1 h)
      dsimp only
      rw [hs, metS, ite_eq_right h2]; simp
    · simp
  have hJ1 : ∀ w : LF.Momentum × ℝ, 0 < w.2 → ∫ y in Ioo (0 : ℝ) 1, ∫ θ in Ioo (0 : ℝ) Real.pi, polW x q ε (w.1, (y, (w.2, θ))) *
      polA (edgeDens nf f) (realNum Pp Pm x q A 0 ε) x q w.1 y w.2 θ = J w := fun w hw => by
    rw [real_metric_pt hG hx Pp Pm A hε w.1 hw, metI_eq nf f A ε w.1 w.2 hw, ← hc]
  have hJi : Integrable J := by
    have h := integrable_partial i1
    have hm : (volume : Measure LF.Momentum).prod ((volume : Measure ℝ).restrict (Ioi 0)) =
        (volume : Measure (LF.Momentum × ℝ)).restrict (univ ×ˢ Ioi 0) := by
      rw [Measure.volume_eq_prod LF.Momentum ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
    have hS : MeasurableSet ((univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
    rw [hm] at h
    have h2 : IntegrableOn J ((univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ)) :=
      h.congr ((ae_restrict_mem hS).mono fun w hw => hJ1 w hw.2)
    refine ((integrable_indicator_iff hS).2 h2).congr (Eventually.of_forall fun w => ?_)
    by_cases hw : 0 < w.2
    · rw [indicator_of_mem (show w ∈ (univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hw⟩)]
    · rw [indicator_of_notMem (fun h : w ∈ (univ : Set LF.Momentum) ×ˢ Ioi (0 : ℝ) => hw h.2), hJ0 w hw]
  -- the change of variables
  let e : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ → LF.Momentum × ℝ := fun w => ((x + w.2, w.1.2), w.1.1 + (q - ‖w.1.2‖ ^ 2 / (2 * w.2)))
  have he : MeasurePreserving e := by
    have h1 : MeasurePreserving (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => ((w.2, w.1.2), w.1.1)) := by
      have a1 := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure ℝ)
      have a2 : MeasurePreserving (fun z : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => (z.2.swap, z.1))
          ((volume : Measure ℝ).prod ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)))
          (((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod (volume : Measure ℝ)) :=
        (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap
      exact a2.comp a1
    have h2 : MeasurePreserving (fun w : LF.Momentum × ℝ => (((x + w.1.1, w.1.2) : LF.Momentum), w.2 + (q - ‖w.1.2‖ ^ 2 / (2 * w.1.1)))) := by
      have b1 : MeasurePreserving (fun k : LF.Momentum => ((x + k.1, k.2) : LF.Momentum)) :=
        (measurePreserving_add_left volume x).prod (MeasurePreserving.id volume)
      exact b1.skew_product (g := fun (k : LF.Momentum) (u : ℝ) => u + (q - ‖k.2‖ ^ 2 / (2 * k.1))) (by fun_prop)
        (Eventually.of_forall fun k => (measurePreserving_add_right volume _).map_eq)
    exact h2.comp h1
  have hJe : ∀ w, J (e w) = c * metI x q A ε w.1 w.2 := fun w => by
    simp only [J, e, add_sub_cancel_left]
    by_cases hK : 0 < w.2
    · have hu : polU x q (x + w.2, w.1.2) (w.1.1 + (q - ‖w.1.2‖ ^ 2 / (2 * w.2))) = w.1.1 := by
        unfold polU; simp only [add_sub_cancel_left]; field_simp; ring
      rw [hu]
    · unfold metI; rw [ite_eq_right hK, ite_eq_right hK]
  have hI : Integrable (fun w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ => c * metI x q A ε w.1 w.2) :=
    (he.integrable_comp_of_integrable hJi).congr (Eventually.of_forall hJe)
  rw [← hc]
  refine ⟨hI, ?_⟩
  have e1 : ∫ w, J w = ∫ w : (ℝ × EuclideanSpace ℝ (Fin 2)) × ℝ, c * metI x q A ε w.1 w.2 := by
    have h := integral_map (μ := volume) he.measurable.aemeasurable (f := J) (by rw [he.map_eq]; exact hJi.1)
    rw [he.map_eq] at h
    rw [h]
    exact integral_congr_ae (Eventually.of_forall hJe)
  have r1 : c * ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), ∫ K : ℝ, metI x q A ε z K =
      ∫ z : ℝ × EuclideanSpace ℝ (Fin 2), ∫ K : ℝ, c * metI x q A ε z K := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => (integral_const_mul _ _).symm)
  rw [real_metric hG (by norm_num) hx hq Pp Pm A hε hε', ← hc, r1, ← integral_const_mul]
  rw [Measure.volume_eq_prod LF.Momentum ℝ] at hJi e1
  rw [Measure.volume_eq_prod (ℝ × EuclideanSpace ℝ (Fin 2)) ℝ] at hI
  rw [integral_prod _ hJi, integral_prod _ hI] at e1
  refine Eq.trans ?_ e1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  beta_reduce
  rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  beta_reduce
  by_cases hσ : 0 < σ
  · rw [indicator_of_mem (show σ ∈ Ioi (0 : ℝ) from hσ), metI_eq nf f A ε p σ hσ]
  · rw [indicator_of_notMem (show σ ∉ Ioi (0 : ℝ) from hσ), hJ0 (p, σ) hσ]

end DISFact.NonVac
