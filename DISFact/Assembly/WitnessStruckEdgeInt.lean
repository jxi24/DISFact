import DISFact.Assembly.WitnessStruckEdge
import DISFact.Assembly.WitnessStruckIntegrable

/-!
# Joint integrability at the collinear point, with the support edge [P5.V.d2]

The bound of `norm_struck_three_cuts_jump` in all six variables `(P⁻, P_T)`, `(l⁻, l_T)` on the collinear region
`P⁺_real − P⁺_on ≤ e`, `0 < P⁻ < Q⁻`: the jump over `P⁻² δ²` is confined to the edge and integrates to `≤ 2π² e Q⁻`
(times its bound), the regular part `1/(P⁻ l⁻ (P⁻ − l⁻))` to `≤ 4π² e E Q⁻`. The order of integration matters: at fixed `P`
the edge term is not integrable in `l_T` where `P⁺_on` is exactly at the edge; `P_T` has to be integrated at fixed `δ`.
-/

open MeasureTheory Set

namespace DISFact

namespace LF

/-- **[P5.V.d2] Order of integration** `P⁻, l⁻, δ, P_T` with `l_T = δ + (l⁻/P⁻) P_T`, and a slice bound `C/P⁻`. -/
theorem lintegral_collinear_le (H : Momentum × Momentum → ENNReal) (hH : Measurable H) (Qm : ℝ) (C : ENNReal)
    (h0 : ∀ a b, ¬ (0 < b ∧ b < a ∧ a < Qm) → ∀ p t, H ((a, p), (b, t)) = 0)
    (h : ∀ a b, 0 < b → b < a → a < Qm →
      ∫⁻ δ : EuclideanSpace ℝ (Fin 2), ∫⁻ p : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, δ + (b / a) • p)) ≤
        C * ENNReal.ofReal (1 / a)) :
    ∫⁻ z, H z ≤ C * ENNReal.ofReal Qm := by
  have hm : Measurable fun P : Momentum => ∫⁻ l : Momentum, H (P, l) := hH.lintegral_prod_right'
  have e1 : ∫⁻ z, H z = ∫⁻ P : Momentum, ∫⁻ l : Momentum, H (P, l) :=
    lintegral_prod (μ := volume) (ν := volume) H hH.aemeasurable
  have e2 : ∫⁻ P : Momentum, ∫⁻ l : Momentum, H (P, l) =
      ∫⁻ a : ℝ, ∫⁻ p : EuclideanSpace ℝ (Fin 2), ∫⁻ l : Momentum, H ((a, p), l) :=
    lintegral_prod (μ := volume) (ν := volume) (fun P : Momentum => ∫⁻ l : Momentum, H (P, l)) hm.aemeasurable
  have e3 : ∀ (a : ℝ) (p : EuclideanSpace ℝ (Fin 2)), ∫⁻ l : Momentum, H ((a, p), l) =
      ∫⁻ b : ℝ, ∫⁻ t : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, t)) := fun a p =>
    lintegral_prod (μ := volume) (ν := volume) (fun l : Momentum => H ((a, p), l))
      (hH.comp measurable_prodMk_left).aemeasurable
  have e4 : ∀ a : ℝ, ∫⁻ p : EuclideanSpace ℝ (Fin 2), ∫⁻ b : ℝ, ∫⁻ t : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, t)) =
      ∫⁻ b : ℝ, ∫⁻ p : EuclideanSpace ℝ (Fin 2), ∫⁻ t : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, t)) := by
    intro a
    have hm2 : Measurable fun z : (EuclideanSpace ℝ (Fin 2) × ℝ) × EuclideanSpace ℝ (Fin 2) =>
        H ((a, z.1.1), (z.1.2, z.2)) := hH.comp (by fun_prop)
    exact lintegral_lintegral_swap (μ := volume) (ν := volume)
      (f := fun (p : EuclideanSpace ℝ (Fin 2)) (b : ℝ) => ∫⁻ t : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, t)))
      hm2.lintegral_prod_right'.aemeasurable
  have e5 : ∀ a b : ℝ, ∫⁻ p : EuclideanSpace ℝ (Fin 2), ∫⁻ t : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, t)) =
      ∫⁻ δ : EuclideanSpace ℝ (Fin 2), ∫⁻ p : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, δ + (b / a) • p)) := by
    intro a b
    have h1 : ∀ p : EuclideanSpace ℝ (Fin 2), ∫⁻ t : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, t)) =
        ∫⁻ δ : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, δ + (b / a) • p)) := fun p =>
      (lintegral_add_right_eq_self (μ := volume) (fun t : EuclideanSpace ℝ (Fin 2) => H ((a, p), (b, t)))
        ((b / a) • p)).symm
    have hm3 : Measurable fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        H ((a, z.1), (b, z.2 + (b / a) • z.1)) := hH.comp (by fun_prop)
    exact (lintegral_congr h1).trans (lintegral_lintegral_swap (μ := volume) (ν := volume)
      (f := fun (p δ : EuclideanSpace ℝ (Fin 2)) => H ((a, p), (b, δ + (b / a) • p))) hm3.aemeasurable)
  have e6 : ∫⁻ z, H z = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ p : EuclideanSpace ℝ (Fin 2), ∫⁻ t : EuclideanSpace ℝ (Fin 2),
      H ((a, p), (b, t)) :=
    e1.trans (e2.trans (lintegral_congr fun a => (lintegral_congr (e3 a)).trans (e4 a)))
  have hslice : ∀ a : ℝ, ∫⁻ b : ℝ, ∫⁻ p : EuclideanSpace ℝ (Fin 2), ∫⁻ t : EuclideanSpace ℝ (Fin 2),
      H ((a, p), (b, t)) ≤ (Ioo 0 Qm).indicator (fun _ => C) a := by
    intro a
    have hb : ∀ b : ℝ, ∫⁻ p : EuclideanSpace ℝ (Fin 2), ∫⁻ t : EuclideanSpace ℝ (Fin 2), H ((a, p), (b, t)) ≤
        (Ioo 0 a).indicator (fun _ => (Ioo 0 Qm).indicator (fun _ => C * ENNReal.ofReal (1 / a)) a) b := by
      intro b
      by_cases hz : 0 < b ∧ b < a ∧ a < Qm
      · rw [indicator_of_mem (show b ∈ Ioo 0 a from ⟨hz.1, hz.2.1⟩),
          indicator_of_mem (show a ∈ Ioo 0 Qm from ⟨hz.1.trans hz.2.1, hz.2.2⟩), e5]
        exact h a b hz.1 hz.2.1 hz.2.2
      · simp only [h0 a b hz, lintegral_zero]
        exact zero_le
    refine (lintegral_mono hb).trans ?_
    rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    by_cases ha : a ∈ Ioo 0 Qm
    · rw [indicator_of_mem ha, indicator_of_mem ha, mul_assoc, ← ENNReal.ofReal_mul (by have := ha.1; positivity),
        one_div_mul_cancel ha.1.ne', ENNReal.ofReal_one, mul_one]
    · rw [indicator_of_notMem ha, indicator_of_notMem ha, zero_mul]
  rw [e6]
  refine (lintegral_mono hslice).trans (le_of_eq ?_)
  rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero]

/-- **[P5.V.d2] Collinear region** in all six variables: `0 < l⁻ < P⁻ < Q⁻`, `P⁺_real − P⁺_on ≤ e`. -/
def struckColl (e Qm : ℝ) : Set (Momentum × Momentum) :=
  {z | (0 < z.2.1 ∧ z.2.1 < z.1.1 ∧ z.1.1 < Qm) ∧
    ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2 ≤ 2 * e * (z.2.1 * (z.1.1 - z.2.1)) / z.1.1}

/-- **[P5.V.d2] The edge:** `E` lies between `P⁺` on the virtual and on the real cut. -/
def struckEdge (E : ℝ) : Set (Momentum × Momentum) :=
  {z | ‖z.1.2‖ ^ 2 / (2 * z.1.1) ≤ E ∧ E < struckPlusReal z.1.1 z.2.1 z.1.2 z.2.2}

/-- **[P5.V.d2]** The relative momentum is measurable. -/
theorem measurable_struckRel : Measurable fun z : Momentum × Momentum => struckRel z.1.1 z.2.1 z.1.2 z.2.2 := by
  unfold struckRel
  fun_prop

/-- **[P5.V.d2]** The collinear region is measurable. -/
theorem measurableSet_struckColl (e Qm : ℝ) : MeasurableSet (struckColl e Qm) := by
  have h1 : MeasurableSet {z : Momentum × Momentum | 0 < z.2.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {z : Momentum × Momentum | z.2.1 < z.1.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h3 : MeasurableSet {z : Momentum × Momentum | z.1.1 < Qm} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h4 : MeasurableSet {z : Momentum × Momentum | ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2 ≤
      2 * e * (z.2.1 * (z.1.1 - z.2.1)) / z.1.1} :=
    measurableSet_le (measurable_struckRel.norm.pow_const 2) (by fun_prop)
  exact (h1.inter (h2.inter h3)).inter h4

/-- **[P5.V.d2]** The edge is measurable. -/
theorem measurableSet_struckEdge (E : ℝ) : MeasurableSet (struckEdge E) := by
  have h1 : MeasurableSet {z : Momentum × Momentum | ‖z.1.2‖ ^ 2 / (2 * z.1.1) ≤ E} :=
    measurableSet_le (by fun_prop) measurable_const
  have h2 : MeasurableSet {z : Momentum × Momentum | E < struckPlusReal z.1.1 z.2.1 z.1.2 z.2.2} := by
    unfold struckPlusReal
    exact measurableSet_lt measurable_const (by fun_prop)
  exact h1.inter h2

/-- **[P5.V.d2]** Shifting `l_T` to `δ`. -/
theorem struckRel_add (a b : ℝ) (p δ : EuclideanSpace ℝ (Fin 2)) : struckRel a b p (δ + (b / a) • p) = δ := by
  simp [struckRel]

/-- **[P5.V.d2]** Area of the disc `v² ≤ R`. -/
theorem volume_disc_sq {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt R)) = ENNReal.ofReal (R * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hR,
    ← ENNReal.ofReal_mul hR]

/-- **[P5.V.d2] The edge term is integrable in all six variables:** `1/(P⁻² δ²)` on the collinear region at the edge. -/
theorem lintegral_struckEdge_le {e : ℝ} (he : 0 ≤ e) (Qm E : ℝ) :
    ∫⁻ z, (struckColl e Qm ∩ struckEdge E).indicator
        (fun z => ENNReal.ofReal ((z.1.1 ^ 2 * ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2)⁻¹)) z ≤
      ENNReal.ofReal (2 * Real.pi ^ 2 * e) * ENNReal.ofReal Qm := by
  have hS := (measurableSet_struckColl e Qm).inter (measurableSet_struckEdge E)
  refine lintegral_collinear_le _ (Measurable.indicator ?_ hS) Qm _ ?_ ?_
  · exact (((measurable_fst.comp measurable_fst).pow_const 2).mul
      (measurable_struckRel.norm.pow_const 2)).inv.ennreal_ofReal
  · intro a b hz p t
    exact indicator_of_notMem (s := struckColl e Qm ∩ struckEdge E) (fun h => hz h.1.1) _
  · intro a b hb hab _
    have ha : 0 < a := hb.trans hab
    have hs : 0 < a - b := sub_pos.mpr hab
    have hR : 0 ≤ 2 * e * (b * (a - b)) / a := by positivity
    have hc : 0 ≤ a ^ 2 / (b * (a - b)) := by positivity
    have pt : ∀ δ p : EuclideanSpace ℝ (Fin 2), (struckColl e Qm ∩ struckEdge E).indicator
        (fun z => ENNReal.ofReal ((z.1.1 ^ 2 * ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2)⁻¹))
          ((a, p), (b, δ + (b / a) • p)) ≤
        ENNReal.ofReal (a ^ 2)⁻¹ * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
          (Real.sqrt (2 * e * (b * (a - b)) / a))).indicator (fun δ =>
            {v : EuclideanSpace ℝ (Fin 2) | 2 * a * E - a ^ 2 / (b * (a - b)) * ‖δ‖ ^ 2 < ‖v‖ ^ 2 ∧
              ‖v‖ ^ 2 ≤ 2 * a * E}.indicator (fun _ => ENNReal.ofReal (1 / ‖δ‖ ^ 2)) p) δ := by
      intro δ p
      by_cases hz : ((a, p), (b, δ + (b / a) • p)) ∈ struckColl e Qm ∩ struckEdge E
      · have h1 : ‖struckRel a b p (δ + (b / a) • p)‖ ^ 2 ≤ 2 * e * (b * (a - b)) / a := hz.1.2
        have h2 := (struck_edge_iff hb hab E p (δ + (b / a) • p)).mp hz.2
        rw [struckRel_add] at h1 h2
        have m1 : δ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * e * (b * (a - b)) / a)) := by
          rw [mem_closedBall_zero_iff]
          exact Real.le_sqrt_of_sq_le h1
        rw [indicator_of_mem hz, indicator_of_mem m1, indicator_of_mem (by exact h2),
          ← ENNReal.ofReal_mul (by positivity)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        simp only [struckRel_add]
        rw [mul_inv, one_div]
      · rw [indicator_of_notMem hz]
        exact zero_le
    have st : ∀ δ : EuclideanSpace ℝ (Fin 2), ∫⁻ p : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (a ^ 2)⁻¹ *
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * e * (b * (a - b)) / a))).indicator (fun δ =>
            {v : EuclideanSpace ℝ (Fin 2) | 2 * a * E - a ^ 2 / (b * (a - b)) * ‖δ‖ ^ 2 < ‖v‖ ^ 2 ∧
              ‖v‖ ^ 2 ≤ 2 * a * E}.indicator (fun _ => ENNReal.ofReal (1 / ‖δ‖ ^ 2)) p) δ =
        ENNReal.ofReal (a ^ 2)⁻¹ * (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
          (Real.sqrt (2 * e * (b * (a - b)) / a))).indicator (fun δ => ∫⁻ p : EuclideanSpace ℝ (Fin 2),
            {v : EuclideanSpace ℝ (Fin 2) | 2 * a * E - a ^ 2 / (b * (a - b)) * ‖δ‖ ^ 2 < ‖v‖ ^ 2 ∧
              ‖v‖ ^ 2 ≤ 2 * a * E}.indicator (fun _ => ENNReal.ofReal (1 / ‖δ‖ ^ 2)) p) δ := by
      intro δ
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      by_cases hδ : δ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * e * (b * (a - b)) / a))
      · simp only [indicator_of_mem hδ]
      · simp only [indicator_of_notMem hδ, lintegral_zero]
    refine (lintegral_mono fun δ => (lintegral_mono (pt δ)).trans (st δ).le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    refine (mul_le_mul_right (lintegral_edge_le (2 * a * E) hc _) _).trans (le_of_eq ?_)
    rw [volume_disc_sq hR, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    have h1 := ha.ne'
    have h2 := hb.ne'
    have h3 := hs.ne'
    field_simp

/-- **[P5.V.d2] The regular term is integrable in all six variables:** `1/(P⁻ l⁻ (P⁻ − l⁻))` on the collinear region with
`P⁺_on ≤ E`. -/
theorem lintegral_struckRegular_le {e : ℝ} (he : 0 ≤ e) (Qm : ℝ) {E : ℝ} (hE : 0 ≤ E) :
    ∫⁻ z, (struckColl e Qm ∩ {z | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E}).indicator
        (fun z => ENNReal.ofReal ((z.1.1 * z.2.1 * (z.1.1 - z.2.1))⁻¹)) z ≤
      ENNReal.ofReal (4 * Real.pi ^ 2 * e * E) * ENNReal.ofReal Qm := by
  have hS : MeasurableSet (struckColl e Qm ∩ {z : Momentum × Momentum | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E}) :=
    (measurableSet_struckColl e Qm).inter (measurableSet_le (by fun_prop) (by fun_prop))
  refine lintegral_collinear_le _ (Measurable.indicator (by fun_prop) hS) Qm _ ?_ ?_
  · intro a b hz p t
    exact indicator_of_notMem (s := struckColl e Qm ∩ {z : Momentum × Momentum | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E})
      (fun h => hz h.1.1) _
  · intro a b hb hab _
    have ha : 0 < a := hb.trans hab
    have hs : 0 < a - b := sub_pos.mpr hab
    have hR : 0 ≤ 2 * e * (b * (a - b)) / a := by positivity
    have hA : 0 ≤ 2 * a * E := by positivity
    have pt : ∀ δ : EuclideanSpace ℝ (Fin 2), ∫⁻ p : EuclideanSpace ℝ (Fin 2),
        (struckColl e Qm ∩ {z | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E}).indicator
          (fun z => ENNReal.ofReal ((z.1.1 * z.2.1 * (z.1.1 - z.2.1))⁻¹)) ((a, p), (b, δ + (b / a) • p)) ≤
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * e * (b * (a - b)) / a))).indicator
          (fun _ => ENNReal.ofReal (a * b * (a - b))⁻¹ * ENNReal.ofReal (2 * a * E * Real.pi)) δ := by
      intro δ
      by_cases hδ : δ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * e * (b * (a - b)) / a))
      · rw [indicator_of_mem hδ, ← volume_disc_sq hA,
          ← lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
        refine lintegral_mono fun p => ?_
        by_cases hz : ((a, p), (b, δ + (b / a) • p)) ∈
            struckColl e Qm ∩ {z : Momentum × Momentum | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E}
        · have m1 : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt (2 * a * E)) := by
            rw [mem_closedBall_zero_iff]
            exact Real.le_sqrt_of_sq_le hz.2
          rw [indicator_of_mem hz, indicator_of_mem m1]
        · rw [indicator_of_notMem hz]
          exact zero_le
      · rw [indicator_of_notMem hδ]
        refine le_of_eq ((lintegral_congr fun p => indicator_of_notMem (fun hz => hδ ?_) _).trans lintegral_zero)
        have h1 : ‖struckRel a b p (δ + (b / a) • p)‖ ^ 2 ≤ 2 * e * (b * (a - b)) / a := hz.1.2
        rw [struckRel_add] at h1
        rw [mem_closedBall_zero_iff]
        exact Real.le_sqrt_of_sq_le h1
    refine (lintegral_mono pt).trans (le_of_eq ?_)
    rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, volume_disc_sq hR,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    have h1 := ha.ne'
    have h2 := hb.ne'
    have h3 := hs.ne'
    field_simp
    <;> ring

/-- **[P5.V.d2]** A nonnegative function with finite integral over a measurable set. -/
theorem integrable_indicator_of_lintegral {S : Set (Momentum × Momentum)} (hS : MeasurableSet S)
    {g : Momentum × Momentum → ℝ} (hg : Measurable g) (h0 : ∀ z ∈ S, 0 ≤ g z)
    (h : ∫⁻ z, S.indicator (fun z => ENNReal.ofReal (g z)) z < ⊤) : Integrable (S.indicator g) := by
  refine ⟨(hg.indicator hS).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) h
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, indicator_of_mem hz, Real.enorm_of_nonneg (h0 z hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, enorm_zero]

/-- **[P5.V.d2] The bound of `norm_struck_three_cuts_jump` is integrable in all six variables** on the collinear region:
`j` is the jump of the functional, zero off the edge, and `w` its regular part, zero for `P⁺_on > E`. -/
theorem integrableOn_struck_bound {e : ℝ} (he : 0 ≤ e) (Qm : ℝ) {E : ℝ} (hE : 0 ≤ E) {j w : Momentum × Momentum → ℝ}
    (hj : Measurable j) (hw : Measurable w) {J W : ℝ} (hJ : ∀ z ∈ struckColl e Qm, |j z| ≤ J)
    (hW : ∀ z ∈ struckColl e Qm, |w z| ≤ W) (hj0 : ∀ z ∈ struckColl e Qm, z ∉ struckEdge E → j z = 0)
    (hw0 : ∀ z ∈ struckColl e Qm, 2 * z.1.1 * E < ‖z.1.2‖ ^ 2 → w z = 0) :
    IntegrableOn (fun z : Momentum × Momentum =>
      2 * Real.pi ^ 2 / (z.1.1 ^ 2 * ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2) * j z +
        Real.pi ^ 2 / (z.1.1 * z.2.1 * (z.1.1 - z.2.1)) * w z) (struckColl e Qm) := by
  have hD := measurableSet_struckColl e Qm
  have m1 : Measurable fun z : Momentum × Momentum => (z.1.1 ^ 2 * ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2)⁻¹ :=
    (((measurable_fst.comp measurable_fst).pow_const 2).mul (measurable_struckRel.norm.pow_const 2)).inv
  have m2 : Measurable fun z : Momentum × Momentum => (z.1.1 * z.2.1 * (z.1.1 - z.2.1))⁻¹ := by fun_prop
  have hS2 : MeasurableSet (struckColl e Qm ∩ {z : Momentum × Momentum | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E}) :=
    hD.inter (measurableSet_le (by fun_prop) (by fun_prop))
  have pos : ∀ z ∈ struckColl e Qm, 0 ≤ (z.1.1 * z.2.1 * (z.1.1 - z.2.1))⁻¹ := by
    intro z hz
    have h1 : 0 < z.2.1 := hz.1.1
    have h2 : 0 < z.1.1 - z.2.1 := sub_pos.mpr hz.1.2.1
    have h3 : 0 < z.1.1 := h1.trans hz.1.2.1
    positivity
  have i1 := integrable_indicator_of_lintegral (hD.inter (measurableSet_struckEdge E)) m1
    (fun z _ => by positivity) (lt_of_le_of_lt (lintegral_struckEdge_le he Qm E)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have i2 := integrable_indicator_of_lintegral hS2 m2 (fun z hz => pos z hz.1)
    (lt_of_le_of_lt (lintegral_struckRegular_le he Qm hE)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have k1 : IntegrableOn (fun z : Momentum × Momentum =>
      2 * Real.pi ^ 2 / (z.1.1 ^ 2 * ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2) * j z) (struckColl e Qm) := by
    refine ((i1.const_mul (2 * Real.pi ^ 2 * J)).integrableOn (s := struckColl e Qm)).mono' ?_ ?_
    · simp only [div_eq_mul_inv]
      exact ((m1.const_mul _).mul hj).aestronglyMeasurable
    · refine (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall fun z hz => ?_)
      by_cases hE' : z ∈ struckEdge E
      · rw [indicator_of_mem (show z ∈ struckColl e Qm ∩ struckEdge E from ⟨hz, hE'⟩), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity), div_eq_mul_inv]
        have h1 := mul_le_mul_of_nonneg_left (hJ z hz) (show 0 ≤ 2 * Real.pi ^ 2 *
          (z.1.1 ^ 2 * ‖struckRel z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2)⁻¹ by positivity)
        linarith
      · have hn : z ∉ struckColl e Qm ∩ struckEdge E := fun h => hE' h.2
        rw [hj0 z hz hE', mul_zero, norm_zero, indicator_of_notMem hn, mul_zero]
  have k2 : IntegrableOn (fun z : Momentum × Momentum =>
      Real.pi ^ 2 / (z.1.1 * z.2.1 * (z.1.1 - z.2.1)) * w z) (struckColl e Qm) := by
    refine ((i2.const_mul (Real.pi ^ 2 * W)).integrableOn (s := struckColl e Qm)).mono' ?_ ?_
    · simp only [div_eq_mul_inv]
      exact ((m2.const_mul _).mul hw).aestronglyMeasurable
    · refine (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall fun z hz => ?_)
      have hp := pos z hz
      by_cases hE' : ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E
      · rw [indicator_of_mem (show z ∈ struckColl e Qm ∩ {z : Momentum × Momentum | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E}
          from ⟨hz, hE'⟩), Real.norm_eq_abs, abs_mul, div_eq_mul_inv, abs_of_nonneg (mul_nonneg (by positivity) hp)]
        have h1 := mul_le_mul_of_nonneg_left (hW z hz) (mul_nonneg (sq_nonneg Real.pi) hp)
        linarith
      · have hn : z ∉ struckColl e Qm ∩ {z : Momentum × Momentum | ‖z.1.2‖ ^ 2 ≤ 2 * z.1.1 * E} := fun h => hE' h.2
        rw [hw0 z hz (not_le.mp hE'), mul_zero, norm_zero, indicator_of_notMem hn, mul_zero]
  exact k1.add k2

/-- **[P5.V.d2]** The regular part of the bound for `T_{T}Γ` (`P̂ = (q̂⁻, 0_T)`) is integrable over the collinear region in
`(l⁻, l_T)` and over the target momentum `k`, if the functional is bounded by an integrable function of `k`. There is no
jump term for `e` below the distance to the edge (`struck_edge_zero`). -/
theorem integrableOn_struck_target_bound {e q : ℝ} (he : 0 < e) (hq : 0 < q) {w : Momentum × Momentum → ℝ}
    (hw : Measurable w) {G : Momentum → ℝ} (hG : Integrable G)
    (h : ∀ z : Momentum × Momentum, z.2 ∈ struckDisc e q 0 → |w z| ≤ G z.1) :
    IntegrableOn (fun z : Momentum × Momentum => Real.pi ^ 2 / (q * z.2.1 * (q - z.2.1)) * w z)
      {z | z.2 ∈ struckDisc e q 0} := by
  have hm := measurableSet_struckDisc e q 0
  have hD : MeasurableSet {z : Momentum × Momentum | z.2 ∈ struckDisc e q 0} := measurable_snd hm
  have i1 : Integrable ((struckDisc e q 0).indicator fun l : Momentum => (l.1 * (q - l.1))⁻¹) :=
    (integrable_indicator_iff hm).mpr (integrableOn_struckDisc he hq 0)
  have i2 : Integrable (fun z : Momentum × Momentum => G z.1 *
      (struckDisc e q 0).indicator (fun l : Momentum => (l.1 * (q - l.1))⁻¹) z.2) := hG.mul_prod i1
  have i3 : IntegrableOn (fun z : Momentum × Momentum => Real.pi ^ 2 / q * (G z.1 *
      (struckDisc e q 0).indicator (fun l : Momentum => (l.1 * (q - l.1))⁻¹) z.2))
      {z : Momentum × Momentum | z.2 ∈ struckDisc e q 0} := (i2.const_mul (Real.pi ^ 2 / q)).integrableOn
  refine Integrable.mono' i3 ?_ ?_
  · have m1 : Measurable fun z : Momentum × Momentum => Real.pi ^ 2 / (q * z.2.1 * (q - z.2.1)) := by fun_prop
    exact (m1.mul hw).aestronglyMeasurable
  · refine (ae_restrict_iff' hD).mpr (Filter.Eventually.of_forall fun z hz => ?_)
    have hz' : z.2 ∈ struckDisc e q 0 := hz
    have h1 : 0 < z.2.1 := hz'.1
    have h2 : 0 < q - z.2.1 := sub_pos.mpr hz'.2.1
    rw [indicator_of_mem hz', Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h z hz') (by positivity)).trans (le_of_eq ?_)
    have h3 := h1.ne'
    have h4 := h2.ne'
    field_simp

end LF

end DISFact
