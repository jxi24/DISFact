import DISFact.Foundations.LightCone

/-!
# [R.15a.3.E.h2w66]–[R.15a.3.E.h2w72] One-loop majorant for the ctQuark FG `hint` (step (ii), analytic core)

For the four `ctQuark` FG skeletons the `η = 0` integrand is, a.e., `Σ_σ K σ · targetFactor`
([R.15a.3.E.h2w63]) with four target legs `k, k + q, k′, k′ + q`. [H3] `decay` at `N = 3/2` bounds
the amplitude by `∏ⱼ |kⱼ⁺|^{η−1} w(kⱼ)` with the leg weight `w(k) = (1 + (|k²| + |k_T|²)/m²)^{−3/2}`
(`legW`). This file proves that the per-loop factor `|k⁺|^e |k⁺+a|^e w(k) w(k + y)` (`e = η − 1`,
`a = y⁺ ≠ 0`, `|k⁺|, |k⁺ + a| ≤ P⁺`) has an integrable majorant `loopMaj` on `(k⁺, k⁻, k_T)`:
on `|k⁺| ≥ |a|/2` the weight of `k` gives `∫ dk⁻ ≲ 1/|k⁺| ≤ 2/|a|`, otherwise `|k⁺ + a| ≥ |a|/2`
and the weight of `k + y` does the same after a translation. The other weight of the pair gives the decay in `k_T`.
-/

open MeasureTheory

namespace DISFact.CtGraphs

/-- **[R.15a.3.E.h2w66] Fubini majorant**: `φ(s) (1 + |c s m|)^{−3/2} g(v)` is integrable on `(s, m,
v)` if `φ ≥ 0` is integrable and vanishes on `|s| < r` (`∫ dm = 4/|c s| ≤ 4/(|c| r)`) and `g ≥ 0` is
integrable. -/
theorem integrable_loopMaj {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ : Integrable φ) (h0 : ∀ s, 0 ≤ φ s)
    {r : ℝ} (hr : 0 < r) (hφr : ∀ s, |s| < r → φ s = 0) {c : ℝ} (hc : c ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hgm : Measurable g) (hg : Integrable g) (hg0 : ∀ v, 0 ≤ g v) :
    Integrable (fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      φ p.1 * ((1 + ‖c * p.1 * p.2.1‖) ^ (-(3 / 2 : ℝ)) * g p.2.2)) := by
  set f : ℝ → ℝ := fun u => (1 + ‖u‖) ^ (-(3 / 2 : ℝ)) with hfdef
  have hf : Integrable f := integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
  have hf0 : ∀ u, 0 ≤ f u := fun u => Real.rpow_nonneg (by positivity) _
  have hmeas : Measurable (fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      φ p.1 * ((1 + ‖c * p.1 * p.2.1‖) ^ (-(3 / 2 : ℝ)) * g p.2.2)) :=
    (hφm.comp measurable_fst).mul ((by fun_prop : Measurable fun p : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      (1 + ‖c * p.1 * p.2.1‖) ^ (-(3 / 2 : ℝ))).mul (hgm.comp (measurable_snd.comp measurable_snd)))
  have hne : ∀ s, φ s ≠ 0 → c * s ≠ 0 := fun s hs h =>
    hs (hφr s (by rcases mul_eq_zero.1 h with h | h; exacts [(hc h).elim, by simp [h, hr]]))
  rw [Measure.volume_eq_prod, integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · refine ae_of_all _ fun s => ?_
    by_cases hs : φ s = 0
    · simp only [hs, zero_mul]; exact integrable_zero _ _ _
    · rw [Measure.volume_eq_prod]
      exact ((hf.comp_mul_left' (hne s hs)).mul_prod hg).const_mul (φ s)
  · have hK : ∀ s, ∫ y : ℝ × EuclideanSpace ℝ (Fin 2),
        ‖φ s * ((1 + ‖c * s * y.1‖) ^ (-(3 / 2 : ℝ)) * g y.2)‖ =
        φ s * |c * s|⁻¹ * ((∫ u, f u) * ∫ v, g v) := by
      intro s
      by_cases hs : φ s = 0
      · simp [hs]
      have hn : ∀ y : ℝ × EuclideanSpace ℝ (Fin 2),
          ‖φ s * ((1 + ‖c * s * y.1‖) ^ (-(3 / 2 : ℝ)) * g y.2)‖ =
            φ s * (f (c * s * y.1) * g y.2) := by
        intro y
        exact Real.norm_of_nonneg (mul_nonneg (h0 s) (mul_nonneg (hf0 _) (hg0 _)))
      simp_rw [hn]
      rw [integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (fun u => f (c * s * u)) g, Measure.integral_comp_mul_left, abs_inv,
        smul_eq_mul]
      ring
    simp_rw [hK]
    refine Integrable.mono' ((hφ.mul_const (|c|⁻¹ * r⁻¹)).mul_const ((∫ u, f u) * ∫ v, g v)) ?_ ?_
    · exact (((hφm.mul ((measurable_const.mul measurable_id).abs.inv)).mul_const _)).aestronglyMeasurable
    · refine ae_of_all _ fun s => ?_
      have hI : 0 ≤ (∫ u, f u) * ∫ v, g v :=
        mul_nonneg (integral_nonneg hf0) (integral_nonneg hg0)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (h0 s) (inv_nonneg.2 (abs_nonneg _))) hI)]
      refine mul_le_mul_of_nonneg_right ?_ hI
      by_cases hs : φ s = 0
      · simp [hs]
      refine mul_le_mul_of_nonneg_left ?_ (h0 s)
      rw [abs_mul, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (not_lt.1 fun h => hs (hφr s h)))
        (inv_nonneg.2 (abs_nonneg c))

/-- **[R.15a.3.E.h2w67]** `|x|^e` is interval integrable for `e > −1`. -/
theorem intervalIntegrable_abs_rpow {e : ℝ} (he : -1 < e) (a b : ℝ) :
    IntervalIntegrable (fun x => |x| ^ e) volume a b := by
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x => |x| ^ e) volume 0 c := by
    intro c hc
    have h := intervalIntegral.intervalIntegrable_rpow' he (a := 0) (b := c)
    rw [intervalIntegrable_iff] at h ⊢
    refine h.congr_fun (fun x hx => ?_) measurableSet_uIoc
    rw [Set.uIoc_of_le hc] at hx
    simp [abs_of_pos hx.1]
  have this : ∀ c : ℝ, IntervalIntegrable (fun x => |x| ^ e) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      simpa [abs_neg] using hpos (-c) (by linarith)
  exact (this a).symm.trans (this b)

/-- **[R.15a.3.E.h2w67] Small-`k⁺` factor**: `1_{|s| ≤ P, |s+a| ≤ P, |s| ≥ |a|/2} |s|^e |s+a|^e` is
integrable for `a ≠ 0`, `−1 < e ≤ 0`. -/
theorem integrable_loopPlus {P a e : ℝ} (ha : a ≠ 0) (he1 : -1 < e) (he0 : e ≤ 0) :
    Integrable (Set.indicator {s : ℝ | |s| ≤ P ∧ |s + a| ≤ P ∧ |a| / 2 ≤ |s|}
      (fun s => |s| ^ e * |s + a| ^ e)) := by
  have hS : MeasurableSet {s : ℝ | |s| ≤ P ∧ |s + a| ≤ P ∧ |a| / 2 ≤ |s|} :=
    (measurableSet_le measurable_id.abs measurable_const).inter
      ((measurableSet_le (measurable_id.add_const a).abs measurable_const).inter
        (measurableSet_le measurable_const measurable_id.abs))
  have hI : Integrable (Set.indicator (Set.Icc (-P) P) (fun s : ℝ => |s + a| ^ e)) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    refine IntegrableOn.mono_set (t := Set.Icc (-|P|) |P|) ?_
      (Set.Icc_subset_Icc (neg_le_neg (le_abs_self P)) (le_abs_self P))
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [abs_nonneg P])]
    simpa using (intervalIntegrable_abs_rpow he1 (-|P| + a) (|P| + a)).comp_add_right a
  have hha : 0 < |a| / 2 := by positivity
  refine (hI.const_mul ((|a| / 2) ^ e)).mono' ?_ (ae_of_all _ fun s => ?_)
  · exact ((by fun_prop : Measurable fun s : ℝ => |s| ^ e * |s + a| ^ e).indicator hS).aestronglyMeasurable
  · by_cases hs : s ∈ {s : ℝ | |s| ≤ P ∧ |s + a| ≤ P ∧ |a| / 2 ≤ |s|}
    · have hs' : s ∈ Set.Icc (-P) P := abs_le.1 hs.1
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs',
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hha hs.2.2 he0) (by positivity)
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)

/-- **[R.15a.3.E.h2w68] Leg weight bounds**: `(1 + (|2sm − |v|²| + |v|²)/μ²)^{−3/2}` is at most
`(1 + |sm|/μ²)^{−3/2}` and at most `(1 + |v|²/(2μ²))^{−3/2}`. -/
theorem weight_le {mu : ℝ} (hmu : 0 < mu) (s m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (1 + (|2 * s * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / mu ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 + ‖(mu ^ 2)⁻¹ * s * m‖) ^ (-(3 / 2 : ℝ)) ∧
      (1 + (|2 * s * m - ‖v‖ ^ 2| + ‖v‖ ^ 2) / mu ^ 2) ^ (-(3 / 2 : ℝ)) ≤
        (1 + (2 * mu ^ 2)⁻¹ * ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
  set X := |2 * s * m - ‖v‖ ^ 2|
  set A := ‖(mu ^ 2)⁻¹ * s * m‖
  set B := (2 * mu ^ 2)⁻¹ * ‖v‖ ^ 2
  have hm2 : 0 < mu ^ 2 := by positivity
  have hA0 : 0 ≤ A := norm_nonneg _
  have hB0 : 0 ≤ B := by positivity
  have hX0 : 0 ≤ X := abs_nonneg _
  have eA : A = |s * m| / mu ^ 2 := by
    simp only [A, Real.norm_eq_abs, mul_assoc, abs_mul, abs_inv, abs_of_pos hm2]
    ring
  have h1 : 2 * |s * m| ≤ X + ‖v‖ ^ 2 := by
    have := abs_sub_abs_le_abs_sub (2 * s * m) (‖v‖ ^ 2)
    rw [abs_of_nonneg (sq_nonneg ‖v‖)] at this
    have e : |2 * s * m| = 2 * |s * m| := by rw [mul_assoc, abs_mul, abs_two]
    linarith
  have hY : 1 + A + B ≤ 1 + (X + ‖v‖ ^ 2) / mu ^ 2 := by
    have : A + B ≤ (X + ‖v‖ ^ 2) / mu ^ 2 := by
      rw [eA, show B = ‖v‖ ^ 2 / (2 * mu ^ 2) by simp only [B]; field_simp, div_add_div _ _ hm2.ne'
        (by positivity), div_le_div_iff₀ (by positivity) hm2]
      have key : 2 * |s * m| + ‖v‖ ^ 2 ≤ 2 * (X + ‖v‖ ^ 2) := by linarith [sq_nonneg ‖v‖]
      nlinarith [mul_le_mul_of_nonneg_right key (sq_nonneg (mu ^ 2))]
    linarith
  exact ⟨Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num),
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)⟩

/-- **[R.15a.3.E.h2w69] Separated loop weight** `(1 + |sm|/μ²)^{−3/2} (1 + |v + w|²/(2μ²))^{−3/2}` at `x =
(s, m, v)`: the decay in `m` is that of the leg `x`, the decay in `v` that of the other leg of the pair, shifted by `w`. -/
noncomputable def loopW (mu : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (x : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 + ‖(mu ^ 2)⁻¹ * x.1 * x.2.1‖) ^ (-(3 / 2 : ℝ)) * (1 + (2 * mu ^ 2)⁻¹ * ‖x.2.2 + w‖ ^ 2) ^ (-(3 / 2 : ℝ))

/-- **[R.15a.3.E.h2w69] Leg weight** `(1 + (|k²| + |k_T|²)/μ²)^{−3/2}` at `k = (s, m, v)` (`k² = 2sm −
|v|²`), cf. [H3.d1] at `N = 3/2`. -/
noncomputable def legW (mu : ℝ) (x : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (1 + (|2 * x.1 * x.2.1 - ‖x.2.2‖ ^ 2| + ‖x.2.2‖ ^ 2) / mu ^ 2) ^ (-(3 / 2 : ℝ))

/-- **[R.15a.3.E.h2w69] Small-`k⁺` factor** of [R.15a.3.E.h2w67]. -/
noncomputable def loopPlus (P a e : ℝ) : ℝ → ℝ :=
  Set.indicator {s : ℝ | |s| ≤ P ∧ |s + a| ≤ P ∧ |a| / 2 ≤ |s|} (fun s => |s| ^ e * |s + a| ^ e)

/-- **[R.15a.3.E.h2w69] One-loop majorant** for the leg pair `x`, `x + y`. -/
noncomputable def loopMaj (mu P e : ℝ) (y x : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ :=
  loopPlus P y.1 e x.1 * loopW mu y.2.2 x + loopPlus P (-y.1) e (x + y).1 * loopW mu (-y.2.2) (x + y)

/-- **[R.15a.3.E.h2w70]** The transverse weight `(1 + |v|²/(2μ²))^{−3/2}` is integrable on `ℝ²`. -/
theorem integrable_transW {mu : ℝ} (hmu : 0 < mu) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 2) => (1 + (2 * mu ^ 2)⁻¹ * ‖v‖ ^ 2) ^ (-(3 / 2 : ℝ))) := by
  have hκ : 0 < (2 * mu ^ 2)⁻¹ := by positivity
  have hG := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (μ := volume)
    (r := 3) (by simp; norm_num)
  refine (hG.comp_smul (Real.sqrt_pos.2 hκ).ne').congr (ae_of_all _ fun v => ?_)
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hκ.le]
  norm_num

/-- **[R.15a.3.E.h2w70]** `loopPlus · loopW` is integrable ([R.15a.3.E.h2w66], [R.15a.3.E.h2w67]).
-/
theorem integrable_loopPlusW {mu P a e : ℝ} (hmu : 0 < mu) (ha : a ≠ 0) (he1 : -1 < e) (he0 : e ≤ 0)
    (w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)) => loopPlus P a e x.1 * loopW mu w x) := by
  have hS : MeasurableSet {s : ℝ | |s| ≤ P ∧ |s + a| ≤ P ∧ |a| / 2 ≤ |s|} :=
    (measurableSet_le measurable_id.abs measurable_const).inter
      ((measurableSet_le (measurable_id.add_const a).abs measurable_const).inter
        (measurableSet_le measurable_const measurable_id.abs))
  have h := integrable_loopMaj (φ := loopPlus P a e)
    ((by fun_prop : Measurable fun s : ℝ => |s| ^ e * |s + a| ^ e).indicator hS)
    (integrable_loopPlus ha he1 he0)
    (fun s => Set.indicator_nonneg (fun _ _ => by positivity) _) (r := |a| / 2) (by positivity)
    (fun s hs => Set.indicator_of_notMem
      (fun h : s ∈ {s : ℝ | |s| ≤ P ∧ |s + a| ≤ P ∧ |a| / 2 ≤ |s|} => absurd h.2.2 (not_le.2 hs)) _)
    (c := (mu ^ 2)⁻¹) (by positivity) (by fun_prop) ((integrable_transW hmu).comp_add_right w)
    (fun _ => Real.rpow_nonneg (by positivity) _)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [loopW, mul_assoc]

/-- **[R.15a.3.E.h2w70] The one-loop majorant is integrable** for `y⁺ ≠ 0` (second term by
translation). -/
theorem integrable_loopMaj' {mu P e : ℝ} (hmu : 0 < mu) (y : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))
    (ha : y.1 ≠ 0) (he1 : -1 < e) (he0 : e ≤ 0) : Integrable (loopMaj mu P e y) := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact (integrable_loopPlusW hmu ha he1 he0 _).add
    ((integrable_loopPlusW hmu (neg_ne_zero.2 ha) he1 he0 _).comp_add_right y)

/-- **[R.15a.3.E.h2w71]** The leg weight is nonnegative. -/
theorem legW_nonneg (mu : ℝ) (x : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) : 0 ≤ legW mu x :=
  Real.rpow_nonneg (by positivity) _

/-- **[R.15a.3.E.h2w71]** The leg weight is at most `1`. -/
theorem legW_le_one (mu : ℝ) (x : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) : legW mu x ≤ 1 := by
  have h : 0 ≤ (|2 * x.1 * x.2.1 - ‖x.2.2‖ ^ 2| + ‖x.2.2‖ ^ 2) / mu ^ 2 := by positivity
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

/-- **[R.15a.3.E.h2w71] Pointwise bound by the majorant**: for `|s|, |s + y⁺| ≤ P`, `|s|^e |s+y⁺|^e
w(x) w(x + y) ≤ loopMaj y x`. -/
theorem le_loopMaj {mu P e : ℝ} (hmu : 0 < mu) (y x : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))
    (hx : |x.1| ≤ P) (hxy : |x.1 + y.1| ≤ P) :
    |x.1| ^ e * |x.1 + y.1| ^ e * (legW mu x * legW mu (x + y)) ≤ loopMaj mu P e y x := by
  have hA : ∀ z, legW mu z ≤ (1 + ‖(mu ^ 2)⁻¹ * z.1 * z.2.1‖) ^ (-(3 / 2 : ℝ)) := fun z => (weight_le hmu z.1 z.2.1 z.2.2).1
  have hB : ∀ z, legW mu z ≤ (1 + (2 * mu ^ 2)⁻¹ * ‖z.2.2‖ ^ 2) ^ (-(3 / 2 : ℝ)) := fun z =>
    (weight_le hmu z.1 z.2.1 z.2.2).2
  have hW1 : legW mu x * legW mu (x + y) ≤ loopW mu y.2.2 x :=
    mul_le_mul (hA x) (hB (x + y)) (legW_nonneg _ _) (by positivity)
  have hW2 : legW mu x * legW mu (x + y) ≤ loopW mu (-y.2.2) (x + y) := by
    have h := mul_le_mul (hA (x + y)) (hB x) (legW_nonneg _ _) (by positivity)
    rw [mul_comm] at h
    unfold loopW
    rwa [show (x + y).2.2 + -y.2.2 = x.2.2 by simp]
  have hp0 : ∀ a b, 0 ≤ loopPlus P a e b := fun a b =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hw0 : ∀ w z, 0 ≤ loopW mu w z := fun w z => by unfold loopW; positivity
  have hE : 0 ≤ |x.1| ^ e * |x.1 + y.1| ^ e := by positivity
  unfold loopMaj
  by_cases h1 : |y.1| / 2 ≤ |x.1|
  · have hm : loopPlus P y.1 e x.1 = |x.1| ^ e * |x.1 + y.1| ^ e :=
      Set.indicator_of_mem (show x.1 ∈ {s : ℝ | |s| ≤ P ∧ |s + y.1| ≤ P ∧ |y.1| / 2 ≤ |s|} from
        ⟨hx, hxy, h1⟩) _
    rw [hm]
    exact (mul_le_mul_of_nonneg_left hW1 hE).trans
      (le_add_of_nonneg_right (mul_nonneg (hp0 (-y.1) (x + y).1) (hw0 _ (x + y))))
  · have h2 : |y.1| / 2 ≤ |x.1 + y.1| := by
      have := abs_sub (x.1 + y.1) x.1
      simp only [add_sub_cancel_left] at this
      linarith
    have hm : loopPlus P (-y.1) e (x + y).1 = |x.1| ^ e * |x.1 + y.1| ^ e := by
      rw [Prod.fst_add, loopPlus, Set.indicator_of_mem (show x.1 + y.1 ∈
        {s : ℝ | |s| ≤ P ∧ |s + -y.1| ≤ P ∧ |-y.1| / 2 ≤ |s|} by
          refine ⟨hxy, ?_, ?_⟩ <;> simpa [abs_neg])]
      simp only [add_neg_cancel_right]; ring
    rw [hm]
    exact (mul_le_mul_of_nonneg_left hW2 hE).trans
      (le_add_of_nonneg_left (mul_nonneg (hp0 y.1 x.1) (hw0 _ x)))

/-- **[R.15a.3.E.h2w72] Light-cone form of the leg weight**: for `k : LC`,
`(1 + (|k·k| + |k_T|²)/μ²)^{−3/2} = legW μ (k⁺, k⁻, k_T)`. -/
theorem legW_lc (mu : ℝ) (k : LC) :
    (1 + (|LC.dot k k| + ‖k.perp‖ ^ 2) / mu ^ 2) ^ (-(3 / 2 : ℝ)) = legW mu (k.plus, (k.minus, k.perp)) := by
  simp only [legW, LC.dot, real_inner_self_eq_norm_sq]
  ring_nf

/-- **[R.15a.3.E.h2w72] Two-loop majorant**: the product of the two one-loop majorants is
integrable on the two loops' `(k⁺, k⁻, k_T)`. -/
theorem integrable_loopMaj_two {mu P e : ℝ} (hmu : 0 < mu) (y y' : ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))
    (ha : y.1 ≠ 0) (ha' : y'.1 ≠ 0) (he1 : -1 < e) (he0 : e ≤ 0) :
    Integrable (fun z : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) =>
      loopMaj mu P e y z.1 * loopMaj mu P e y' z.2) := by
  rw [Measure.volume_eq_prod]
  exact (integrable_loopMaj' hmu y ha he1 he0).mul_prod (integrable_loopMaj' hmu y' ha' he1 he0)

end DISFact.CtGraphs
