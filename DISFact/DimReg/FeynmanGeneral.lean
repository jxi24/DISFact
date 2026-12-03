import DISFact.DimReg.FeynmanParam

/-!
# Chapter 2 — Dimensional regularization: general Feynman parametrization (P0.FP)

`∏ᵢ Aᵢ^{−bᵢ} = Γ(Σb)/∏Γ(bᵢ) ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢAᵢ)^{−Σb}` for real `Aᵢ > 0` and complex
`bᵢ` with `Re bᵢ > 0` (Agent J2, task 1). These are ordinary Lebesgue integrals; no dimensional
regularization is involved.

**Simplex parametrization.** The simplex measure `simplexMeasure n` on `ℝ^{n+1}` ([P0.FP.d3]) is
built recursively by splitting the last barycentric coordinate `y_n` into `(t y_n, (1 − t) y_n)`,
`t ∈ (0, 1)`, with Jacobian `y_n`. Fubini is then `Measure.prod`, and the induction step merges the
last two factors with the two-factor formula [P0.FP.2] (proved by a real substitution that maps it
to the Beta integral).

**Scope.** The masses `Aᵢ` are real and positive, which is all the `r = 0` products with real
`μᵢ ≥ 0` need. Complex `Aᵢ` (common half plane) are not covered yet; see `PROGRESS.md`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set
open scoped ENNReal NNReal

/-- **[P0.FP.a1]** For `x > 0`, `x^c = exp(c log x)` with the real logarithm. -/
theorem cpow_ofReal_pos {x : ℝ} (hx : 0 < x) (c : ℂ) :
    (x : ℂ) ^ c = exp (Real.log x * c) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ofReal_log hx.le]

/-- **[P0.FP.a2]** For `x > 0`, `x = exp(log x)` in `ℂ`. -/
theorem ofReal_pos_eq_exp {x : ℝ} (hx : 0 < x) : (x : ℂ) = exp (Real.log x) := by
  rw [← ofReal_exp, Real.exp_log hx]

/-- **[P0.FP.2d1] Substitution for the two-factor formula** `s ↦ B s/(A(1 − s) + B s)`, a bijection
of `(0, 1)` for `A, B > 0`. -/
noncomputable def feynSub (A B : ℝ) (s : ℝ) : ℝ := B * s / (A * (1 - s) + B * s)

/-- **[P0.FP.2a]** The denominator `A(1 − s) + B s` is positive on `[0, 1]`. -/
theorem feynSub_den_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < A * (1 - s) + B * s := by
  obtain ⟨h0, h1⟩ := hs
  rcases le_or_gt s (1/2) with h | h
  · nlinarith [mul_nonneg hB.le h0]
  · nlinarith [mul_nonneg hA.le (sub_nonneg.2 h1)]

/-- **[P0.FP.2b]** The substitution maps `(0, 1)` onto `(0, 1)`. -/
theorem image_feynSub {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    feynSub A B '' Ioo 0 1 = Ioo 0 1 := by
  ext t
  simp only [mem_image, mem_Ioo, feynSub]
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    have hD := feynSub_den_pos hA hB ⟨h0.le, h1.le⟩
    refine ⟨div_pos (by positivity) hD, ?_⟩
    rw [div_lt_one hD]; nlinarith
  · rintro ⟨h0, h1⟩
    have hE : 0 < A * t + B * (1 - t) := by nlinarith [mul_pos hA h0, mul_pos hB (sub_pos.2 h1)]
    refine ⟨A * t / (A * t + B * (1 - t)), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one hE]; nlinarith
    · have hD : A * (1 - A * t / (A * t + B * (1 - t))) + B * (A * t / (A * t + B * (1 - t)))
          = A * B / (A * t + B * (1 - t)) := by field_simp; ring
      rw [hD]; field_simp

/-- **[P0.FP.2c]** Derivative of the substitution: `AB/(A(1 − s) + B s)²`. -/
theorem hasDerivWithinAt_feynSub {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (s : ℝ)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (feynSub A B) (A * B / (A * (1 - s) + B * s) ^ 2) (Ioo 0 1) s := by
  have hD := feynSub_den_pos hA hB ⟨hs.1.le, hs.2.le⟩
  have h := ((hasDerivAt_id s).const_mul B).div
    (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).const_mul A |>.add
      ((hasDerivAt_id s).const_mul B)) hD.ne'
  convert h.hasDerivWithinAt using 1
  · funext x; simp [feynSub]
  · simp; ring

/-- **[P0.FP.2d]** The substitution is injective on `(0, 1)`. -/
theorem injOn_feynSub {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : InjOn (feynSub A B) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hDx := feynSub_den_pos hA hB ⟨hx.1.le, hx.2.le⟩
  have hDy := feynSub_den_pos hA hB ⟨hy.1.le, hy.2.le⟩
  simp only [feynSub] at hxy
  rw [div_eq_div_iff hDx.ne' hDy.ne'] at hxy
  have : A * B * (x - y) = 0 := by linear_combination hxy
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (by positivity)
  · linarith

/-- **[P0.FP.2e]** Pointwise identity: the substitution turns the Feynman integrand into `A^{−a}
B^{−b}` times the Beta integrand. -/
theorem feynSub_pointwise {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (a b : ℂ) (s : ℝ)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    |A * B / (A * (1 - s) + B * s) ^ 2| •
      (((feynSub A B s : ℝ) : ℂ) ^ (a - 1) * ((1 - feynSub A B s : ℝ) : ℂ) ^ (b - 1) *
        ((feynSub A B s * A + (1 - feynSub A B s) * B : ℝ) : ℂ) ^ (-(a + b))) =
      (A : ℂ) ^ (-a) * (B : ℂ) ^ (-b) * ((s : ℂ) ^ (a - 1) * (1 - (s : ℂ)) ^ (b - 1)) := by
  obtain ⟨h0, h1⟩ := hs
  have hD := feynSub_den_pos hA hB ⟨h0.le, h1.le⟩
  set D := A * (1 - s) + B * s with hDdef
  have e1 : feynSub A B s = B * s / D := rfl
  have e2 : 1 - feynSub A B s = A * (1 - s) / D := by rw [e1]; field_simp; ring
  have e3 : feynSub A B s * A + (1 - feynSub A B s) * B = A * B / D := by
    rw [e2, e1]; field_simp; ring
  have h1s : 0 < 1 - s := by linarith
  rw [e3, e2, e1, abs_of_pos (by positivity), real_smul,
    show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring,
    cpow_ofReal_pos (by positivity), cpow_ofReal_pos (by positivity),
    cpow_ofReal_pos (by positivity), cpow_ofReal_pos hA, cpow_ofReal_pos hB,
    cpow_ofReal_pos h0, cpow_ofReal_pos h1s, ofReal_pos_eq_exp (by positivity)]
  simp only [← Complex.exp_add]
  congr 1
  rw [Real.log_div (by positivity) hD.ne', Real.log_div (by positivity) hD.ne',
    Real.log_div (by positivity) hD.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul hB.ne' h0.ne', Real.log_mul hA.ne' h1s.ne', Real.log_mul hA.ne' hB.ne',
    Real.log_pow]
  push_cast
  ring

/-- **[P0.FP.2d2] Two-factor Feynman integrand** `t^{a−1} (1 − t)^{b−1} (t A + (1 − t) B)^{−(a+b)}`.
-/
noncomputable def feynTwoIntegrand (A B : ℝ) (a b : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * ((1 - t : ℝ) : ℂ) ^ (b - 1) *
    ((t * A + (1 - t) * B : ℝ) : ℂ) ^ (-(a + b))

/-- **[P0.FP.2] Two-factor Feynman parametrization with general powers.** For `A, B > 0` and `Re a,
Re b > 0` the integrand is integrable on `(0, 1)` and
`∫₀¹ t^{a−1}(1 − t)^{b−1}(t A + (1 − t) B)^{−(a+b)} dt = Γ(a)Γ(b)/Γ(a + b) · A^{−a} B^{−b}`. -/
theorem feynman_two_pow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {a b : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) :
    IntegrableOn (feynTwoIntegrand A B a b) (Ioo 0 1) ∧
    ∫ t in Ioo (0 : ℝ) 1, feynTwoIntegrand A B a b t =
      Gamma a * Gamma b / Gamma (a + b) * ((A : ℂ) ^ (-a) * (B : ℂ) ^ (-b)) := by
  have hpt : ∀ s ∈ Ioo (0 : ℝ) 1, |A * B / (A * (1 - s) + B * s) ^ 2| •
      feynTwoIntegrand A B a b (feynSub A B s) =
      (A : ℂ) ^ (-a) * (B : ℂ) ^ (-b) * ((s : ℂ) ^ (a - 1) * (1 - (s : ℂ)) ^ (b - 1)) :=
    fun s hs => feynSub_pointwise hA hB a b s hs
  have hbeta := betaIntegral_convergent ha hb
  have hbetaI : IntegrableOn (fun s : ℝ => (s : ℂ) ^ (a - 1) * (1 - (s : ℂ)) ^ (b - 1))
      (Ioo 0 1) := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hbeta
  rw [← image_feynSub hA hB,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (hasDerivWithinAt_feynSub hA hB) (injOn_feynSub hA hB),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (hasDerivWithinAt_feynSub hA hB) (injOn_feynSub hA hB),
    integrableOn_congr_fun hpt measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo hpt]
  refine ⟨hbetaI.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← betaIntegral,
    betaIntegral_eq_Gamma_mul_div _ _ ha hb]
  ring

/-- **[P0.FP.d1] Splitting the last barycentric coordinate:** `(y₀, …, y_n) ↦ (y₀, …, y_{n−1}, t
y_n, (1 − t) y_n)`. -/
noncomputable def simplexSplit (n : ℕ) (y : Fin (n + 1) → ℝ) (t : ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc (Function.update y (Fin.last n) (t * y (Fin.last n))) ((1 - t) * y (Fin.last n))

/-- **[P0.FP.d2]** The Jacobian `y_n` of [P0.FP.d1] (as an `ℝ≥0` density). -/
noncomputable def simplexDensity (n : ℕ) (y : Fin (n + 1) → ℝ) : ℝ≥0 :=
  Real.toNNReal (y (Fin.last n))

/-- **[P0.FP.d3] Measure on the standard simplex** `Δ_n = {x ∈ ℝ^{n+1} : xᵢ ≥ 0, Σ xᵢ = 1}`, defined
recursively: `Δ₀` is the point `1`, and `Δ_{n+1}` is the image of `(0, 1) × Δ_n` under
[P0.FP.d1] with density `y_n`. In barycentric terms this is the measure `∏ dxᵢ δ(1 − Σ xᵢ)` of the
physics literature (the Jacobian of `(t, y) ↦ x` is `y_n`); the identification with the
`n`-dimensional Lebesgue measure of the projected simplex is not proved here and is not needed.
The recursive form is chosen because it reduces Fubini and the induction step of [P0.FP.1] to
`Measure.prod`, `withDensity` and `Measure.map`. -/
noncomputable def simplexMeasure : (n : ℕ) → Measure (Fin (n + 1) → ℝ)
  | 0 => Measure.dirac fun _ => 1
  | n + 1 => Measure.map (fun p : ℝ × (Fin (n + 1) → ℝ) => simplexSplit n p.2 p.1)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((simplexMeasure n).withDensity fun y => (simplexDensity n y : ℝ≥0∞)))

/-- **[P0.FP.d3a]** The simplex measure is s-finite. -/
instance sFinite_simplexMeasure (n : ℕ) : SFinite (simplexMeasure n) := by
  induction n with
  | zero => simp only [simplexMeasure]; infer_instance
  | succ n ih => simp only [simplexMeasure]; infer_instance

/-- **[P0.FP.s1]** The splitting map is measurable. -/
theorem measurable_simplexSplit (n : ℕ) :
    Measurable fun p : ℝ × (Fin (n + 1) → ℝ) => simplexSplit n p.2 p.1 := by
  unfold simplexSplit
  fun_prop


/-- **[P0.FP.s2]** The density is measurable. -/
theorem measurable_simplexDensity (n : ℕ) :
    Measurable fun y : Fin (n + 1) → ℝ => (simplexDensity n y : ℝ≥0∞) := by
  unfold simplexDensity; fun_prop

/-- **[P0.FP.s3]** The open simplex `{xᵢ > 0, Σ xᵢ = 1}` is measurable. -/
theorem measurableSet_simplexSupport (n : ℕ) :
    MeasurableSet {x : Fin (n + 1) → ℝ | (∀ i, 0 < x i) ∧ ∑ i, x i = 1} := by
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

/-- **[P0.FP.s4]** Splitting preserves positivity for `t ∈ (0, 1)`. -/
theorem simplexSplit_pos {n : ℕ} {y : Fin (n + 1) → ℝ} (hy : ∀ i, 0 < y i) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ i, 0 < simplexSplit n y t i := by
  intro i
  obtain ⟨h0, h1⟩ := ht
  have hl := hy (Fin.last n)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [simplexSplit, Fin.snoc_last]; nlinarith
  · simp only [simplexSplit, Fin.snoc_castSucc]
    rcases eq_or_ne j (Fin.last n) with rfl | hj
    · simp only [Function.update_self]; positivity
    · rw [Function.update_of_ne hj]; exact hy j

/-- **[P0.FP.s5]** Splitting preserves the coordinate sum. -/
theorem sum_simplexSplit (n : ℕ) (y : Fin (n + 1) → ℝ) (t : ℝ) :
    ∑ i, simplexSplit n y t i = ∑ i, y i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := y)]
  simp only [simplexSplit, Fin.snoc_castSucc, Fin.snoc_last]
  have : ∀ j : Fin n, Function.update y (Fin.last n) (t * y (Fin.last n)) j.castSucc =
      y j.castSucc := fun j => Function.update_of_ne (Fin.castSucc_lt_last j).ne _ _
  simp only [this, Function.update_self]
  ring

/-- **[P0.FP.s6] Support.** Almost every point of the simplex measure has positive coordinates
summing to `1`. -/
theorem ae_simplexMeasure (n : ℕ) :
    ∀ᵐ x ∂simplexMeasure n, (∀ i, 0 < x i) ∧ ∑ i, x i = 1 := by
  induction n with
  | zero =>
    simp only [simplexMeasure]
    rw [ae_dirac_iff (measurableSet_simplexSupport 0)]
    simp
  | succ n ih =>
    simp only [simplexMeasure]
    rw [ae_map_iff (measurable_simplexSplit n).aemeasurable (measurableSet_simplexSupport _)]
    have h1 : ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((simplexMeasure n).withDensity fun y => (simplexDensity n y : ℝ≥0∞)),
        p.1 ∈ Ioo (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((simplexMeasure n).withDensity fun y => (simplexDensity n y : ℝ≥0∞)),
        (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i = 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ((withDensity_absolutelyContinuous _ _).ae_le ih)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨simplexSplit_pos hp2.1 hp1, by rw [sum_simplexSplit, hp2.2]⟩

/-- **[P0.FP.s7]** Lower integrals over `Δ_{n+1}` as iterated integrals over `(0, 1)` and `Δ_n`. -/
theorem lintegral_simplexMeasure_succ (n : ℕ) {F : (Fin (n + 2) → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂simplexMeasure (n + 1) = ∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (y (Fin.last n)) * F (simplexSplit n y t) ∂simplexMeasure n := by
  simp only [simplexMeasure]
  rw [lintegral_map hF (measurable_simplexSplit n),
    lintegral_prod (fun p => F (simplexSplit n p.2 p.1))
      (hF.comp (measurable_simplexSplit n)).aemeasurable]
  refine lintegral_congr fun t => ?_
  have hm : Measurable fun y => F (simplexSplit n y t) :=
    hF.comp ((measurable_simplexSplit n).comp (measurable_prodMk_left (x := t)))
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_simplexDensity n) hm

/-- **[P0.FP.s8]** Integrals over `Δ_{n+1}` as iterated integrals over `(0, 1)` and `Δ_n`. -/
theorem integral_simplexMeasure_succ (n : ℕ) {F : (Fin (n + 2) → ℝ) → ℂ}
    (hF : Integrable F (simplexMeasure (n + 1))) :
    ∫ x, F x ∂simplexMeasure (n + 1) = ∫ t in Ioo (0 : ℝ) 1,
      ∫ y, (y (Fin.last n) : ℂ) * F (simplexSplit n y t) ∂simplexMeasure n := by
  have hF' := hF
  simp only [simplexMeasure] at hF' ⊢
  have hm := (measurable_simplexSplit n).aemeasurable
    (μ := (volume.restrict (Ioo (0 : ℝ) 1)).prod
        ((simplexMeasure n).withDensity fun y => (simplexDensity n y : ℝ≥0∞)))
  rw [integral_map hm hF'.aestronglyMeasurable]
  rw [integrable_map_measure hF'.aestronglyMeasurable hm] at hF'
  rw [integral_prod (fun p => F (simplexSplit n p.2 p.1)) hF']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [integral_withDensity_eq_integral_smul (by unfold simplexDensity; fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexMeasure n] with y hy
  simp only [simplexDensity, NNReal.smul_def, Real.coe_toNNReal _ (hy.1 _).le, real_smul]

/-- **[P0.FP.d4]** Merging the last two entries by addition: `(β₀, …, β_{n−1}, β_n + β_{n+1})`. -/
def mergeLast {α : Type*} [Add α] (n : ℕ) (β : Fin (n + 2) → α) : Fin (n + 1) → α :=
  Fin.snoc (fun k : Fin n => β k.castSucc.castSucc)
    (β (Fin.last n).castSucc + β (Fin.last (n + 1)))

/-- **[P0.FP.s9]** Splitting leaves the first coordinates unchanged. -/
theorem simplexSplit_castSucc_castSucc (n : ℕ) (y : Fin (n + 1) → ℝ) (t : ℝ) (k : Fin n) :
    simplexSplit n y t k.castSucc.castSucc = y k.castSucc := by
  simp only [simplexSplit, Fin.snoc_castSucc]
  exact Function.update_of_ne (Fin.castSucc_lt_last k).ne _ _

/-- **[P0.FP.s10]** The next-to-last coordinate after splitting is `t y_n`. -/
theorem simplexSplit_last_castSucc (n : ℕ) (y : Fin (n + 1) → ℝ) (t : ℝ) :
    simplexSplit n y t (Fin.last n).castSucc = t * y (Fin.last n) := by
  simp [simplexSplit]

/-- **[P0.FP.s11]** The last coordinate after splitting is `(1 − t) y_n`. -/
theorem simplexSplit_last (n : ℕ) (y : Fin (n + 1) → ℝ) (t : ℝ) :
    simplexSplit n y t (Fin.last (n + 1)) = (1 - t) * y (Fin.last n) := by
  simp [simplexSplit]

/-- **[P0.FP.s12]** Pointwise identity for the Dirichlet weight under splitting (real exponents). -/
theorem dirichlet_pointwise_real (n : ℕ) (β : Fin (n + 2) → ℝ) {y : Fin (n + 1) → ℝ}
    (hy : ∀ i, 0 < y i) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    y (Fin.last n) * ∏ i, simplexSplit n y t i ^ (β i - 1) =
      (t ^ (β (Fin.last n).castSucc - 1) * (1 - t) ^ (β (Fin.last (n + 1)) - 1)) *
        ∏ j, y j ^ (mergeLast n β j - 1) := by
  obtain ⟨h0, h1⟩ := ht
  have hl := hy (Fin.last n)
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [simplexSplit_castSucc_castSucc, simplexSplit_last_castSucc, simplexSplit_last,
    mergeLast, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Real.mul_rpow h0.le hl.le, Real.mul_rpow (by linarith) hl.le]
  have e : y (Fin.last n) ^ (β (Fin.last n).castSucc + β (Fin.last (n + 1)) - 1) =
      y (Fin.last n) ^ (1 : ℝ) * y (Fin.last n) ^ (β (Fin.last n).castSucc - 1) *
        y (Fin.last n) ^ (β (Fin.last (n + 1)) - 1) := by
    rw [← Real.rpow_add hl, ← Real.rpow_add hl]; ring_nf
  rw [e, Real.rpow_one]; ring

/-- **[P0.FP.s13]** The Dirichlet weight is measurable. -/
theorem measurable_prod_rpow (n : ℕ) (β : Fin (n + 1) → ℝ) :
    Measurable fun x : Fin (n + 1) → ℝ => ∏ i, ENNReal.ofReal (x i ^ (β i - 1)) := by
  fun_prop

/-- **[P0.FP.s14]** The real Beta integrand has finite lower integral on `(0, 1)`. -/
theorem beta_lintegral_lt_top {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1) * (1 - t) ^ (q - 1)) < ⊤ := by
  have hc := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (betaIntegral_convergent (u := (p : ℂ)) (v := (q : ℂ)) (by simpa using hp)
      (by simpa using hq))
  have hn : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)‖)
      (Ioo 0 1) := hc.norm
  have heq : EqOn (fun t : ℝ => ‖(t : ℂ) ^ ((p : ℂ) - 1) * (1 - (t : ℂ)) ^ ((q : ℂ) - 1)‖)
      (fun t => t ^ (p - 1) * (1 - t) ^ (q - 1)) (Ioo 0 1) := by
    intro t ⟨h0, h1⟩
    simp only [norm_mul]
    rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
      norm_cpow_eq_rpow_re_of_pos h0, norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp
  rw [integrableOn_congr_fun heq measurableSet_Ioo] at hn
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1) * (1 - t) ^ (q - 1))
      ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖t ^ (p - 1) * (1 - t) ^ (q - 1)‖ₑ :=
        lintegral_mono fun t => ENNReal.ofReal_le_of_le_toReal (by
          rw [toReal_eNorm]; exact le_abs_self _)
    _ < ⊤ := hn.2

/-- **[P0.FP.s15] Dirichlet integral is finite:** `∫_{Δ_n} ∏ xᵢ^{βᵢ−1} < ∞` for `βᵢ > 0`. -/
theorem dirichlet_lintegral_lt_top (n : ℕ) (β : Fin (n + 1) → ℝ) (hβ : ∀ i, 0 < β i) :
    ∫⁻ x, ∏ i, ENNReal.ofReal (x i ^ (β i - 1)) ∂simplexMeasure n < ⊤ := by
  induction n with
  | zero =>
    simp only [simplexMeasure]
    rw [lintegral_dirac' _ (measurable_prod_rpow 0 β)]
    simp
  | succ n ih =>
    rw [lintegral_simplexMeasure_succ n (measurable_prod_rpow _ β)]
    have hβ' : ∀ j, 0 < mergeLast n β j := by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [mergeLast, Fin.snoc_last]
        linarith [hβ (Fin.last n).castSucc, hβ (Fin.last (n + 1))]
      · simp only [mergeLast, Fin.snoc_castSucc]; exact hβ _
    have key : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫⁻ y, ENNReal.ofReal (y (Fin.last n)) *
          ∏ i, ENNReal.ofReal (simplexSplit n y t i ^ (β i - 1)) ∂simplexMeasure n =
        ENNReal.ofReal (t ^ (β (Fin.last n).castSucc - 1) *
          (1 - t) ^ (β (Fin.last (n + 1)) - 1)) *
          ∫⁻ y, ∏ j, ENNReal.ofReal (y j ^ (mergeLast n β j - 1)) ∂simplexMeasure n := by
      intro t ht
      rw [← lintegral_const_mul _ (measurable_prod_rpow _ _)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_simplexMeasure n] with y hy
      have hs := simplexSplit_pos hy.1 ht
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.rpow_pos_of_pos (hs i) _).le),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.rpow_pos_of_pos (hy.1 i) _).le),
        ← ENNReal.ofReal_mul (hy.1 _).le, ← ENNReal.ofReal_mul (by
          have := ht.1; have := ht.2
          exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)),
        dirichlet_pointwise_real n β hy.1 ht]
    rw [setLIntegral_congr_fun measurableSet_Ioo key, lintegral_mul_const' _ _ (ih _ hβ').ne]
    exact ENNReal.mul_lt_top (beta_lintegral_lt_top (hβ _) (hβ _)) (ih _ hβ')

/-- **[P0.FP.d5] Feynman-parameter weight** `∏ xᵢ^{bᵢ−1}`. -/
noncomputable def feynWeight {n : ℕ} (b : Fin (n + 1) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  ∏ i, (x i : ℂ) ^ (b i - 1)

/-- **[P0.FP.d6] Feynman-parameter integrand** `∏ xᵢ^{bᵢ−1} (Σ xᵢ Aᵢ)^{−Σ bᵢ}`. -/
noncomputable def feynIntegrand {n : ℕ} (A : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℂ)
    (x : Fin (n + 1) → ℝ) : ℂ :=
  feynWeight b x * ((∑ i, x i * A i : ℝ) : ℂ) ^ (-(∑ i, b i))

/-- **[P0.FP.s16]** The Feynman-parameter integrand is measurable. -/
theorem measurable_feynIntegrand {n : ℕ} (A : Fin (n + 1) → ℝ) (b : Fin (n + 1) → ℂ) :
    Measurable (feynIntegrand A b) := by
  unfold feynIntegrand feynWeight
  fun_prop

/-- **[P0.FP.s17]** For `Aᵢ > 0` and `Re bᵢ > 0` the Feynman-parameter integrand is integrable on
the simplex. -/
theorem integrable_feynIntegrand {n : ℕ} {A : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hA : ∀ i, 0 < A i) (hb : ∀ i, 0 < (b i).re) :
    Integrable (feynIntegrand A b) (simplexMeasure n) := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ A ⟨0, Finset.mem_univ _⟩
  set m := A i₀
  have hm : 0 < m := hA i₀
  set β : Fin (n + 1) → ℝ := fun i => (b i).re
  have hg : Integrable (fun x : Fin (n + 1) → ℝ => ∏ i, x i ^ (β i - 1)) (simplexMeasure n) := by
    have hmeas : Measurable fun x : Fin (n + 1) → ℝ => ∏ i, x i ^ (β i - 1) := by fun_prop
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · calc ∫⁻ x, ENNReal.ofReal (∏ i, x i ^ (β i - 1)) ∂simplexMeasure n
          = ∫⁻ x, ∏ i, ENNReal.ofReal (x i ^ (β i - 1)) ∂simplexMeasure n := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_simplexMeasure n] with x hx
            exact ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.rpow_pos_of_pos (hx.1 i) _).le
        _ < ⊤ := dirichlet_lintegral_lt_top n β hb
    · filter_upwards [ae_simplexMeasure n] with x hx
      exact Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hx.1 i) _).le
  refine (hg.const_mul (m ^ (-(∑ i, b i).re))).mono'
    (measurable_feynIntegrand A b).aestronglyMeasurable ?_
  filter_upwards [ae_simplexMeasure n] with x hx
  have hS : m ≤ ∑ i, x i * A i := by
    calc m = ∑ i, x i * m := by rw [← Finset.sum_mul, hx.2, one_mul]
      _ ≤ ∑ i, x i * A i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ _)) (hx.1 i).le
  have hBre : 0 ≤ (∑ i, b i).re := by
    rw [re_sum]; exact Finset.sum_nonneg fun i _ => (hb i).le
  simp only [feynIntegrand, feynWeight, norm_mul, norm_prod]
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith), mul_comm]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [neg_re]
    exact Real.rpow_le_rpow_of_nonpos hm hS (by linarith)
  · refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [norm_cpow_eq_rpow_re_of_pos (hx.1 i)]
    simp [β]

/-- **[P0.FP.d7]** Merging the last two masses: `(A₀, …, A_{n−1}, t A_n + (1 − t) A_{n+1})`. -/
noncomputable def mergeLastA (n : ℕ) (A : Fin (n + 2) → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun k : Fin n => A k.castSucc.castSucc)
    (t * A (Fin.last n).castSucc + (1 - t) * A (Fin.last (n + 1)))

/-- **[P0.FP.s18]** Merging preserves the sum of the powers. -/
theorem sum_mergeLast (n : ℕ) (b : Fin (n + 2) → ℂ) : ∑ j, mergeLast n b j = ∑ i, b i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := b),
    Fin.sum_univ_castSucc (f := fun i => b (Fin.castSucc i))]
  simp only [mergeLast, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- **[P0.FP.s19]** `Σ xᵢ Aᵢ` after splitting equals `Σ yⱼ A′ⱼ` with merged masses. -/
theorem sum_split_mul (n : ℕ) (A : Fin (n + 2) → ℝ) (y : Fin (n + 1) → ℝ) (t : ℝ) :
    ∑ i, simplexSplit n y t i * A i = ∑ j, y j * mergeLastA n A t j := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun j => y j * _)]
  simp only [simplexSplit_castSucc_castSucc, simplexSplit_last_castSucc, simplexSplit_last,
    mergeLastA, Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- **[P0.FP.s20]** Pointwise identity for the Feynman weight under splitting (complex exponents).
-/
theorem feyn_pointwise (n : ℕ) (b : Fin (n + 2) → ℂ) {y : Fin (n + 1) → ℝ}
    (hy : ∀ i, 0 < y i) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (y (Fin.last n) : ℂ) * feynWeight b (simplexSplit n y t) =
      ((t : ℂ) ^ (b (Fin.last n).castSucc - 1) *
        ((1 - t : ℝ) : ℂ) ^ (b (Fin.last (n + 1)) - 1)) *
        feynWeight (mergeLast n b) y := by
  obtain ⟨h0, h1⟩ := ht
  have hl := hy (Fin.last n)
  have hlc : (y (Fin.last n) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold feynWeight
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [simplexSplit_castSucc_castSucc, simplexSplit_last_castSucc, simplexSplit_last,
    mergeLast, Fin.snoc_castSucc, Fin.snoc_last]
  rw [ofReal_mul, ofReal_mul, mul_cpow_ofReal_nonneg h0.le hl.le,
    mul_cpow_ofReal_nonneg (by linarith) hl.le]
  have e : (y (Fin.last n) : ℂ) ^ (b (Fin.last n).castSucc + b (Fin.last (n + 1)) - 1) =
      (y (Fin.last n) : ℂ) ^ (1 : ℂ) * (y (Fin.last n) : ℂ) ^ (b (Fin.last n).castSucc - 1) *
        (y (Fin.last n) : ℂ) ^ (b (Fin.last (n + 1)) - 1) := by
    rw [← cpow_add _ _ hlc, ← cpow_add _ _ hlc]; ring_nf
  rw [e, cpow_one]; ring

/-- **[P0.FP.s21]** The product of propagators with merged masses. -/
theorem prod_mergeLastA_cpow (n : ℕ) (A : Fin (n + 2) → ℝ) (b : Fin (n + 2) → ℂ) (t : ℝ) :
    ∏ j, (mergeLastA n A t j : ℂ) ^ (-mergeLast n b j) =
      (∏ k : Fin n, (A k.castSucc.castSucc : ℂ) ^ (-b k.castSucc.castSucc)) *
        ((t * A (Fin.last n).castSucc + (1 - t) * A (Fin.last (n + 1)) : ℝ) : ℂ) ^
          (-(b (Fin.last n).castSucc + b (Fin.last (n + 1)))) := by
  rw [Fin.prod_univ_castSucc]
  simp only [mergeLastA, mergeLast, Fin.snoc_castSucc, Fin.snoc_last]

/-- **[P0.FP.1] General Feynman parametrization** (`n + 1` factors). For `Aᵢ > 0` and `Re bᵢ > 0`,
`∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Aᵢ)^{−Σb} = ∏Γ(bᵢ)/Γ(Σb) · ∏ Aᵢ^{−bᵢ}`.
Proof: induction on `n`, merging the last two factors with [P0.FP.2]. -/
theorem integral_feynIntegrand (n : ℕ) {A : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hA : ∀ i, 0 < A i) (hb : ∀ i, 0 < (b i).re) :
    ∫ x, feynIntegrand A b x ∂simplexMeasure n =
      (∏ i, Gamma (b i)) / Gamma (∑ i, b i) * ∏ i, (A i : ℂ) ^ (-b i) := by
  induction n with
  | zero =>
    simp only [simplexMeasure]
    rw [integral_dirac]
    simp only [feynIntegrand, feynWeight, Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, ofReal_one, one_cpow, Finset.prod_const_one, one_mul, Finset.sum_singleton,
      Finset.prod_singleton]
    rw [div_self (Gamma_ne_zero_of_re_pos (hb 0)), one_mul]
  | succ n ih =>
    rw [integral_simplexMeasure_succ n (integrable_feynIntegrand hA hb)]
    set c := b (Fin.last n).castSucc
    set d := b (Fin.last (n + 1))
    have hb' : ∀ j, 0 < (mergeLast n b j).re := by
      intro j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [mergeLast, Fin.snoc_last, add_re]
        linarith [hb (Fin.last n).castSucc, hb (Fin.last (n + 1))]
      · simp only [mergeLast, Fin.snoc_castSucc]; exact hb _
    have hA' : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, 0 < mergeLastA n A t j := by
      intro t ⟨h0, h1⟩ j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [mergeLastA, Fin.snoc_last]
        nlinarith [hA (Fin.last n).castSucc, hA (Fin.last (n + 1))]
      · simp only [mergeLastA, Fin.snoc_castSucc]; exact hA _
    set K := (∏ j, Gamma (mergeLast n b j)) / Gamma (∑ j, mergeLast n b j) *
      ∏ k : Fin n, (A k.castSucc.castSucc : ℂ) ^ (-b k.castSucc.castSucc)
    have key : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫ y, (y (Fin.last n) : ℂ) * feynIntegrand A b (simplexSplit n y t) ∂simplexMeasure n =
          K * feynTwoIntegrand (A (Fin.last n).castSucc) (A (Fin.last (n + 1))) c d t := by
      intro t ht
      have h := ih (hA' t ht) hb'
      have e : ∫ y, (y (Fin.last n) : ℂ) * feynIntegrand A b (simplexSplit n y t)
            ∂simplexMeasure n =
          ((t : ℂ) ^ (c - 1) * ((1 - t : ℝ) : ℂ) ^ (d - 1)) *
            ∫ y, feynIntegrand (mergeLastA n A t) (mergeLast n b) y ∂simplexMeasure n := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_simplexMeasure n] with y hy
        simp only [feynIntegrand]
        rw [← mul_assoc, feyn_pointwise n b hy.1 ht, sum_split_mul, sum_mergeLast]
        ring
      rw [e, h, prod_mergeLastA_cpow, sum_mergeLast]
      simp only [K, feynTwoIntegrand, sum_mergeLast]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo key, integral_const_mul,
      (feynman_two_pow (hA _) (hA _) (hb _) (hb _)).2]
    have hcd : Gamma (c + d) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      rw [add_re]; linarith [hb (Fin.last n).castSucc, hb (Fin.last (n + 1))])
    simp only [K, sum_mergeLast]
    rw [Fin.prod_univ_castSucc (f := fun j => Gamma (mergeLast n b j))]
    simp only [mergeLast, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.prod_univ_castSucc (f := fun i => Gamma (b i)),
      Fin.prod_univ_castSucc (f := fun i => Gamma (b (Fin.castSucc i))),
      Fin.prod_univ_castSucc (f := fun i => (A i : ℂ) ^ (-b i)),
      Fin.prod_univ_castSucc (f := fun i => (A (Fin.castSucc i) : ℂ) ^ (-b (Fin.castSucc i)))]
    have hcd' : Gamma (b (Fin.last n).castSucc + b (Fin.last (n + 1))) ≠ 0 := hcd
    field_simp

/-- **[P0.FP.1a] General Feynman parametrization, standard form.** For `Aᵢ > 0`, `Re bᵢ > 0`:
`∏ Aᵢ^{−bᵢ} = Γ(Σb)/∏Γ(bᵢ) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Aᵢ)^{−Σb}`. -/
theorem feynman_simplex (n : ℕ) {A : Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℂ}
    (hA : ∀ i, 0 < A i) (hb : ∀ i, 0 < (b i).re) :
    ∏ i, (A i : ℂ) ^ (-b i) =
      Gamma (∑ i, b i) / (∏ i, Gamma (b i)) * ∫ x, feynIntegrand A b x ∂simplexMeasure n := by
  have hB : Gamma (∑ i, b i) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [re_sum]
    exact Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty)
  have hP : ∏ i, Gamma (b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero_of_re_pos (hb i)
  rw [integral_feynIntegrand n hA hb]
  field_simp

end DISFact.DR
