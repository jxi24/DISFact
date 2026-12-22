import DISFact.DimReg.SplitLebesgue
import DISFact.DimReg.RadialProduct
import DISFact.DimReg.WilsonProof

/-!
# P0a.4: agreement with Lebesgue integration (abstract rungs)

Lemma ladder: `NOTES/blockers/B98.md`. This file holds the abstract rungs: interpolation of power
weights ([P0a.4.1]), analyticity of a piece integral on a strip where the weighted lift is integrable
([P0a.4.2]), and the version of [P0a.4g] with strip integrability in place of analyticity
([P0a.4.4]).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0a.4.0] Weighted lift** `(v, ρ) ↦ ρ^{s−r−1} f(v, ρ)` on `ℝʳ × ℝ`: the integrand of the
parallel-space integral of the radial integral in dimension `s − r`. -/
noncomputable def weightedLift (r : ℕ) (f : DRIntegrand r) (s : ℂ) :
    EuclideanSpace ℝ (Fin r) × ℝ → ℂ :=
  fun x => (x.2 : ℂ) ^ (s - r - 1) * f x.1 x.2

/-- **[P0a.4.1a] Pointwise interpolation of power weights.** For `t > 0` and
`σ₁ ≤ Re s ≤ σ₂`, `|t^{s−c} y| ≤ |t^{σ₁−c} y| + |t^{σ₂−c} y|`. -/
theorem norm_cpow_mul_le_add {t : ℝ} (ht : 0 < t) (y c : ℂ) {σ₁ σ₂ : ℝ} {s : ℂ}
    (hs₁ : σ₁ ≤ s.re) (hs₂ : s.re ≤ σ₂) :
    ‖(t : ℂ) ^ (s - c) * y‖ ≤
      ‖(t : ℂ) ^ ((σ₁ : ℂ) - c) * y‖ + ‖(t : ℂ) ^ ((σ₂ : ℂ) - c) * y‖ := by
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.ofReal_re]
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht h (show σ₁ - c.re ≤ s.re - c.re by linarith)
    have := Real.rpow_nonneg ht.le (σ₂ - c.re)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show s.re - c.re ≤ σ₂ - c.re by linarith)
    have := Real.rpow_nonneg ht.le (σ₁ - c.re)
    linarith

/-- **[P0a.4.1] Interpolation of power weights.** If `ρ > 0` a.e. and `ρ^{σᵢ−c} g` is integrable
for `i = 1, 2`, then `ρ^{s−c} g` is integrable for `σ₁ ≤ Re s ≤ σ₂`. -/
theorem integrable_cpow_mul_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρm : Measurable ρ) (hρ : ∀ᵐ x ∂μ, 0 < ρ x) {g : α → ℂ} (c : ℂ)
    {σ₁ σ₂ : ℝ} {s : ℂ} (hs₁ : σ₁ ≤ s.re) (hs₂ : s.re ≤ σ₂)
    (h₁ : Integrable (fun x => (ρ x : ℂ) ^ ((σ₁ : ℂ) - c) * g x) μ)
    (h₂ : Integrable (fun x => (ρ x : ℂ) ^ ((σ₂ : ℂ) - c) * g x) μ) :
    Integrable (fun x => (ρ x : ℂ) ^ (s - c) * g x) μ := by
  refine (h₁.norm.add h₂.norm).mono' ?_ ?_
  · have hm : AEStronglyMeasurable (fun x => (ρ x : ℂ) ^ (s - σ₁)) μ :=
      ((Complex.measurable_ofReal.comp hρm).pow_const _).aestronglyMeasurable
    refine (hm.mul h₁.aestronglyMeasurable).congr ?_
    filter_upwards [hρ] with x hx
    have hx0 : (ρ x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hx0]
    congr 2
    ring
  · filter_upwards [hρ] with x hx
    exact norm_cpow_mul_le_add hx _ _ hs₁ hs₂

/-- **[P0a.4.1b]** The weighted lift with exponent `s − (r + 1)`. -/
theorem weightedLift_eq (r : ℕ) (f : DRIntegrand r) (s : ℂ) :
    weightedLift r f s = fun x => (x.2 : ℂ) ^ (s - ((r : ℂ) + 1)) * f x.1 x.2 := by
  funext x
  simp only [weightedLift, sub_sub]

/-- **[P0a.4.2] A piece integral is analytic where the weighted lift is integrable.** If the
profiles of `f` are radially admissible and the weighted lift is integrable on `A × (0, ∞)` at
`σ₁` and at `σ₂`, the piece integral over `A` is analytic on the strip `σ₁ < Re s < σ₂`. -/
theorem analyticAt_pieceIntegral_of_weighted {r : ℕ} {f : DRIntegrand r}
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v)))
    {A : Set (EuclideanSpace ℝ (Fin r))} (hA : MeasurableSet A) {σ₁ σ₂ : ℝ}
    (h₁ : IntegrableOn (weightedLift r f σ₁) (A ×ˢ Ioi 0))
    (h₂ : IntegrableOn (weightedLift r f σ₂) (A ×ˢ Ioi 0))
    {s₀ : ℂ} (hs₁ : σ₁ < s₀.re) (hs₂ : s₀.re < σ₂) :
    AnalyticAt ℂ (pieceIntegral r f A) s₀ := by
  set μ := (volume.restrict A).prod (volume.restrict (Ioi (0 : ℝ)))
  have hμ : μ = volume.restrict (A ×ˢ Ioi 0) := by
    show (volume.restrict A).prod (volume.restrict (Ioi (0 : ℝ))) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  rw [IntegrableOn, ← hμ] at h₁ h₂
  set V : Set ℂ := {s | σ₁ < s.re ∧ s.re < σ₂}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hρ : ∀ᵐ x ∂μ, 0 < x.2 := by
    rw [hμ]
    exact (ae_restrict_mem (hA.prod measurableSet_Ioi)).mono fun x hx => hx.2
  have hint : ∀ s ∈ V, Integrable (weightedLift r f s) μ := fun s hs => by
    rw [weightedLift_eq] at h₁ h₂ ⊢
    exact integrable_cpow_mul_of_le measurable_snd hρ _ hs.1.le hs.2.le h₁ h₂
  have heq : ∀ s ∈ V,
      pieceIntegral r f A s = sphereArea (s - r) * ∫ x, weightedLift r f s x ∂μ := by
    intro s hs
    rw [integral_prod _ (hint s hs), pieceIntegral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(hint s hs).prod_right_ae] with v hv
    obtain ⟨Av⟩ := hadm v
    rw [transverseDR, radialDRAny_eq Av, radialDR_eq_radialIntegral (s := s - r) Av one_pos hv]
    rfl
  have hI : DifferentiableOn ℂ (fun s => ∫ x, weightedLift r f s x ∂μ) V := by
    intro z hz
    obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV z hz
    refine (differentiableAt_integral_of_holo hR (h₁.norm.add h₂.norm)
      (fun w hw => (hint w (hRV hw)).aestronglyMeasurable) ?_ ?_).differentiableWithinAt
    · filter_upwards [hρ] with x hx
      have hx0 : (x.2 : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      intro w _
      exact ((((differentiableAt_id.sub_const _).sub_const _).const_cpow
        (Or.inl hx0)).mul_const _).differentiableWithinAt
    · filter_upwards [hρ] with x hx
      intro w hw
      simp only [weightedLift_eq]
      exact norm_cpow_mul_le_add hx _ _ (hRV hw).1.le (hRV hw).2.le
  have hG : AnalyticAt ℂ (fun s => sphereArea (s - r) * ∫ x, weightedLift r f s x ∂μ) s₀ := by
    refine DifferentiableOn.analyticAt (fun z hz => ?_) (hV.mem_nhds ⟨hs₁, hs₂⟩)
    exact (((analyticAt_sphereArea _).differentiableAt.comp z
      (differentiableAt_id.sub_const _)).mul
      ((hI z hz).differentiableAt (hV.mem_nhds hz))).differentiableWithinAt
  exact hG.congr (eventually_of_mem (hV.mem_nhds ⟨hs₁, hs₂⟩) fun s hs => (heq s hs).symm)

/-- **[P0a.4.3] The integrable lift gives the weighted lift at `σ = r + m`.** If
`(v, ρ) ↦ f(v, ρ)` is a.e. strongly measurable on `ℝʳ × (0, ∞)` and the lift
`(v, k) ↦ f(v, |k|)` to `ℝʳ × ℝᵐ` (`m ≥ 1`) is integrable, the weighted lift at `r + m` is
integrable on `ℝʳ × (0, ∞)` (Fubini and polar coordinates in `ℝᵐ`). -/
theorem integrableOn_weightedLift_natCast {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
      ((volume : Measure (EuclideanSpace ℝ (Fin r))).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    IntegrableOn (weightedLift r f ((r + m : ℕ) : ℂ)) (univ ×ˢ Ioi 0) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hμ : volume.restrict (univ ×ˢ Ioi (0 : ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin r))).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hμ]
  have hwm : AEStronglyMeasurable (weightedLift r f ((r + m : ℕ) : ℂ))
      ((volume : Measure (EuclideanSpace ℝ (Fin r))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (((Complex.measurable_ofReal.comp measurable_snd).pow_const _).aestronglyMeasurable).mul hmeas
  have hexp : ((r + m : ℕ) : ℂ) - r - 1 = (m : ℂ) - 1 := by push_cast; ring
  have hsecf : ∀ v, (fun y : ℝ => weightedLift r f ((r + m : ℕ) : ℂ) (v, y)) =
      fun t : ℝ => (t : ℂ) ^ ((m : ℂ) - 1) * f v t := fun v => by
    funext t; simp only [weightedLift, hexp]
  have hnorm : ∀ v, ∀ t ∈ Ioi (0 : ℝ),
      ‖weightedLift r f ((r + m : ℕ) : ℂ) (v, t)‖ = t ^ (m - 1) • ‖f v t‖ := by
    intro v t ht
    rw [congrFun (hsecf v) t, ← rpow_smul_eq_cpow_mul hm ht, norm_smul, smul_eq_mul,
      Real.norm_of_nonneg (pow_nonneg (le_of_lt ht) _)]
  set C : ℝ := m * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hC : 0 < C := by
    have : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hsec : ∀ v, (∫ k : EuclideanSpace ℝ (Fin m), ‖f v ‖k‖‖) =
      C * ∫ ρ in Ioi (0 : ℝ), ‖weightedLift r f ((r + m : ℕ) : ℂ) (v, ρ)‖ := by
    intro v
    rw [integral_fun_norm_addHaar volume (fun t => ‖f v t‖), finrank_euclideanSpace_fin,
      setIntegral_congr_fun measurableSet_Ioi (hnorm v), nsmul_eq_mul, smul_eq_mul, mul_assoc]
  refine (integrable_prod_iff hwm).mpr ⟨?_, ?_⟩
  · filter_upwards [hint.prod_right_ae] with v hv
    rw [integrable_fun_norm_addHaar (μ := volume) (f := f v), finrank_euclideanSpace_fin] at hv
    rw [hsecf v]
    exact hv.congr_fun (fun t ht => rpow_smul_eq_cpow_mul hm ht _) measurableSet_Ioi
  · refine (hint.integral_norm_prod_left.const_mul C⁻¹).congr (ae_of_all _ fun v => ?_)
    simp only
    rw [hsec v, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

/-- **[P0a.4.4] [P0a.4g] with strip integrability.** As [P0a.4g], with the analyticity of the two
pieces at `r + m` replaced by integrability of the weighted lift on `ℝʳ × (0, ∞)` at some
`σ₁ < r + m` and some `σ₂ > r + m` ([P0a.4.2]). -/
theorem radialDimReg_eq_lebesgue_of_strip (r m : ℕ) (hm : 1 ≤ m) {f : DRIntegrand r} {R₀ : ℝ}
    (hst : StableRadius r f R₀) (hadm : ∀ v, Nonempty (RadialAdmissible (f v))) {δ : ℝ}
    (hδ : 0 < δ)
    (hIR : MeromorphicOn (pieceIntegral r f (Metric.ball 0 R₀)) (rightHalf ((r + m : ℕ) - δ)))
    (hUV : MeromorphicOn (pieceIntegral r f (Metric.ball 0 R₀)ᶜ) (leftHalf ((r + m : ℕ) + δ)))
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ < ((r + m : ℕ) : ℝ)) (hσ₂ : ((r + m : ℕ) : ℝ) < σ₂)
    (h₁ : IntegrableOn (weightedLift r f σ₁) (univ ×ˢ Ioi 0))
    (h₂ : IntegrableOn (weightedLift r f σ₂) (univ ×ˢ Ioi 0))
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r f =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m), f x.1 ‖x.2‖ := by
  have hre : (((r + m : ℕ) : ℂ)).re = ((r + m : ℕ) : ℝ) := by simp
  have hp : ∀ {A : Set (EuclideanSpace ℝ (Fin r))}, MeasurableSet A →
      AnalyticAt ℂ (pieceIntegral r f A) ((r + m : ℕ) : ℂ) := fun hA =>
    analyticAt_pieceIntegral_of_weighted hadm hA
      (h₁.mono_set (prod_mono (subset_univ _) le_rfl))
      (h₂.mono_set (prod_mono (subset_univ _) le_rfl)) (by rw [hre]; exact hσ₁)
      (by rw [hre]; exact hσ₂)
  exact radialDimReg_eq_lebesgue_of_good r m hm hst hadm hδ hIR hUV
    (hp Metric.isOpen_ball.measurableSet) (hp Metric.isOpen_ball.measurableSet.compl) hint

/-- **[P0a.4.5a] Lists of measurable factors.** A product over a list of jointly measurable
factors is jointly measurable. -/
theorem measurable_list_prod_uncurry {r : ℕ} {ι : Type*} (l : List ι)
    (F : ι → EuclideanSpace ℝ (Fin r) → ℝ → ℂ)
    (hF : ∀ t ∈ l, Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => F t x.1 x.2) :
    Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => (l.map fun t => F t x.1 x.2).prod := by
  induction l with
  | nil => simpa using measurable_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hF a List.mem_cons_self).mul
      (ih fun t ht => hF t (List.mem_cons_of_mem _ ht))

/-- **[P0a.4.5b] Generators are jointly measurable.** -/
theorem measurable_uncurry_of_mem_wilsonGen {r : ℕ} {f : DRIntegrand r} (hf : f ∈ wilsonGen r) :
    Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2 := by
  obtain ⟨c, p, -, hg⟩ := hf
  have hT : ∀ g : DRIntegrand r, (Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => g x.1 x.2) →
      Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => translate (rescale g c) p x.1 x.2 := by
    intro g hg
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => (c • (x.1 + p), c * x.2) :=
      ((measurable_fst.add_const p).const_smul c).prodMk (measurable_snd.const_mul c)
    exact hg.comp hm
  rcases hg with rfl | ⟨l, ⟨-, rfl⟩ | ⟨l', -, rfl⟩⟩
  · refine hT _ ?_
    simp only [gaussian]
    fun_prop
  · refine hT _ ?_
    refine measurable_list_prod_uncurry l (fun t => propagatorIntegrand r t.1 t.2.1 t.2.2)
      fun t _ => ?_
    simp only [propagatorIntegrand]
    exact (Complex.measurable_ofReal.comp (by fun_prop)).pow_const _
  · refine hT _ ?_
    refine measurable_list_prod_uncurry l' (fun t => propagatorIntegrandC r t.1 t.2.1 t.2.2)
      fun t _ => ?_
    simp only [propagatorIntegrandC]
    exact ((Complex.measurable_ofReal.comp (by fun_prop)).add_const _).pow_const _

/-- **[P0a.4.5c] Admissible integrands are jointly measurable** (span induction from
[P0a.4.5b]). -/
theorem measurable_uncurry_of_mem_admissible {r : ℕ} {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r) :
    Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2 := by
  rw [radialDimReg_admissible_eq] at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact measurable_uncurry_of_mem_wilsonGen hg
  | zero => exact measurable_const
  | add g h _ _ hg hh => exact hg.add hh
  | smul a g _ hg => exact hg.const_mul a

/-- **[P0a.4.3'] [P0a.4.3] for admissible integrands.** -/
theorem integrableOn_weightedLift_of_mem_admissible {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    IntegrableOn (weightedLift r f ((r + m : ℕ) : ℂ)) (univ ×ˢ Ioi 0) :=
  integrableOn_weightedLift_natCast hm
    (measurable_uncurry_of_mem_admissible hf).aestronglyMeasurable hint

/-- **[P0a.4.8a] A continued piece is meromorphic on the continuation region.** If `G` continues
the piece over `A` from an open `H`, the literal piece integral is meromorphic at every point of
`H`. -/
theorem meromorphicAt_pieceIntegral_of_continues {r : ℕ} {f : DRIntegrand r}
    {A : Set (EuclideanSpace ℝ (Fin r))} {H : Set ℂ} (hH : IsOpen H) {G : ℂ → ℂ}
    (hG : ContinuesPiece r f A H G) {z : ℂ} (hz : z ∈ H) :
    MeromorphicAt (pieceIntegral r f A) z := by
  refine (hG.1 z (mem_univ z)).congr ?_
  have h2 := hG.2
  rw [Filter.Eventually, mem_codiscreteWithin] at h2
  have h3 := Filter.disjoint_principal_right.mp (h2 z hz)
  filter_upwards [h3, mem_nhdsWithin_of_mem_nhds (hH.mem_nhds hz)] with y h1 hy
  by_contra hne
  exact h1 ⟨hy, fun hS => hne hS.2⟩

/-- **[P0a.4.8b] [P0a.4g] from strip integrability and continuation regions.** Let `R₀` be a stable
radius, the profiles radially admissible, and the weighted lift integrable on `ℝʳ × (0, ∞)` at
`σ₁ < r + m < σ₂`. Suppose the ball piece at `R₀` is continued from a right half-plane
`Re s > σ_IR` with `σ_IR < σ₂`, and the outer piece from a left half-plane `Re s < σ_UV` with
`σ_UV > σ₁`. If the lift to `ℝʳ × ℝᵐ` is integrable, the regulated value in dimension `r + m`
is the Lebesgue integral. -/
theorem radialDimReg_eq_lebesgue_of_continues (r m : ℕ) (hm : 1 ≤ m) {f : DRIntegrand r}
    {R₀ : ℝ} (hst : StableRadius r f R₀) (hadm : ∀ v, Nonempty (RadialAdmissible (f v)))
    {σ₁ σ₂ σIR σUV : ℝ} (hσ₁ : σ₁ < ((r + m : ℕ) : ℝ)) (hσ₂ : ((r + m : ℕ) : ℝ) < σ₂)
    (hIRσ : σIR < σ₂) (hUVσ : σ₁ < σUV) {G₁ G₂ : ℂ → ℂ}
    (hG₁ : ContinuesPiece r f (Metric.ball 0 R₀) (rightHalf σIR) G₁)
    (hG₂ : ContinuesPiece r f (Metric.ball 0 R₀)ᶜ (leftHalf σUV) G₂)
    (h₁ : IntegrableOn (weightedLift r f σ₁) (univ ×ˢ Ioi 0))
    (h₂ : IntegrableOn (weightedLift r f σ₂) (univ ×ˢ Ioi 0))
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    radialDimReg.integral ((r + m : ℕ) : ℂ) r f =
      ∫ x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m), f x.1 ‖x.2‖ := by
  set δ := min (((r + m : ℕ) : ℝ) - σ₁) (σ₂ - ((r + m : ℕ) : ℝ))
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ₁ : δ ≤ ((r + m : ℕ) : ℝ) - σ₁ := min_le_left _ _
  have hδ₂ : δ ≤ σ₂ - ((r + m : ℕ) : ℝ) := min_le_right _ _
  have hp : ∀ {A : Set (EuclideanSpace ℝ (Fin r))}, MeasurableSet A → ∀ z : ℂ,
      σ₁ < z.re → z.re < σ₂ → MeromorphicAt (pieceIntegral r f A) z := fun hA z hz₁ hz₂ =>
    (analyticAt_pieceIntegral_of_weighted hadm hA
      (h₁.mono_set (prod_mono (subset_univ _) le_rfl))
      (h₂.mono_set (prod_mono (subset_univ _) le_rfl)) hz₁ hz₂).meromorphicAt
  refine radialDimReg_eq_lebesgue_of_strip r m hm hst hadm hδ ?_ ?_ hσ₁ hσ₂ h₁ h₂ hint
  · intro z hz
    change ((r + m : ℕ) : ℝ) - δ < z.re at hz
    rcases lt_or_ge z.re σ₂ with h | h
    · exact hp Metric.isOpen_ball.measurableSet z (by linarith) h
    · exact meromorphicAt_pieceIntegral_of_continues (isOpen_rightHalf σIR) hG₁
        (show σIR < z.re by linarith)
  · intro z hz
    change z.re < ((r + m : ℕ) : ℝ) + δ at hz
    rcases lt_or_ge σ₁ z.re with h | h
    · exact hp Metric.isOpen_ball.measurableSet.compl z h (by linarith)
    · exact meromorphicAt_pieceIntegral_of_continues (isOpen_leftHalf σUV) hG₂
        (show z.re < σUV by linarith)

end DR

end DISFact
