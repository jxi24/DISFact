import DISFact.DimReg.LebesgueProof
import DISFact.DimReg.Endpoint
import DISFact.DimReg.LebesgueProofTail
import DISFact.DimReg.LebesgueProofMargin

/-!
# P0a.4: the IR rung (ball piece continued past the margin)

Lemma ladder: `NOTES/blockers/B98.md`. The transverse continuation at `v` splits at `ρ = 1` into
the literal integral over `(0, 1]` and the continued tail `uvPart … 1` ([P0a.4.9c]). The `(0, 1]`
part of the ball piece is analytic on all of `Re s > σ₁` once the weighted lift is integrable at
`σ₁` (on `(0, 1]`, `ρ^{σ−r−1} ≤ ρ^{σ₁−r−1}` for `σ ≥ σ₁`). So the ball piece is meromorphic on
`Re s > max σ₁ σ_T` as soon as the tail part is continued from `Re s > σ_T` ([P0a.4.9h]). This
gives [P0a.4.8b] with the IR continuation hypothesis replaced by a tail continuation ([P0a.4.9i]).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

/-- **[P0a.4.9a] Radial tail** of a profile in dimension `x`: the continued UV piece
`uvPart … 1 x` `= ∫₁^∞ ρ^{x−1} g` (continued), using the chosen admissibility data, or `0`. -/
noncomputable def radialTail (g : ℝ → ℂ) (x : ℂ) : ℂ :=
  open Classical in
  if h : Nonempty (RadialAdmissible g) then uvPart (h.some.uv (cutoffOrder x)) 1 x else 0

/-- **[P0a.4.9b]** The cutoff order exceeds `−Re x`. -/
theorem re_add_pos_of_cutoffOrder_le (x : ℂ) {o : ℝ} (ho : ((cutoffOrder x : ℕ) : ℝ) ≤ o) :
    0 < x.re + o := by
  have h1 : |x.re| ≤ (⌈|x.re|⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : ((cutoffOrder x : ℕ) : ℝ) = (⌈|x.re|⌉₊ : ℝ) + 1 := by simp [cutoffOrder]
  have h3 := neg_abs_le x.re
  linarith

/-- **[P0a.4.9c] Splitting the radial continuation at `ρ = 1`.** If `ρ^{x−1} g` is integrable on
`(0, 1)`, the radial continuation is the literal integral over `(0, 1)` plus the radial tail. -/
theorem radialDRAny_eq_integral_add_tail {g : ℝ → ℂ} (A : RadialAdmissible g) {x : ℂ}
    (hi : IntervalIntegrable (fun ρ : ℝ => (ρ : ℂ) ^ (x - 1) * g ρ) volume 0 1) :
    radialDRAny g x = (∫ ρ in (0 : ℝ)..1, (ρ : ℂ) ^ (x - 1) * g ρ) + radialTail g x := by
  have hA : Nonempty (RadialAdmissible g) := ⟨A⟩
  unfold radialDRAny radialTail
  rw [dif_pos hA, dif_pos hA, radialDR, irPart_eq_integral hA.some.cont _
    (re_add_pos_of_cutoffOrder_le x (hA.some.ir_order _)) one_pos hi]

/-- **[P0a.4.9d] Tail continuation over `A` from `H`:** `G` is meromorphic on `ℂ`, and off a
discrete subset of `H` the tail part `v ↦ sphereArea(s − r) · radialTail (f v) (s − r)` of the
piece over `A` is integrable on `A` with integral `G s`. -/
def TailContinues (r : ℕ) (f : DRIntegrand r) (A : Set (EuclideanSpace ℝ (Fin r))) (H : Set ℂ)
    (G : ℂ → ℂ) : Prop :=
  MeromorphicOn G univ ∧
    ∀ᶠ s in codiscreteWithin H,
      IntegrableOn (fun v => sphereArea (s - r) * radialTail (f v) (s - r)) A ∧
        G s = ∫ v in A, sphereArea (s - r) * radialTail (f v) (s - r)

/-- **[P0a.4.9e]** A tail continuation from `H` is one from every `H' ⊆ H`. -/
theorem TailContinues.mono {r : ℕ} {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    {H H' : Set ℂ} {G : ℂ → ℂ} (hG : TailContinues r f A H G) (hH : H' ⊆ H) :
    TailContinues r f A H' G :=
  ⟨hG.1, hG.2.filter_mono (codiscreteWithin_mono hH)⟩

/-- **[P0a.4.9f] One-sided power bound on `(0, 1]`.** For `0 < t ≤ 1` and `σ₁ ≤ Re s`,
`|t^{s−c} y| ≤ |t^{σ₁−c} y|`. -/
theorem norm_cpow_mul_le_of_le_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (y c : ℂ) {σ₁ : ℝ}
    {s : ℂ} (hs : σ₁ ≤ s.re) :
    ‖(t : ℂ) ^ (s - c) * y‖ ≤ ‖(t : ℂ) ^ ((σ₁ : ℂ) - c) * y‖ := by
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) (norm_nonneg _)

/-- **[P0a.4.9g] One-sided interpolation on `(0, 1]`.** If `0 < ρ ≤ 1` a.e. and `ρ^{σ₁−c} g` is
integrable, then `ρ^{s−c} g` is integrable for `σ₁ ≤ Re s`. -/
theorem integrable_cpow_mul_of_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρm : Measurable ρ) (hρ : ∀ᵐ x ∂μ, 0 < ρ x ∧ ρ x ≤ 1) {g : α → ℂ} (c : ℂ)
    {σ₁ : ℝ} {s : ℂ} (hs : σ₁ ≤ s.re)
    (h₁ : Integrable (fun x => (ρ x : ℂ) ^ ((σ₁ : ℂ) - c) * g x) μ) :
    Integrable (fun x => (ρ x : ℂ) ^ (s - c) * g x) μ := by
  refine h₁.norm.mono' ?_ ?_
  · have hm : AEStronglyMeasurable (fun x => (ρ x : ℂ) ^ (s - σ₁)) μ :=
      ((Complex.measurable_ofReal.comp hρm).pow_const _).aestronglyMeasurable
    refine (hm.mul h₁.aestronglyMeasurable).congr ?_
    filter_upwards [hρ] with x hx
    have hx0 : (ρ x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← Complex.cpow_add _ _ hx0]
    congr 2
    ring
  · filter_upwards [hρ] with x hx
    exact norm_cpow_mul_le_of_le_one hx.1 hx.2 _ _ hs

/-- **[P0a.4.9h] (IR) The piece is meromorphic past the margin.** If the profiles are radially
admissible, the weighted lift is integrable on `A × (0, ∞)` at `σ₁`, and the tail part of the
piece over `A` is continued from `Re s > σ_T`, then the literal piece integral over `A` is
meromorphic at every `z` with `Re z > max σ₁ σ_T`. -/
theorem meromorphicAt_pieceIntegral_of_tail {r : ℕ} {f : DRIntegrand r}
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v)))
    {A : Set (EuclideanSpace ℝ (Fin r))} (hA : MeasurableSet A) {σ₁ σT : ℝ}
    (h₁ : IntegrableOn (weightedLift r f σ₁) (A ×ˢ Ioi 0)) {G : ℂ → ℂ}
    (hT : TailContinues r f A (rightHalf σT) G) {z : ℂ} (hz₁ : σ₁ < z.re) (hzT : σT < z.re) :
    MeromorphicAt (pieceIntegral r f A) z := by
  set μ := (volume.restrict A).prod (volume.restrict (Ioc (0 : ℝ) 1))
  have hμ : μ = volume.restrict (A ×ˢ Ioc 0 1) := by
    show (volume.restrict A).prod (volume.restrict (Ioc (0 : ℝ) 1)) = _
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have h₁' : Integrable (weightedLift r f σ₁) μ := by
    rw [hμ]
    exact h₁.mono_set (prod_mono le_rfl Ioc_subset_Ioi_self)
  have hρ : ∀ᵐ x ∂μ, 0 < x.2 ∧ x.2 ≤ 1 := by
    rw [hμ]
    exact (ae_restrict_mem (hA.prod measurableSet_Ioc)).mono fun x hx => hx.2
  have hint : ∀ s : ℂ, σ₁ ≤ s.re → Integrable (weightedLift r f s) μ := fun s hs => by
    rw [weightedLift_eq] at h₁' ⊢
    exact integrable_cpow_mul_of_ge measurable_snd hρ _ hs h₁'
  have hV : IsOpen (rightHalf σ₁) := isOpen_rightHalf σ₁
  set P : ℂ → ℂ := fun s => sphereArea (s - r) * ∫ x, weightedLift r f s x ∂μ
  have hI : DifferentiableOn ℂ (fun s => ∫ x, weightedLift r f s x ∂μ) (rightHalf σ₁) := by
    intro w hw
    obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV w hw
    refine (differentiableAt_integral_of_holo hR h₁'.norm
      (fun u hu => (hint u (show σ₁ < u.re from hRV hu).le).aestronglyMeasurable) ?_
      ?_).differentiableWithinAt
    · filter_upwards [hρ] with x hx
      have hx0 : (x.2 : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
      intro u _
      exact ((((differentiableAt_id.sub_const _).sub_const _).const_cpow
        (Or.inl hx0)).mul_const _).differentiableWithinAt
    · filter_upwards [hρ] with x hx
      intro u hu
      simp only [weightedLift_eq]
      exact norm_cpow_mul_le_of_le_one hx.1 hx.2 _ _ (show σ₁ < u.re from hRV hu).le
  have hP : AnalyticAt ℂ P z := by
    refine DifferentiableOn.analyticAt (fun w hw => ?_) (hV.mem_nhds hz₁)
    exact (((analyticAt_sphereArea _).differentiableAt.comp w
      (differentiableAt_id.sub_const _)).mul
      ((hI w hw).differentiableAt (hV.mem_nhds hw))).differentiableWithinAt
  have heq : ∀ s : ℂ, σ₁ < s.re →
      (IntegrableOn (fun v => sphereArea (s - r) * radialTail (f v) (s - r)) A ∧
        G s = ∫ v in A, sphereArea (s - r) * radialTail (f v) (s - r)) →
      pieceIntegral r f A s = P s + G s := by
    intro s hs hTs
    obtain ⟨hTi, hTv⟩ := hTs
    have hs' := hint s hs.le
    have hae : ∀ᵐ v ∂(volume.restrict A), transverseDR s r f v =
        sphereArea (s - r) * (∫ ρ in Ioc (0 : ℝ) 1, weightedLift r f s (v, ρ)) +
          sphereArea (s - r) * radialTail (f v) (s - r) := by
      filter_upwards [hs'.prod_right_ae] with v hv
      have hii : IntervalIntegrable (fun ρ : ℝ => (ρ : ℂ) ^ (s - r - 1) * f v ρ) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hv
      rw [transverseDR, radialDRAny_eq_integral_add_tail (hadm v).some hii, mul_add,
        intervalIntegral.integral_of_le zero_le_one]
      rfl
    rw [pieceIntegral, integral_congr_ae hae,
      integral_add (hs'.integral_prod_left.const_mul _) hTi, ← hTv, integral_const_mul,
      ← integral_prod (weightedLift r f s) hs']
  have hev : P + G =ᶠ[𝓝[≠] z] pieceIntegral r f A := by
    have h2 := hT.2
    rw [Filter.Eventually, mem_codiscreteWithin] at h2
    have h3 := Filter.disjoint_principal_right.mp (h2 z hzT)
    filter_upwards [h3, mem_nhdsWithin_of_mem_nhds ((isOpen_rightHalf σT).mem_nhds hzT),
      mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz₁)] with y h1 hyT hy1
    by_contra hne
    exact h1 ⟨hyT, fun hS => hne (heq y hy1 hS).symm⟩
  exact (hP.meromorphicAt.add (hT.1 z (mem_univ z))).congr hev

/-- **[P0a.4.9i] [P0a.4.8b] with a tail continuation.** As [P0a.4.8b], with the continuation of
the ball piece from `Re s > σ_IR` replaced by a continuation of its tail part from `Re s > σ_T`,
`σ_T < σ₂`. -/
theorem radialDimReg_eq_lebesgue_of_tail (r m : ℕ) (hm : 1 ≤ m) {f : DRIntegrand r}
    {R₀ : ℝ} (hst : StableRadius r f R₀) (hadm : ∀ v, Nonempty (RadialAdmissible (f v)))
    {σ₁ σ₂ σT σUV : ℝ} (hσ₁ : σ₁ < ((r + m : ℕ) : ℝ)) (hσ₂ : ((r + m : ℕ) : ℝ) < σ₂)
    (hTσ : σT < σ₂) (hUVσ : σ₁ < σUV) {G₁ G₂ : ℂ → ℂ}
    (hT : TailContinues r f (Metric.ball 0 R₀) (rightHalf σT) G₁)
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
    · exact meromorphicAt_pieceIntegral_of_tail hadm Metric.isOpen_ball.measurableSet
        (h₁.mono_set (prod_mono (subset_univ _) le_rfl)) hT (by linarith) (by linarith)
  · intro z hz
    change z.re < ((r + m : ℕ) : ℝ) + δ at hz
    rcases lt_or_ge σ₁ z.re with h | h
    · exact hp Metric.isOpen_ball.measurableSet.compl z h (by linarith)
    · exact meromorphicAt_pieceIntegral_of_continues (isOpen_leftHalf σUV) hG₂
        (show z.re < σUV by linarith)

/-! ### Remaining TODO rungs for P0a.4 (`NOTES/blockers/B98.md`) -/

/-- **[P0a.4.10] (M) Margin.** For admissible `f` whose lift to `ℝʳ × ℝᵐ` is integrable,
the weighted lift is integrable on `ℝʳ × (0, ∞)` at some `σ₁ < r + m` and some `σ₂ > r + m`
(`σ = r + m ∓ δ` from the lift-space margin [P0a.4.28] via [P0a.4.27]). -/
theorem exists_weightedLift_margin {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    ∃ σ₁ σ₂ : ℝ, σ₁ < ((r + m : ℕ) : ℝ) ∧ ((r + m : ℕ) : ℝ) < σ₂ ∧
      IntegrableOn (weightedLift r f σ₁) (univ ×ˢ Ioi 0) ∧
      IntegrableOn (weightedLift r f σ₂) (univ ×ˢ Ioi 0) := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := exists_lift_margin hm hf hint
  have hmeas := measurable_uncurry_of_mem_admissible hf
  exact ⟨((r + m : ℕ) : ℝ) + -δ, ((r + m : ℕ) : ℝ) + δ, by linarith, by linarith,
    integrableOn_weightedLift_of_lift_cpow hm hmeas (-δ) h₂,
    integrableOn_weightedLift_of_lift_cpow hm hmeas δ h₁⟩

/-- **[P0a.4.11] (TODO) (UV) Outer piece continued past `r + m`.** For admissible `f` whose lift
to `ℝʳ × ℝᵐ` is integrable and a stable radius `R₀`, the outer piece over `|v| ≥ R₀` is continued
from a left half-plane `Re s < σ_UV` with `σ_UV > r + m`. -/
theorem exists_continuesPiece_outer {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) {R₀ : ℝ} (hst : StableRadius r f R₀) :
    ∃ σUV : ℝ, ((r + m : ℕ) : ℝ) < σUV ∧
      ∃ G, ContinuesPiece r f (Metric.ball 0 R₀)ᶜ (leftHalf σUV) G := by
  sorry

/-- **[P0a.4.12] Tail regularity of admissible integrands.** For admissible `f` and every
`R`, the tail part of the ball piece over `|v| < R` is continued from all of `ℂ` (per generator:
no singular point on `ρ ≥ 1`, `|v| < R`; span-closed by linearity of `uvPart`). -/
theorem exists_tailContinues_of_mem_admissible {r : ℕ} {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r) (R : ℝ) :
    ∃ G, TailContinues r f (Metric.ball 0 R) univ G := by
  obtain ⟨-, hadm⟩ := splitGood_of_mem_admissible hf
  have h := tailPiece_of_tailRegular (A := Metric.ball 0 R) measurableSet_ball
    measure_ball_lt_top.ne (measurable_uncurry_of_mem_admissible hf)
    (tailRegular_of_mem_admissible hf R) (fun v x => radialTail (f v) x) fun v _ E x hx => by
      have hlt : x.re < ((hadm v).some.uv (cutoffOrder x)).order := by
        refine lt_of_lt_of_le ?_ ((hadm v).some.uv_order _)
        have h1 : |x.re| ≤ (⌈|x.re|⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((cutoffOrder x : ℕ) : ℝ) = (⌈|x.re|⌉₊ : ℝ) + 1 := by simp [cutoffOrder]
        linarith [le_abs_self x.re]
      show radialTail (f v) x = uvPart E 1 x
      rw [radialTail, dif_pos (hadm v)]
      exact uvPart_indep (hadm v).some.cont _ _ hlt hx one_pos
  exact ⟨_, h.1, Eventually.of_forall fun s => ⟨h.2 s, rfl⟩⟩

end DR

end DISFact
