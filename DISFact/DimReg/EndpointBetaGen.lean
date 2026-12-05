import DISFact.DimReg.EndpointBeta

/-!
# Chapter 2 — `ε`-continued Beta integrals with affine exponents (phase C, G.37 library)

Every `l⁺` (or `y = l⁺/K⁺`) integral of a phase-C one-loop graph, after the `l⁻` residue and the
transverse integral (virtual graphs) or the sphere integral (real emission), is a finite sum of
terms `C(ε) x^{p(ε) − 1}(1 − x)^{q(ε) − 1}` with exponents affine in `ε`
(`NOTES/report-agent-G-O1.md` §5: `x^{−1−ε}`, `(1 − y)^{−1−ε}`, `(y(1 − y))^{−ε}` times
polynomials). This file generalizes the model check [P0.E2.m] to all such terms:

* [H.E1] the family `x^{p(ε)−1}(1 − x)^{q(ε)−1}`, `p(ε) = p₀ + p₁ε`, `q(ε) = q₀ + q₁ε`, is an
  admissible endpoint family ([P0.E2.d7]) on `Re p > −1`, `Re q > −1`;
* [H.E2] its `ε`-continued integral is `Γ(p)Γ(q)/Γ(p + q)` wherever `p, q ≠ 0`;
* [H.E3] fixed-`ε` linearity of the regulated endpoint integral (`endpointRegAny`): it depends only
  on the integrand on `(0, L)` and commutes with constant factors and sums, so `ε`-dependent
  prefactors such as `Γ(ε)(Q²)^{−ε}` can be pulled out pointwise in `ε`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology Asymptotics

/-! ### Fixed-`ε` linearity of `endpointRegAny` -/

/-- **[H.E3a]** Interval integrals over `(0, ρ]` only see the integrand on `(0, ρ]`. -/
theorem intervalIntegral_congr_Ioc {f g : ℝ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : EqOn f g (Ioc 0 ρ)) :
    ∫ x in (0 : ℝ)..ρ, f x = ∫ x in (0 : ℝ)..ρ, g x := by
  rw [intervalIntegral.integral_of_le hρ, intervalIntegral.integral_of_le hρ]
  exact setIntegral_congr_fun measurableSet_Ioc h

/-- **[H.E3b]** Endpoint data transfer along a function equal on `(0, L)`. -/
def EndpointData.congr {g h : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (hgh : EqOn g h (Ioo 0 L)) :
    EndpointData h L where
  L_pos := D.L_pos
  cont := D.cont.congr hgh.symm
  lo := ⟨D.lo.terms, D.lo.order, D.lo.bound.congr' (by
    filter_upwards [Ioo_mem_nhdsGT D.L_pos] with x hx
    rw [hgh hx]) EventuallyEq.rfl⟩
  lo_order := D.lo_order
  hi := ⟨D.hi.terms, D.hi.order, D.hi.bound.congr' (by
    filter_upwards [Ioo_mem_nhdsGT D.L_pos] with y hy
    rw [hgh ⟨by linarith [hy.2], by linarith [hy.1]⟩]) EventuallyEq.rfl⟩
  hi_order := D.hi_order

/-- **[H.E3c]** `endpointReg` is unchanged by the transfer [H.E3b]. -/
theorem endpointReg_congr {g h : ℝ → ℂ} {L : ℝ} (D : EndpointData g L)
    (hgh : EqOn g h (Ioo 0 L)) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 L) :
    endpointReg (D.congr hgh) x₀ = endpointReg D x₀ := by
  simp only [endpointReg, irPart, EndpointData.congr]
  congr 2
  · refine intervalIntegral_congr_Ioc hx₀.1.le fun x hx => ?_
    rw [hgh ⟨hx.1, hx.2.trans_lt hx₀.2⟩]
  · refine intervalIntegral_congr_Ioc (by linarith [hx₀.2]) fun y hy => ?_
    rw [hgh ⟨by linarith [hy.2, hx₀.1], by linarith [hy.1]⟩]

/-- **[H.E3] `endpointRegAny` only depends on the integrand on `(0, L)`.** -/
theorem endpointRegAny_congr {g h : ℝ → ℂ} {L : ℝ} (hgh : EqOn g h (Ioo 0 L)) :
    endpointRegAny g L = endpointRegAny h L := by
  by_cases hg : Nonempty (EndpointData g L)
  · obtain ⟨D⟩ := hg
    have hL := D.L_pos
    rw [endpointRegAny_eq D, endpointRegAny_eq (D.congr hgh),
      endpointReg_congr D hgh ⟨by linarith, by linarith⟩]
  · have hh : ¬ Nonempty (EndpointData h L) := fun ⟨D⟩ => hg ⟨D.congr hgh.symm⟩
    unfold endpointRegAny
    rw [dif_neg hg, dif_neg hh]

/-- **[H.E3d]** Scaled terms `(c a, α)`. -/
def smulTerms (c : ℂ) (L : List (ℂ × ℂ)) : List (ℂ × ℂ) := L.map fun t => (c * t.1, t.2)

/-- **[H.E3e]** `powerSum` of scaled terms. -/
theorem powerSum_smulTerms (c : ℂ) (L : List (ℂ × ℂ)) (r : ℝ) :
    powerSum (smulTerms c L) r = c * powerSum L r := by
  induction L with
  | nil => simp [smulTerms]
  | cons t L ih =>
    simp only [smulTerms, List.map_cons, powerSum_cons] at ih ⊢
    rw [ih]; ring

/-- **[H.E3f]** `powerSumIntegral` of scaled terms. -/
theorem powerSumIntegral_smulTerms (c : ℂ) (L : List (ℂ × ℂ)) (ρ : ℝ) (s : ℂ) :
    powerSumIntegral (smulTerms c L) ρ s = c * powerSumIntegral L ρ s := by
  induction L with
  | nil => simp [smulTerms]
  | cons t L ih =>
    simp only [smulTerms, List.map_cons, powerSumIntegral_cons] at ih ⊢
    rw [ih]; ring

/-- **[H.E3i]** Endpoint data of `c · g`. -/
def EndpointData.smul {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (c : ℂ) :
    EndpointData (fun x => c * g x) L where
  L_pos := D.L_pos
  cont := continuousOn_const.mul D.cont
  lo := ⟨smulTerms c D.lo.terms, D.lo.order, by
    have := D.lo.bound.const_mul_left c
    refine this.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [powerSum_smulTerms]; ring⟩
  lo_order := D.lo_order
  hi := ⟨smulTerms c D.hi.terms, D.hi.order, by
    have := D.hi.bound.const_mul_left c
    refine this.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [powerSum_smulTerms]; ring⟩
  hi_order := D.hi_order

/-- **[H.E3j]** `endpointReg` of `c · g`. -/
theorem endpointReg_smul {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (c : ℂ) (x₀ : ℝ) :
    endpointReg (D.smul c) x₀ = c * endpointReg D x₀ := by
  simp only [endpointReg, irPart, EndpointData.smul, powerSum_smulTerms,
    powerSumIntegral_smulTerms]
  rw [show (fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) * (c * g r - c * powerSum D.lo.terms r)) =
      fun r : ℝ => c * ((r : ℂ) ^ ((1 : ℂ) - 1) * (g r - powerSum D.lo.terms r)) by
      funext r; ring,
    show (fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) * (c * g (L - r) - c * powerSum D.hi.terms r)) =
      fun r : ℝ => c * ((r : ℂ) ^ ((1 : ℂ) - 1) * (g (L - r) - powerSum D.hi.terms r)) by
      funext r; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **[H.E3k] `endpointRegAny` commutes with constant factors.** -/
theorem endpointRegAny_smul {g : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (c : ℂ) :
    endpointRegAny (fun x => c * g x) L = c * endpointRegAny g L := by
  rw [endpointRegAny_eq (D.smul c), endpointRegAny_eq D, endpointReg_smul]

/-- **[H.E3l]** The remainder of an endpoint expansion is interval integrable on `[0, ρ]`,
`0 < ρ < L`. -/
theorem intervalIntegrable_remainder_Ioo {f : ℝ → ℂ} {L : ℝ} (hf : ContinuousOn f (Ioo 0 L))
    (E : IRExpansion f) (hE : -1 < E.order) {ρ : ℝ} (hρ : 0 < ρ) (hρL : ρ < L) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) * (f r - powerSum E.terms r))
      volume 0 ρ := by
  have h := intervalIntegrable_ir (continuousOn_clamp hf hρ hρL) (E.clamp hρ) (s := 1)
    (by simp only [one_re, IRExpansion.clamp]; linarith) hρ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le] at h ⊢
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioc
  simp only [IRExpansion.clamp, min_eq_left hr.2]

/-- **[H.E3m]** Endpoint data of `g + h`. -/
def EndpointData.add {g h : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (D' : EndpointData h L) :
    EndpointData (fun x => g x + h x) L where
  L_pos := D.L_pos
  cont := D.cont.add D'.cont
  lo := ⟨D.lo.terms ++ D'.lo.terms, min D.lo.order D'.lo.order, by
    have h1 := D.lo.bound.trans (rpow_isBigO_nhdsGT_of_le (min_le_left D.lo.order D'.lo.order))
    have h2 := D'.lo.bound.trans (rpow_isBigO_nhdsGT_of_le (min_le_right D.lo.order D'.lo.order))
    refine (h1.add h2).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [powerSum_append]; ring⟩
  lo_order := lt_min D.lo_order D'.lo_order
  hi := ⟨D.hi.terms ++ D'.hi.terms, min D.hi.order D'.hi.order, by
    have h1 := D.hi.bound.trans (rpow_isBigO_nhdsGT_of_le (min_le_left D.hi.order D'.hi.order))
    have h2 := D'.hi.bound.trans (rpow_isBigO_nhdsGT_of_le (min_le_right D.hi.order D'.hi.order))
    refine (h1.add h2).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
    simp only [powerSum_append]; ring⟩
  hi_order := lt_min D.hi_order D'.hi_order

/-- **[H.E3n]** `endpointReg` of `g + h`, for a split point inside `(0, L)`. -/
theorem endpointReg_add {g h : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (D' : EndpointData h L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 L) :
    endpointReg (D.add D') x₀ = endpointReg D x₀ + endpointReg D' x₀ := by
  have hlo := intervalIntegrable_remainder_Ioo D.cont D.lo D.lo_order hx₀.1 hx₀.2
  have hlo' := intervalIntegrable_remainder_Ioo D'.cont D'.lo D'.lo_order hx₀.1 hx₀.2
  have hy : 0 < L - x₀ := by linarith [hx₀.2]
  have hyL : L - x₀ < L := by linarith [hx₀.1]
  have hhi := intervalIntegrable_remainder_Ioo (continuousOn_reflect D.cont) D.hi D.hi_order hy hyL
  have hhi' := intervalIntegrable_remainder_Ioo (continuousOn_reflect D'.cont) D'.hi D'.hi_order
    hy hyL
  simp only [endpointReg, irPart, EndpointData.add, powerSum_append, powerSumIntegral_append]
  rw [show (fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) *
        (g r + h r - (powerSum D.lo.terms r + powerSum D'.lo.terms r))) =
      fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) * (g r - powerSum D.lo.terms r) +
        (r : ℂ) ^ ((1 : ℂ) - 1) * (h r - powerSum D'.lo.terms r) by funext r; ring,
    show (fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) *
        (g (L - r) + h (L - r) - (powerSum D.hi.terms r + powerSum D'.hi.terms r))) =
      fun r : ℝ => (r : ℂ) ^ ((1 : ℂ) - 1) * (g (L - r) - powerSum D.hi.terms r) +
        (r : ℂ) ^ ((1 : ℂ) - 1) * (h (L - r) - powerSum D'.hi.terms r) by funext r; ring,
    intervalIntegral.integral_add hlo hlo', intervalIntegral.integral_add hhi hhi']
  ring

/-- **[H.E3o] `endpointRegAny` is additive.** -/
theorem endpointRegAny_add {g h : ℝ → ℂ} {L : ℝ} (D : EndpointData g L) (D' : EndpointData h L) :
    endpointRegAny (fun x => g x + h x) L = endpointRegAny g L + endpointRegAny h L := by
  have hL := D.L_pos
  rw [endpointRegAny_eq (D.add D'), endpointRegAny_eq D, endpointRegAny_eq D',
    endpointReg_add D D' ⟨by linarith, by linarith⟩]

/-! ### The Beta family with affine exponents -/

/-- **[H.E1a] Affine exponent** `a₀ + a₁ ε`. -/
def affExp (a₀ a₁ ε : ℂ) : ℂ := a₀ + a₁ * ε

/-- **[H.E1b] Beta integrand** `x^{p(ε)−1}(1 − x)^{q(ε)−1}` with affine `p, q`. -/
noncomputable def betaGen (p₀ p₁ q₀ q₁ : ℂ) (ε : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (affExp p₀ p₁ ε - 1) * (1 - (x : ℂ)) ^ (affExp q₀ q₁ ε - 1)

/-- **[H.E1c] Domain** `Re p(ε) > −1`, `Re q(ε) > −1` (one subtraction at each endpoint). -/
def betaGenDomain (p₀ p₁ q₀ q₁ : ℂ) : Set ℂ :=
  {ε | -1 < (affExp p₀ p₁ ε).re ∧ -1 < (affExp q₀ q₁ ε).re}

/-- **[H.E1d]** `Re (a₀ + a₁ε)` is continuous in `ε`. -/
theorem continuous_re_affExp (a₀ a₁ : ℂ) : Continuous fun ε => (affExp a₀ a₁ ε).re := by
  unfold affExp; fun_prop

/-- **[H.E1e]** The domain is open. -/
theorem isOpen_betaGenDomain (p₀ p₁ q₀ q₁ : ℂ) : IsOpen (betaGenDomain p₀ p₁ q₀ q₁) := by
  rw [betaGenDomain, Set.ofPred_and]
  exact (isOpen_lt continuous_const (continuous_re_affExp p₀ p₁)).inter
    (isOpen_lt continuous_const (continuous_re_affExp q₀ q₁))

/-- **[H.E1f]** The domain is convex, hence preconnected. -/
theorem convex_betaGenDomain (p₀ p₁ q₀ q₁ : ℂ) : Convex ℝ (betaGenDomain p₀ p₁ q₀ q₁) := by
  have key : ∀ a₀ a₁ : ℂ, Convex ℝ {ε : ℂ | -1 < (affExp a₀ a₁ ε).re} := by
    intro a₀ a₁ x hx y hy s t hs ht hst
    simp only [Set.mem_ofPred_eq, affExp] at hx hy ⊢
    have e : (a₀ + a₁ * (s • x + t • y)).re =
        s * (a₀ + a₁ * x).re + t * (a₀ + a₁ * y).re := by
      simp only [Complex.real_smul, add_re, mul_re, ofReal_re, ofReal_im, add_im, mul_im]
      linear_combination (-a₀.re) * hst
    rw [e]
    rcases hs.eq_or_lt with rfl | hs'
    · simp only [zero_add] at hst; subst hst; simpa using hy
    · nlinarith
  exact (key p₀ p₁).inter (key q₀ q₁)

/-- **[H.E1g] Radius** of the neighbourhood of `ε₀` used for the expansions:
`(1 + m₀)/(2(‖p₁‖ + ‖q₁‖ + 1))`, `m₀ = min(Re p(ε₀), Re q(ε₀))`. -/
noncomputable def betaGenRadius (p₀ p₁ q₀ q₁ ε₀ : ℂ) : ℝ :=
  (1 + min (affExp p₀ p₁ ε₀).re (affExp q₀ q₁ ε₀).re) / (2 * (‖p₁‖ + ‖q₁‖ + 1))

/-- **[H.E1h]** Order of the remainders near `ε₀`: `(m₀ − 1)/2 > −1`. -/
noncomputable def betaGenOrder (p₀ p₁ q₀ q₁ ε₀ : ℂ) : ℝ :=
  (min (affExp p₀ p₁ ε₀).re (affExp q₀ q₁ ε₀).re - 1) / 2

/-- **[H.E1i]** On the ball, `Re a(ε)` stays above the order, for `a = p, q`. -/
theorem betaGen_ball_re {p₀ p₁ q₀ q₁ ε₀ ε : ℂ} (h₀ : ε₀ ∈ betaGenDomain p₀ p₁ q₀ q₁)
    (h : ε ∈ Metric.ball ε₀ (betaGenRadius p₀ p₁ q₀ q₁ ε₀)) :
    betaGenOrder p₀ p₁ q₀ q₁ ε₀ ≤ (affExp p₀ p₁ ε).re ∧
      betaGenOrder p₀ p₁ q₀ q₁ ε₀ ≤ (affExp q₀ q₁ ε).re := by
  obtain ⟨hp, hq⟩ := h₀
  set m₀ := min (affExp p₀ p₁ ε₀).re (affExp q₀ q₁ ε₀).re
  have hm₀ : -1 < m₀ := lt_min hp hq
  rw [Metric.mem_ball, dist_eq_norm] at h
  have hden : 0 < 2 * (‖p₁‖ + ‖q₁‖ + 1) := by positivity
  have hr : ‖ε - ε₀‖ * (2 * (‖p₁‖ + ‖q₁‖ + 1)) < 1 + m₀ := by
    rw [betaGenRadius, lt_div_iff₀ hden] at h; exact h
  have bnd : ∀ a₀ a₁ : ℂ, ‖a₁‖ ≤ ‖p₁‖ + ‖q₁‖ + 1 →
      (affExp a₀ a₁ ε₀).re - (1 + m₀) / 2 ≤ (affExp a₀ a₁ ε).re := by
    intro a₀ a₁ ha
    have e : affExp a₀ a₁ ε = affExp a₀ a₁ ε₀ + a₁ * (ε - ε₀) := by unfold affExp; ring
    have h1 : |(a₁ * (ε - ε₀)).re| ≤ ‖a₁‖ * ‖ε - ε₀‖ := by
      rw [← norm_mul]; exact abs_re_le_norm _
    have h2 : ‖a₁‖ * ‖ε - ε₀‖ ≤ (1 + m₀) / 2 := by
      have := mul_le_mul_of_nonneg_right ha (norm_nonneg (ε - ε₀))
      nlinarith [norm_nonneg (ε - ε₀)]
    rw [e, add_re]
    linarith [(abs_le.mp h1).1]
  have hpm : m₀ ≤ (affExp p₀ p₁ ε₀).re := min_le_left _ _
  have hqm : m₀ ≤ (affExp q₀ q₁ ε₀).re := min_le_right _ _
  have bp := bnd p₀ p₁ (by linarith [norm_nonneg q₁])
  have bq := bnd q₀ q₁ (by linarith [norm_nonneg p₁])
  unfold betaGenOrder
  constructor <;> linarith

/-- **[H.E1j]** On the ball, `‖a(ε) − 1‖ ≤ ‖a₀‖ + ‖a₁‖(‖ε₀‖ + r) + 1`. -/
theorem betaGen_ball_norm {a₀ a₁ ε₀ ε : ℂ} {r : ℝ} (h : ε ∈ Metric.ball ε₀ r) :
    ‖affExp a₀ a₁ ε - 1‖ ≤ ‖a₀‖ + ‖a₁‖ * (‖ε₀‖ + r) + 1 := by
  rw [Metric.mem_ball, dist_eq_norm] at h
  have hε : ‖ε‖ ≤ ‖ε₀‖ + r := by
    calc ‖ε‖ = ‖ε₀ + (ε - ε₀)‖ := by ring_nf
      _ ≤ ‖ε₀‖ + ‖ε - ε₀‖ := norm_add_le _ _
      _ ≤ ‖ε₀‖ + r := by linarith
  calc ‖affExp a₀ a₁ ε - 1‖ ≤ ‖affExp a₀ a₁ ε‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖a₀‖ + ‖a₁‖ * ‖ε‖ + 1 := by
        unfold affExp; rw [norm_one]
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ ‖a₀‖ + ‖a₁‖ * (‖ε₀‖ + r) + 1 := by gcongr

/-- **[H.E1k]** The remainder at `0`. -/
theorem betaGen_lo (p₀ p₁ q₀ q₁ ε : ℂ) (x : ℝ) :
    betaGen p₀ p₁ q₀ q₁ ε x -
        powerSum (evalTerms [(fun _ => 1, fun ε => affExp p₀ p₁ ε - 1)] ε) x =
      (x : ℂ) ^ (affExp p₀ p₁ ε - 1) * (((1 - x : ℝ) : ℂ) ^ (affExp q₀ q₁ ε - 1) - 1) := by
  simp only [betaGen, evalTerms, List.map_cons, List.map_nil, powerSum_cons, powerSum_nil]
  push_cast; ring

/-- **[H.E1l]** The remainder at `1`, in `y = 1 − x`. -/
theorem betaGen_hi (p₀ p₁ q₀ q₁ ε : ℂ) (y : ℝ) :
    betaGen p₀ p₁ q₀ q₁ ε (1 - y) -
        powerSum (evalTerms [(fun _ => 1, fun ε => affExp q₀ q₁ ε - 1)] ε) y =
      (y : ℂ) ^ (affExp q₀ q₁ ε - 1) * (((1 - y : ℝ) : ℂ) ^ (affExp p₀ p₁ ε - 1) - 1) := by
  simp only [betaGen, evalTerms, List.map_cons, List.map_nil, powerSum_cons, powerSum_nil]
  push_cast
  rw [show (1 : ℂ) - (1 - (y : ℂ)) = y by ring]
  ring

/-- **[H.E1m]** Uniform endpoint expansions of the family near `ε₀ ∈ betaGenDomain`. -/
noncomputable def betaGenExpansion (p₀ p₁ q₀ q₁ ε₀ : ℂ) (h₀ : ε₀ ∈ betaGenDomain p₀ p₁ q₀ q₁) :
    EndpointExpansion (betaGen p₀ p₁ q₀ q₁) 1
      (Metric.ball ε₀ (betaGenRadius p₀ p₁ q₀ q₁ ε₀)) where
  lo := [(fun _ => 1, fun ε => affExp p₀ p₁ ε - 1)]
  hi := [(fun _ => 1, fun ε => affExp q₀ q₁ ε - 1)]
  lo_diff := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨differentiableOn_const _, by unfold affExp; fun_prop⟩
  hi_diff := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨differentiableOn_const _, by unfold affExp; fun_prop⟩
  order := betaGenOrder p₀ p₁ q₀ q₁ ε₀
  order_gt := by
    have := lt_min h₀.1 h₀.2
    unfold betaGenOrder; linarith
  C := 2 * (‖p₀‖ + ‖q₀‖ + (‖p₁‖ + ‖q₁‖) * (‖ε₀‖ + betaGenRadius p₀ p₁ q₀ q₁ ε₀) + 1) *
    Real.exp (‖p₀‖ + ‖q₀‖ + (‖p₁‖ + ‖q₁‖) * (‖ε₀‖ + betaGenRadius p₀ p₁ q₀ q₁ ε₀) + 1)
  lo_bound := by
    intro ε hε x hx
    obtain ⟨hp, -⟩ := betaGen_ball_re h₀ hε
    have hr : 0 ≤ ‖ε₀‖ + betaGenRadius p₀ p₁ q₀ q₁ ε₀ := by
      have := Metric.nonempty_ball.mp ⟨ε, hε⟩; positivity
    rw [betaGen_lo]
    refine model_remainder_bound hx _ _ ?_ ?_
    · refine (betaGen_ball_norm hε).trans ?_
      have := mul_nonneg (norm_nonneg p₁) hr
      nlinarith [norm_nonneg p₀, norm_nonneg q₀, norm_nonneg p₁, norm_nonneg q₁]
    · simp only [sub_re, one_re]; linarith
  hi_bound := by
    intro ε hε y hy
    obtain ⟨-, hq⟩ := betaGen_ball_re h₀ hε
    have hr : 0 ≤ ‖ε₀‖ + betaGenRadius p₀ p₁ q₀ q₁ ε₀ := by
      have := Metric.nonempty_ball.mp ⟨ε, hε⟩; positivity
    rw [betaGen_hi]
    refine model_remainder_bound hy _ _ ?_ ?_
    · refine (betaGen_ball_norm hε).trans ?_
      have := mul_nonneg (norm_nonneg q₁) hr
      nlinarith [norm_nonneg p₀, norm_nonneg q₀, norm_nonneg p₁, norm_nonneg q₁]
    · simp only [sub_re, one_re]; linarith

/-- **[H.E1] The Beta family is an admissible endpoint family** on `betaGenDomain`. -/
noncomputable def betaGenFamily (p₀ p₁ q₀ q₁ : ℂ) :
    EndpointFamily (betaGen p₀ p₁ q₀ q₁) 1 (betaGenDomain p₀ p₁ q₀ q₁) where
  L_pos := one_pos
  isOpen := isOpen_betaGenDomain p₀ p₁ q₀ q₁
  cont := by
    intro ε _ x hx
    have hs : (1 - (x : ℂ)) ∈ slitPlane := by
      rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (by linarith [hx.2])
    exact ((continuousAt_ofReal_cpow_const x _ (Or.inr hx.1.ne')).mul
      ((continuousAt_const.sub continuous_ofReal.continuousAt).cpow continuousAt_const hs)
      ).continuousWithinAt
  holo := by
    intro x hx
    have h1 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have h2 : (1 - (x : ℂ)) ≠ 0 := by
      rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast (show (1 - x : ℝ) ≠ 0 by linarith [hx.2])
    have hp : DifferentiableOn ℂ (fun ε => affExp p₀ p₁ ε - 1) (betaGenDomain p₀ p₁ q₀ q₁) := by
      unfold affExp; fun_prop
    have hq : DifferentiableOn ℂ (fun ε => affExp q₀ q₁ ε - 1) (betaGenDomain p₀ p₁ q₀ q₁) := by
      unfold affExp; fun_prop
    exact (hp.const_cpow (Or.inl h1)).mul (hq.const_cpow (Or.inl h2))
  nbhd ε₀ := Metric.ball ε₀ (betaGenRadius p₀ p₁ q₀ q₁ ε₀)
  nbhd_open _ _ := Metric.isOpen_ball
  mem_nbhd ε₀ h := Metric.mem_ball_self (by
    have := lt_min h.1 h.2
    unfold betaGenRadius
    have : 0 < 2 * (‖p₁‖ + ‖q₁‖ + 1) := by positivity
    apply div_pos <;> linarith)
  nbhd_sub ε₀ h ε hε := by
    obtain ⟨hp, hq⟩ := betaGen_ball_re h hε
    have := lt_min h.1 h.2
    have ho : -1 < betaGenOrder p₀ p₁ q₀ q₁ ε₀ := by unfold betaGenOrder; linarith
    exact ⟨by linarith, by linarith⟩
  exp ε₀ h := betaGenExpansion p₀ p₁ q₀ q₁ ε₀ h

/-- **[H.E2a]** `Γ` is differentiable at `a` when `Re a > −1` and `a ≠ 0`. -/
theorem differentiableAt_Gamma_of_re_gt {a : ℂ} (ha : -1 < a.re) (h0 : a ≠ 0) :
    DifferentiableAt ℂ Gamma a := by
  refine differentiableAt_Gamma _ fun m hm => ?_
  rcases m with _ | m
  · exact h0 (by simpa using hm)
  · have := congrArg re hm
    simp at this
    linarith

/-- **[H.E2b]** The candidate poles of the Beta family are `p(ε) = 0` and `q(ε) = 0`. -/
theorem not_mem_betaGenFamily_poles {p₀ p₁ q₀ q₁ ε : ℂ} (hp : affExp p₀ p₁ ε ≠ 0)
    (hq : affExp q₀ q₁ ε ≠ 0) : ε ∉ (betaGenFamily p₀ p₁ q₀ q₁).poles := by
  rintro ⟨h, t, ht, heq⟩
  simp only [betaGenFamily, betaGenExpansion, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact hp (by linear_combination heq)
  · exact hq (by linear_combination heq)

/-- **[H.E2] The `ε`-continued Beta integral.** If somewhere `Re p, Re q > 0` (so the convergence
region is nonempty), then for every `ε` with `Re p(ε), Re q(ε) > −1`, `p(ε), q(ε) ≠ 0`:
`∫₀¹ x^{p(ε)−1}(1 − x)^{q(ε)−1} dx = Γ(p(ε))Γ(q(ε))/Γ(p(ε) + q(ε))` (continued in `ε`). -/
theorem endpointDR_betaGen {p₀ p₁ q₀ q₁ ε : ℂ}
    (hW : ∃ ε', 0 < (affExp p₀ p₁ ε').re ∧ 0 < (affExp q₀ q₁ ε').re)
    (hε : ε ∈ betaGenDomain p₀ p₁ q₀ q₁) (hp : affExp p₀ p₁ ε ≠ 0)
    (hq : affExp q₀ q₁ ε ≠ 0) :
    endpointDR (betaGen p₀ p₁ q₀ q₁) 1 ε =
      Gamma (affExp p₀ p₁ ε) * Gamma (affExp q₀ q₁ ε) /
        Gamma (affExp p₀ p₁ ε + affExp q₀ q₁ ε) := by
  set G : ℂ → ℂ := fun ε => Gamma (affExp p₀ p₁ ε) * Gamma (affExp q₀ q₁ ε) /
    Gamma (affExp p₀ p₁ ε + affExp q₀ q₁ ε)
  have hG : MeromorphicOn G (betaGenDomain p₀ p₁ q₀ q₁) := by
    simp only [G, affExp]; fun_prop
  set W : Set ℂ := {ε | 0 < (affExp p₀ p₁ ε).re ∧ 0 < (affExp q₀ q₁ ε).re}
  have hWo : IsOpen W := by
    simp only [W, Set.ofPred_and]
    exact (isOpen_lt continuous_const (continuous_re_affExp p₀ p₁)).inter
      (isOpen_lt continuous_const (continuous_re_affExp q₀ q₁))
  have hWU : W ⊆ betaGenDomain p₀ p₁ q₀ q₁ := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hGc : ContinuousAt G ε := by
    have e : G = fun ε => Gamma (affExp p₀ p₁ ε) * Gamma (affExp q₀ q₁ ε) *
        (Gamma (affExp p₀ p₁ ε + affExp q₀ q₁ ε))⁻¹ := by
      funext z; simp only [G, div_eq_mul_inv]
    rw [e]
    have hA : Continuous fun z => affExp p₀ p₁ z := by unfold affExp; fun_prop
    have hB : Continuous fun z => affExp q₀ q₁ z := by unfold affExp; fun_prop
    exact (((differentiableAt_Gamma_of_re_gt hε.1 hp).continuousAt.comp hA.continuousAt).mul
      ((differentiableAt_Gamma_of_re_gt hε.2 hq).continuousAt.comp hB.continuousAt)).mul
      (differentiable_one_div_Gamma.continuous.comp (hA.add hB)).continuousAt
  refine (betaGenFamily p₀ p₁ q₀ q₁).endpointDR_eq_of_eqOn
    (convex_betaGenDomain p₀ p₁ q₀ q₁).isPreconnected hG hWo hWU hW (fun z hz => ?_) hε
    (not_mem_betaGenFamily_poles hp hq) hGc
  have hi : IntervalIntegrable (betaGen p₀ p₁ q₀ q₁ z) volume 0 1 :=
    betaIntegral_convergent hz.1 hz.2
  rw [endpointDR_eq_integral (betaGenFamily p₀ p₁ q₀ q₁) (hWU hz) hi]
  exact betaIntegral_eq_Gamma_mul_div _ _ hz.1 hz.2

/-- **[H.E2c]** Endpoint data of a Beta integrand at a point of the domain. -/
noncomputable def betaGenData (p₀ p₁ q₀ q₁ : ℂ) {ε : ℂ} (hε : ε ∈ betaGenDomain p₀ p₁ q₀ q₁) :
    EndpointData (betaGen p₀ p₁ q₀ q₁ ε) 1 :=
  ((betaGenFamily p₀ p₁ q₀ q₁).exp ε hε).dataAt one_pos
    ((betaGenFamily p₀ p₁ q₀ q₁).mem_nbhd ε hε) ((betaGenFamily p₀ p₁ q₀ q₁).cont ε hε)

/-- **[H.E2d] A scaled Beta term.** If `g = c · x^{p(ε)−1}(1 − x)^{q(ε)−1}` on `(0, 1)`, under the
hypotheses of [H.E2], the regulated endpoint integral of `g` is `c Γ(p)Γ(q)/Γ(p + q)`. -/
theorem endpointRegAny_smul_betaGen {p₀ p₁ q₀ q₁ ε : ℂ}
    (hW : ∃ ε', 0 < (affExp p₀ p₁ ε').re ∧ 0 < (affExp q₀ q₁ ε').re)
    (hε : ε ∈ betaGenDomain p₀ p₁ q₀ q₁) (hp : affExp p₀ p₁ ε ≠ 0)
    (hq : affExp q₀ q₁ ε ≠ 0) (c : ℂ) {g : ℝ → ℂ}
    (hg : EqOn g (fun x => c * betaGen p₀ p₁ q₀ q₁ ε x) (Ioo 0 1)) :
    endpointRegAny g 1 = c * (Gamma (affExp p₀ p₁ ε) * Gamma (affExp q₀ q₁ ε) /
        Gamma (affExp p₀ p₁ ε + affExp q₀ q₁ ε)) := by
  rw [endpointRegAny_congr hg, endpointRegAny_smul (betaGenData p₀ p₁ q₀ q₁ hε) c,
    ← endpointDR, endpointDR_betaGen hW hε hp hq]

end DISFact.DR
