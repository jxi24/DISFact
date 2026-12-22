import DISFact.DimReg.WilsonProof
import DISFact.DimReg.SplitHardLoop
import DISFact.DimReg.SplitIsotropic

/-!
# Chapter 2 — Dimensional regularization: the scaling axiom of P0b

Rescaling `f ↦ f(c v, c ρ)` moves the radial split point `1 ↦ c` in every transverse
continuation, and the radial continuation is independent of the split point only off its poles
(B96). The span-closed property `ScaleRegular` ([P0b.s8]) records that the transverse profiles obey
`radialDRAny (g(c ·)) x = c^{−x} radialDRAny g x` for every `v`, every `c > 0` and every `x` off a
set `D` with `s − r ∉ D` off a discrete set of `s`. The generators satisfy it because their radial
data have exponents in finitely many arithmetic progressions independent of `v` ([P0b.s12],
[P0b.s15]); with it the IR and UV pieces transform by the change of variables `v ↦ c v`
([P0b.s17]), and [P0b.20] is the `scaling` field of [P0b].
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology
open scoped Pointwise

namespace DR

/-- **[P0b.s8] Scale regularity:** every transverse profile is radially admissible, and there is a
set `D` (with `s − r ∉ D` off a discrete set of `s`) off which every profile `f(v, ·)` obeys the
radial scaling law `radialDRAny (f v (c ·)) x = c^{−x} radialDRAny (f v) x` for all `c > 0`. -/
def ScaleRegular (r : ℕ) (f : DRIntegrand r) : Prop :=
  (∀ v, Nonempty (RadialAdmissible (f v))) ∧
    ∃ D : Set ℂ, (∀ᶠ s in codiscrete ℂ, s - (r : ℂ) ∉ D) ∧
      ∀ v (c : ℝ), 0 < c → ∀ x ∉ D,
        radialDRAny (fun ρ => f v (c * ρ)) x = (c : ℂ) ^ (-x) * radialDRAny (f v) x

/-- **[P0b.s9]** Scale regularity from admissibility data whose candidate poles lie in a fixed
set `D`. -/
theorem scaleRegular_of_poles {r : ℕ} {f : DRIntegrand r} {D : Set ℂ}
    (hD : ∀ᶠ s in codiscrete ℂ, s - (r : ℂ) ∉ D)
    (h : ∀ v, ∃ A : RadialAdmissible (f v), A.poles ⊆ D) : ScaleRegular r f :=
  ⟨fun v => ⟨(h v).choose⟩, D, hD, fun v _ hc _ hx =>
    radialDRAny_scale (h v).choose hc fun hp => hx ((h v).choose_spec hp)⟩

/-- **[P0b.s9a]** Scale regularity is closed under `f, g ↦ a f + g`. -/
theorem ScaleRegular.add_smul {r : ℕ} {f g : DRIntegrand r} (hf : ScaleRegular r f)
    (hg : ScaleRegular r g) (a : ℂ) : ScaleRegular r (a • f + g) := by
  obtain ⟨af, Df, hDf, ef⟩ := hf
  obtain ⟨ag, Dg, hDg, eg⟩ := hg
  have adm : ∀ v, Nonempty (RadialAdmissible ((a • f + g) v)) := fun v => by
    obtain ⟨A⟩ := af v
    obtain ⟨B⟩ := ag v
    exact ⟨(B.addSmul A a).congr fun ρ _ => by
      change g v ρ + a * f v ρ = a * f v ρ + g v ρ
      ring⟩
  refine ⟨adm, Df ∪ Dg, ?_, fun v c hc x hx => ?_⟩
  · filter_upwards [hDf, hDg] with s h1 h2
    exact fun h => h.elim h1 h2
  · rw [mem_union, not_or] at hx
    obtain ⟨A⟩ := af v
    obtain ⟨B⟩ := ag v
    have e1 : (fun ρ => (a • f + g) v (c * ρ)) = fun ρ => a * f v (c * ρ) + g v (c * ρ) := rfl
    have e2 : (a • f + g) v = fun ρ => a * f v ρ + g v ρ := rfl
    rw [e1, e2, radialDRAny_add_smul ⟨A.scale hc⟩ ⟨B.scale hc⟩, radialDRAny_add_smul ⟨A⟩ ⟨B⟩,
      ef v c hc x hx.1, eg v c hc x hx.2]
    ring

/-- **[P0b.s9b]** `0` is scale regular. -/
theorem scaleRegular_zero (r : ℕ) : ScaleRegular r 0 :=
  ⟨fun _ => nonempty_radialAdmissible_zero, ∅, Eventually.of_forall fun _ => by simp,
    fun v c _ x _ => by
      have e : (fun ρ => (0 : DRIntegrand r) v (c * ρ)) = fun _ => 0 := rfl
      have e' : (0 : DRIntegrand r) v = fun _ => 0 := rfl
      rw [e, e', radialDRAny_zero, mul_zero]⟩

/-- **[P0b.s9c]** Scale regularity is preserved by translation. -/
theorem ScaleRegular.translate {r : ℕ} {f : DRIntegrand r} (hf : ScaleRegular r f)
    (p : EuclideanSpace ℝ (Fin r)) : ScaleRegular r (translate f p) := by
  obtain ⟨af, D, hD, e⟩ := hf
  exact ⟨fun v => af (v + p), D, hD, fun v => e (v + p)⟩

/-- **[P0b.s9d]** Scale regularity is preserved by rescaling. -/
theorem ScaleRegular.rescale {r : ℕ} {f : DRIntegrand r} (hf : ScaleRegular r f) {c' : ℝ}
    (hc' : 0 < c') : ScaleRegular r (DR.rescale f c') := by
  obtain ⟨af, D, hD, e⟩ := hf
  refine ⟨fun v => ?_, D, hD, fun v c hc x hx => ?_⟩
  · obtain ⟨A⟩ := af (c' • v)
    exact ⟨A.scale hc'⟩
  · have h1 : (fun ρ => DR.rescale f c' v (c * ρ)) = fun ρ => f (c' • v) (c' * c * ρ) := by
      funext ρ
      simp only [DR.rescale, mul_assoc]
    have h2 : DR.rescale f c' v = fun ρ => f (c' • v) (c' * ρ) := rfl
    rw [h1, h2, e (c' • v) (c' * c) (mul_pos hc' hc) x hx, e (c' • v) c' hc' x hx, ofReal_mul,
      mul_cpow_ofReal_nonneg hc'.le hc.le]
    ring

/-- **[P0b.s10] The scale-regular integrands form a submodule.** -/
def scaleRegularSubmodule (r : ℕ) : Submodule ℂ (DRIntegrand r) where
  carrier := {f | ScaleRegular r f}
  add_mem' {f g} hf hg := by
    have h := ScaleRegular.add_smul hf hg 1
    rwa [one_smul] at h
  zero_mem' := scaleRegular_zero r
  smul_mem' c f hf := by
    have h := ScaleRegular.add_smul hf (scaleRegular_zero r) c
    rwa [add_zero] at h

/-! ### The Gaussian -/

/-- **[P0b.s11]** The Gaussian data are in exponent form `(0, 0)`: IR exponents `2k`, no UV
terms. -/
theorem expForm_gaussAdmissible {c : ℝ} (hc : 0 < c) : (gaussAdmissible hc).ExpForm 0 0 := by
  intro N
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [gaussAdmissible, gaussIRTerms, List.mem_map, List.mem_range] at ht
    obtain ⟨k, -, rfl⟩ := ht
    exact ⟨k, by push_cast; ring⟩
  · simp [gaussAdmissible] at ht

/-- **[P0b.s12] The Gaussian is scale regular.** -/
theorem scaleRegular_gaussian (r : ℕ) : ScaleRegular r (gaussian r) := by
  have key : ∀ v : EuclideanSpace ℝ (Fin r), gaussian r v =
      fun ρ => (Real.exp (-‖v‖ ^ 2) : ℂ) * gaussRadial 1 ρ + 0 := fun v => by
    funext ρ
    simp only [gaussian, gaussRadial]
    rw [add_zero, ← ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  refine ⟨fun v => ?_, propagatorPoles 0 0, eventually_sub_not_mem_propagatorPoles 0 0 r,
    fun v c hc x hx => ?_⟩
  · rw [key v]
    exact ⟨(nonempty_radialAdmissible_zero.some.addSmul (gaussAdmissible one_pos)
      (Real.exp (-‖v‖ ^ 2) : ℂ)).congr fun ρ _ => by simp⟩
  · have hx' : x ∉ (gaussAdmissible one_pos).poles := fun h =>
      hx ((expForm_gaussAdmissible one_pos).poles_subset h)
    have h1 := radialDRAny_add_smul ⟨(gaussAdmissible one_pos).scale hc⟩
      nonempty_radialAdmissible_zero (Real.exp (-‖v‖ ^ 2) : ℂ) x
    have h2 := radialDRAny_add_smul ⟨gaussAdmissible one_pos⟩
      nonempty_radialAdmissible_zero (Real.exp (-‖v‖ ^ 2) : ℂ) x
    have h3 := radialDRAny_scale (gaussAdmissible one_pos) hc hx'
    rw [key v]
    dsimp only
    rw [h1, h2, h3, radialDRAny_zero]
    ring

/-! ### Propagator products -/

/-- **[P0b.s13] Exponent pairs of a propagator product:** for each subset of the factors that are
massless at `v`, the pair `(−2 Σ_{massless} bᵢ, Σ_{massive} bᵢ)`. -/
def expPairs {r : ℕ} : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ) → List (ℂ × ℂ)
  | [] => [(0, 0)]
  | t :: l => (expPairs l).map (fun q => (-2 * t.2.2 + q.1, 0 + q.2)) ++
      (expPairs l).map (fun q => (0 + q.1, t.2.2 + q.2))

/-- **[P0b.s13a]** One complex-mass propagator at `v` has data in exponent form: scaleless
`(−2b, 0)` if its mass vanishes at `v`, massive `(0, b)` otherwise. -/
theorem exists_expForm_factorC {r : ℕ} (v p : EuclideanSpace ℝ (Fin r)) {μ : ℂ}
    (hμ : μ ∈ complexMassDomain) (b : ℂ) :
    ∃ A : RadialAdmissible (fun ρ : ℝ => propagatorIntegrandC r p μ b v ρ),
      A.ExpForm (-2 * b) 0 ∨ A.ExpForm 0 b := by
  set μ' : ℂ := ((‖v + p‖ ^ 2 : ℝ) : ℂ) + μ with hμ'
  have hf : ∀ ρ : ℝ, propagatorIntegrandC r p μ b v ρ = ((ρ : ℂ) ^ 2 + μ') ^ (-b) := fun ρ => by
    simp only [propagatorIntegrandC, hμ']
    congr 1
    push_cast
    ring
  rcases eq_or_ne μ' 0 with h0 | h0
  · have heq : EqOn (fun ρ : ℝ => (ρ : ℂ) ^ (-2 * b))
        (fun ρ : ℝ => propagatorIntegrandC r p μ b v ρ) (Ioi 0) := fun ρ hρ => by
      have hρ0 : 0 ≤ ρ := (mem_Ioi.mp hρ).le
      simp only [hf, h0, add_zero]
      rw [show -2 * b = 2 * -b by ring,
        cpow_mul (x := (ρ : ℂ)) (y := 2) (-b)
          (by simp [log_im, arg_ofReal_of_nonneg hρ0, Real.pi_pos])
          (by simp [log_im, arg_ofReal_of_nonneg hρ0, Real.pi_pos.le]), cpow_two]
    exact ⟨(scalelessAdmissible (-2 * b)).congr heq, Or.inl ((expForm_scaleless _).congr heq)⟩
  · have hs : μ' ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      simp only [complexMassDomain, mem_ofPred_eq] at hμ
      have hre : μ'.re = ‖v + p‖ ^ 2 + μ.re := by rw [hμ', add_re, ofReal_re]
      have him : μ'.im = μ.im := by rw [hμ', add_im, ofReal_im, zero_add]
      rcases hμ with h | ⟨h1, h2⟩
      · right
        rw [him]
        exact h.ne
      · left
        rcases (show 0 ≤ μ'.re by rw [hre]; positivity).lt_or_eq with h3 | h3
        · exact h3
        · exact absurd (Complex.ext (by rw [Complex.zero_re]; exact h3.symm)
            (by rw [Complex.zero_im, him, h1])) h0
    have heq : EqOn (propagatorRadialC 0 b μ') (fun ρ : ℝ => propagatorIntegrandC r p μ b v ρ)
        (Ioi 0) := fun ρ _ => by
      simp only [propagatorRadialC, cpow_zero, one_mul, hf]
    exact ⟨(propagatorAdmissibleC 0 b hs).congr heq,
      Or.inr ((expForm_propagatorC b hs).congr heq)⟩

/-- **[P0b.s13b]** A complex-mass propagator product at `v` has data in exponent form with an
exponent pair from `expPairs l`. -/
theorem exists_expForm_propagatorProductC {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) :
    ∀ l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ), (∀ t ∈ l, t.2.1 ∈ complexMassDomain) →
      ∃ A : RadialAdmissible (propagatorProductC r l v), ∃ q ∈ expPairs l, A.ExpForm q.1 q.2
  | [], _ => by
    have heq : EqOn (fun ρ : ℝ => (ρ : ℂ) ^ (0 : ℂ)) (propagatorProductC r [] v) (Ioi 0) :=
      fun ρ _ => by simp [propagatorProductC]
    exact ⟨(scalelessAdmissible 0).congr heq, (0, 0), by simp [expPairs],
      (expForm_scaleless 0).congr heq⟩
  | t :: l, hl => by
    obtain ⟨A, q, hq, hA⟩ := exists_expForm_propagatorProductC v l fun t' ht' =>
      hl t' (List.mem_cons_of_mem _ ht')
    obtain ⟨B, hB⟩ := exists_expForm_factorC v t.1 (hl t (by simp)) t.2.2
    have heq : EqOn (fun ρ : ℝ => propagatorIntegrandC r t.1 t.2.1 t.2.2 v ρ *
        propagatorProductC r l v ρ) (propagatorProductC r (t :: l) v) (Ioi 0) := fun ρ _ => by
      simp [propagatorProductC]
    refine ⟨(B.mul A).congr heq, ?_⟩
    rcases hB with hB | hB
    · refine ⟨(-2 * t.2.2 + q.1, 0 + q.2), ?_, (hB.mul hA).congr heq⟩
      simp only [expPairs, List.mem_append, List.mem_map]
      exact Or.inl ⟨q, hq, rfl⟩
    · refine ⟨(0 + q.1, t.2.2 + q.2), ?_, (hB.mul hA).congr heq⟩
      simp only [expPairs, List.mem_append, List.mem_map]
      exact Or.inr ⟨q, hq, rfl⟩

/-- **[P0b.s14]** The union of the closed-form pole sets of the exponent pairs is avoided by
`s − r` off a discrete set. -/
theorem eventually_not_mem_expPairsPoles {r : ℕ} (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) :
    ∀ᶠ s in codiscrete ℂ,
      s - (r : ℂ) ∉ {x | ∃ q ∈ expPairs l, x ∈ propagatorPoles q.1 q.2} := by
  have h := (Filter.eventually_all_finite (expPairs l).finite_toSet).mpr
    fun q _ => eventually_sub_not_mem_propagatorPoles q.1 q.2 r
  filter_upwards [h] with s hs
  rintro ⟨q, hq, hx⟩
  exact hs q hq hx

/-- **[P0b.s15] Complex-mass propagator products are scale regular.** -/
theorem scaleRegular_propagatorProductC {r : ℕ} (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ))
    (hl : ∀ t ∈ l, t.2.1 ∈ complexMassDomain) : ScaleRegular r (propagatorProductC r l) :=
  scaleRegular_of_poles (eventually_not_mem_expPairsPoles l) fun v => by
    obtain ⟨A, q, hq, hA⟩ := exists_expForm_propagatorProductC v l hl
    exact ⟨A, fun x hx => ⟨q, hq, hA.poles_subset hx⟩⟩

/-- **[P0b.s15a] Real-mass propagator products are scale regular.** -/
theorem scaleRegular_propagatorProduct {r : ℕ} (l : List (EuclideanSpace ℝ (Fin r) × ℝ × ℂ)) :
    ScaleRegular r (propagatorProduct r l) := by
  rw [← propagatorProductC_ofReal_sq]
  refine scaleRegular_propagatorProductC _ fun t ht => ?_
  obtain ⟨t', -, rfl⟩ := List.mem_map.mp ht
  exact ofReal_sq_mem_complexMassDomain _

/-- **[P0b.s16] Every admissible integrand is scale regular.** -/
theorem scaleRegular_of_mem_admissible {r : ℕ} {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r) : ScaleRegular r f := by
  refine (Submodule.span_le.mpr (fun g hg => ?_) :
    Submodule.span ℂ (wilsonGen r) ≤ scaleRegularSubmodule r) hf
  obtain ⟨c, q, hc, h⟩ := hg
  rcases h with rfl | ⟨l, ⟨-, rfl⟩ | ⟨l', hl', rfl⟩⟩
  · exact ((scaleRegular_gaussian r).rescale hc).translate q
  · exact ((scaleRegular_propagatorProduct l).rescale hc).translate q
  · exact ((scaleRegular_propagatorProductC l' hl').rescale hc).translate q

/-! ### Change of variables in the pieces -/

/-- **[P0b.s17] Pieces of a rescaled integrand:** if `G` continues the piece of `f` over `c • A`,
then `c^{−s} G` continues the piece of `rescale f c` over `A`. -/
theorem ContinuesPiece.rescale {r : ℕ} {f : DRIntegrand r} (hreg : ScaleRegular r f) {c : ℝ}
    (hc : 0 < c) {A : Set (EuclideanSpace ℝ (Fin r))} (hA : MeasurableSet A)
    (hcA : MeasurableSet (c • A)) {H : Set ℂ} {G : ℂ → ℂ} (h : ContinuesPiece r f (c • A) H G) :
    ContinuesPiece r (DR.rescale f c) A H (fun s => (c : ℂ) ^ (-s) * G s) := by
  obtain ⟨-, D, hD, hsc⟩ := hreg
  obtain ⟨hG, hev⟩ := h
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hslit : (c : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hc
  refine ⟨fun z hz => ((analyticAt_const.cpow (by fun_prop : AnalyticAt ℂ (fun s : ℂ => -s) z)
    hslit).meromorphicAt).mul (hG z hz), ?_⟩
  filter_upwards [hev, hD.filter_mono (codiscreteWithin_mono (subset_univ H))] with s hs hsD
  obtain ⟨hi, hs⟩ := hs
  have ht : transverseDR s r (DR.rescale f c) =
      fun v => (c : ℂ) ^ (-(s - r)) * transverseDR s r f (c • v) := funext fun v => by
    unfold transverseDR
    rw [show DR.rescale f c v = fun ρ => f (c • v) (c * ρ) from rfl, hsc (c • v) c hc _ hsD]
    ring
  have hint : IntegrableOn (fun v => transverseDR s r f (c • v)) A := by
    rw [← integrable_indicator_iff hA]
    have e : A.indicator (fun v => transverseDR s r f (c • v)) =
        fun v => (c • A).indicator (transverseDR s r f) (c • v) := by
      funext v
      by_cases hv : v ∈ A <;> simp [Set.indicator, smul_mem_smul_set_iff₀ hc.ne', hv]
    rw [e, integrable_comp_smul_iff volume ((c • A).indicator (transverseDR s r f)) hc.ne',
      integrable_indicator_iff hcA]
    exact hi
  refine ⟨by rw [ht]; exact hint.const_mul _, ?_⟩
  rw [pieceIntegral, ht, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume (transverseDR s r f) A hc,
    finrank_euclideanSpace_fin, show ∫ v in c • A, transverseDR s r f v =
      pieceIntegral r f (c • A) s from rfl, ← hs, real_smul, ofReal_inv, ofReal_pow,
    show -(s - (r : ℂ)) = -s + r by ring, cpow_add _ _ hc0, cpow_natCast]
  have hcr : (c : ℂ) ^ r ≠ 0 := pow_ne_zero _ hc0
  field_simp

/-- **[P0b.s18] Scaling of the split continuation** for a good, scale-regular integrand. -/
theorem splitDR_rescale_of_scaleRegular {r : ℕ} {f : DRIntegrand r} (hf : SplitGood r f)
    (hreg : ScaleRegular r f) {c : ℝ} (hc : 0 < c) :
    splitDR r (DR.rescale f c) =ᶠ[codiscrete ℂ] fun s => (c : ℂ) ^ (-s) * splitDR r f s := by
  obtain ⟨⟨R₀, hR₀⟩, -⟩ := hf
  refine (splitDR_of_pieces (div_pos hR₀.1 hc) fun R hR => ?_).2
  have hcR : R₀ ≤ c * R := by
    rw [div_le_iff₀ hc] at hR
    linarith
  have hball : c • Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R = Metric.ball 0 (c * R) := by
    rw [smul_ball hc.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hc]
  have hcompl : c • (Metric.ball (0 : EuclideanSpace ℝ (Fin r)) R)ᶜ =
      (Metric.ball 0 (c * R))ᶜ := by
    rw [← hball]
    exact smul_set_compl (α := ℝˣ) (a := Units.mk0 c hc.ne')
  obtain ⟨⟨G₁, σ₁, h₁⟩, ⟨G₂, σ₂, h₂⟩, e⟩ := hR₀.2 (c * R) hcR
  have h₁' : ContinuesPiece r f (c • Metric.ball 0 R) (rightHalf σ₁) G₁ := by
    rw [hball]; exact h₁
  have h₂' : ContinuesPiece r f (c • (Metric.ball 0 R)ᶜ) (leftHalf σ₂) G₂ := by
    rw [hcompl]; exact h₂
  refine ⟨_, _, ⟨σ₁, h₁'.rescale hreg hc measurableSet_ball
      (by rw [hball]; exact measurableSet_ball)⟩,
    ⟨σ₂, h₂'.rescale hreg hc measurableSet_ball.compl
      (by rw [hcompl]; exact measurableSet_ball.compl)⟩, ?_⟩
  rw [splitDR_eq hR₀, ← e]
  filter_upwards [splitValue_eventuallyEq ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩] with s hs
  simp only [Pi.add_apply] at hs ⊢
  rw [hs]
  ring

/-- **[P0b.20] Scaling axiom of `radialDimReg`** (the `scaling` field of [P0b]). -/
theorem radialDimReg_scaling (r : ℕ) (f : DRIntegrand r) (c : ℝ) (hc : 0 < c)
    (hf : f ∈ radialDimReg.admissible r) :
    (fun s => radialDimReg.integral s r (rescale f c)) =ᶠ[codiscrete ℂ]
      fun s => (c : ℂ) ^ (-s) * radialDimReg.integral s r f :=
  splitDR_rescale_of_scaleRegular (splitGood_of_mem_admissible hf)
    (scaleRegular_of_mem_admissible hf) hc

end DR

end DISFact
