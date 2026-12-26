import DISFact.DimReg.SplitMixtureFull

/-!
# [P4.h11.c3.e5] Finite sums of mixtures, and Lemma E at `s = 2 − 2ε`

Linearity of the split continuation on finite sums of the mixtures of [P4.h11.c3.e3] and
[P4.h11.c3.e4], the two-denominator form
`∫ (a₀ + a₂ W + Σⱼ ⟨eⱼ, v + q⟩ a₁ⱼ)/((W + μ)(W + μ')) dω`, `W = ‖v + q‖² + ρ²`, `μ' = μ + δ`, of the
one-loop ladder (partial fractions), and the values at `s = 2 − 2ε`, `0 < |ε| < 1`.
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {a b μ μ' : Ω → ℂ} {η : ℝ} {r : ℕ}

/-- **[P4.h11.c3.e5.h1] Linearity on finite sums** of good integrands. -/
theorem splitGood_finsetSum {ι : Type*} (T : Finset ι) (c : ι → ℂ) (f : ι → DRIntegrand r)
    (hf : ∀ i ∈ T, SplitGood r (f i)) :
    SplitGood r (∑ i ∈ T, c i • f i) ∧
      splitDR r (∑ i ∈ T, c i • f i) =ᶠ[codiscrete ℂ]
        fun s => ∑ i ∈ T, c i * splitDR r (f i) s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨splitGood_zero r, ?_⟩
    have h := (SplitGood.add_smul (splitGood_zero r) (splitGood_zero r) (-1)).2
    simp only [smul_zero, add_zero] at h
    filter_upwards [h] with s hs
    linear_combination hs
  | insert i T hi ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    have h := SplitGood.add_smul (hf i (Finset.mem_insert_self i T)) h1 (c i)
    refine ⟨h.1, ?_⟩
    filter_upwards [h.2, h2] with s hs hs2
    rw [hs, hs2]

namespace MixedMass

/-- **[P4.h11.c3.e5.h2]** Sums of weights. -/
theorem add (ha : MixedMass ν a μ η) (hb : MixedMass ν b μ η) :
    MixedMass ν (fun ω => a ω + b ω) μ η where
  eta_pos := ha.eta_pos
  meas_weight := ha.meas_weight.add hb.meas_weight
  meas_mass := ha.meas_mass
  le_abs_im := ha.le_abs_im
  moment N := by
    refine ((ha.moment N).add (hb.moment N)).mono' ((ha.meas_weight.add hb.meas_weight).norm.mul
      (ha.meas_mass.norm.pow_const N).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul]
    gcongr
    exact norm_add_le _ _

/-- **[P4.h11.c3.e5.h3]** Constant multiples of weights. -/
theorem const_mul (h : MixedMass ν a μ η) (c : ℂ) : MixedMass ν (fun ω => c * a ω) μ η where
  eta_pos := h.eta_pos
  meas_weight := h.meas_weight.const_mul c
  meas_mass := h.meas_mass
  le_abs_im := h.le_abs_im
  moment N := ((h.moment N).const_mul ‖c‖).congr
    (Eventually.of_forall fun ω => by simp only [norm_mul]; ring)

/-- **[P4.h11.c3.e5.h4]** Weights times the mass. -/
theorem mul_mass (h : MixedMass ν a μ η) : MixedMass ν (fun ω => a ω * μ ω) μ η where
  eta_pos := h.eta_pos
  meas_weight := h.meas_weight.mul h.meas_mass.aestronglyMeasurable
  meas_mass := h.meas_mass
  le_abs_im := h.le_abs_im
  moment N := (h.moment (N + 1)).congr
    (Eventually.of_forall fun ω => by simp only [norm_mul]; ring)

/-- **[P4.h11.c3.e5.h5]** Masses shifted by a complex constant that stay away from the real axis. -/
theorem of_add_const (h : MixedMass ν a μ η) {δ : ℂ} (hμ : ∀ ω, μ' ω = μ ω + δ)
    (him : ∀ ω, η ≤ |(μ' ω).im|) : MixedMass ν a μ' η where
  eta_pos := h.eta_pos
  meas_weight := h.meas_weight
  meas_mass := by rw [funext hμ]; exact h.meas_mass.add_const δ
  le_abs_im := him
  moment N := by
    have hm : Measurable μ' := by rw [funext hμ]; exact h.meas_mass.add_const δ
    refine (h.moment_affine ‖δ‖ 1 N).mono' (h.meas_weight.norm.mul
      (hm.norm.pow_const N).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity), hμ]
    gcongr
    linarith [norm_add_le (μ ω) δ]

/-- **[P4.h11.c3.e5.h6]** One mixture denominator is integrable in `ω`. -/
theorem integrable_div (h : MixedMass ν a μ η) (X : ℝ) :
    Integrable (fun ω => a ω / ((X : ℂ) + μ ω)) ν :=
  (h.integrable_mul_cpow (-1) X).congr
    (Eventually.of_forall fun ω => by simp only [cpow_neg_one, div_eq_mul_inv])

end MixedMass

/-- **[P4.h11.c3.e5] Finite sums of mixtures:** the terms without numerator give their closed forms
([P4.h11.c3.e3]), the terms linear in `v + q` give `0`. -/
theorem splitDR_sum_mixIntegrand [SFinite ν] {ι κ : Type*} (hr : 1 ≤ r)
    (q : EuclideanSpace ℝ (Fin r)) (T : Finset ι) (c : ι → ℂ) {a μ : ι → Ω → ℂ} {η : ι → ℝ}
    (h : ∀ i ∈ T, MixedMass ν (a i) (μ i) (η i)) (S : Finset κ) (d : κ → ℂ) {a' μ' : κ → Ω → ℂ}
    {η' : κ → ℝ} (h' : ∀ j ∈ S, MixedMass ν (a' j) (μ' j) (η' j))
    (e : κ → EuclideanSpace ℝ (Fin r)) {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 + 2 * n) :
    splitDR r (fun v ρ => ∑ i ∈ T, c i * mixIntegrand r ν (a i) (μ i) q v ρ +
        ∑ j ∈ S, d j * mixIntegrandLin r ν (a' j) (μ' j) q (e j) v ρ) s =
      ∑ i ∈ T, c i * ((Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) *
        ∫ ω, a i ω * μ i ω ^ (s / 2 - 1) ∂ν) := by
  obtain ⟨g1, v1⟩ := splitGood_finsetSum T c (fun i => mixIntegrand r ν (a i) (μ i) q)
    fun i hi => ((h i hi).splitGood_mixIntegrand hr q).1
  obtain ⟨g2, v2⟩ := splitGood_finsetSum S d (fun j => mixIntegrandLin r ν (a' j) (μ' j) q (e j))
    fun j hj => ((h' j hj).splitGood_mixIntegrandLin hr q (e j)).1
  have h3 := (g1.add_smul g2 1).2
  have ef : (1 : ℂ) • (∑ i ∈ T, c i • mixIntegrand r ν (a i) (μ i) q) +
      ∑ j ∈ S, d j • mixIntegrandLin r ν (a' j) (μ' j) q (e j) =
      fun v ρ => ∑ i ∈ T, c i * mixIntegrand r ν (a i) (μ i) q v ρ +
        ∑ j ∈ S, d j * mixIntegrandLin r ν (a' j) (μ' j) q (e j) v ρ := by
    funext v ρ
    simp only [one_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [ef] at h3
  have hv : splitDR r (fun v ρ => ∑ i ∈ T, c i * mixIntegrand r ν (a i) (μ i) q v ρ +
        ∑ j ∈ S, d j * mixIntegrandLin r ν (a' j) (μ' j) q (e j) v ρ) =ᶠ[codiscrete ℂ]
      fun s => ∑ i ∈ T, c i * splitDR r (mixIntegrand r ν (a i) (μ i) q) s := by
    filter_upwards [h3, v1, v2] with s h3 v1 v2
    rw [h3, v1, v2, one_mul, Finset.sum_eq_zero (s := S), add_zero]
    intro j hj
    rw [(h' j hj).splitDR_mixIntegrandLin hr q (e j) s, mul_zero]
  have hc : ∀ i ∈ T, splitDR r (mixIntegrand r ν (a i) (μ i) q) =ᶠ[codiscrete ℂ] _ :=
    fun i hi => ((h i hi).splitGood_mixIntegrand hr q).2
  have hall := (Filter.eventually_all_finset T).mpr hc
  refine splitDR_eq_of_analyticAt (G := fun s => ∑ i ∈ T, c i * ((Real.pi : ℂ) ^ (s / 2) *
    Gamma (1 - s / 2) * ∫ ω, a i ω * μ i ω ^ (s / 2 - 1) ∂ν)) ?_ ?_
  · filter_upwards [hv, hall] with s hv hall
    rw [hv]
    exact Finset.sum_congr rfl fun i hi => by rw [hall i hi]
  · exact Finset.analyticAt_fun_sum T fun i hi =>
      analyticAt_const.mul ((h i hi).analyticAt_closed hs)

/-- **[P4.h11.c3.e5.d1] The two-denominator mixture**
`∫ (a₀ + a₂ W + Σⱼ ⟨eⱼ, v + q⟩ a₁ⱼ)/((W + μ)(W + μ')) dω` with `W = ‖v + q‖² + ρ²`. -/
noncomputable def mixPair {κ : Type*} (r : ℕ) (ν : Measure Ω) (a₀ a₂ : Ω → ℂ) (S : Finset κ)
    (a₁ : κ → Ω → ℂ) (e : κ → EuclideanSpace ℝ (Fin r)) (μ μ' : Ω → ℂ)
    (q : EuclideanSpace ℝ (Fin r)) : DRIntegrand r :=
  fun v ρ => ∫ ω, (a₀ ω + a₂ ω * ((‖v + q‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) +
      ∑ j ∈ S, ((inner ℝ (e j) (v + q) : ℝ) : ℂ) * a₁ j ω) /
    ((((‖v + q‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + μ ω) * (((‖v + q‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + μ' ω)) ∂ν

/-- **[P4.h11.c3.e5.h7]** Partial fractions for the two-denominator mixture. -/
theorem mixPair_eq {κ : Type*} {a₀ a₂ : Ω → ℂ} {S : Finset κ} {a₁ : κ → Ω → ℂ}
    (h₀ : MixedMass ν a₀ μ η) (h₂ : MixedMass ν a₂ μ η) (h₁ : ∀ j ∈ S, MixedMass ν (a₁ j) μ η)
    {δ : ℂ} (hδ : δ ≠ 0) (hμ : ∀ ω, μ' ω = μ ω + δ) (him : ∀ ω, η ≤ |(μ' ω).im|)
    (e : κ → EuclideanSpace ℝ (Fin r)) (q v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ) :
    mixPair r ν a₀ a₂ S a₁ e μ μ' q v ρ =
      δ⁻¹ * mixIntegrand r ν (fun ω => a₀ ω + -1 * (a₂ ω * μ ω)) μ q v ρ +
        -δ⁻¹ * mixIntegrand r ν (fun ω => a₀ ω + -1 * (a₂ ω * μ' ω)) μ' q v ρ +
      ∑ j ∈ S, (δ⁻¹ * mixIntegrandLin r ν (a₁ j) μ q (e j) v ρ +
        -δ⁻¹ * mixIntegrandLin r ν (a₁ j) μ' q (e j) v ρ) := by
  have h₀' := h₀.of_add_const hμ him
  have h₂' := h₂.of_add_const hμ him
  unfold mixPair mixIntegrandLin mixIntegrand
  generalize hX : ‖v + q‖ ^ 2 + ρ ^ 2 = X
  have i1 := ((h₀.add (h₂.mul_mass.const_mul (-1))).integrable_div X).const_mul δ⁻¹
  have i2 := ((h₀'.add (h₂'.mul_mass.const_mul (-1))).integrable_div X).const_mul (-δ⁻¹)
  have i3 : ∀ j ∈ S, Integrable (fun ω => δ⁻¹ * (((inner ℝ (e j) (v + q) : ℝ) : ℂ) *
      (a₁ j ω / ((X : ℂ) + μ ω)))) ν := fun j hj =>
    (((h₁ j hj).integrable_div X).const_mul _).const_mul _
  have i4 : ∀ j ∈ S, Integrable (fun ω => -δ⁻¹ * (((inner ℝ (e j) (v + q) : ℝ) : ℂ) *
      (a₁ j ω / ((X : ℂ) + μ' ω)))) ν := fun j hj =>
    ((((h₁ j hj).of_add_const hμ him).integrable_div X).const_mul _).const_mul _
  simp only [← integral_const_mul]
  have i5 : ∀ j ∈ S, Integrable (fun ω => δ⁻¹ * (((inner ℝ (e j) (v + q) : ℝ) : ℂ) *
      (a₁ j ω / ((X : ℂ) + μ ω))) + -δ⁻¹ * (((inner ℝ (e j) (v + q) : ℝ) : ℂ) *
      (a₁ j ω / ((X : ℂ) + μ' ω)))) ν := fun j hj => (i3 j hj).add (i4 j hj)
  have i6 : Integrable (fun ω => δ⁻¹ * ((a₀ ω + -1 * (a₂ ω * μ ω)) / ((X : ℂ) + μ ω)) +
      -δ⁻¹ * ((a₀ ω + -1 * (a₂ ω * μ' ω)) / ((X : ℂ) + μ' ω))) ν := i1.add i2
  rw [← integral_add i1 i2,
    Finset.sum_congr rfl fun j hj => (integral_add (i3 j hj) (i4 j hj)).symm,
    ← integral_finsetSum S i5, ← integral_add i6 (integrable_finsetSum S i5)]
  congr 1; funext ω
  have n1 := h₀.add_ne_zero X ω
  have n2 := h₀'.add_ne_zero X ω
  have es : ∑ j ∈ S, (δ⁻¹ * (((inner ℝ (e j) (v + q) : ℝ) : ℂ) * (a₁ j ω / ((X : ℂ) + μ ω))) +
      -δ⁻¹ * (((inner ℝ (e j) (v + q) : ℝ) : ℂ) * (a₁ j ω / ((X : ℂ) + μ' ω)))) =
      (∑ j ∈ S, ((inner ℝ (e j) (v + q) : ℝ) : ℂ) * a₁ j ω) *
        (δ⁻¹ * (1 / ((X : ℂ) + μ ω) - 1 / ((X : ℂ) + μ' ω))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [es]
  generalize (∑ j ∈ S, ((inner ℝ (e j) (v + q) : ℝ) : ℂ) * a₁ j ω) = K
  rw [hμ] at n2 ⊢
  field_simp
  ring

/-- **[P4.h11.c3.e5.h8] Lemma E for the two-denominator mixture.** With `μ' = μ + δ`, `δ ≠ 0`, both
masses at distance `≥ η` from the real axis, and all moments of the numerator weights finite, the
regulated value is
`π^{s/2} Γ(1 − s/2) δ⁻¹ [∫ (a₀ − a₂ μ) μ^{s/2−1} − ∫ (a₀ − a₂ μ') μ'^{s/2−1}]` at every
`s ∉ {2, 4, 6, …}`. -/
theorem splitDR_mixPair [SFinite ν] {κ : Type*} {a₀ a₂ : Ω → ℂ} {S : Finset κ} {a₁ : κ → Ω → ℂ}
    (hr : 1 ≤ r) (h₀ : MixedMass ν a₀ μ η) (h₂ : MixedMass ν a₂ μ η)
    (h₁ : ∀ j ∈ S, MixedMass ν (a₁ j) μ η) {δ : ℂ} (hδ : δ ≠ 0) (hμ : ∀ ω, μ' ω = μ ω + δ)
    (him : ∀ ω, η ≤ |(μ' ω).im|) (e : κ → EuclideanSpace ℝ (Fin r))
    (q : EuclideanSpace ℝ (Fin r)) {s : ℂ} (hs : ∀ n : ℕ, s ≠ 2 + 2 * n) :
    splitDR r (mixPair r ν a₀ a₂ S a₁ e μ μ' q) s =
      (Real.pi : ℂ) ^ (s / 2) * Gamma (1 - s / 2) * (δ⁻¹ *
        ((∫ ω, (a₀ ω - a₂ ω * μ ω) * μ ω ^ (s / 2 - 1) ∂ν) -
          ∫ ω, (a₀ ω - a₂ ω * μ' ω) * μ' ω ^ (s / 2 - 1) ∂ν)) := by
  have h₀' := h₀.of_add_const hμ him
  have h₂' := h₂.of_add_const hμ him
  set M : Bool → Ω → ℂ := fun i => bif i then μ else μ'
  set C : Bool → ℂ := fun i => bif i then δ⁻¹ else -δ⁻¹
  have key := splitDR_sum_mixIntegrand (ν := ν) hr q (Finset.univ : Finset Bool) C
    (a := fun i ω => a₀ ω + -1 * (a₂ ω * M i ω)) (μ := M) (η := fun _ => η)
    (fun i _ => by
      cases i
      · exact h₀'.add (h₂'.mul_mass.const_mul (-1))
      · exact h₀.add (h₂.mul_mass.const_mul (-1)))
    (S ×ˢ (Finset.univ : Finset Bool)) (fun j => C j.2) (a' := fun j => a₁ j.1)
    (μ' := fun j => M j.2) (η' := fun _ => η)
    (fun j hj => by
      obtain ⟨j, i⟩ := j
      have hj' := h₁ j (Finset.mem_product.mp hj).1
      cases i
      · exact hj'.of_add_const hμ him
      · exact hj') (fun j => e j.1) hs
  have ef : mixPair r ν a₀ a₂ S a₁ e μ μ' q = fun v ρ =>
      ∑ i : Bool, C i * mixIntegrand r ν (fun ω => a₀ ω + -1 * (a₂ ω * M i ω)) (M i) q v ρ +
        ∑ j ∈ S ×ˢ (Finset.univ : Finset Bool),
          C j.2 * mixIntegrandLin r ν (a₁ j.1) (M j.2) q (e j.1) v ρ := by
    funext v ρ
    rw [mixPair_eq h₀ h₂ h₁ hδ hμ him e q v ρ, Finset.sum_product]
    simp only [Fintype.sum_bool, M, C, Bool.cond_true, Bool.cond_false]
  rw [ef, key]
  simp only [Fintype.sum_bool, M, C, Bool.cond_true, Bool.cond_false, neg_one_mul, ← sub_eq_add_neg]
  ring

/-! ### Values at `s = 2 − 2ε` -/

/-- **[P4.h11.c3.e3.h11]** For `0 < |ε| < 1` the dimension `2 − 2ε` is not a pole. -/
theorem two_sub_two_mul_ne {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) (n : ℕ) :
    (2 : ℂ) - 2 * ε ≠ 2 + 2 * n := fun h => by
  have e : ε = -(n : ℂ) := by linear_combination -h / 2
  rw [e, norm_neg, norm_natCast] at h1
  have hn : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    omega
  exact h0 (by rw [e, hn]; simp)

/-- **[P4.h11.c3.e3.eps] Lemma E at `s = 2 − 2ε`**, for every `ε` with `0 < |ε| < 1` (either sign of
`Re ε`): the regulated value is `π^{1−ε} Γ(ε) ∫ a(ω) μ(ω)^{−ε} dω`. -/
theorem MixedMass.splitDR_mixIntegrand_eps [SFinite ν] (h : MixedMass ν a μ η) (hr : 1 ≤ r)
    (q : EuclideanSpace ℝ (Fin r)) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) :
    splitDR r (mixIntegrand r ν a μ q) (2 - 2 * ε) =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * ∫ ω, a ω * μ ω ^ (-ε) ∂ν := by
  rw [h.splitDR_mixIntegrand hr q (two_sub_two_mul_ne h0 h1)]
  rw [show (2 - 2 * ε) / 2 = 1 - ε by ring, show (1 : ℂ) - (1 - ε) = ε by ring,
    show (1 : ℂ) - ε - 1 = -ε by ring]

/-- **[P4.h11.c3.e5.eps] The two-denominator mixture at `s = 2 − 2ε`**, `0 < |ε| < 1`. -/
theorem splitDR_mixPair_eps [SFinite ν] {κ : Type*} {a₀ a₂ : Ω → ℂ} {S : Finset κ}
    {a₁ : κ → Ω → ℂ} (hr : 1 ≤ r) (h₀ : MixedMass ν a₀ μ η) (h₂ : MixedMass ν a₂ μ η)
    (h₁ : ∀ j ∈ S, MixedMass ν (a₁ j) μ η) {δ : ℂ} (hδ : δ ≠ 0) (hμ : ∀ ω, μ' ω = μ ω + δ)
    (him : ∀ ω, η ≤ |(μ' ω).im|) (e : κ → EuclideanSpace ℝ (Fin r))
    (q : EuclideanSpace ℝ (Fin r)) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) :
    splitDR r (mixPair r ν a₀ a₂ S a₁ e μ μ' q) (2 - 2 * ε) =
      (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (δ⁻¹ *
        ((∫ ω, (a₀ ω - a₂ ω * μ ω) * μ ω ^ (-ε) ∂ν) -
          ∫ ω, (a₀ ω - a₂ ω * μ' ω) * μ' ω ^ (-ε) ∂ν)) := by
  rw [splitDR_mixPair hr h₀ h₂ h₁ hδ hμ him e q (two_sub_two_mul_ne hε hε1)]
  rw [show (2 - 2 * ε) / 2 = 1 - ε by ring, show (1 : ℂ) - (1 - ε) = ε by ring,
    show (1 : ℂ) - ε - 1 = -ε by ring]

/-- **[P4.h11.c3.e4.h3]** The coordinate numerator `(v + q)ᵢ` is the case `e = eᵢ` of
[P4.h11.c3.e4.d1]. -/
theorem mixIntegrandLin_single (ν : Measure Ω) (a μ : Ω → ℂ) (q : EuclideanSpace ℝ (Fin r))
    (i : Fin r) (v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ) :
    mixIntegrandLin r ν a μ q (EuclideanSpace.single i 1) v ρ =
      (((v + q) i : ℝ) : ℂ) * mixIntegrand r ν a μ q v ρ := by
  simp [mixIntegrandLin, EuclideanSpace.inner_single_left]

end DISFact.DR
