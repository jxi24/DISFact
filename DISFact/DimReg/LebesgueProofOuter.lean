import DISFact.DimReg.LebesgueProofCrit
import DISFact.DimReg.LebesgueProofInfGen
import DISFact.DimReg.LebesgueProofDecay
import DISFact.DimReg.LebesgueProofLimit
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# P0a.4, step B4: the outer piece of an integrand that decays at infinity

If `InfDecay r f a` ([P0a.4.60]) with `a > r + m`, the piece over `|v| ≥ R` is continued from
`Re s < a` ([P0a.4.70]). For `ρ ≤ |v|/4` the profile `f v` is its Taylor polynomial in `ρ²` plus a
remainder `O(ρ^{2K} |v|^{−a−2K})` ([P0a.4.71d]). Subtracting the polynomial there gives
`outerRem`, whose weighted lift is integrable for `r − 2K < Re s < a` ([P0a.4.75]); the
polynomial contributes `∑ⱼ (∫_A cⱼ(v) (|v|/4)^{s−r+2j} dv) / (s−r+2j)` ([P0a.4.77]). So the piece
integral is meromorphic on `Re s < a` ([P0a.4.78]), and the identity theorem applies.
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology

namespace DR

/-! ### Taylor coefficients in `ρ²` -/

/-- **[P0a.4.71a]** The `j`-th Taylor coefficient of `g` at `0`. -/
noncomputable def tayC (g : ℂ → ℂ) (j : ℕ) : ℂ := ((j.factorial : ℂ))⁻¹ * iteratedDeriv j g 0

/-- **[P0a.4.71b] Cauchy estimates.** If `g` is holomorphic with `‖g‖ ≤ M` on `‖u‖ < N²/4`, its
Taylor coefficients are `≤ M (8/N²)^j`, and for `‖u‖ ≤ N²/16` the Taylor remainder of order `K` is
`≤ 2M (8‖u‖/N²)^K`. -/
theorem taylor_bounds {g : ℂ → ℂ} {N M : ℝ} (hN : 0 < N) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 (N ^ 2 / 4)))
    (hb : ∀ u ∈ Metric.ball (0 : ℂ) (N ^ 2 / 4), ‖g u‖ ≤ M) :
    (∀ j, ‖tayC g j‖ ≤ M * (8 / N ^ 2) ^ j) ∧ ∀ (K : ℕ) (u : ℂ), ‖u‖ ≤ N ^ 2 / 16 →
      ‖g u - ∑ j ∈ Finset.range K, tayC g j * u ^ j‖ ≤ 2 * M * (8 * ‖u‖ / N ^ 2) ^ K := by
  have hN2 : 0 < N ^ 2 := by positivity
  have hsub : Metric.closedBall (0 : ℂ) (N ^ 2 / 8) ⊆ Metric.ball 0 (N ^ 2 / 4) :=
    Metric.closedBall_subset_ball (by linarith)
  have hc : ∀ j, ‖tayC g j‖ ≤ M * (8 / N ^ 2) ^ j := fun j => by
    have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
      (show 0 < N ^ 2 / 8 by positivity) (hg.diffContOnCl_ball hsub)
      (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
    have hj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    rw [tayC, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hj]
    refine h.trans (le_of_eq ?_)
    rw [show (8 / N ^ 2) = (N ^ 2 / 8)⁻¹ by rw [inv_div], inv_pow, div_eq_mul_inv, mul_assoc]
  refine ⟨hc, fun K u hu => ?_⟩
  have hu' : u ∈ Metric.ball (0 : ℂ) (N ^ 2 / 4) := by
    rw [mem_ball_zero_iff]; linarith
  have hs : HasSum (fun j => tayC g j * u ^ j) (g u) := by
    refine (Complex.hasSum_taylorSeries_on_ball hg hu').congr_fun ?_
    intro j
    simp only [tayC, sub_zero, smul_eq_mul]
    ring
  set q := 8 * ‖u‖ / N ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ hN2]; linarith
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := q) (C := M) (by linarith)
    (fun j => by
      rw [norm_mul, norm_pow]
      calc _ ≤ M * (8 / N ^ 2) ^ j * ‖u‖ ^ j :=
            mul_le_mul_of_nonneg_right (hc j) (by positivity)
        _ = M * q ^ j := by rw [mul_assoc, ← mul_pow, hq]; congr 2; ring) hs K
  rw [norm_sub_rev]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hM (pow_nonneg hq0 K)]

/-- **[P0a.4.71c] Taylor data of decay `a`:** for almost every `v` with `‖v‖ ≥ R₀`, `f v` has the
expansion `∑ cⱼ(v) ρ^{2j}` on `ρ ≤ ‖v‖/4`, with coefficients `O(‖v‖^{−a−2j})` and remainders
`O(ρ^{2K} ‖v‖^{−a−2K})`, and `f v ρ = O(ρ^{−a})`. -/
def TaylorDecay {r : ℕ} (f : DRIntegrand r) (a R₀ : ℝ)
    (c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ) (D : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ D j) ∧ ∀ᵐ v : EuclideanSpace ℝ (Fin r), R₀ ≤ ‖v‖ →
    (∀ j : ℕ, ‖c j v‖ ≤ D j * ‖v‖ ^ (-(a + 2 * j))) ∧
    (∀ (K : ℕ) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ‖v‖ / 4 →
      ‖f v ρ - ∑ j ∈ Finset.range K, c j v * (ρ : ℂ) ^ (2 * j)‖ ≤
        D K * ρ ^ (2 * K) * ‖v‖ ^ (-(a + 2 * K))) ∧
    ∀ ρ : ℝ, 0 < ρ → ‖f v ρ‖ ≤ D 0 * ρ ^ (-a)

/-- **[P0a.4.71d]** Decay at infinity gives Taylor data. -/
theorem InfDecay.exists_taylorDecay {r : ℕ} {f : DRIntegrand r} {a : ℝ} (ha : 0 ≤ a)
    (hd : InfDecay r f a) : ∃ R₀ c D, 1 ≤ R₀ ∧ TaylorDecay f a R₀ c D := by
  obtain ⟨g, hfg, R, C, hR, hC, h⟩ := hd
  refine ⟨R, fun j v => tayC (g v) j, fun j => 2 * C * 8 ^ j, hR, fun j => by positivity, ?_⟩
  filter_upwards [h] with v hv hRv
  obtain ⟨h1, h2, h3⟩ := hv hRv
  have hN : 0 < ‖v‖ := by linarith
  have hpow : ∀ j : ℕ, ‖v‖ ^ (-(a + 2 * j)) = ‖v‖ ^ (-a) * ((‖v‖ ^ 2) ^ j)⁻¹ := fun j => by
    rw [neg_add, Real.rpow_add hN, Real.rpow_neg hN.le (2 * j), ← pow_mul]
    norm_cast
  obtain ⟨hc, hrem⟩ := taylor_bounds hN (by positivity : 0 ≤ C * ‖v‖ ^ (-a)) h1 h2
  refine ⟨fun j => (hc j).trans ?_, fun K ρ hρ hρv => ?_, fun ρ hρ => (h3 ρ hρ).trans ?_⟩
  · rw [hpow, div_pow, div_eq_mul_inv]
    have : 0 ≤ C * ‖v‖ ^ (-a) * (8 ^ j * ((‖v‖ ^ 2) ^ j)⁻¹) := by positivity
    linarith
  · have hn : ‖(ρ : ℂ) ^ 2‖ = ρ ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ]
    have := hrem K ((ρ : ℂ) ^ 2) (by rw [hn]; nlinarith)
    rw [hfg v ρ hρ]
    simp only [pow_mul]
    refine this.trans (le_of_eq ?_)
    rw [hpow, hn, div_pow, mul_pow]
    ring
  · have hle : ρ ≤ infSize v ((ρ : ℂ) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith [sq_nonneg ‖v‖]
    have h4 := Real.rpow_le_rpow_of_nonpos hρ hle (by linarith : -a ≤ 0)
    have h5 : 0 ≤ C * ρ ^ (-a) := by positivity
    calc _ ≤ C * ρ ^ (-a) := mul_le_mul_of_nonneg_left h4 hC
      _ ≤ _ := by simp only [pow_zero]; linarith

/-- **[P0a.4.72]** The Taylor coefficients are a.e. measurable: `cⱼ(v)` is the limit of
`(f(v, t) − ∑_{i<j} cᵢ(v) t^{2i}) / t^{2j}` as `t → 0⁺`. -/
theorem TaylorDecay.aemeasurable {r : ℕ} {f : DRIntegrand r} {a R₀ : ℝ}
    {c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ} {D : ℕ → ℝ} (h : TaylorDecay f a R₀ c D)
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2) {R : ℝ}
    (hR₀ : R₀ ≤ R) (hR : 0 < R) (j : ℕ) :
    AEMeasurable (c j) (volume.restrict (Metric.ball 0 R)ᶜ) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have htt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun n v =>
    (f v (t n) - ∑ i ∈ Finset.range j, c i v * (t n : ℂ) ^ (2 * i)) / (t n : ℂ) ^ (2 * j))
    (fun n => ?_) ?_
  · refine AEMeasurable.div_const (AEMeasurable.sub ?_ ?_) _
    · exact (hmeas.comp (measurable_id.prodMk measurable_const)).aemeasurable
    · exact Finset.aemeasurable_fun_sum _ fun i hi =>
        (ih i (Finset.mem_range.mp hi)).mul_const _
  · filter_upwards [ae_restrict_of_ae h.2, ae_restrict_mem measurableSet_ball.compl] with v hv hvA
    have hvR : R ≤ ‖v‖ := by simpa using hvA
    obtain ⟨-, h2, -⟩ := hv (hR₀.trans hvR)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n => D (j + 1) * ‖v‖ ^ (-(a + 2 * ((j + 1 : ℕ) : ℝ))) * t n ^ 2)
        atTop (𝓝 0) := by simpa using (htt.pow 2).const_mul (D (j + 1) * _)
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
    filter_upwards [htt.eventually_le_const (show 0 < ‖v‖ / 4 by linarith)] with n hn
    have htc : (t n : ℂ) ^ (2 * j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (ht0 n).ne')
    have h3 := h2 (j + 1) (t n) (ht0 n).le hn
    rw [Finset.sum_range_succ, ← sub_sub] at h3
    rw [div_sub' htc, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ht0 n).le,
      div_le_iff₀ (pow_pos (ht0 n) _), mul_comm ((t n : ℂ) ^ (2 * j))]
    refine h3.trans (le_of_eq ?_)
    ring

/-! ### Integrability tools -/

/-- **[P0a.4.73a]** `‖v‖^{−p}` is integrable over `|v| ≥ R` for `p > r`, `R ≥ 1`. -/
theorem integrableOn_norm_rpow_compl_ball {r : ℕ} {p R : ℝ} (hp : (r : ℝ) < p) (hR : 1 ≤ R) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin r) => ‖v‖ ^ (-p)) (Metric.ball 0 R)ᶜ := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg r) hp
  have h := (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin r)) (μ := volume) (r := p)
    (by simpa using hp)).const_mul (2 ^ p)
  refine h.integrableOn.mono' (measurable_norm.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with v hv
  have hvR : R ≤ ‖v‖ := by simpa using hv
  have hN : 0 < ‖v‖ := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := Real.rpow_le_rpow_of_nonpos (show 0 < (1 + ‖v‖) / 2 by positivity)
    (show (1 + ‖v‖) / 2 ≤ ‖v‖ by linarith) (show -p ≤ 0 by linarith)
  refine h1.trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]

/-- **[P0a.4.73b]** The radial majorant: `ρ^e` for `ρ ≤ 1` and `ρ^{e'}` for `ρ > 1`. -/
noncomputable def radMaj (e e' : ℝ) (ρ : ℝ) : ℝ := if ρ ≤ 1 then ρ ^ e else ρ ^ e'

/-- **[P0a.4.73c]** The radial majorant is integrable on `(0, ∞)` for `e > −1 > e'`. -/
theorem integrableOn_radMaj {e e' : ℝ} (he : -1 < e) (he' : e' < -1) :
    IntegrableOn (radMaj e e') (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' he)) (fun ρ hρ => ?_) measurableSet_Ioc
    simp [radMaj, hρ.2]
  · refine IntegrableOn.congr_fun (integrableOn_Ioi_rpow_of_lt he' one_pos) (fun ρ hρ => ?_)
      measurableSet_Ioi
    simp [radMaj, not_le.mpr (mem_Ioi.mp hρ)]

/-- **[P0a.4.73d] Power-weighted integrals are analytic in the exponent.** If `ρ > 0` a.e. and
`ρ^{σᵢ−c} g` is integrable for `i = 1, 2`, then `s ↦ ∫ ρ^{s−c} g` is analytic on
`σ₁ < Re s < σ₂` (the parameter integral in [P0a.4.2], on any measure space). -/
theorem analyticAt_integral_cpow_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρm : Measurable ρ) (hρ : ∀ᵐ x ∂μ, 0 < ρ x) {g : α → ℂ} (c : ℂ)
    {σ₁ σ₂ : ℝ} {s₀ : ℂ} (hs₁ : σ₁ < s₀.re) (hs₂ : s₀.re < σ₂)
    (h₁ : Integrable (fun x => (ρ x : ℂ) ^ ((σ₁ : ℂ) - c) * g x) μ)
    (h₂ : Integrable (fun x => (ρ x : ℂ) ^ ((σ₂ : ℂ) - c) * g x) μ) :
    AnalyticAt ℂ (fun s => ∫ x, (ρ x : ℂ) ^ (s - c) * g x ∂μ) s₀ := by
  set V : Set ℂ := {s | σ₁ < s.re ∧ s.re < σ₂}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  refine DifferentiableOn.analyticAt (fun z hz => ?_) (hV.mem_nhds ⟨hs₁, hs₂⟩)
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV z hz
  refine (differentiableAt_integral_of_holo hR (h₁.norm.add h₂.norm)
    (fun w hw => (integrable_cpow_mul_of_le hρm hρ c (hRV hw).1.le (hRV hw).2.le
      h₁ h₂).aestronglyMeasurable) ?_ ?_).differentiableWithinAt
  · filter_upwards [hρ] with x hx
    have hx0 : (ρ x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    intro w _
    exact (((differentiableAt_id.sub_const _).const_cpow (Or.inl hx0)).mul_const
      _).differentiableWithinAt
  · filter_upwards [hρ] with x hx
    intro w hw
    exact norm_cpow_mul_le_add hx _ _ (hRV hw).1.le (hRV hw).2.le

/-! ### The subtracted integrand -/

/-- **[P0a.4.74]** `f` minus its Taylor polynomial of order `K` on `ρ ≤ ‖v‖/4`. -/
noncomputable def outerRem {r : ℕ} (f : DRIntegrand r) (c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ)
    (K : ℕ) : DRIntegrand r := fun v ρ =>
  f v ρ - if ρ ≤ ‖v‖ / 4 then ∑ j ∈ Finset.range K, c j v * (ρ : ℂ) ^ (2 * j) else 0

/-- **[P0a.4.74a]** Order `0` subtracts nothing. -/
theorem outerRem_zero {r : ℕ} (f : DRIntegrand r) (c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ) :
    outerRem f c 0 = f := by
  funext v ρ
  simp [outerRem]

/-- **[P0a.4.75a] Separated bound** for the weighted subtracted integrand, `δ = (a − σ)/2`. -/
theorem norm_weighted_outerRem_le {N ρ σ a q D₀ D₁ y : ℝ} {K : ℕ} (hN : 4 ≤ N) (hρ : 0 < ρ)
    (hσ : q - 2 * K < σ) (hσa : σ < a) (hq : 0 ≤ q) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (h₁ : ρ ≤ N / 4 → y ≤ D₁ * ρ ^ (2 * K) * N ^ (-(a + 2 * K)))
    (h₂ : N / 4 < ρ → y ≤ D₀ * ρ ^ (-a)) :
    ρ ^ (σ - q - 1) * y ≤ (D₁ + D₀ * 4 ^ (q + (a - σ) / 2)) *
      (N ^ (-(q + (a - σ) / 2)) * radMaj (σ - q - 1 + 2 * K) (-1 - (a - σ) / 2) ρ) := by
  set δ := (a - σ) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hN0 : 0 < N := by linarith
  have hm0 : 0 ≤ radMaj (σ - q - 1 + 2 * K) (-1 - δ) ρ := by
    unfold radMaj; split_ifs <;> positivity
  have hw : 0 ≤ ρ ^ (σ - q - 1) := by positivity
  have hP : 0 ≤ N ^ (-(q + δ)) := by positivity
  have h4 : (0 : ℝ) ≤ 4 ^ (q + δ) := by positivity
  rcases le_or_gt ρ (N / 4) with h | h
  · set X := a + 2 * K - q - δ with hX
    have hX0 : 0 < X := by rw [hX, hδ]; linarith
    have key : ρ ^ (σ - q - 1) * (ρ ^ (2 * K) * N ^ (-(a + 2 * K))) ≤
        N ^ (-(q + δ)) * radMaj (σ - q - 1 + 2 * K) (-1 - δ) ρ := by
      have e1 : N ^ (-(a + 2 * K)) = N ^ (-(q + δ)) * N ^ (-X) := by
        rw [← Real.rpow_add hN0]; congr 1; rw [hX]; ring
      have e2 : ρ ^ (σ - q - 1) * ρ ^ (2 * K) = ρ ^ (σ - q - 1 + 2 * K) := by
        rw [Real.rpow_add hρ]; norm_cast
      rw [e1, ← mul_assoc, e2, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hP
      unfold radMaj
      split_ifs with h1
      · exact mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
      · calc _ ≤ ρ ^ (σ - q - 1 + 2 * K) * ρ ^ (-X) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hρ (by linarith) (by linarith)) (by positivity)
          _ = _ := by rw [← Real.rpow_add hρ]; congr 1; rw [hX, hδ]; ring
    calc _ ≤ ρ ^ (σ - q - 1) * (D₁ * ρ ^ (2 * K) * N ^ (-(a + 2 * K))) :=
          mul_le_mul_of_nonneg_left (h₁ h) hw
      _ = D₁ * (ρ ^ (σ - q - 1) * (ρ ^ (2 * K) * N ^ (-(a + 2 * K)))) := by ring
      _ ≤ D₁ * (N ^ (-(q + δ)) * radMaj (σ - q - 1 + 2 * K) (-1 - δ) ρ) :=
          mul_le_mul_of_nonneg_left key hD₁
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (by positivity)
  · have hρ1 : ¬ ρ ≤ 1 := by linarith
    have e1 : ρ ^ (σ - q - 1) * ρ ^ (-a) = ρ ^ (-(q + δ)) * ρ ^ (-1 - δ) := by
      rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 1; rw [hδ]; ring
    have e2 : ρ ^ (-(q + δ)) ≤ 4 ^ (q + δ) * N ^ (-(q + δ)) := by
      refine (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < N / 4) h.le (by linarith)).trans
        (le_of_eq ?_)
      rw [Real.div_rpow hN0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
        div_inv_eq_mul, mul_comm]
    calc _ ≤ ρ ^ (σ - q - 1) * (D₀ * ρ ^ (-a)) := mul_le_mul_of_nonneg_left (h₂ h) hw
      _ = D₀ * (ρ ^ (-(q + δ)) * ρ ^ (-1 - δ)) := by rw [← e1]; ring
      _ ≤ D₀ * ((4 ^ (q + δ) * N ^ (-(q + δ))) * ρ ^ (-1 - δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (by positivity)) hD₀
      _ = (D₀ * 4 ^ (q + δ)) * (N ^ (-(q + δ)) * radMaj (σ - q - 1 + 2 * K) (-1 - δ) ρ) := by
          rw [radMaj, ite_eq_right hρ1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD₁) (by positivity)

/-- **[P0a.4.75] The weighted lift of the subtracted integrand** is integrable over
`|v| ≥ R`, `ρ > 0` for `r − 2K < σ < a`. -/
theorem TaylorDecay.integrableOn_outerRem {r : ℕ} {f : DRIntegrand r} {a R₀ : ℝ}
    {c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ} {D : ℕ → ℝ} (h : TaylorDecay f a R₀ c D)
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2) {R : ℝ}
    (hR₀ : R₀ ≤ R) (hR : 4 ≤ R) {K : ℕ} {σ : ℝ} (hσ : r - 2 * K < σ) (hσa : σ < a) :
    IntegrableOn (weightedLift r (outerRem f c K) σ) ((Metric.ball 0 R)ᶜ ×ˢ Ioi 0) := by
  set A : Set (EuclideanSpace ℝ (Fin r)) := (Metric.ball 0 R)ᶜ
  have hA : MeasurableSet A := measurableSet_ball.compl
  have hμ : volume.restrict (A ×ˢ Ioi (0 : ℝ)) =
      (volume.restrict A).prod (volume.restrict (Ioi 0)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hv : ∀ᵐ x ∂(volume.restrict A).prod (volume.restrict (Ioi (0 : ℝ))), x.1 ∈ A ∧ 0 < x.2 := by
    rw [← hμ]
    exact (ae_restrict_mem (hA.prod measurableSet_Ioi)).mono fun x hx => hx
  have hT := Measure.quasiMeasurePreserving_fst (μ := volume.restrict A)
    (ν := volume.restrict (Ioi (0 : ℝ))) |>.ae (ae_restrict_of_ae h.2)
  have hdom := ((integrableOn_norm_rpow_compl_ball (r := r) (p := r + (a - σ) / 2)
    (by linarith) (by linarith : 1 ≤ R)).mul_prod (integrableOn_radMaj
      (e := σ - r - 1 + 2 * K) (e' := -1 - (a - σ) / 2) (by linarith) (by linarith))).const_mul
      (D K + D 0 * 4 ^ ((r : ℝ) + (a - σ) / 2))
  rw [IntegrableOn, hμ]
  refine hdom.mono' ?_ ?_
  · have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin r) × ℝ | x.2 ≤ ‖x.1‖ / 4} :=
      measurableSet_le measurable_snd (measurable_fst.norm.div_const _)
    have hsum : AEMeasurable (fun x : EuclideanSpace ℝ (Fin r) × ℝ =>
        ∑ j ∈ Finset.range K, c j x.1 * (x.2 : ℂ) ^ (2 * j))
        ((volume.restrict A).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      Finset.aemeasurable_fun_sum _ fun j _ =>
        ((h.aemeasurable hmeas hR₀ (by linarith) j).comp_fst).mul
          ((Complex.measurable_ofReal.comp measurable_snd).pow_const _).aemeasurable
    refine
      (((Complex.measurable_ofReal.comp measurable_snd).pow_const ((σ : ℂ) - r -
        1)).aemeasurable.mul
      (hmeas.aemeasurable.sub (hsum.indicator hS))).aestronglyMeasurable.congr
      (ae_of_all _ fun x => ?_)
    simp [weightedLift, outerRem, indicator]
  · filter_upwards [hv, hT] with x hx hxT
    have hvR : R ≤ ‖x.1‖ := by simpa [A] using hx.1
    obtain ⟨-, h2, h3⟩ := hxT (hR₀.trans hvR)
    have he : ((σ : ℂ) - r - 1).re = σ - r - 1 := by simp
    rw [weightedLift, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.2, he]
    refine norm_weighted_outerRem_le (hR.trans hvR) hx.2 hσ hσa (Nat.cast_nonneg r) (h.1 0)
      (h.1 K) (fun hle => ?_) (fun hlt => ?_)
    · simpa [outerRem, hle] using h2 K x.2 hx.2.le hle
    · simpa [outerRem, not_le.mpr hlt] using h3 x.2 hx.2

/-- **[P0a.4.76]** The coefficient integrand `(‖v‖/4)^{σ−(r−2j)} cⱼ(v)` is integrable over
`|v| ≥ R` for `σ < a`. -/
theorem TaylorDecay.integrableOn_coeff {r : ℕ} {f : DRIntegrand r} {a R₀ : ℝ}
    {c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ} {D : ℕ → ℝ} (h : TaylorDecay f a R₀ c D)
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2) {R : ℝ}
    (hR₀ : R₀ ≤ R) (hR : 1 ≤ R) (j : ℕ) {σ : ℝ} (hσa : σ < a) :
    IntegrableOn (fun v => ((‖v‖ / 4 : ℝ) : ℂ) ^ ((σ : ℂ) - (r - 2 * j)) * c j v)
      (Metric.ball 0 R)ᶜ := by
  refine ((integrableOn_norm_rpow_compl_ball (r := r) (p := r + (a - σ)) (by linarith)
    hR).const_mul (D j * (4 ^ (σ - (r - 2 * j)))⁻¹)).mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp (measurable_norm.div_const 4)).pow_const
      _).aestronglyMeasurable.mul (h.aemeasurable hmeas hR₀ (by linarith) j).aestronglyMeasurable
  · filter_upwards [ae_restrict_of_ae h.2, ae_restrict_mem measurableSet_ball.compl] with v hv hvA
    have hvR : R ≤ ‖v‖ := by simpa using hvA
    have hN : 0 < ‖v‖ := by linarith
    have he : ((σ : ℂ) - (r - 2 * j)).re = σ - (r - 2 * j) := by simp
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), he]
    refine (mul_le_mul_of_nonneg_left ((hv (hR₀.trans hvR)).1 j) (by positivity)).trans
      (le_of_eq ?_)
    have e : ‖v‖ ^ (-(r + (a - σ))) = ‖v‖ ^ (σ - (r - 2 * j)) * ‖v‖ ^ (-(a + 2 * j)) := by
      rw [← Real.rpow_add hN]; congr 1; ring
    rw [e, Real.div_rpow hN.le (by norm_num), div_eq_mul_inv]
    ring

/-! ### The transverse continuation -/

/-- **[P0a.4.77] The radial continuation at a point of the outer region:** the convergent integral
of the subtracted profile plus the continued integrals of the Taylor polynomial over
`(0, ‖v‖/4)`. -/
theorem radialDRAny_eq_outerRem {r : ℕ} {f : DRIntegrand r}
    {c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ} {v : EuclideanSpace ℝ (Fin r)} (hv : 4 ≤ ‖v‖)
    (hadm : Nonempty (RadialAdmissible (f v))) {K : ℕ} {C : ℝ}
    (hrem : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ‖v‖ / 4 →
      ‖f v ρ - ∑ j ∈ Finset.range K, c j v * (ρ : ℂ) ^ (2 * j)‖ ≤ C * ρ ^ (2 * K))
    {x : ℂ} (hx : 0 < x.re + 2 * K) (hne : ∀ j ∈ Finset.range K, x + 2 * j ≠ 0)
    (hint : IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (x - 1) * outerRem f c K v ρ) (Ioi 0)) :
    radialDRAny (f v) x = (∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (x - 1) * outerRem f c K v ρ) +
      ∑ j ∈ Finset.range K, ((‖v‖ / 4 : ℝ) : ℂ) ^ (x + 2 * j) * c j v / (x + 2 * j) := by
  obtain ⟨Av⟩ := hadm
  set L : ℝ := ‖v‖ / 4
  have hL1 : 1 ≤ L := by simp only [L]; linarith
  have hL : 0 < L := by linarith
  set T : List (ℂ × ℂ) := (List.range K).map fun j => (c j v, 2 * (j : ℂ)) with hT
  have hP : ∀ ρ : ℝ, powerSum T ρ = ∑ j ∈ Finset.range K, c j v * (ρ : ℂ) ^ (2 * j) := fun ρ => by
    rw [hT, powerSum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only
    norm_cast
  have hPI : powerSumIntegral T L x =
      ∑ j ∈ Finset.range K, (L : ℂ) ^ (x + 2 * j) * c j v / (x + 2 * j) := by
    rw [powerSumIntegral, hT, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    exact Finset.sum_congr rfl fun j _ => by simp only [Function.comp_apply]; ring
  have hTne : ∀ t ∈ T, x + t.2 ≠ 0 := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact hne j (Finset.mem_range.mpr (List.mem_range.mp hj))
  let E : IRExpansion (f v) :=
    { terms := T
      order := ((2 * K : ℕ) : ℝ)
      bound := by
        refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [Ioo_mem_nhdsGT hL] with ρ hρ
        rw [hP, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hρ.1.le _)]
        exact hrem ρ hρ.1.le hρ.2.le }
  have hEo : 0 < x.re + E.order := by
    change 0 < x.re + ((2 * K : ℕ) : ℝ)
    push_cast
    exact hx
  have hlow : ∀ ρ : ℝ, ρ ≤ L → outerRem f c K v ρ = f v ρ - powerSum T ρ := fun ρ hρ => by
    rw [hP, outerRem, ite_eq_left hρ]
  have hup : ∀ ρ : ℝ, L < ρ → outerRem f c K v ρ = f v ρ := fun ρ hρ => by
    rw [outerRem, ite_eq_right (not_le.mpr hρ), sub_zero]
  have hfL : IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (x - 1) * f v ρ) (Ioi L) :=
    (hint.mono_set (Ioi_subset_Ioi hL.le)).congr_fun (fun ρ hρ => by simp only [hup ρ hρ])
      measurableSet_Ioi
  have hi1 := intervalIntegrable_remainder Av.cont T x hL one_pos
  have hi2 := intervalIntegrable_powerSum T x hL one_pos
  have hsplit : ∀ ρ : ℝ, (ρ : ℂ) ^ (x - 1) * f v ρ =
      (ρ : ℂ) ^ (x - 1) * (f v ρ - powerSum T ρ) + (ρ : ℂ) ^ (x - 1) * powerSum T ρ :=
    fun ρ => by ring
  have hf1L : IntervalIntegrable (fun ρ : ℝ => (ρ : ℂ) ^ (x - 1) * f v ρ) volume 1 L := by
    simp_rw [hsplit]; exact hi1.add hi2
  have hf1 : IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (x - 1) * f v ρ) (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi hL1]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL1).mp hf1L).union hfL
  obtain ⟨hE, hF⟩ := Av.order_bounds x
  rw [radialDRAny_eq Av, radialDR, irPart_indep Av.cont _ E hE hEo one_pos,
    uvPart_eq_integral Av.cont _ hF one_pos hf1, ← hPI]
  have s1 : (∫ ρ in (0 : ℝ)..1, (ρ : ℂ) ^ (x - 1) * (f v ρ - powerSum T ρ)) +
      ∫ ρ in (1 : ℝ)..L, (ρ : ℂ) ^ (x - 1) * (f v ρ - powerSum T ρ) =
      ∫ ρ in (0 : ℝ)..L, (ρ : ℂ) ^ (x - 1) * (f v ρ - powerSum T ρ) :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ir Av.cont E hEo one_pos) hi1
  have s2 := integral_powerSum T hL one_pos hTne
  have s3 : (∫ ρ in (1 : ℝ)..L, (ρ : ℂ) ^ (x - 1) * f v ρ) =
      (∫ ρ in (1 : ℝ)..L, (ρ : ℂ) ^ (x - 1) * (f v ρ - powerSum T ρ)) +
        ∫ ρ in (1 : ℝ)..L, (ρ : ℂ) ^ (x - 1) * powerSum T ρ := by
    simp_rw [hsplit]; exact intervalIntegral.integral_add hi1 hi2
  have s4 := intervalIntegral.integral_interval_add_Ioi hf1 hfL
  have s5 := intervalIntegral.integral_interval_add_Ioi hint
    (hint.mono_set (Ioi_subset_Ioi hL.le))
  have s6 : (∫ ρ in (0 : ℝ)..L, (ρ : ℂ) ^ (x - 1) * outerRem f c K v ρ) =
      ∫ ρ in (0 : ℝ)..L, (ρ : ℂ) ^ (x - 1) * (f v ρ - powerSum T ρ) :=
    intervalIntegral.integral_congr fun ρ hρ => by
      rw [uIcc_of_le hL.le] at hρ
      simp only [hlow ρ hρ.2]
  have s7 : (∫ ρ in Ioi L, (ρ : ℂ) ^ (x - 1) * outerRem f c K v ρ) =
      ∫ ρ in Ioi L, (ρ : ℂ) ^ (x - 1) * f v ρ :=
    setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => by simp only [hup ρ hρ]
  change (∫ ρ in (0 : ℝ)..1, (ρ : ℂ) ^ (x - 1) * (f v ρ - powerSum T ρ)) +
    powerSumIntegral T 1 x + _ = _
  linear_combination s1 + s2 + s3 - s4 + s5 - s6 - s7

/-- **[P0a.4.77a]** [P0a.4.77] for the transverse continuation in dimension `s − r`. -/
theorem transverseDR_eq_outerRem {r : ℕ} {f : DRIntegrand r}
    {c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ} {v : EuclideanSpace ℝ (Fin r)} (hv : 4 ≤ ‖v‖)
    (hadm : Nonempty (RadialAdmissible (f v))) {K : ℕ} {C : ℝ}
    (hrem : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ‖v‖ / 4 →
      ‖f v ρ - ∑ j ∈ Finset.range K, c j v * (ρ : ℂ) ^ (2 * j)‖ ≤ C * ρ ^ (2 * K))
    {s : ℂ} (hs : r - 2 * K < s.re) (hne : ∀ j ∈ Finset.range K, s - r + 2 * (j : ℂ) ≠ 0)
    (hint : IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (s - ((r : ℂ) + 1)) * outerRem f c K v ρ)
      (Ioi 0)) :
    transverseDR s r f v = sphereArea (s - r) *
      ((∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (s - ((r : ℂ) + 1)) * outerRem f c K v ρ) +
        ∑ j ∈ Finset.range K,
          ((‖v‖ / 4 : ℝ) : ℂ) ^ (s - (r - 2 * j)) * c j v / (s - r + 2 * j)) := by
  have hx : 0 < (s - r).re + 2 * K := by
    rw [Complex.sub_re, Complex.natCast_re]; linarith
  rw [← sub_sub] at hint ⊢
  rw [transverseDR, radialDRAny_eq_outerRem hv hadm hrem hx hne hint]
  simp only [← sub_add]

/-! ### The outer piece -/

/-- **[P0a.4.78] The outer piece on `Re s < a`:** near every `z` with `Re z < a` (punctured), the
transverse continuation is integrable over `|v| ≥ R`; the piece integral is meromorphic at `z`. -/
theorem TaylorDecay.outerPiece {r : ℕ} {f : DRIntegrand r} {a R₀ : ℝ}
    {c : ℕ → EuclideanSpace ℝ (Fin r) → ℂ} {D : ℕ → ℝ} (h : TaylorDecay f a R₀ c D)
    (hmeas : Measurable fun x : EuclideanSpace ℝ (Fin r) × ℝ => f x.1 x.2)
    (hadm : ∀ v, Nonempty (RadialAdmissible (f v))) {R : ℝ} (hR₀ : R₀ ≤ R) (hR : 4 ≤ R)
    {z : ℂ} (hz : z.re < a) :
    (∀ᶠ s in 𝓝[≠] z, IntegrableOn (transverseDR s r f) (Metric.ball 0 R)ᶜ) ∧
      MeromorphicAt (pieceIntegral r f (Metric.ball 0 R)ᶜ) z := by
  set A : Set (EuclideanSpace ℝ (Fin r)) := (Metric.ball 0 R)ᶜ with hAdef
  have hA : MeasurableSet A := measurableSet_ball.compl
  have hAR : ∀ v ∈ A, R ≤ ‖v‖ := fun v hv => by simpa [A] using hv
  obtain ⟨K, hK⟩ := exists_nat_gt ((r : ℝ) - z.re)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨σ₁, hσ₁, hσ₁z⟩ := exists_between (show (r : ℝ) - 2 * K < z.re by linarith)
  obtain ⟨σ₂, hzσ₂, hσ₂⟩ := exists_between hz
  have hw₁ := h.integrableOn_outerRem hmeas hR₀ hR hσ₁ (hσ₁z.trans hz)
  have hw₂ := h.integrableOn_outerRem hmeas hR₀ hR (hσ₁.trans (hσ₁z.trans hzσ₂)) hσ₂
  rw [weightedLift_eq] at hw₁ hw₂
  have hq₁ := fun j => h.integrableOn_coeff hmeas hR₀ (by linarith) j (hσ₁z.trans hz)
  have hq₂ := fun j => h.integrableOn_coeff hmeas hR₀ (by linarith) j hσ₂
  have hpos : ∀ᵐ x ∂(volume.restrict (A ×ˢ Ioi (0 : ℝ))), 0 < x.2 :=
    (ae_restrict_mem (hA.prod measurableSet_Ioi)).mono fun x hx => hx.2
  have hposv : ∀ᵐ v ∂(volume.restrict A), 0 < ‖v‖ / 4 :=
    (ae_restrict_mem hA).mono fun v hv => by have := hAR v hv; linarith
  have hmv : Measurable fun v : EuclideanSpace ℝ (Fin r) => ‖v‖ / 4 := measurable_norm.div_const 4
  set H : ℂ → ℂ := fun s => ∫ x in A ×ˢ Ioi (0 : ℝ), (x.2 : ℂ) ^ (s - ((r : ℂ) + 1)) *
    outerRem f c K x.1 x.2 with hH
  set Q : ℕ → ℂ → ℂ := fun j s =>
    ∫ v in A, ((‖v‖ / 4 : ℝ) : ℂ) ^ (s - (r - 2 * j)) * c j v with hQ
  have hHa : AnalyticAt ℂ H z :=
    analyticAt_integral_cpow_mul measurable_snd hpos _ hσ₁z hzσ₂ hw₁ hw₂
  have hQa : ∀ j, AnalyticAt ℂ (Q j) z := fun j =>
    analyticAt_integral_cpow_mul hmv hposv _ hσ₁z hzσ₂ (hq₁ j) (hq₂ j)
  have hev : ∀ᶠ s in 𝓝[≠] z, IntegrableOn (transverseDR s r f) A ∧
      pieceIntegral r f A s =
        sphereArea (s - r) * (H s + ∑ j ∈ Finset.range K, Q j s / (s - r + 2 * j)) := by
    have hne : ∀ᶠ s in 𝓝[≠] z, ∀ j ∈ Finset.range K, s - r + 2 * (j : ℂ) ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro j _
      by_cases hzj : z - r + 2 * (j : ℂ) = 0
      · filter_upwards [self_mem_nhdsWithin] with s hs h0
        exact hs (show s = z by linear_combination h0 - hzj)
      · exact nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) hzj)
    have hV : IsOpen {s : ℂ | σ₁ < s.re ∧ s.re < σ₂} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hne, nhdsWithin_le_nhds (hV.mem_nhds ⟨hσ₁z, hzσ₂⟩)] with s hsne hs
    have hws := integrable_cpow_mul_of_le measurable_snd hpos _ hs.1.le hs.2.le hw₁ hw₂
    have hqs := fun j => integrable_cpow_mul_of_le hmv hposv _ hs.1.le hs.2.le (hq₁ j) (hq₂ j)
    obtain ⟨p1, p2, p3⟩ := setIntegral_prod_volume hws
    have hsum : Integrable (fun v => ∑ j ∈ Finset.range K,
        ((‖v‖ / 4 : ℝ) : ℂ) ^ (s - (r - 2 * j)) * c j v / (s - r + 2 * j))
        (volume.restrict A) := integrable_finsetSum _ fun j _ => (hqs j).div_const _
    have hae : (fun v => sphereArea (s - r) *
        ((∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (s - ((r : ℂ) + 1)) * outerRem f c K v ρ) +
          ∑ j ∈ Finset.range K,
            ((‖v‖ / 4 : ℝ) : ℂ) ^ (s - (r - 2 * j)) * c j v / (s - r + 2 * j)))
        =ᵐ[volume.restrict A] transverseDR s r f := by
      filter_upwards [p1, ae_restrict_of_ae h.2, ae_restrict_mem hA] with v hv1 hv2 hvA
      have hvR := hAR v hvA
      obtain ⟨-, h2, -⟩ := hv2 (hR₀.trans hvR)
      refine (transverseDR_eq_outerRem (hR.trans hvR) (hadm v)
        (C := D K * ‖v‖ ^ (-(a + 2 * K))) (fun ρ h0 h1 => (h2 K ρ h0 h1).trans
          (le_of_eq (by ring))) ?_ hsne hv1).symm
      linarith [hs.1]
    refine ⟨((p2.add hsum).const_mul _).congr hae, ?_⟩
    rw [pieceIntegral, ← integral_congr_ae hae, integral_const_mul, integral_add p2 hsum,
      integral_finsetSum _ fun j _ => (hqs j).div_const _, ← p3]
    simp only [integral_div, hH, hQ]
  refine ⟨hev.mono fun s hs => hs.1, ?_⟩
  have hΩ : MeromorphicAt (fun s : ℂ => sphereArea (s - r)) z :=
    (AnalyticAt.comp (g := sphereArea) (f := fun s : ℂ => s - r) (analyticAt_sphereArea _)
      (by fun_prop)).meromorphicAt
  have hS : MeromorphicAt (fun s => ∑ j ∈ Finset.range K, Q j s / (s - r + 2 * j)) z :=
    MeromorphicAt.fun_sum fun j _ => (hQa j).meromorphicAt.div
      (AnalyticAt.meromorphicAt (f := fun s : ℂ => s - r + 2 * (j : ℂ)) (by fun_prop))
  refine (hΩ.mul (hHa.meromorphicAt.add hS)).congr ?_
  filter_upwards [hev] with s hs
  exact hs.2.symm

/-- **[P0a.4.70] The outer piece of an integrand that decays at infinity.** If `f` is admissible and
decays with order `a > r + m` ([P0a.4.60]), then for every large enough `R` the weighted lift is
integrable over `|v| ≥ R` at some `σ₁ < r + m`, and the outer piece is continued from a left
half-plane `Re s < σ_UV` with `σ_UV > σ₁` (`σ_UV = a`). -/
theorem exists_outer_of_infDecay {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r) {a : ℝ} (ha : ((r + m : ℕ) : ℝ) < a)
    (hd : InfDecay r f a) :
    ∃ R₁ : ℝ, ∀ R, R₁ ≤ R → ∃ σ₁ σUV : ℝ, σ₁ < ((r + m : ℕ) : ℝ) ∧ σ₁ < σUV ∧
      (∃ G, ContinuesPiece r f (Metric.ball 0 R)ᶜ (leftHalf σUV) G) ∧
        IntegrableOn (weightedLift r f σ₁) ((Metric.ball 0 R)ᶜ ×ˢ Ioi 0) := by
  obtain ⟨⟨Rs, -, hRs⟩, hadm⟩ := splitGood_of_mem_admissible hf
  have hmeas := measurable_uncurry_of_mem_admissible hf
  have hrm : (r : ℝ) < ((r + m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_add_of_pos_right hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨R₀, c, D, -, hT⟩ := hd.exists_taylorDecay (by linarith)
  refine ⟨max Rs (max R₀ 4), fun R hR => ?_⟩
  have hR1 : Rs ≤ R := (le_max_left _ _).trans hR
  have hR2 : R₀ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR3 : 4 ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  obtain ⟨σ₁, hσ₁, hσ₁'⟩ := exists_between hrm
  refine ⟨σ₁, a, hσ₁', hσ₁'.trans ha, ?_, ?_⟩
  · obtain ⟨-, ⟨G, σ, hG, hGe⟩, -⟩ := hRs R hR1
    refine ⟨G, hG, mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr fun z hz => ?_⟩
    have hlt : ∀ τ : ℝ, IsOpen (leftHalf τ) := fun τ => isOpen_lt continuous_re continuous_const
    have hsub : leftHalf (min σ a) ⊆ leftHalf a := fun s hs =>
      lt_of_lt_of_le (show s.re < min σ a from hs) (min_le_right _ _)
    have hsub' : leftHalf (min σ a) ⊆ leftHalf σ := fun s hs =>
      lt_of_lt_of_le (show s.re < min σ a from hs) (min_le_left _ _)
    have hid := eventuallyEq_nhdsNE_of_codiscreteWithin (I := pieceIntegral r f (Metric.ball 0 R)ᶜ)
      hG (fun w hw => (hT.outerPiece hmeas hadm hR2 hR3 hw).2)
      (convex_halfSpace_re_lt a).isPreconnected (hlt _) hsub
      ⟨((min σ a - 1 : ℝ) : ℂ), by
        change ((min σ a - 1 : ℝ) : ℂ).re < min σ a
        rw [ofReal_re]; linarith⟩
      ((hGe.filter_mono (codiscreteWithin_mono hsub')).mono fun s hs => hs.2) hz
    filter_upwards [hid, (hT.outerPiece hmeas hadm hR2 hR3 hz).1] with s h1 h2
    exact Or.inl ⟨h2, h1⟩
  · have := hT.integrableOn_outerRem hmeas hR2 hR3 (K := 0) (σ := σ₁) (by simpa using hσ₁)
      (hσ₁'.trans ha)
    rwa [outerRem_zero] at this

/-- **[P0a.4.11] (UV) Outer piece near `r + m`.** For admissible `f` whose lift to `ℝʳ × ℝᵐ`
is integrable and every large enough radius `R` (beyond the singular points of all generators),
there is `σ₁ < r + m` at which the weighted lift is integrable over `|v| ≥ R`, and the outer piece is
continued from a left half-plane `Re s < σ_UV` with `σ_UV > σ₁`. -/
theorem exists_continuesPiece_outer {r m : ℕ} (hm : 1 ≤ m) {f : DRIntegrand r}
    (hf : f ∈ radialDimReg.admissible r)
    (hint : Integrable fun x : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin m) =>
      f x.1 ‖x.2‖) :
    ∃ R₁ : ℝ, ∀ R, R₁ ≤ R → ∃ σ₁ σUV : ℝ, σ₁ < ((r + m : ℕ) : ℝ) ∧ σ₁ < σUV ∧
      (∃ G, ContinuesPiece r f (Metric.ball 0 R)ᶜ (leftHalf σUV) G) ∧
        IntegrableOn (weightedLift r f σ₁) ((Metric.ball 0 R)ᶜ ×ˢ Ioi 0) := by
  obtain ⟨-, hadm⟩ := splitGood_of_mem_admissible hf
  obtain ⟨a, ha, hd⟩ := exists_infDecay hm (infRegular_of_mem_admissible hf)
    (measurable_uncurry_of_mem_admissible hf) hadm hint
  exact exists_outer_of_infDecay hm hf ha hd

end DR

end DISFact
