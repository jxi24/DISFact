import DISFact.Assembly.UVCatEarsLonePole
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# [R.15a.3.E.h2y19] The `η → 0⁺` limit of a virtual loop under a blob (N1c-η, analytic core)

At N1 the plus components of the target legs, `a ∈ X`, are integrated against the blob `w(a)`, and the
plus component `m` of the vertex loop is damped ([LF.27a]). The lines are `2 xⱼ (m + rⱼ(a)) − Eⱼ(a) + iη`,
with fixed minus components `xⱼ`. On the support of the blob `rⱼ` is bounded (`leg_support`), while
`Eⱼ ∼ tt`; so for large `tt` the poles in `a` of the loop value lie outside the support (B103, "Check at
`ξ = 1` for B99", (i)). There is no singular integral, and dominated convergence gives the limit.

* [h2y19c] at `η > 0` the damped double integral tends to `∫ w · loopValue`;
* [h2y19f], [h2y19g] for three lines the loop value is bounded uniformly in `η ∈ [0, 1]` and
  tends to its value at `η = 0`;
* [h2y19h] hence `∫ w · loopValue_η → ∫ w · loneValue_0`;
* [h2y19i], [h2y19j] the gap hypothesis holds for `tt` above an explicit threshold, uniformly in the
  shell parameter `σ` and the angle.
-/

namespace DISFact.LF

open Complex Polynomial Finset Filter Topology MeasureTheory

/-- **[R.15a.3.E.h2y19]** Loop numerator of degree `≤ n − 1` with coefficients `c`. -/
noncomputable def numPoly {n : ℕ} (c : Fin n → ℂ) : ℂ[X] := ∑ k : Fin n, C (c k) * X ^ (k : ℕ)

/-- **[R.15a.3.E.h2y19]** -/
theorem eval_numPoly {n : ℕ} (c : Fin n → ℂ) (z : ℂ) :
    (numPoly c).eval z = ∑ k : Fin n, c k * z ^ (k : ℕ) := by
  simp [numPoly, eval_finsetSum]

/-- **[R.15a.3.E.h2y19]** -/
theorem natDegree_numPoly {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) :
    (numPoly c).natDegree + 1 ≤ n := by
  have : (numPoly c).natDegree ≤ n - 1 := natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := k.2; omega)
  omega

/-- **[R.15a.3.E.h2y19]** -/
theorem coeff_numPoly {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) :
    (numPoly c).coeff (n - 1) = c ⟨n - 1, by omega⟩ := by
  rw [numPoly, finsetSum_coeff, Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, if_neg]
    exact fun h => hk (Fin.ext h.symm)
  · simp

/-- **[R.15a.3.E.h2y19]** -/
theorem norm_eval_numPoly_le {n : ℕ} {c : Fin n → ℂ} {K : ℝ} (hc : ∀ k, ‖c k‖ ≤ K) {z : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) : ‖(numPoly c).eval z‖ ≤ n * (K * M ^ (n - 1)) := by
  rw [eval_numPoly]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ (univ : Finset (Fin n)), ‖c k * z ^ (k : ℕ)‖ ≤ K * M ^ (n - 1) := fun k _ => by
    have hK : 0 ≤ K := (norm_nonneg _).trans (hc k)
    rw [norm_mul, norm_pow]
    refine mul_le_mul (hc k) ?_ (by positivity) hK
    exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
      (pow_le_pow_right₀ hM (by have := k.2; omega))
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- **[R.15a.3.E.h2y19a]** The virtual-loop value [LF.27j] at `η`, with numerator coefficients `c`. -/
noncomputable def loopValue {n : ℕ} (x r E : Fin n → ℝ) (c : Fin n → ℂ) (η : ℝ) : ℂ :=
  (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
    ∑ j ∈ univ.filter (fun j => x j < 0),
      residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) j)

/-- **[R.15a.3.E.h2y19a]** The loop integrand at `η`. -/
noncomputable def loopFun {n : ℕ} (x r E : Fin n → ℝ) (c : Fin n → ℂ) (η m : ℝ) : ℂ :=
  (numPoly c).eval (m : ℂ) / ∏ j, (2 * (x j : ℂ) * ((m : ℂ) + r j) - E j + η * I)

/-- **[R.15a.3.E.h2y19b] A line denominator grows linearly**, uniformly for bounded shifts. -/
theorem le_norm_line {x η R : ℝ} (hx : x ≠ 0) (hη : 0 < η) (hR : 0 ≤ R) :
    ∃ b > 0, ∀ r E m : ℝ, |r| ≤ R → |E| ≤ R →
      1 + |m| ≤ b * ‖2 * (x : ℂ) * ((m : ℂ) + r) - E + η * I‖ := by
  have hx' : 0 < |x| := abs_pos.2 hx
  set K : ℝ := 2 * |x| * R + R
  have hK : 0 ≤ K := by positivity
  refine ⟨1 / η + (1 + K / η) / (2 * |x|), by positivity, fun r E m hr hE => ?_⟩
  set D : ℂ := 2 * (x : ℂ) * ((m : ℂ) + r) - E + η * I
  have him : D.im = η := by simp [D]
  have hre : D.re = 2 * x * (m + r) - E := by simp [D]
  have h1 : η ≤ ‖D‖ := by
    have := Complex.abs_im_le_norm D
    rwa [him, abs_of_pos hη] at this
  have h2 : 2 * |x| * |m| ≤ ‖D‖ + K := by
    have h := Complex.abs_re_le_norm D
    rw [hre] at h
    have e : 2 * x * m = (2 * x * (m + r) - E) + (-(2 * x * r) + E) := by ring
    have h3 : |2 * x * m| ≤ |2 * x * (m + r) - E| + (|2 * x * r| + |E|) := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans ?_))
      rw [abs_neg]
    have h4 : |2 * x * r| ≤ 2 * |x| * R := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    have h5 : |2 * x * m| = 2 * |x| * |m| := by rw [abs_mul, abs_mul, abs_two]
    rw [← h5]
    simp only [K]
    linarith
  have h6 : 1 ≤ ‖D‖ / η := (one_le_div hη).2 h1
  have h7 : K ≤ K * (‖D‖ / η) := le_mul_of_one_le_right hK h6
  have h8 : |m| ≤ (‖D‖ + K * (‖D‖ / η)) / (2 * |x|) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc 1 + |m| ≤ ‖D‖ / η + (‖D‖ + K * (‖D‖ / η)) / (2 * |x|) := add_le_add h6 h8
    _ = _ := by ring

/-- **[R.15a.3.E.h2y19b]** The damping factor decays linearly. -/
theorem norm_damp_le {δ : ℝ} (hδ : 0 < δ) (m : ℝ) :
    ‖(1 - ((δ * m : ℝ) : ℂ) * I)⁻¹‖ ≤ (1 + 1 / δ) * (1 + |m|)⁻¹ := by
  set D : ℂ := 1 - ((δ * m : ℝ) : ℂ) * I
  have h1 : 1 ≤ ‖D‖ := by
    have := Complex.abs_re_le_norm D
    simpa [D] using this
  have h2 : δ * |m| ≤ ‖D‖ := by
    have := Complex.abs_im_le_norm D
    simpa [D, abs_mul, abs_of_pos hδ] using this
  have h3 : |m| ≤ ‖D‖ / δ := by rw [le_div_iff₀ hδ]; linarith
  have h4 : 1 + |m| ≤ (1 + 1 / δ) * ‖D‖ := by
    calc 1 + |m| ≤ ‖D‖ + ‖D‖ / δ := add_le_add h1 h3
      _ = _ := by ring
  rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by linarith)]
  linarith

/-- **[R.15a.3.E.h2y19b] The loop integrand decays like `1/|m|`** at fixed `η > 0`, uniformly for
bounded `r`, `E`, `c`. -/
theorem norm_loopFun_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ j, x j ≠ 0) {η R : ℝ}
    (hη : 0 < η) (hR : 0 ≤ R) :
    ∃ B, 0 ≤ B ∧ ∀ (r E : Fin n → ℝ) (c : Fin n → ℂ), (∀ j, |r j| ≤ R) → (∀ j, |E j| ≤ R) →
      (∀ j, ‖c j‖ ≤ R) → ∀ m : ℝ, ‖loopFun x r E c η m‖ ≤ B * (1 + |m|)⁻¹ := by
  choose b hb hbd using fun j => le_norm_line (hx j) hη hR
  refine ⟨n * R * ∏ j, b j,
    mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => (hb j).le),
    fun r E c hr hE hc m => ?_⟩
  have hm : 0 < 1 + |m| := by positivity
  have h1 : ‖(numPoly c).eval (m : ℂ)‖ ≤ n * (R * (1 + |m|) ^ (n - 1)) :=
    norm_eval_numPoly_le hc (by linarith [abs_nonneg m])
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  have h2 : (1 + |m|) ^ n ≤ (∏ j, b j) *
      ‖∏ j, (2 * (x j : ℂ) * ((m : ℂ) + r j) - E j + η * I)‖ := by
    rw [norm_prod, ← Finset.prod_mul_distrib]
    calc (1 + |m|) ^ n = ∏ _j : Fin n, (1 + |m|) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hm.le) fun j _ => hbd j _ _ _ (hr j) (hE j)
  have h3 : 0 < ‖∏ j, (2 * (x j : ℂ) * ((m : ℂ) + r j) - E j + η * I)‖ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos hm n) h2)
      (Finset.prod_nonneg fun j _ => (hb j).le)
  have hpow : (1 + |m|) ^ n = (1 + |m|) ^ (n - 1) * (1 + |m|) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [loopFun, norm_div, div_le_iff₀ h3]
  refine h1.trans ?_
  have h4 : (1 + |m|) ^ (n - 1) ≤ (1 + |m|)⁻¹ * ((∏ j, b j) *
      ‖∏ j, (2 * (x j : ℂ) * ((m : ℂ) + r j) - E j + η * I)‖) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hm, ← hpow]
    exact h2
  calc (n : ℝ) * (R * (1 + |m|) ^ (n - 1)) = (n * R) * (1 + |m|) ^ (n - 1) := by ring
    _ ≤ (n * R) * _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- **[R.15a.3.E.h2y19d] Residue bound** from a lower bound of the pole differences. -/
theorem norm_residue_le {n : ℕ} {z : Fin n → ℂ} {c : Fin n → ℂ} {K M κ : ℝ} (hK : 0 ≤ K)
    (hc : ∀ k, ‖c k‖ ≤ K) (hM : 1 ≤ M) (hκ : 0 < κ) {j : Fin n} (hz : ‖z j‖ ≤ M)
    (hd : ∀ k, k ≠ j → κ ≤ ‖z j - z k‖) :
    ‖residue z (numPoly c) j‖ ≤ n * (K * M ^ (n - 1)) / κ ^ (n - 1) := by
  rw [residue, norm_div]
  refine div_le_div₀ (by positivity) (norm_eval_numPoly_le hc hM hz) (by positivity) ?_
  rw [norm_prod]
  calc κ ^ (n - 1) = ∏ _k ∈ univ.erase j, κ := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hκ.le) fun k hk => hd k (Finset.ne_of_mem_erase hk)

/-- **[R.15a.3.E.h2y19d]** The poles are bounded, uniformly in `η ∈ [0, H]`. -/
theorem norm_lfPole_le {x r E η R H : ℝ} (hr : |r| ≤ R) (hE : |E| ≤ R) (hη : 0 ≤ η) (hH : η ≤ H) :
    ‖lfPole x r E η‖ ≤ R + (R + H) / (2 * |x|) := by
  rw [lfPole]
  refine (norm_add_le _ _).trans (add_le_add (by simpa using hr) ?_)
  rw [norm_div]
  have h2 : ‖(2 * (x : ℂ))‖ = 2 * |x| := by simp
  rw [h2]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (by simpa using hE) ?_))
    (by positivity)
  simpa [abs_of_nonneg hη] using hH

/-- **[R.15a.3.E.h2y19d]** A common bound of all poles. -/
theorem exists_norm_lfPole_le {n : ℕ} (x : Fin n → ℝ) (R H : ℝ) (hR : 0 ≤ R) (hH : 0 ≤ H) :
    ∃ M, 1 ≤ M ∧ ∀ (r E : Fin n → ℝ) (η : ℝ), (∀ j, |r j| ≤ R) → (∀ j, |E j| ≤ R) → 0 ≤ η → η ≤ H →
      ∀ j, ‖lfPole (x j) (r j) (E j) η‖ ≤ M := by
  refine ⟨1 + ∑ j, (R + (R + H) / (2 * |x j|)), ?_, fun r E η hr hE h0 h1 j => ?_⟩
  · have : 0 ≤ ∑ j, (R + (R + H) / (2 * |x j|)) := Finset.sum_nonneg fun j _ => by positivity
    linarith
  · refine (norm_lfPole_le (hr j) (hE j) h0 h1).trans ?_
    have := Finset.single_le_sum (f := fun j => R + (R + H) / (2 * |x j|))
      (fun j _ => by positivity) (Finset.mem_univ j)
    linarith

/-- **[R.15a.3.E.h2y19d]** Distinct minus components separate the imaginary parts of the poles. -/
theorem exists_im_gap {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x)
    {η : ℝ} (hη : 0 < η) (j : Fin n) :
    ∃ κ > 0, ∀ k, k ≠ j → κ ≤ |-η / (2 * x j) - -η / (2 * x k)| := by
  by_cases hne : (univ.erase j).Nonempty
  · obtain ⟨k₀, hk₀, hmin⟩ := (univ.erase j).exists_min_image
      (fun k => |-η / (2 * x j) - -η / (2 * x k)|) hne
    refine ⟨|-η / (2 * x j) - -η / (2 * x k₀)|, abs_pos.2 (sub_ne_zero.2 fun h => ?_),
      fun k hk => hmin k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)⟩
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (hx j)) (mul_ne_zero two_ne_zero (hx k₀))] at h
    exact Finset.ne_of_mem_erase hk₀ (hinj (mul_left_cancel₀
      (mul_ne_zero (neg_ne_zero.2 hη.ne') two_ne_zero) (by linear_combination h)))
  · exact ⟨1, one_pos, fun k hk => (hne ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩).elim⟩

/-- **[R.15a.3.E.h2y19d]** At fixed `η > 0` the residues are bounded, uniformly for bounded `r`, `E`,
`c` (the poles are separated by their imaginary parts). -/
theorem exists_norm_residue_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ j, x j ≠ 0)
    (hinj : Function.Injective x) {η R : ℝ} (hη : 0 < η) (hR : 0 ≤ R) :
    ∃ B, 0 ≤ B ∧ ∀ (r E : Fin n → ℝ) (c : Fin n → ℂ), (∀ j, |r j| ≤ R) → (∀ j, |E j| ≤ R) →
      (∀ j, ‖c j‖ ≤ R) → ∀ j,
        ‖residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) j‖ ≤ B := by
  obtain ⟨M, hM, hMb⟩ := exists_norm_lfPole_le x R η hR hη.le
  choose κ hκ hκb using exists_im_gap hx hinj hη
  obtain ⟨D, hD⟩ : ∃ D : Fin n → ℝ, D = fun j => n * (R * M ^ (n - 1)) / κ j ^ (n - 1) := ⟨_, rfl⟩
  have hD0 : ∀ j, 0 ≤ D j := fun j => by
    have := (hκ j).le
    rw [hD]
    positivity
  refine ⟨∑ j, D j, Finset.sum_nonneg fun j _ => hD0 j, fun r E c hr hE hc j => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (f := D) (fun j _ => hD0 j) (Finset.mem_univ j))
  rw [hD]
  refine norm_residue_le hR hc hM (hκ j) (hMb r E η hr hE hη.le le_rfl j) fun k hk =>
    (hκb j k hk).trans ?_
  have := Complex.abs_im_le_norm (lfPole (x j) (r j) (E j) η - lfPole (x k) (r k) (E k) η)
  rwa [sub_im, lfPole_im, lfPole_im] at this

section Blob

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {n : ℕ} {x : Fin n → ℝ}
  {r E : X → Fin n → ℝ} {c : X → Fin n → ℂ} {w : X → ℂ} {R : ℝ}

/-- **[R.15a.3.E.h2y19c]** Joint measurability of the loop integrand. -/
theorem measurable_loopFun (hr : ∀ j, Measurable fun a => r a j) (hE : ∀ j, Measurable fun a => E a j)
    (hc : ∀ j, Measurable fun a => c a j) (η : ℝ) :
    Measurable fun p : X × ℝ => loopFun x (r p.1) (E p.1) (c p.1) η p.2 := by
  simp only [loopFun, eval_numPoly]
  have h1 := fun j => (hr j).comp (measurable_fst : Measurable (Prod.fst : X × ℝ → X))
  have h2 := fun j => (hE j).comp (measurable_fst : Measurable (Prod.fst : X × ℝ → X))
  have h3 := fun j => (hc j).comp (measurable_fst : Measurable (Prod.fst : X × ℝ → X))
  simp only [Function.comp_def] at h1 h2 h3
  fun_prop

/-- **[R.15a.3.E.h2y19c]** At `δ, η > 0` the damped integrand is integrable on the blob variables times
the loop's plus component. -/
theorem integrable_damp_loopFun (hn : 0 < n) (hx : ∀ j, x j ≠ 0) (hw : Integrable w ν)
    (hr : ∀ j, Measurable fun a => r a j) (hE : ∀ j, Measurable fun a => E a j)
    (hc : ∀ j, Measurable fun a => c a j) (hR : 0 ≤ R)
    (hb : ∀ a, w a ≠ 0 → ∀ j, |r a j| ≤ R ∧ |E a j| ≤ R ∧ ‖c a j‖ ≤ R)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    Integrable (fun p : X × ℝ => w p.1 * ((1 - ((δ * p.2 : ℝ) : ℂ) * I)⁻¹ *
      loopFun x (r p.1) (E p.1) (c p.1) η p.2)) (ν.prod volume) := by
  obtain ⟨B, hB, hBb⟩ := norm_loopFun_le hn hx hη hR
  have hg : Integrable (fun m : ℝ => ((1 + 1 / δ) * B) * (1 + m ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul _
  refine (hw.norm.mul_prod hg).mono' ?_ (ae_of_all _ fun p => ?_)
  · refine hw.1.comp_fst.mul (Measurable.aestronglyMeasurable ?_)
    exact Measurable.mul (by fun_prop) (measurable_loopFun hr hE hc η)
  · by_cases h : w p.1 = 0
    · simp [h]
    have hb' := hb _ h
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 := norm_damp_le hδ p.2
    have h2 := hBb _ _ _ (fun j => (hb' j).1) (fun j => (hb' j).2.1) (fun j => (hb' j).2.2) p.2
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
    have h3 : (1 + |p.2|)⁻¹ * (1 + |p.2|)⁻¹ ≤ (1 + p.2 ^ 2)⁻¹ := by
      rw [← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      nlinarith [abs_nonneg p.2, sq_abs p.2]
    calc _ = ((1 + 1 / δ) * B) * ((1 + |p.2|)⁻¹ * (1 + |p.2|)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **[R.15a.3.E.h2y19c] The damped value under a blob, at `η > 0`:** the `δ → 0⁺` limit [LF.27a] of the
double integral over the blob variables and the loop's plus component is `∫ w · loopValue`. -/
theorem tendsto_integral_damp_loopFun (hn : 0 < n) (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x)
    (hw : Integrable w ν) (hr : ∀ j, Measurable fun a => r a j)
    (hE : ∀ j, Measurable fun a => E a j) (hc : ∀ j, Measurable fun a => c a j) (hR : 0 ≤ R)
    (hb : ∀ a, w a ≠ 0 → ∀ j, |r a j| ≤ R ∧ |E a j| ≤ R ∧ ‖c a j‖ ≤ R) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun δ : ℝ => ∫ p : X × ℝ, w p.1 * ((1 - ((δ * p.2 : ℝ) : ℂ) * I)⁻¹ *
        loopFun x (r p.1) (E p.1) (c p.1) η p.2) ∂(ν.prod volume)) (𝓝[>] 0)
      (𝓝 (∫ a, w a * loopValue x (r a) (E a) (c a) η ∂ν)) := by
  obtain ⟨B, hB, hBb⟩ := exists_norm_residue_le hx hinj hη hR
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hne : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ ≠ 2 * x j / η := by
    rw [eventually_all]
    intro j
    exact (eventually_ne_nhds (div_ne_zero (mul_ne_zero two_ne_zero (hx j))
      hη.ne').symm).filter_mono nhdsWithin_le_nhds
  have hint := fun δ (hδ : 0 < δ) => integrable_damp_loopFun hn hx hw hr hE hc hR hb hη hδ
  have hlim : Tendsto (fun δ : ℝ => ∫ a, w a * (∫ m : ℝ, (1 - ((δ * m : ℝ) : ℂ) * I)⁻¹ *
      loopFun x (r a) (E a) (c a) η m) ∂ν) (𝓝[>] 0)
      (𝓝 (∫ a, w a * loopValue x (r a) (E a) (c a) η ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a => ‖w a‖ * (‖(∏ j, (2 * (x j : ℂ)))⁻¹‖ * (2 * Real.pi * (n * B)))) ?_ ?_
      (hw.norm.mul_const _) (ae_of_all _ fun a => ?_)
    · filter_upwards [hpos] with δ hδ
      have := (hint δ hδ).integral_prod_left.1
      simpa only [integral_const_mul] using this
    · filter_upwards [hpos, hne] with δ hδ hδx
      refine ae_of_all _ fun a => ?_
      by_cases h : w a = 0
      · simp [h]
      have hb' := hb _ h
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simp only [loopFun]
      rw [integral_lfLoop_damped x (r a) (E a) η hη hx (lfPole_injective _ _ hη.ne' hx hinj) _
        (natDegree_numPoly hn _) hδ hδx, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h2 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [h2]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      refine (Finset.sum_le_sum (g := fun _ => B) fun j hj => ?_).trans ?_
      · rw [norm_mul]
        have h3 := hBb _ _ _ (fun j => (hb' j).1) (fun j => (hb' j).2.1) (fun j => (hb' j).2.2) j
        have h4 : ‖I / ((δ : ℂ) * lfPole (x j) (r a j) (E a j) η + I)‖ ≤ 1 := by
          rw [norm_div, norm_I]
          refine div_le_one_of_le₀ ?_ (norm_nonneg _)
          have h5 := Complex.abs_im_le_norm ((δ : ℂ) * lfPole (x j) (r a j) (E a j) η + I)
          have h6 := (lfPole_im_pos_iff (r := r a j) (E := E a j) hη (hx j)).2
            (Finset.mem_filter.1 hj).2
          rw [add_im, im_ofReal_mul, I_im] at h5
          have h7 : 0 < δ * (lfPole (x j) (r a j) (E a j) η).im := mul_pos hδ h6
          have h8 := le_abs_self (δ * (lfPole (x j) (r a j) (E a j) η).im + 1)
          exact le_trans (by linarith) h5
        exact (mul_le_mul h3 h4 (norm_nonneg _) hB).trans (mul_one B).le
      · rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    · exact (tendsto_lfLoop_damped x (r a) (E a) η hη hx (lfPole_injective _ _ hη.ne' hx hinj) _
        (natDegree_numPoly hn _)).const_mul _
  refine hlim.congr' ?_
  filter_upwards [hpos] with δ hδ
  rw [integral_prod _ (hint δ hδ)]
  simp only [integral_const_mul]

end Blob

/-- **[R.15a.3.E.h2y19e] Real part of the pole difference** `z_j − z_k` ([R.15a.3.E.h2y16g]); no `η`. -/
noncomputable def poleGap {n : ℕ} (x r E : Fin n → ℝ) (j k : Fin n) : ℝ :=
  r k - r j + E j / (2 * x j) - E k / (2 * x k)

/-- **[R.15a.3.E.h2y19e]** -/
theorem poleGap_comm {n : ℕ} (x r E : Fin n → ℝ) (j k : Fin n) :
    |poleGap x r E j k| = |poleGap x r E k j| := by
  rw [← abs_neg]; congr 1; simp only [poleGap]; ring

open Classical in
/-- **[R.15a.3.E.h2y19f] The loop value closed on the side with fewer poles:** the residues with
`xⱼ < 0` if there is at most one, else the arc coefficient minus the residues with `xⱼ > 0`. Defined at
`η = 0` too: for three lines every residue in it is alone on its side. -/
noncomputable def loneValue {n : ℕ} (x r E : Fin n → ℝ) (c : Fin n → ℂ) (η : ℝ) : ℂ :=
  (∏ j, (2 * (x j : ℂ)))⁻¹ * (2 * Real.pi * I *
    if (univ.filter fun j => x j < 0).card ≤ 1 then
      ∑ j ∈ univ.filter (fun j => x j < 0),
        residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) j
    else (numPoly c).coeff (n - 1) - ∑ j ∈ univ.filter (fun j => ¬ x j < 0),
        residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) j)

/-- **[R.15a.3.E.h2y19f]** At `η > 0` it is the loop value [R.15a.3.E.h2y19a]. -/
theorem loopValue_eq_loneValue {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ j, x j ≠ 0)
    (hinj : Function.Injective x) (r E : Fin n → ℝ) (c : Fin n → ℂ) {η : ℝ} (hη : 0 < η) :
    loopValue x r E c η = loneValue x r E c η := by
  unfold loopValue loneValue
  split_ifs with h
  · rfl
  · have h1 := sum_residue_eq_coeff (lfPole_injective r E hη.ne' hx hinj) (numPoly c)
      (natDegree_numPoly hn c)
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => x j < 0)] at h1
    rw [← h1, add_sub_cancel_right]

/-- **[R.15a.3.E.h2y19f]** For three lines, a line on the side with fewer poles is alone there. -/
theorem lone_of_three {x : Fin 3 → ℝ} (hx : ∀ j, x j ≠ 0) :
    ((univ.filter fun j => x j < 0).card ≤ 1 → ∀ j, x j < 0 → ∀ k, k ≠ j → 0 < x k) ∧
    (¬ (univ.filter fun j => x j < 0).card ≤ 1 → ∀ j, ¬ x j < 0 → ∀ k, k ≠ j → x k < 0) := by
  refine ⟨fun h j hj k hk => ?_, fun h j hj k hk => ?_⟩
  · refine lt_of_le_of_ne (not_lt.1 fun hk' => hk ?_) (hx k).symm
    exact Finset.card_le_one.1 h k (by simp [hk']) j (by simp [hj])
  · by_contra hk'
    apply h
    have h2 : (univ.filter fun j => x j < 0) ⊆ (univ.erase j).erase k := fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun e => hk' (e ▸ hi'), fun e => hj (e ▸ hi')⟩
    refine (Finset.card_le_card h2).trans ?_
    rw [Finset.card_erase_of_mem (by simp [hk]), Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

/-- **[R.15a.3.E.h2y19f]** A residue at a line separated from the others is continuous at `η = 0`. -/
theorem tendsto_residue_zero {n : ℕ} (x r E : Fin n → ℝ) (c : Fin n → ℂ) (j : Fin n)
    (hd : ∀ k, k ≠ j → poleGap x r E j k ≠ 0) :
    Tendsto (fun η : ℝ => residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) j) (𝓝[>] 0)
      (𝓝 (residue (fun j => lfPole (x j) (r j) (E j) 0) (numPoly c) j)) := by
  have hz : ∀ k, Continuous fun η : ℝ => lfPole (x k) (r k) (E k) η := fun k => by
    unfold lfPole; fun_prop
  have hne : ∏ k ∈ univ.erase j, (lfPole (x j) (r j) (E j) 0 - lfPole (x k) (r k) (E k) 0) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun k hk h => hd k (Finset.ne_of_mem_erase hk) ?_
    have := abs_le_norm_lfPole_sub (x j) (x k) (r j) (r k) (E j) (E k) 0
    rw [h, norm_zero] at this
    exact abs_nonpos_iff.1 this
  have h1 : Tendsto (fun η : ℝ => (numPoly c).eval (lfPole (x j) (r j) (E j) η)) (𝓝 0)
      (𝓝 ((numPoly c).eval (lfPole (x j) (r j) (E j) 0))) :=
    ((numPoly c).continuous.comp (hz j)).tendsto 0
  have h2 : Tendsto (fun η : ℝ => ∏ k ∈ univ.erase j,
      (lfPole (x j) (r j) (E j) η - lfPole (x k) (r k) (E k) η)) (𝓝 0) (𝓝 _) :=
    (continuous_finsetProd _ fun k _ => (hz j).sub (hz k)).tendsto 0
  exact (h1.div h2 hne).mono_left nhdsWithin_le_nhds

/-- **[R.15a.3.E.h2y19g] The three-line loop value as `η → 0⁺`** when opposite-sign lines have separated
poles: it tends to [R.15a.3.E.h2y19f] at `η = 0`. -/
theorem tendsto_loneValue {x : Fin 3 → ℝ} (hx : ∀ j, x j ≠ 0) (r E : Fin 3 → ℝ) (c : Fin 3 → ℂ)
    (hgap : ∀ j k, x j < 0 → 0 < x k → poleGap x r E j k ≠ 0) :
    Tendsto (fun η => loneValue x r E c η) (𝓝[>] 0) (𝓝 (loneValue x r E c 0)) := by
  obtain ⟨h1, h2⟩ := lone_of_three hx
  unfold loneValue
  split_ifs with h
  · refine ((tendsto_finsetSum _ fun j hj => ?_).const_mul _).const_mul _
    have hj' := (Finset.mem_filter.1 hj).2
    exact tendsto_residue_zero x r E c j fun k hk => hgap j k hj' (h1 h j hj' k hk)
  · refine (((tendsto_finsetSum _ fun j hj => ?_).const_sub _).const_mul _).const_mul _
    have hj' := (Finset.mem_filter.1 hj).2
    refine tendsto_residue_zero x r E c j fun k hk h0 => ?_
    have := hgap k j (h2 h j hj' k hk) (lt_of_le_of_ne (not_lt.1 hj') (hx j).symm)
    rw [← abs_ne_zero, poleGap_comm, h0, abs_zero] at this
    exact this rfl

/-- **[R.15a.3.E.h2y19g] Bound of the three-line loop value, uniform in `η ∈ [0, 1]`**, for bounded
`r`, `E`, `c` and a gap `κ` between the poles of opposite-sign lines. -/
theorem exists_norm_loneValue_le {x : Fin 3 → ℝ} (hx : ∀ j, x j ≠ 0) {R κ : ℝ} (hR : 0 ≤ R)
    (hκ : 0 < κ) :
    ∃ B, 0 ≤ B ∧ ∀ (r E : Fin 3 → ℝ) (c : Fin 3 → ℂ),
      (∀ j, |r j| ≤ R ∧ |E j| ≤ R ∧ ‖c j‖ ≤ R) →
      (∀ j k, x j < 0 → 0 < x k → κ ≤ |poleGap x r E j k|) →
      ∀ η, 0 ≤ η → η ≤ 1 → ‖loneValue x r E c η‖ ≤ B := by
  obtain ⟨M, hM, hMb⟩ := exists_norm_lfPole_le x R 1 hR zero_le_one
  obtain ⟨h1, h2⟩ := lone_of_three hx
  set D : ℝ := (3 : ℕ) * (R * M ^ (3 - 1)) / κ ^ (3 - 1) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨‖(∏ j, (2 * (x j : ℂ)))⁻¹‖ * (2 * Real.pi * (R + 3 * D)), by positivity,
    fun r E c hb hgap η h0 h1' => ?_⟩
  have hπ : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  have hres : ∀ j, (∀ k, k ≠ j → κ ≤ |poleGap x r E j k|) →
      ‖residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) j‖ ≤ D := fun j hj =>
    norm_residue_le hR (fun k => (hb k).2.2) hM hκ
      (hMb r E η (fun j => (hb j).1) (fun j => (hb j).2.1) h0 h1' j) fun k hk =>
        (hj k hk).trans (abs_le_norm_lfPole_sub _ _ _ _ _ _ _)
  have hsum : ∀ s : Finset (Fin 3), (∀ j ∈ s, ∀ k, k ≠ j → κ ≤ |poleGap x r E j k|) →
      ‖∑ j ∈ s, residue (fun j => lfPole (x j) (r j) (E j) η) (numPoly c) j‖ ≤ 3 * D := fun s hs => by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => hres j (hs j hj)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hD0
    exact_mod_cast (Finset.card_le_univ s).trans (by simp)
  unfold loneValue
  rw [norm_mul, norm_mul, hπ]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _)
  split_ifs with h
  · refine (hsum _ fun j hj k hk => ?_).trans (by linarith)
    have hj' := (Finset.mem_filter.1 hj).2
    exact hgap j k hj' (h1 h j hj' k hk)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (hsum _ fun j hj k hk => ?_))
    · rw [coeff_numPoly (by norm_num)]
      exact (hb _).2.2
    · have hj' := (Finset.mem_filter.1 hj).2
      rw [poleGap_comm]
      exact hgap k j (h2 h j hj' k hk) (lt_of_le_of_ne (not_lt.1 hj') (hx j).symm)

section Blob3

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {x : Fin 3 → ℝ}
  {r E : X → Fin 3 → ℝ} {c : X → Fin 3 → ℂ} {w : X → ℂ} {R κ : ℝ}

/-- **[R.15a.3.E.h2y19h]** Measurability of the loop value in the blob variables. -/
theorem measurable_loneValue (hr : ∀ j, Measurable fun a => r a j)
    (hE : ∀ j, Measurable fun a => E a j) (hc : ∀ j, Measurable fun a => c a j) (η : ℝ) :
    Measurable fun a => loneValue x (r a) (E a) (c a) η := by
  have h1 : ∀ j, Measurable fun a => lfPole (x j) (r a j) (E a j) η := fun j => by
    unfold lfPole
    have := hr j
    have := hE j
    fun_prop
  have h2 : ∀ j, Measurable fun a =>
      residue (fun j => lfPole (x j) (r a j) (E a j) η) (numPoly (c a)) j := fun j => by
    simp only [residue, eval_numPoly]
    fun_prop
  unfold loneValue
  split_ifs
  · fun_prop
  · simp only [coeff_numPoly (by norm_num : 0 < 3)]
    have := hc ⟨3 - 1, by omega⟩
    fun_prop

/-- **[R.15a.3.E.h2y19h] N1c-η, analytic core:** for an integrable blob `w` on whose support `r`, `E`, `c`
are bounded and the poles of opposite-sign lines are a distance `κ` apart, `∫ w · loopValue_η` tends to
`∫ w · loneValue_0` as `η → 0⁺`. No regularity of `w` is used. -/
theorem tendsto_integral_loopValue (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x)
    (hw : Integrable w ν) (hr : ∀ j, Measurable fun a => r a j)
    (hE : ∀ j, Measurable fun a => E a j) (hc : ∀ j, Measurable fun a => c a j) (hR : 0 ≤ R)
    (hκ : 0 < κ) (hb : ∀ a, w a ≠ 0 → ∀ j, |r a j| ≤ R ∧ |E a j| ≤ R ∧ ‖c a j‖ ≤ R)
    (hgap : ∀ a, w a ≠ 0 → ∀ j k, x j < 0 → 0 < x k → κ ≤ |poleGap x (r a) (E a) j k|) :
    Tendsto (fun η => ∫ a, w a * loopValue x (r a) (E a) (c a) η ∂ν) (𝓝[>] 0)
      (𝓝 (∫ a, w a * loneValue x (r a) (E a) (c a) 0 ∂ν)) := by
  obtain ⟨B, hB, hBb⟩ := exists_norm_loneValue_le hx hR hκ
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hle : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 :=
    (eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds
  have hlim : Tendsto (fun η => ∫ a, w a * loneValue x (r a) (E a) (c a) η ∂ν) (𝓝[>] 0)
      (𝓝 (∫ a, w a * loneValue x (r a) (E a) (c a) 0 ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖w a‖ * B)
      (Eventually.of_forall fun η => hw.1.mul (measurable_loneValue hr hE hc η).aestronglyMeasurable)
      ?_ (hw.norm.mul_const _) (ae_of_all _ fun a => ?_)
    · filter_upwards [hpos, hle] with η h0 h1
      refine ae_of_all _ fun a => ?_
      by_cases h : w a = 0
      · simp [h]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hBb _ _ _ (hb a h) (hgap a h) η h0.le h1) (norm_nonneg _)
    · by_cases h : w a = 0
      · simp [h]
      exact (tendsto_loneValue hx _ _ _ fun j k hj hk h0 => by
        have := hgap a h j k hj hk
        rw [h0, abs_zero] at this
        exact hκ.not_ge this).const_mul _
  refine hlim.congr' ?_
  filter_upwards [hpos] with η hη
  simp only [loopValue_eq_loneValue (by norm_num : 0 < 3) hx hinj _ _ _ hη]

/-- **[R.15a.3.E.h2y19k] N1c-η in the form of [GE.E30b]:** the damped value [LF.27a] of blob times loop,
taken at each `η`, tends to `∫ w · loneValue_0` as `η → 0⁺` ([R.15a.3.E.h2y19c], [R.15a.3.E.h2y19h]). -/
theorem tendsto_limUnder_damp_loopFun [SFinite ν] (hx : ∀ j, x j ≠ 0) (hinj : Function.Injective x)
    (hw : Integrable w ν) (hr : ∀ j, Measurable fun a => r a j)
    (hE : ∀ j, Measurable fun a => E a j) (hc : ∀ j, Measurable fun a => c a j) (hR : 0 ≤ R)
    (hκ : 0 < κ) (hb : ∀ a, w a ≠ 0 → ∀ j, |r a j| ≤ R ∧ |E a j| ≤ R ∧ ‖c a j‖ ≤ R)
    (hgap : ∀ a, w a ≠ 0 → ∀ j k, x j < 0 → 0 < x k → κ ≤ |poleGap x (r a) (E a) j k|) :
    Tendsto (fun η => limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ =>
        ∫ p : X × ℝ, w p.1 * ((1 - ((δ * p.2 : ℝ) : ℂ) * I)⁻¹ *
          loopFun x (r p.1) (E p.1) (c p.1) η p.2) ∂(ν.prod volume)) (𝓝[>] 0)
      (𝓝 (∫ a, w a * loneValue x (r a) (E a) (c a) 0 ∂ν)) := by
  refine (tendsto_integral_loopValue hx hinj hw hr hE hc hR hκ hb hgap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (tendsto_integral_damp_loopFun (by norm_num) hx hinj hw hr hE hc hR hb hη).limUnder_eq.symm

end Blob3

/-- **[R.15a.3.E.h2y19i] The gap from a lower bound of the transverse energies:** if `e ≤ Eⱼ` and
`|rⱼ| ≤ R`, the poles of opposite-sign lines are at least `e (1/2|xⱼ| + 1/2x_k) − 2R` apart. With
`|rⱼ| ≤ R` from `leg_support` and `e ∼ tt` this puts the poles outside the support (B103 (i)). -/
theorem le_abs_poleGap {n : ℕ} {x r E : Fin n → ℝ} {R e : ℝ} (hr : ∀ j, |r j| ≤ R)
    (hE : ∀ j, e ≤ E j) {j k : Fin n} (hj : x j < 0) (hk : 0 < x k) :
    e * (1 / (2 * |x j|) + 1 / (2 * x k)) - 2 * R ≤ |poleGap x r E j k| := by
  have h1 : E j / (2 * x j) = -(E j * (1 / (2 * |x j|))) := by
    rw [abs_of_neg hj]
    field_simp
  have h2 : E k / (2 * x k) = E k * (1 / (2 * x k)) := by ring
  have h3 := mul_le_mul_of_nonneg_right (hE j) (by positivity : 0 ≤ 1 / (2 * |x j|))
  have h4 := mul_le_mul_of_nonneg_right (hE k) (by positivity : 0 ≤ 1 / (2 * x k))
  have h5 := abs_le.1 (hr j)
  have h6 := abs_le.1 (hr k)
  refine le_trans ?_ (neg_le_abs _)
  rw [poleGap, h1, h2]
  linarith

/-- **[R.15a.3.E.h2y19j] Transverse energies on the shell [GE.E30c]:** at `|v|² = (1−σ) tt` and extra part
`σ tt`, a line with outer transverse momentum `κ`, `|κ| ≤ K`, `16 K² ≤ tt`, has
`tt/2 ≤ |κ − v|² + σ tt ≤ 2 tt`, for every `σ ∈ [0, 1]` and every direction of `v`. -/
theorem shell_energy_bounds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {κ v : V}
    {K tt σ : ℝ} (hκ : ‖κ‖ ≤ K) (htt : 16 * K ^ 2 ≤ tt) (h0 : 0 ≤ σ) (h1 : σ ≤ 1)
    (hv : ‖v‖ ^ 2 = (1 - σ) * tt) :
    tt / 2 ≤ ‖κ - v‖ ^ 2 + σ * tt ∧ ‖κ - v‖ ^ 2 + σ * tt ≤ 2 * tt := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hκ
  have ht : 0 ≤ tt := le_trans (by positivity) htt
  have hvt : ‖v‖ ^ 2 ≤ tt := by rw [hv]; nlinarith
  have hc : |inner ℝ κ v| ≤ tt / 4 := by
    refine (abs_real_inner_le_norm _ _).trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : ‖κ‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hκ 2
    calc (‖κ‖ * ‖v‖) ^ 2 = ‖κ‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ K ^ 2 * tt := mul_le_mul this hvt (by positivity) (by positivity)
      _ ≤ (tt / 4) ^ 2 := by nlinarith
  have hc' := abs_le.1 hc
  have hk2 : ‖κ‖ ^ 2 ≤ tt / 16 := by
    have : ‖κ‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hκ 2
    linarith
  rw [norm_sub_sq_real, hv]
  constructor <;> nlinarith [sq_nonneg ‖κ‖]

end DISFact.LF
