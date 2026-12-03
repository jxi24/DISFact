import DISFact.DimReg.FeynmanComplex

/-!
# Chapter 2 — Dimensional regularization: `r = 0` products with E1 complex masses (P0.FP.E)

E1 masses (`NOTES/design-dimreg-dis-class.md` §3, decision E1(a), 2026-12-03): `μ` in the open
lower half plane or `μ > 0` (`complexMassDomain` minus `0`). Then `ρ² + μ` can have negative real
part, so [P0.FP.8] (which needs `Re Aᵢ > 0`) does not apply directly.

**Rotation.** With `ω = 1 + iL` for large `L ≥ 0`, every `ω μᵢ`, and hence every `ω(ρ² + μᵢ)`,
has positive real part. For `z` in the closed lower half plane minus `(−∞, 0]` we have
`arg ω ∈ [0, π/2]` and `arg z ∈ (−π, 0]`, so `arg ω + arg z ∈ (−π, π]` and the principal branch
factorizes: `(ω z)^c = ω^c z^c` ([P0.FP.E3]). The factors `ω^{−bᵢ}` cancel between the two sides of
[P0.FP.8], which gives the Feynman formula for E1 masses ([P0.FP.E5]). No branch is crossed: all
powers stay principal, in agreement with E1(c) (the branch reached from below).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[P0.FP.Ed1] E1 masses without zero:** `Im z < 0`, or `z` real and positive
(`complexMassDomain ∖ {0}`). -/
def lowerSlit : Set ℂ := {z | z.im < 0 ∨ (z.im = 0 ∧ 0 < z.re)}

/-- **[P0.FP.E1a]** `complexMassDomain ∖ {0} = lowerSlit`. -/
theorem mem_lowerSlit_of_mem_complexMassDomain {μ : ℂ} (hμ : μ ∈ complexMassDomain)
    (h0 : μ ≠ 0) : μ ∈ lowerSlit := by
  rcases hμ with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, h2.lt_of_ne fun h => h0 (Complex.ext h.symm (by simp [h1]))⟩

/-- **[P0.FP.E1b]** `lowerSlit` lies in the slit plane. -/
theorem mem_slitPlane_of_mem_lowerSlit {z : ℂ} (hz : z ∈ lowerSlit) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hz with h | ⟨_, h⟩
  · exact Or.inr h.ne
  · exact Or.inl h

/-- **[P0.FP.E1c]** Elements of `lowerSlit` are nonzero. -/
theorem ne_zero_of_mem_lowerSlit {z : ℂ} (hz : z ∈ lowerSlit) : z ≠ 0 :=
  slitPlane_ne_zero (mem_slitPlane_of_mem_lowerSlit hz)

/-- **[P0.FP.E1d]** On `lowerSlit`, `arg z ≤ 0`. -/
theorem arg_nonpos_of_mem_lowerSlit {z : ℂ} (hz : z ∈ lowerSlit) : arg z ≤ 0 := by
  rcases hz with h | ⟨h1, h2⟩
  · exact (arg_neg_iff.mpr h).le
  · have : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h1])
    rw [this, arg_ofReal_of_nonneg h2.le]

/-- **[P0.FP.E1e]** Adding a nonnegative real keeps `lowerSlit`. -/
theorem ofReal_add_mem_lowerSlit {z : ℂ} (hz : z ∈ lowerSlit) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + z ∈ lowerSlit := by
  rcases hz with h | ⟨h1, h2⟩
  · left; simpa using h
  · right; constructor
    · simpa using h1
    · simp; linarith

/-- **[P0.FP.E1f]** Positive combinations of points of `lowerSlit` stay in `lowerSlit`. -/
theorem sum_mem_lowerSlit {n : ℕ} {A : Fin (n + 1) → ℂ} (hA : ∀ i, A i ∈ lowerSlit)
    {x : Fin (n + 1) → ℝ} (hx : ∀ i, 0 < x i) : ∑ i, (x i : ℂ) * A i ∈ lowerSlit := by
  have him : (∑ i, (x i : ℂ) * A i).im = ∑ i, x i * (A i).im := by
    rw [im_sum]; simp
  have hre : (∑ i, (x i : ℂ) * A i).re = ∑ i, x i * (A i).re := by
    rw [re_sum]; simp
  have hle : ∀ i, (A i).im ≤ 0 := fun i => by
    rcases hA i with h | ⟨h, _⟩ <;> linarith
  by_cases h : ∃ i, (A i).im < 0
  · obtain ⟨j, hj⟩ := h
    left
    rw [him]
    refine Finset.sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hx i).le (hle i))
      ⟨j, Finset.mem_univ _, mul_neg_of_pos_of_neg (hx j) hj⟩
  · push Not at h
    have h0 : ∀ i, (A i).im = 0 := fun i => le_antisymm (hle i) (h i)
    have hpos : ∀ i, 0 < (A i).re := fun i => by
      rcases hA i with h' | ⟨_, h'⟩
      · linarith [h i]
      · exact h'
    right
    refine ⟨by rw [him]; simp [h0], ?_⟩
    rw [hre]
    exact Finset.sum_pos (fun i _ => mul_pos (hx i) (hpos i)) Finset.univ_nonempty

/-- **[P0.FP.E2] Choice of the rotation.** For finitely many masses in `lowerSlit` there is
`ω = 1 + iL`, `L ≥ 0`, with `Re(ω μᵢ) ≥ m > 0` for all `i`. -/
theorem exists_rotation {n : ℕ} {μ : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) :
    ∃ ω : ℂ, ω.re = 1 ∧ 0 ≤ ω.im ∧ ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ (ω * μ i).re := by
  set L := ∑ i, (|(μ i).re| + 1) / (-(μ i).im)
  have hterm : ∀ i, 0 ≤ (|(μ i).re| + 1) / (-(μ i).im) := fun i => by
    rcases hμ i with h | ⟨h, _⟩
    · exact div_nonneg (by positivity) (by linarith)
    · simp [h]
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => hterm i
  set ω : ℂ := 1 + L * I
  have hre : ∀ i, (ω * μ i).re = (μ i).re - L * (μ i).im := fun i => by
    simp [ω]
  have hpos : ∀ i, 0 < (ω * μ i).re := by
    intro i
    rw [hre]
    rcases hμ i with h | ⟨h1, h2⟩
    · have hle : (|(μ i).re| + 1) / (-(μ i).im) ≤ L :=
        Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ i)
      have hneg : 0 < -(μ i).im := by linarith
      have : |(μ i).re| + 1 ≤ L * (-(μ i).im) := by
        rwa [div_le_iff₀ hneg] at hle
      have := neg_abs_le (μ i).re
      nlinarith
    · rw [h1]; simpa using h2
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => (ω * μ i).re)
    ⟨0, Finset.mem_univ _⟩
  exact ⟨ω, by simp [ω], by simp [ω, hL], _, hpos i₀, fun i => hi₀ i (Finset.mem_univ _)⟩

/-- **[P0.FP.E3] No branch crossing under the rotation.** If `Re ω ≥ 0`, `Im ω ≥ 0`, `ω ≠ 0` and
`z ∈ lowerSlit`, then `(ω z)^c = ω^c z^c` (principal branches). -/
theorem mul_cpow_of_mem_lowerSlit {ω z : ℂ} (hωr : 0 ≤ ω.re) (hωi : 0 ≤ ω.im) (hω : ω ≠ 0)
    (hz : z ∈ lowerSlit) (c : ℂ) : (ω * z) ^ c = ω ^ c * z ^ c := by
  have hz0 := ne_zero_of_mem_lowerSlit hz
  have h1 : 0 ≤ arg ω := arg_nonneg_iff.mpr hωi
  have h2 : arg ω ≤ Real.pi / 2 := (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hωr)).2
  have h3 := arg_nonpos_of_mem_lowerSlit hz
  have h4 := neg_pi_lt_arg z
  have hlog : log (ω * z) = log ω + log z :=
    (log_mul_eq_add_log_iff hω hz0).mpr ⟨by linarith, by linarith [Real.pi_pos]⟩
  rw [cpow_def_of_ne_zero (mul_ne_zero hω hz0), cpow_def_of_ne_zero hω, cpow_def_of_ne_zero hz0,
    hlog, add_mul, Complex.exp_add]

/-- **[P0.FP.E4]** `∏ ω^{−bᵢ} = ω^{−Σb}` for `ω ≠ 0`. -/
theorem prod_cpow_neg {ω : ℂ} (hω : ω ≠ 0) {ι : Type*} (S : Finset ι) (b : ι → ℂ) :
    ∏ i ∈ S, ω ^ (-b i) = ω ^ (-(∑ i ∈ S, b i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, ← cpow_add _ _ hω]
    ring_nf

/-- **[P0.FP.E5] Feynman parametrization for E1 masses.** If every `Aᵢ ∈ lowerSlit` and some
`ω` with `Re ω ≥ 0`, `Im ω ≥ 0` has `Re(ω Aᵢ) > 0` for all `i`, then for `Re bᵢ > 0`:
`∏ Aᵢ^{−bᵢ} = Γ(Σb)/∏Γ(bᵢ) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ Aᵢ)^{−Σb}` (principal branches). -/
theorem feynman_simplexE1 (n : ℕ) {A : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hA : ∀ i, A i ∈ lowerSlit) {ω : ℂ} (hωr : 0 ≤ ω.re) (hωi : 0 ≤ ω.im)
    (hωA : ∀ i, 0 < (ω * A i).re) (hb : ∀ i, 0 < (b i).re) :
    ∏ i, (A i) ^ (-b i) =
      Gamma (∑ i, b i) / (∏ i, Gamma (b i)) * ∫ x, feynIntegrandC A b x ∂simplexMeasure n := by
  have hω : ω ≠ 0 := fun h => by have := hωA 0; simp [h] at this
  have hF := feynman_simplexC n (A := fun i => ω * A i) hωA hb
  have hL : ∏ i, (ω * A i) ^ (-b i) = ω ^ (-(∑ i, b i)) * ∏ i, (A i) ^ (-b i) := by
    rw [← prod_cpow_neg hω, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_cpow_of_mem_lowerSlit hωr hωi hω (hA i) _
  have hR : ∫ x, feynIntegrandC (fun i => ω * A i) b x ∂simplexMeasure n =
      ω ^ (-(∑ i, b i)) * ∫ x, feynIntegrandC A b x ∂simplexMeasure n := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_simplexMeasure n] with x hx
    simp only [feynIntegrandC]
    have e : ∑ i, (x i : ℂ) * (ω * A i) = ω * ∑ i, (x i : ℂ) * A i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, mul_cpow_of_mem_lowerSlit hωr hωi hω (sum_mem_lowerSlit hA hx.1)]
    ring
  rw [hL, hR] at hF
  have hc : ω ^ (-(∑ i, b i)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hω)
  apply mul_left_cancel₀ hc
  rw [hF]
  ring

/-! ### Radial integrals of E1 products at `r = 0` -/

/-- **[P0.FP.Ed2] Radial integrand of an E1 propagator product:** `ρ^a ∏ᵢ (ρ² + μᵢ)^{−bᵢ}`. -/
noncomputable def radialProductC {n : ℕ} (a : ℂ) (μ : Fin (n + 1) → ℂ) (b : Fin (n + 1) → ℂ)
    (ρ : ℝ) : ℂ :=
  (ρ : ℂ) ^ a * ∏ i, ((ρ : ℂ) ^ 2 + μ i) ^ (-b i)

/-- **[P0.FP.Ed3] Complex Feynman-parameter mass** `Σ xᵢ μᵢ`. -/
noncomputable def feynMassC {n : ℕ} (μ : Fin (n + 1) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  ∑ i, (x i : ℂ) * μ i

/-- **[P0.FP.Ed4] Feynman-parameter integral with E1 masses:**
`∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢ μᵢ)^{z/2 − Σb}` (principal branch). -/
noncomputable def feynMassIntegralC {n : ℕ} (z : ℂ) (μ : Fin (n + 1) → ℂ)
    (b : Fin (n + 1) → ℂ) : ℂ :=
  ∫ x, feynWeight b x * (feynMassC μ x) ^ (z / 2 - ∑ i, b i) ∂simplexMeasure n

/-- **[P0.FP.E6a]** `Re(ω z) ≤ ‖ω‖ ‖z‖`. -/
theorem re_mul_le_norm_mul (ω z : ℂ) : (ω * z).re ≤ ‖ω‖ * ‖z‖ := by
  rw [← norm_mul]; exact re_le_norm _

/-- **[P0.FP.E6b]** Lower bound `‖ρ² + w‖ ≥ k (ρ² + 1)` from `Re(ω w) ≥ m > 0`, `Re ω = 1`. -/
theorem norm_sq_add_ge {ω w : ℂ} (hωr : ω.re = 1) {m : ℝ} (_hm : 0 < m) (hw : m ≤ (ω * w).re)
    (ρ : ℝ) : min m 1 / ‖ω‖ * (ρ ^ 2 + 1) ≤ ‖(ρ : ℂ) ^ 2 + w‖ := by
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  have e : (ω * ((ρ : ℂ) ^ 2 + w)).re = ρ ^ 2 + (ω * w).re := by
    rw [mul_add, add_re, ← ofReal_pow, mul_comm ω, re_ofReal_mul, hωr, mul_one]
  have h1 := re_mul_le_norm_mul ω ((ρ : ℂ) ^ 2 + w)
  rw [e] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hω, mul_comm _ ‖ω‖]
  have := min_le_left m 1
  have := min_le_right m 1
  nlinarith [sq_nonneg ρ, min_le_left m 1, (le_min _hm.le zero_le_one : (0 : ℝ) ≤ min m 1)]

/-- **[P0.FP.E6c]** On the simplex, `Re(ω Σ xᵢμᵢ) ≥ m` when every `Re(ω μᵢ) ≥ m`. -/
theorem le_re_mul_feynMassC {n : ℕ} {μ : Fin (n + 1) → ℂ} {ω : ℂ} {m : ℝ}
    (hm : ∀ i, m ≤ (ω * μ i).re) {x : Fin (n + 1) → ℝ} (hx : (∀ i, 0 < x i) ∧ ∑ i, x i = 1) :
    m ≤ (ω * feynMassC μ x).re := by
  have e : (ω * feynMassC μ x).re = ∑ i, x i * (ω * μ i).re := by
    simp only [feynMassC, Finset.mul_sum, re_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_left_comm, re_ofReal_mul]
  rw [e]
  calc m = ∑ i, x i * m := by rw [← Finset.sum_mul, hx.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hx.1 i).le

/-- **[P0.FP.E7]** The E1 radial integrand, Feynman-parametrized, for `ρ > 0`. -/
theorem radialProductC_feynman {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    (ρ : ℂ) ^ (s - 1) * radialProductC a μ b ρ =
      Gamma (∑ i, b i) / (∏ i, Gamma (b i)) * ∫ x, (ρ : ℂ) ^ (s + a - 1) *
        (feynWeight b x * ((ρ : ℂ) ^ 2 + feynMassC μ x) ^ (-(∑ i, b i)))
        ∂simplexMeasure n := by
  obtain ⟨ω, hωr, hωi, m, hm, hmμ⟩ := exists_rotation hμ
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hA : ∀ i, (ρ : ℂ) ^ 2 + μ i ∈ lowerSlit := fun i => by
    have := ofReal_add_mem_lowerSlit (hμ i) (sq_nonneg ρ)
    simpa using this
  have hωA : ∀ i, 0 < (ω * ((ρ : ℂ) ^ 2 + μ i)).re := fun i => by
    rw [mul_add, add_re, ← ofReal_pow, mul_comm ω, re_ofReal_mul, hωr, mul_one]
    nlinarith [hmμ i, sq_nonneg ρ]
  have hF := feynman_simplexE1 n hA (by rw [hωr]; norm_num) hωi hωA hb
  rw [radialProductC, ← mul_assoc, ← cpow_add _ _ hρ0, hF, integral_const_mul,
    show s - 1 + a = s + a - 1 by ring, mul_left_comm]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexMeasure n] with x hx
  simp only [feynIntegrandC, feynMassC]
  congr 2
  have e : ∑ i, (x i : ℂ) * ((ρ : ℂ) ^ 2 + μ i) =
      (ρ : ℂ) ^ 2 * ∑ i, (x i : ℂ) + ∑ i, (x i : ℂ) * μ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : ∑ i, (x i : ℂ) = 1 := by exact_mod_cast hx.2
  rw [e, hs, mul_one]

/-- **[P0.FP.E8]** The Feynman-parametrized E1 radial integrand is integrable on
`(0, ∞) × Δ_n` in the strip `0 < Re z < 2 Re Σb`. -/
theorem integrable_radialFeynmanC {n : ℕ} {μ : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) {z : ℂ} (h₁ : 0 < z.re)
    (h₂ : z.re < 2 * (∑ i, b i).re) :
    Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (p.1 : ℂ) ^ (z - 1) *
      (feynWeight b p.2 * ((p.1 : ℂ) ^ 2 + feynMassC μ p.2) ^ (-(∑ i, b i))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (simplexMeasure n)) := by
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ
  set B := ∑ i, b i
  set k := min m 1 / ‖ω‖
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  have hk : 0 < k := div_pos (lt_min hm one_pos) hω
  have hBre : 0 ≤ B.re := by
    simp only [B, re_sum]; exact Finset.sum_nonneg fun i _ => (hb i).le
  set E := Real.exp (Real.pi * |B.im|)
  have hmaj := ((integrableOn_radial_majorant h₁ h₂).const_mul (k ^ (-B.re) * E)).mul_prod
    (integrable_feynWeight hb).norm
  refine hmaj.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold feynWeight feynMassC
    fun_prop
  · have h1 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (simplexMeasure n), p.1 ∈ Ioi 0 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioi)
    have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod (simplexMeasure n),
        (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i = 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_simplexMeasure n)
    filter_upwards [h1, h2] with p (hp1 : 0 < p.1) hp2
    have hlow := norm_sq_add_ge hωr hm (le_re_mul_feynMassC hmμ hp2) p.1
    have h3 : ‖(p.1 : ℂ) ^ 2 + feynMassC μ p.2‖ ^ (-B.re) ≤ (k * (p.1 ^ 2 + 1)) ^ (-B.re) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
    rw [Real.mul_rpow hk.le (by positivity)] at h3
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hp1]
    have h4 := norm_cpow_neg_le ((p.1 : ℂ) ^ 2 + feynMassC μ p.2) B
    simp only [sub_re, one_re]
    have : 0 ≤ p.1 ^ (z.re - 1) := Real.rpow_nonneg hp1.le _
    have hE : 0 ≤ E := (Real.exp_pos _).le
    calc p.1 ^ (z.re - 1) * (‖feynWeight b p.2‖ *
          ‖((p.1 : ℂ) ^ 2 + feynMassC μ p.2) ^ (-B)‖)
        ≤ p.1 ^ (z.re - 1) * (‖feynWeight b p.2‖ *
            (k ^ (-B.re) * (p.1 ^ 2 + 1) ^ (-B.re) * E)) := by
          gcongr
          exact h4.trans (mul_le_mul_of_nonneg_right h3 hE)
      _ = _ := by ring

/-- **[P0.FP.E9] Convergent radial integral of an E1 product at `r = 0`.** For `μᵢ ∈ lowerSlit`,
`Re bᵢ > 0`, `0 < Re(s + a) < 2 Re Σb`:
`∫₀^∞ ρ^{s−1} ρ^a ∏ (ρ² + μᵢ)^{−bᵢ} dρ
  = Γ((s+a)/2) Γ(Σb − (s+a)/2)/(2∏Γ(bᵢ)) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{(s+a)/2−Σb}`. -/
theorem radialIntegral_radialProductC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (h₁ : 0 < (s + a).re) (h₂ : (s + a).re < 2 * (∑ i, b i).re) :
    radialIntegral s (radialProductC a μ b) =
      Gamma ((s + a) / 2) * Gamma ((∑ i, b i) - (s + a) / 2) / (2 * ∏ i, Gamma (b i)) *
        feynMassIntegralC (s + a) μ b := by
  set B := ∑ i, b i
  set z := s + a
  have hΓB : Gamma B ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [B, re_sum]; exact Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty)
  have hΓP : ∏ i, Gamma (b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero_of_re_pos (hb i)
  have hint := integrable_radialFeynmanC hμ hb h₁ h₂
  rw [radialIntegral, setIntegral_congr_fun measurableSet_Ioi
    (fun ρ (hρ : 0 < ρ) => radialProductC_feynman a hμ hb s hρ), integral_const_mul,
    integral_integral_swap hint]
  have hin : ∀ᵐ x ∂simplexMeasure n, ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ (z - 1) *
      (feynWeight b x * ((ρ : ℂ) ^ 2 + feynMassC μ x) ^ (-B)) =
      Gamma (z / 2) * Gamma (B - z / 2) / (2 * Gamma B) *
        (feynWeight b x * (feynMassC μ x) ^ (z / 2 - B)) := by
    filter_upwards [ae_simplexMeasure n] with x hx
    have hsl : feynMassC μ x ∈ slitPlane :=
      mem_slitPlane_of_mem_lowerSlit (sum_mem_lowerSlit hμ hx.1)
    simp_rw [mul_left_comm _ (feynWeight b x)]
    rw [integral_const_mul, radialIntegralC_eq hsl h₁ h₂, propagatorClosedFormC]
    ring
  rw [integral_congr_ae hin, integral_const_mul, feynMassIntegralC]
  field_simp
  simp only [B]
  ring

/-! ### Continuation in `s` for E1 masses -/

/-- **[P0.FP.E10]** Admissibility of the E1 product integrand. -/
theorem nonempty_radialAdmissible_radialProductC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) (b : Fin (n + 1) → ℂ) :
    Nonempty (RadialAdmissible (radialProductC a μ b)) := by
  obtain ⟨P⟩ := nonempty_radialAdmissible_prod Finset.univ
    (fun i ρ => ((ρ : ℂ) ^ 2 + μ i) ^ (-b i))
    (fun i _ => ⟨(propagatorAdmissibleC 0 (b i) (mem_slitPlane_of_mem_lowerSlit (hμ i))).congr
      fun ρ _ => by simp [propagatorRadialC]⟩)
  exact ⟨(scalelessAdmissible a).mul P⟩

/-- **[P0.FP.E11]** In the strip `0 < Re(s + a) < 2 Re Σb`, the E1 radial integrand is integrable
on `(0, ∞)`. -/
theorem integrableOn_radialProductC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) {s : ℂ}
    (h₁ : 0 < (s + a).re) (h₂ : (s + a).re < 2 * (∑ i, b i).re) :
    IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ (s - 1) * radialProductC a μ b ρ) (Ioi 0) := by
  obtain ⟨A⟩ := nonempty_radialAdmissible_radialProductC a hμ b
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ
  set k := min m 1 / ‖ω‖
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  have hk : 0 < k := div_pos (lt_min hm one_pos) hω
  set E := ∏ i, Real.exp (Real.pi * |(b i).im|)
  have hE : 0 ≤ E := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hcont : ContinuousOn (fun ρ : ℝ => (ρ : ℂ) ^ (s - 1) * radialProductC a μ b ρ) (Ioi 0) :=
    (continuousOn_rpow_complex (s - 1)).mul A.cont
  refine Integrable.mono' ((integrableOn_radial_majorant h₁ h₂).const_mul
    (k ^ (-(∑ i, b i).re) * E)) (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : 0 < ρ)
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  rw [radialProductC, ← mul_assoc, ← cpow_add _ _ hρ0, norm_mul, norm_cpow_eq_rpow_re_of_pos hρ,
    norm_prod]
  have hfac : ∀ i, ‖((ρ : ℂ) ^ 2 + μ i) ^ (-b i)‖ ≤
      k ^ (-(b i).re) * (ρ ^ 2 + 1) ^ (-(b i).re) * Real.exp (Real.pi * |(b i).im|) := by
    intro i
    refine (norm_cpow_neg_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [← Real.mul_rpow hk.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_sq_add_ge hωr hm (hmμ i) ρ)
      (by linarith [hb i])
  have hprod : ∏ i, ‖((ρ : ℂ) ^ 2 + μ i) ^ (-b i)‖ ≤
      k ^ (-(∑ i, b i).re) * (ρ ^ 2 + 1) ^ (-(∑ i, b i).re) * E := by
    calc ∏ i, ‖((ρ : ℂ) ^ 2 + μ i) ^ (-b i)‖
        ≤ ∏ i, (k ^ (-(b i).re) * (ρ ^ 2 + 1) ^ (-(b i).re) *
            Real.exp (Real.pi * |(b i).im|)) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hfac i
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, re_sum,
          ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hk,
          Real.rpow_sum_of_pos (by positivity)]
  have hre : (s - 1 + a).re = (s + a).re - 1 := by simp; ring
  rw [hre]
  calc ρ ^ ((s + a).re - 1) * ∏ i, ‖((ρ : ℂ) ^ 2 + μ i) ^ (-b i)‖
      ≤ ρ ^ ((s + a).re - 1) * (k ^ (-(∑ i, b i).re) * (ρ ^ 2 + 1) ^ (-(∑ i, b i).re) * E) :=
        mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hρ.le _)
    _ = _ := by ring

/-- **[P0.FP.E12] The E1 Feynman-parameter integral is entire in `z`.** -/
theorem differentiable_feynMassIntegralC {n : ℕ} {μ : Fin (n + 1) → ℂ} {b : Fin (n + 1) → ℂ}
    (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) :
    Differentiable ℂ fun z => feynMassIntegralC z μ b := by
  intro z₀
  obtain ⟨ω, hωr, -, m, hm, hmμ⟩ := exists_rotation hμ
  have hω : 0 < ‖ω‖ := norm_pos_iff.mpr fun h => by simp [h] at hωr
  set B := ∑ i, b i
  set lo := m / ‖ω‖
  set hi := ∑ i, ‖μ i‖ + lo
  have hlo : 0 < lo := div_pos hm hω
  set t₁ := (z₀ / 2 - B).re - 1
  set t₂ := (z₀ / 2 - B).re + 1
  set C := (lo ^ t₁ + lo ^ t₂ + hi ^ t₁ + hi ^ t₂) *
    Real.exp (Real.pi * (|(z₀ / 2 - B).im| + 1))
  have hΔ : ∀ᵐ x ∂simplexMeasure n, ‖feynMassC μ x‖ ∈ Icc lo hi ∧ feynMassC μ x ≠ 0 := by
    filter_upwards [ae_simplexMeasure n] with x hx
    have h1 := le_re_mul_feynMassC hmμ hx
    have h2 := re_mul_le_norm_mul ω (feynMassC μ x)
    refine ⟨⟨by rw [div_le_iff₀ hω]; linarith, ?_⟩,
      ne_zero_of_mem_lowerSlit (sum_mem_lowerSlit hμ hx.1)⟩
    have : ‖feynMassC μ x‖ ≤ ∑ i, ‖μ i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hx.1 i).le]
      have : x i ≤ 1 := hx.2 ▸ Finset.single_le_sum (fun j _ => (hx.1 j).le)
        (Finset.mem_univ i)
      nlinarith [norm_nonneg (μ i)]
    linarith
  refine differentiableAt_integral_of_holo (R := 1) one_pos
    (bound := fun x => ‖feynWeight b x‖ * C) ((integrable_feynWeight hb).norm.mul_const C)
    (fun z _ => by
      refine Measurable.aestronglyMeasurable ?_
      unfold feynWeight feynMassC
      fun_prop) ?_ ?_
  · filter_upwards [hΔ] with x hx
    intro z _
    refine (DifferentiableAt.mul (differentiableAt_const _) ?_).differentiableWithinAt
    exact ((differentiableAt_id.div_const 2).sub (differentiableAt_const _)).const_cpow
      (Or.inl hx.2)
  · filter_upwards [hΔ] with x hx z hz
    have hd : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have hn : ‖(z / 2 - B) - (z₀ / 2 - B)‖ ≤ ‖z - z₀‖ / 2 := by
      rw [show (z / 2 - B) - (z₀ / 2 - B) = (z - z₀) / 2 by ring, norm_div]; simp
    have hre := (abs_re_le_norm _).trans hn
    have him := (abs_im_le_norm _).trans hn
    rw [sub_re] at hre
    rw [sub_im] at him
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h := norm_cpow_neg_le (feynMassC μ x) (-(z / 2 - B))
    simp only [neg_neg, neg_re, neg_im, abs_neg] at h
    refine h.trans (mul_le_mul (rpow_le_of_mem_Icc hlo hx.1 ⟨?_, ?_⟩) ?_ (Real.exp_pos _).le
      (by positivity))
    · linarith [(abs_le.mp hre).1]
    · linarith [(abs_le.mp hre).2]
    · refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      have := abs_sub_abs_le_abs_sub (z / 2 - B).im (z₀ / 2 - B).im
      linarith

/-- **[P0.FP.E13]** The closed-form right side of [P0.FP.E] is meromorphic in `s`. -/
theorem meromorphicOn_productClosedFormC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ lowerSlit) (hb : ∀ i, 0 < (b i).re) :
    MeromorphicOn (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
      Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) *
        feynMassIntegralC (s + a) μ b) univ := by
  intro s _
  have hpi : AnalyticAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (s / 2)) s :=
    analyticAt_const.cpow (by fun_prop) (ofReal_mem_slitPlane.mpr Real.pi_pos)
  have hinv : AnalyticAt ℂ (fun s : ℂ => (Gamma (s / 2))⁻¹) s :=
    (differentiable_one_div_Gamma.comp (f := fun s : ℂ => s / 2) (by fun_prop)).analyticAt s
  have hF : AnalyticAt ℂ (fun s => feynMassIntegralC (s + a) μ b) s :=
    ((differentiable_feynMassIntegralC hμ hb).comp (f := fun s : ℂ => s + a)
      (by fun_prop)).analyticAt s
  have hG1 : MeromorphicAt (fun s : ℂ => Gamma ((s + a) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have hG2 : MeromorphicAt (fun s : ℂ => Gamma ((∑ i, b i) - (s + a) / 2)) s :=
    (Meromorphic.Gamma _).comp_analyticAt (by fun_prop)
  have e : (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
      Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegralC (s + a) μ b) =
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) * (Gamma (s / 2))⁻¹ *
        Gamma ((∑ i, b i) - (s + a) / 2) * (∏ i, Gamma (b i))⁻¹ *
          feynMassIntegralC (s + a) μ b := by
    funext s; simp only [div_eq_mul_inv]
  rw [e]
  exact ((((hpi.meromorphicAt.mul hG1).mul hinv.meromorphicAt).mul hG2).mul
    (MeromorphicAt.const _ s)).mul hF.meromorphicAt

/-- **[P0.FP.E] Propagator products at `r = 0` with E1 complex masses.** For masses `μᵢ` in the
open lower half plane or `μᵢ > 0` (`complexMassDomain ∖ {0}`), `Re bᵢ > 0`, and a numerator
`ρ^a`, off a discrete set of `s`:
`∫ dˢl (l²)^{a/2} ∏ᵢ (l² + μᵢ)^{−bᵢ}
  = π^{s/2} Γ((s+a)/2)/Γ(s/2) · Γ(Σb − (s+a)/2)/∏Γ(bᵢ)
    · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{(s+a)/2 − Σb}`.
`Σ xᵢμᵢ` stays in `complexMassDomain ∖ {0}`, so every power is principal and never evaluated on
the cut (E1(c)). The `i0` limit (E1(b)) is not taken here. -/
theorem radialDimReg_radialProductC {n : ℕ} (a : ℂ) {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain ∧ μ i ≠ 0)
    (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0 (fun _ ρ => radialProductC a μ b ρ)) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma ((∑ i, b i) - (s + a) / 2) / (∏ i, Gamma (b i)) *
          feynMassIntegralC (s + a) μ b := by
  have hμ' : ∀ i, μ i ∈ lowerSlit := fun i =>
    mem_lowerSlit_of_mem_complexMassDomain (hμ i).1 (hμ i).2
  obtain ⟨A⟩ := nonempty_radialAdmissible_radialProductC a hμ' b
  set B := ∑ i, b i
  have hBre : 0 < B.re := by
    simp only [B, re_sum]; exact Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty
  set U := {s : ℂ | 0 < (s + a).re ∧ (s + a).re < 2 * B.re}
  have hc : Continuous fun s : ℂ => (s + a).re := continuous_re.comp (continuous_id.add
    continuous_const)
  have hU : IsOpen U := by
    rw [show U = {s : ℂ | 0 < (s + a).re} ∩ {s : ℂ | (s + a).re < 2 * B.re} from rfl]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hne : U.Nonempty := by
    refine ⟨(B.re : ℂ) - a, ?_, ?_⟩ <;>
      rw [show ((B.re : ℂ) - a + a).re = B.re by simp] <;> linarith
  have hF : MeromorphicOn (fun s => sphereArea s * radialDR A 1 s) univ := fun s _ =>
    (analyticAt_sphereArea s).meromorphicAt.mul (meromorphicOn_radialDR A one_pos s trivial)
  have hEq : EqOn (fun s => sphereArea s * radialDR A 1 s)
      (fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((s + a) / 2) / Gamma (s / 2) *
        Gamma (B - (s + a) / 2) / (∏ i, Gamma (b i)) * feynMassIntegralC (s + a) μ b) U := by
    intro s ⟨h₁, h₂⟩
    simp only
    rw [radialDR_eq_radialIntegral A one_pos (integrableOn_radialProductC a hμ' hb h₁ h₂),
      radialIntegral_radialProductC a hμ' hb h₁ h₂, sphereArea]
    ring
  filter_upwards [radialDimReg_zero (fun _ ρ => radialProductC a μ b ρ),
    eventuallyEq_codiscrete_of_eqOn hF (meromorphicOn_productClosedFormC a hμ' hb) hU hne hEq]
    with s h1 h2
  rw [h1, radialDRAny_eq A]
  exact h2

/-- **[P0.FP.Ea] [P0.FP.E] in terms of `propagatorProductC`** ([P0.E1.d3]), no numerator: for
`μᵢ ∈ complexMassDomain`, `μᵢ ≠ 0`, `Re bᵢ > 0`, off a discrete set of `s`,
`radialDimReg.integral s 0 (propagatorProductC 0 [(0, μᵢ, bᵢ)])
  = π^{s/2} Γ(Σb − s/2)/∏Γ(bᵢ) · ∫_{Δ_n} ∏ xᵢ^{bᵢ−1} (Σ xᵢμᵢ)^{s/2 − Σb}`. -/
theorem radialDimReg_propagatorProductC_zero {n : ℕ} {μ : Fin (n + 1) → ℂ}
    {b : Fin (n + 1) → ℂ} (hμ : ∀ i, μ i ∈ complexMassDomain ∧ μ i ≠ 0)
    (hb : ∀ i, 0 < (b i).re) :
    (fun s => radialDimReg.integral s 0
        (propagatorProductC 0 (List.ofFn fun i => (0, μ i, b i)))) =ᶠ[codiscrete ℂ]
      fun s => (Real.pi : ℂ) ^ (s / 2) * Gamma ((∑ i, b i) - s / 2) / (∏ i, Gamma (b i)) *
        feynMassIntegralC s μ b := by
  have hcongr : EqOn (propagatorProductC 0 (List.ofFn fun i => (0, μ i, b i)) 0)
      ((fun _ ρ => radialProductC 0 μ b ρ : DRIntegrand 0) 0) (Ioi 0) := by
    intro ρ _
    simp only [propagatorProductC, radialProductC, List.map_ofFn, List.prod_ofFn,
      Function.comp_def, cpow_zero, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [propagatorIntegrandC]
  filter_upwards [radialDimReg_zero_congr
      (f := propagatorProductC 0 (List.ofFn fun i => (0, μ i, b i)))
      (g := fun _ ρ => radialProductC 0 μ b ρ) hcongr,
      radialDimReg_radialProductC 0 hμ hb, gamma_ne_zero_codiscrete 0] with s h1 h2 h3
  rw [h1, h2]
  simp only [add_zero]
  have := h3.1
  field_simp

end DISFact.DR
