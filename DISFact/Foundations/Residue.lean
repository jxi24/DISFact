import Mathlib

/-!
# Chapter 1 — Foundations: real-line integrals of rational functions by residues

The `k⁻` integral of a virtual one-loop light-front integrand is a real-line integral of a
rational function with simple poles off the real axis (`NOTES/design-lightfront.md` §3; with the
`i0` kept finite, each Feynman propagator `1/(2x k⁻ − E + iη)` has its pole at
`k⁻ = (E − iη)/(2x)`). After the instantaneous terms are split off
(`NOTES/report-agent-G-O1.md` §4, decision Q-G2), the integrand decays like `|k⁻|^{−2}`: the
numerator degree is at most the number of poles minus 2.

[G.35b] evaluates such an integral as `2πi` times the sum of the residues in the upper half plane.
The proof uses no contour integration. It decomposes into partial fractions ([LF.13]), uses that
the residues sum to zero ([LF.14]), and computes `∫_{−R}^{R} dt/(t − z) → iπ sign(Im z)` ([LF.16])
with the complex logarithm.
-/

namespace DISFact

namespace LF

open Complex Filter Topology MeasureTheory Polynomial Finset

/-- **[LF.12a] Residue** of `P(t)/∏ⱼ(t − zⱼ)` at the simple pole `zⱼ`:
`P(zⱼ)/∏_{k ≠ j}(zⱼ − z_k)`. -/
noncomputable def residue {n : ℕ} (z : Fin n → ℂ) (P : ℂ[X]) (j : Fin n) : ℂ :=
  P.eval (z j) / ∏ k ∈ univ.erase j, (z j - z k)

/-- **[LF.17] Partial-fraction polynomial** `∑ⱼ cⱼ ∏_{k ≠ j}(X − z_k)`, with `cⱼ` the residues
[LF.12a]. -/
noncomputable def pfPoly {n : ℕ} (z : Fin n → ℂ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j, C (residue z P j) * ∏ k ∈ univ.erase j, (X - C (z k))

/-- **[LF.17a]** For distinct poles, `∏_{k ≠ j}(zⱼ − z_k) ≠ 0`. -/
lemma prod_erase_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) (j : Fin n) :
    ∏ k ∈ univ.erase j, (z j - z k) ≠ 0 := by
  rw [prod_ne_zero_iff]
  intro k hk
  exact sub_ne_zero.mpr fun h => (mem_erase.mp hk).1 (hz h).symm

/-- **[LF.17b]** `∏_{k ≠ j}(X − z_k)` is monic. -/
lemma monic_prod_erase {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    (∏ k ∈ univ.erase j, (X - C (z k))).Monic :=
  monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (z k)

/-- **[LF.17c]** `∏_{k ≠ j}(X − z_k)` has degree `n − 1`. -/
lemma natDegree_prod_erase {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    (∏ k ∈ univ.erase j, (X - C (z k))).natDegree = n - 1 := by
  rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C (z k)]
  simp [card_erase_of_mem (mem_univ j)]

/-- **[LF.17d]** The partial-fraction polynomial agrees with `P` at every pole. -/
lemma eval_pfPoly {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) (P : ℂ[X]) (i : Fin n) :
    (pfPoly z P).eval (z i) = P.eval (z i) := by
  rw [pfPoly, eval_finsetSum, sum_eq_single i]
  · rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [residue, div_mul_cancel₀ _ (prod_erase_ne_zero hz i)]
  · intro j _ hji
    rw [eval_mul, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hji, mem_univ i⟩) (sub_self _), mul_zero]
  · simp

/-- **[LF.17e]** The partial-fraction polynomial has degree at most `n − 1`. -/
lemma natDegree_pfPoly_le {n : ℕ} (z : Fin n → ℂ) (P : ℂ[X]) :
    (pfPoly z P).natDegree ≤ n - 1 := by
  unfold pfPoly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_erase]

/-- **[LF.13] Partial fractions (polynomial form).** If the `zⱼ` are distinct and
`deg P < n`, then `P = ∑ⱼ cⱼ ∏_{k ≠ j}(X − z_k)` with `cⱼ` the residues [LF.12a]. -/
theorem pfPoly_eq {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) (P : ℂ[X])
    (hdeg : P.natDegree + 1 ≤ n) : pfPoly z P = P := by
  refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image z) ?_ ?_
  · rw [card_image_of_injective _ hz, card_univ, Fintype.card_fin]
    refine (degree_sub_le _ _).trans_lt ?_
    rw [max_lt_iff]
    constructor
    · refine (degree_le_natDegree).trans_lt ?_
      have := natDegree_pfPoly_le z P
      exact_mod_cast (show (pfPoly z P).natDegree < n by omega)
    · refine (degree_le_natDegree).trans_lt ?_
      exact_mod_cast (show P.natDegree < n by omega)
  · intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    exact eval_pfPoly hz P i

/-- **[LF.14] The residues sum to zero** when `deg P ≤ n − 2`. -/
theorem sum_residue_eq_zero {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) (P : ℂ[X])
    (hdeg : P.natDegree + 2 ≤ n) : ∑ j, residue z P j = 0 := by
  have h := congrArg (fun p : ℂ[X] => p.coeff (n - 1)) (pfPoly_eq hz P (by omega))
  simp only [pfPoly, finsetSum_coeff] at h
  rw [coeff_eq_zero_of_natDegree_lt (p := P) (by omega)] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  have hm := monic_prod_erase z j
  rw [Monic, leadingCoeff, natDegree_prod_erase] at hm
  rw [coeff_C_mul, hm, mul_one]

/-- **[LF.13a] Partial fractions (pointwise).** At every `w` that is not a pole,
`P(w)/∏ⱼ(w − zⱼ) = ∑ⱼ cⱼ/(w − zⱼ)`. -/
theorem div_prod_eq_sum {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) (P : ℂ[X])
    (hdeg : P.natDegree + 1 ≤ n) (w : ℂ) (hw : ∀ j, w ≠ z j) :
    P.eval w / ∏ j, (w - z j) = ∑ j, residue z P j / (w - z j) := by
  have hne : ∀ j, w - z j ≠ 0 := fun j => sub_ne_zero.mpr (hw j)
  have hP : P.eval w = ∑ j, residue z P j * ∏ k ∈ univ.erase j, (w - z k) := by
    conv_lhs => rw [← pfPoly_eq hz P hdeg]
    simp [pfPoly, eval_finsetSum, eval_prod]
  rw [hP, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_prod_erase univ (fun k => w - z k) (mem_univ j)]
  have h2 : ∏ k ∈ univ.erase j, (w - z k) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => hne k
  field_simp

/-! ### Analytic part -/

/-- **[LF.18]** `‖t − z‖² = (t − Re z)² + (Im z)²` for real `t`. -/
lemma norm_ofReal_sub_sq (t : ℝ) (z : ℂ) : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp
  ring

/-- **[LF.18a]** A real `t` is never a pole off the real axis: `t − z ≠ 0` if `Im z ≠ 0`. -/
lemma ofReal_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  intro h
  apply hz
  have := congrArg Complex.im h
  simpa using this.symm

/-- **[LF.18b]** `t ↦ 1/(t − z)` is continuous on `ℝ` if `Im z ≠ 0`. -/
lemma continuous_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun t : ℝ => 1 / ((t : ℂ) - z) := by
  have h : Continuous fun t : ℝ => ((t : ℂ) - z)⁻¹ :=
    (Continuous.sub continuous_ofReal continuous_const).inv₀ (ofReal_sub_ne_zero hz)
  simpa only [one_div] using h

/-- **[LF.15a]** `t ↦ ((t − a)² + b²)⁻¹` is integrable on `ℝ` for `b ≠ 0`. -/
theorem integrable_inv_sq_add_sq (a b : ℝ) (hb : b ≠ 0) :
    Integrable fun t : ℝ => ((t - a) ^ 2 + b ^ 2)⁻¹ := by
  have h := ((integrable_inv_one_add_sq.comp_div hb).comp_sub_right a).const_mul (b ^ 2)⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  show (b ^ 2)⁻¹ * (1 + ((t - a) / b) ^ 2)⁻¹ = ((t - a) ^ 2 + b ^ 2)⁻¹
  rw [← mul_inv]
  congr 1
  field_simp
  ring

/-- **[LF.18c]** `1/(uv) ≤ (u⁻² + v⁻²)/2` for real `u, v`. -/
lemma inv_mul_le_half (u v : ℝ) :
    1 / (u * v) ≤ (u ^ 2)⁻¹ / 2 + (v ^ 2)⁻¹ / 2 := by
  have h := sq_nonneg (u⁻¹ - v⁻¹)
  rw [one_div, mul_inv, ← inv_pow, ← inv_pow]
  nlinarith [h]

/-- **[LF.15] Integrability** of `1/(t − z) − 1/(t − i)` for `Im z ≠ 0`: it decays like `t^{−2}`. -/
theorem integrable_inv_sub_sub_inv_sub_I {z : ℂ} (hz : z.im ≠ 0) :
    Integrable fun t : ℝ => 1 / ((t : ℂ) - z) - 1 / ((t : ℂ) - I) := by
  have hI : (I : ℂ).im ≠ 0 := by simp
  have g1 := integrable_inv_sq_add_sq z.re z.im hz
  have g2 := integrable_inv_sq_add_sq 0 1 one_ne_zero
  have hg := ((g1.div_const 2).add (g2.div_const 2)).const_mul ‖z - I‖
  refine hg.mono' ((continuous_inv_ofReal_sub hz).sub
    (continuous_inv_ofReal_sub hI)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h1 := ofReal_sub_ne_zero hz t
  have h2 := ofReal_sub_ne_zero hI t
  have e : 1 / ((t : ℂ) - z) - 1 / ((t : ℂ) - I) = (z - I) / (((t : ℂ) - z) * ((t : ℂ) - I)) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, div_eq_mul_one_div]
  have key := inv_mul_le_half ‖(t : ℂ) - z‖ ‖(t : ℂ) - I‖
  rw [norm_ofReal_sub_sq, norm_ofReal_sub_sq] at key
  simp only [I_re, I_im, sub_zero] at key ⊢
  exact mul_le_mul_of_nonneg_left key (norm_nonneg _)

/-- **[LF.16a]** `∫_a^b dt/(t − z) = log(b − z) − log(a − z)` for `Im z ≠ 0` (principal
logarithm; `t − z` never meets the branch cut). -/
theorem integral_inv_ofReal_sub {z : ℂ} (hz : z.im ≠ 0) (a b : ℝ) :
    ∫ t in a..b, 1 / ((t : ℂ) - z) = log ((b : ℂ) - z) - log ((a : ℂ) - z) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => log ((t : ℂ) - z))
    (fun x _ => ?_)
    ((continuous_inv_ofReal_sub hz).intervalIntegrable _ _)
  have hmem : (x : ℂ) - z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    simpa using hz
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ) - z) 1 x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).sub_const z
  exact hd.clog_real hmem

/-- **[LF.18d]** `log(σR − z) = log R + log(σ − z/R)` for `R > 0` (no branch crossing). -/
lemma log_ofReal_sub_eq (z : ℂ) (σ : ℝ) {R : ℝ} (hR : 0 < R) (hne : (σ : ℂ) - z * (R : ℂ)⁻¹ ≠ 0) :
    log (((σ * R : ℝ) : ℂ) - z) = Real.log R + log ((σ : ℂ) - z * (R : ℂ)⁻¹) := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  rw [← log_ofReal_mul hR hne]
  congr 1
  push_cast
  field_simp

/-- **[LF.16] The symmetric integral of a single pole:**
`log(R − z) − log(−R − z) → iπ sign(Im z)` as `R → ∞`. -/
theorem tendsto_log_sub_log {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun R : ℝ => log ((R : ℂ) - z) - log (((-R : ℝ) : ℂ) - z)) atTop
      (𝓝 (Real.pi * I * if 0 < z.im then 1 else -1)) := by
  have hw : Tendsto (fun R : ℝ => z * (R : ℂ)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => ((R⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa using this.const_mul z
  have hne : ∀ (σ : ℝ) (R : ℝ), 0 < R → (σ : ℂ) - z * (R : ℂ)⁻¹ ≠ 0 := by
    intro σ R hR h
    have := congrArg Complex.im h
    have hR' : (R : ℂ)⁻¹ = ((R⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hR'] at this
    simp at this
    rcases this with h1 | h1
    · exact hz h1
    · exact hR.ne' h1
  -- eventually the difference is `log(1 − z/R) − log(−1 − z/R)`
  have hev : (fun R : ℝ => log (1 - z * (R : ℂ)⁻¹) - log (-1 - z * (R : ℂ)⁻¹)) =ᶠ[atTop]
      fun R : ℝ => log ((R : ℂ) - z) - log (((-R : ℝ) : ℂ) - z) := by
    filter_upwards [eventually_gt_atTop 0] with R hR
    have e1 := log_ofReal_sub_eq z 1 hR (by simpa using hne 1 R hR)
    have e2 := log_ofReal_sub_eq z (-1) hR (by simpa using hne (-1) R hR)
    simp only [one_mul, neg_one_mul, ofReal_one, ofReal_neg] at e1 e2
    push_cast
    rw [e1, e2]
    ring
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun R : ℝ => log (1 - z * (R : ℂ)⁻¹)) atTop (𝓝 0) := by
    have hc : ContinuousAt log 1 := continuousAt_clog (by simp)
    have h0 := (tendsto_const_nhds (x := (1 : ℂ))).sub hw
    rw [sub_zero] at h0
    have := hc.tendsto.comp h0
    simpa [Function.comp_def] using this
  have hg : Tendsto (fun R : ℝ => -1 - z * (R : ℂ)⁻¹) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1 : ℂ))).sub hw
  have him : ∀ R : ℝ, (-1 - z * (R : ℂ)⁻¹).im = -(z.im * R⁻¹) := by
    intro R
    have hR' : (R : ℂ)⁻¹ = ((R⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hR']
    simp
  split_ifs with hpos
  · have hin : Tendsto (fun R : ℝ => -1 - z * (R : ℂ)⁻¹) atTop (𝓝[{w : ℂ | w.im < 0}] (-1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with R hR
      simp only [him]
      have := mul_pos hpos (inv_pos.mpr hR)
      linarith
    have h2 := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1) (by simp)
      (by simp)).comp hin
    have := h1.sub h2
    simp only [Function.comp_def, norm_neg, norm_one, Real.log_one, ofReal_zero, zero_sub,
      sub_neg_eq_add, zero_add] at this
    convert this using 2
    ring
  · have hneg : z.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz
    have hin : Tendsto (fun R : ℝ => -1 - z * (R : ℂ)⁻¹) atTop (𝓝[{w : ℂ | 0 ≤ w.im}] (-1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hg, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with R hR
      simp only [him]
      have := mul_neg_of_neg_of_pos hneg (inv_pos.mpr hR)
      linarith
    have h2 := ((continuousWithinAt_log_of_re_neg_of_im_zero (z := -1) (by simp)
      (by simp)).tendsto).comp hin
    have := h1.sub h2
    simp only [Function.comp_def] at this
    rw [log_neg_one] at this
    convert this using 2
    ring

/-- **[G.35b] Real-line integral of a rational function by residues.** Let `z₀, …, z_{n−1}` be
distinct points off the real axis and `P` a polynomial with `deg P ≤ n − 2` (so the integrand
decays like `|t|^{−2}`). Then
`∫_ℝ P(t)/∏ⱼ(t − zⱼ) dt = 2πi ∑_{Im zⱼ > 0} P(zⱼ)/∏_{k ≠ j}(zⱼ − z_k)`,
the sum of the residues in the upper half plane ([LF.12a]). This is the `k⁻` integral of a virtual
light-front loop at finite `i0` (`NOTES/design-lightfront.md` §3). Proof: partial fractions
([LF.13a]), the residues sum to zero ([LF.14]), so the integrand is integrable ([LF.15]); its
symmetric integrals are sums of logarithms ([LF.16a]) with limit `iπ ∑ⱼ cⱼ sign(Im zⱼ)` ([LF.16]). -/
theorem integral_rational_eq_residue_sum {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z)
    (him : ∀ j, (z j).im ≠ 0) (P : ℂ[X]) (hdeg : P.natDegree + 2 ≤ n) :
    ∫ t : ℝ, P.eval (t : ℂ) / ∏ j, ((t : ℂ) - z j) =
      2 * Real.pi * I * ∑ j ∈ univ.filter (fun j => 0 < (z j).im), residue z P j := by
  set c := residue z P with hc
  have hpt : ∀ t : ℝ, P.eval (t : ℂ) / ∏ j, ((t : ℂ) - z j) =
      ∑ j, c j * (1 / ((t : ℂ) - z j)) := by
    intro t
    rw [div_prod_eq_sum hz P (by omega) _
      (fun j h => ofReal_sub_ne_zero (him j) t (sub_eq_zero.mpr h))]
    exact sum_congr rfl fun j _ => div_eq_mul_one_div _ _
  have hsum0 : ∑ j, c j = 0 := sum_residue_eq_zero hz P hdeg
  have hpt2 : ∀ t : ℝ, ∑ j, c j * (1 / ((t : ℂ) - z j)) =
      ∑ j, c j * (1 / ((t : ℂ) - z j) - 1 / ((t : ℂ) - I)) := by
    intro t
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum0, zero_mul, sub_zero]
  have hint : Integrable fun t : ℝ => P.eval (t : ℂ) / ∏ j, ((t : ℂ) - z j) := by
    have h : Integrable fun t : ℝ => ∑ j, c j * (1 / ((t : ℂ) - z j) - 1 / ((t : ℂ) - I)) :=
      integrable_finsetSum _ fun j _ =>
        (integrable_inv_sub_sub_inv_sub_I (him j)).const_mul (c j)
    refine h.congr (ae_of_all _ fun t => ?_)
    simp only
    rw [hpt, hpt2]
  have hlim := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hval : ∀ R : ℝ, ∫ t in (-R)..id R, P.eval (t : ℂ) / ∏ j, ((t : ℂ) - z j) =
      ∑ j, c j * (log ((R : ℂ) - z j) - log (((-R : ℝ) : ℂ) - z j)) := by
    intro R
    simp only [id, hpt]
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      ((continuous_inv_ofReal_sub (him j)).intervalIntegrable _ _).const_mul (c j)]
    refine sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_inv_ofReal_sub (him j)]
  have hlim2 : Tendsto (fun R : ℝ => ∑ j, c j * (log ((R : ℂ) - z j) - log (((-R : ℝ) : ℂ) - z j)))
      atTop (𝓝 (∑ j, c j * (Real.pi * I * if 0 < (z j).im then 1 else -1))) :=
    tendsto_finsetSum _ fun j _ => (tendsto_log_sub_log (him j)).const_mul (c j)
  rw [tendsto_nhds_unique (hlim.congr hval) hlim2]
  have hj : ∀ j, c j * (Real.pi * I * if 0 < (z j).im then 1 else -1) =
      Real.pi * I * (2 * (if 0 < (z j).im then c j else 0) - c j) := by
    intro j
    split_ifs <;> ring
  rw [sum_congr rfl fun j _ => hj j, ← mul_sum, sum_sub_distrib, ← mul_sum, hsum0, ← sum_filter]
  ring

end LF

end DISFact
