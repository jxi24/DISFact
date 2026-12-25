import DISFact.DimReg.LebesgueProofInf

/-!
# P0a.4: admissible integrands have a homogeneous expansion at infinity

Lemma ladder: `NOTES/blockers/B98.md`, "Shorter route", step B2. Every generator is a function of
`a Q + ℓ(v) + m` with `Q = ‖v‖² + u`, `a > 0`, `ℓ` real linear and `m ∈ ℂ` ([P0a.4.51]). At infinity
its real part grows like `n²` ([P0a.4.50]). The Gaussian then decays faster than every power
([P0a.4.52]); a propagator is `(a Q)^{−b} (1 + w)^{−b}` with `w = (ℓ(v) + m) / (a Q) = O(1/n)`, and
the Taylor polynomials of `(1 + w)^{−b}` are finite sums of homogeneous terms ([P0a.4.53]).
-/

namespace DISFact

open Complex MeasureTheory Set Filter Topology DR

namespace DR

variable {r : ℕ}

/-- **[P0a.4.49]** `Q^e`, `Q = ‖v‖² + u`, is homogeneous of degree `2e`. -/
theorem infHom_cpow (e : ℂ) :
    (fun (v : EuclideanSpace ℝ (Fin r)) (u : ℂ) => (((‖v‖ ^ 2 : ℝ) : ℂ) + u) ^ e) ∈
      InfHom r (2 * e) := by
  refine ⟨fun v u hx t ht => ?_, ⟨2 ^ |e.re| * Real.exp (Real.pi * |e.im|), fun v u hx => ?_⟩,
    fun v hv => ?_, ?_⟩
  · have h1 : ((‖t • v‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) ^ 2 * u =
        ((t * t : ℝ) : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]; push_cast; ring
    simp only [h1]
    rw [ofReal_mul_cpow_of_pos (by positivity), ofReal_mul, mul_cpow_ofReal_nonneg ht.le ht.le,
      two_mul, cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
  · have hn := infSize_pos hx
    set n := infSize v u with hn_def
    set Q := ((‖v‖ ^ 2 : ℝ) : ℂ) + u with hQ_def
    have h1 : n ^ 2 / 2 ≤ ‖Q‖ := (infSize_sq_le_re hx).trans (re_le_norm _)
    have h2 : ‖Q‖ ≤ n ^ 2 := by
      rw [hn_def, infSize_sq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have hQ : 0 < ‖Q‖ := lt_of_lt_of_le (by positivity) h1
    have h3 : ‖Q‖ ^ e.re ≤ 2 ^ |e.re| * (n ^ 2) ^ e.re := by
      rcases le_total 0 e.re with he | he
      · calc ‖Q‖ ^ e.re ≤ (n ^ 2) ^ e.re := Real.rpow_le_rpow hQ.le h2 he
          _ ≤ _ := le_mul_of_one_le_left (by positivity)
            (Real.one_le_rpow one_le_two (abs_nonneg _))
      · calc ‖Q‖ ^ e.re ≤ (n ^ 2 / 2) ^ e.re :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1 he
          _ = _ := by
            rw [Real.div_rpow (by positivity) (by norm_num), abs_of_nonpos he,
              Real.rpow_neg (by norm_num)]
            ring
    have h4 : (n ^ 2) ^ e.re = n ^ (2 * e).re := by
      rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn.le]; simp
    have h5 : (Real.exp (arg Q * e.im))⁻¹ ≤ Real.exp (Real.pi * |e.im|) := by
      rw [← Real.exp_neg]
      refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_arg_le_pi Q) (abs_nonneg _)
    rw [norm_cpow_of_ne_zero (norm_pos_iff.1 hQ), div_eq_mul_inv, ← h4]
    calc _ ≤ (2 ^ |e.re| * (n ^ 2) ^ e.re) * Real.exp (Real.pi * |e.im|) :=
          mul_le_mul h3 h5 (by positivity) (by positivity)
      _ = _ := by ring
  · intro u hu
    have hx : (v, u) ∈ infDomain r := mem_infDomain_of_norm_lt (by simpa using hu)
    have : (((‖v‖ ^ 2 : ℝ) : ℂ) + u) ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl
      (lt_of_lt_of_le (by have := infSize_pos hx; positivity) (infSize_sq_le_re hx)))
    exact ((differentiableAt_id.const_add _).cpow_const this).differentiableWithinAt
  · exact Measurable.pow_const (by fun_prop) e

/-- **[P0a.4.49a]** A real linear form in `v` is homogeneous of degree one. -/
theorem infHom_linear (l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) :
    (fun (v : EuclideanSpace ℝ (Fin r)) (_ : ℂ) => ((l v : ℝ) : ℂ)) ∈ InfHom r 1 := by
  refine ⟨fun v u _ t _ => by simp, ⟨‖l‖, fun v u _ => ?_⟩, fun v _ => differentiableOn_const _,
    by fun_prop⟩
  rw [norm_real, one_re, Real.rpow_one]
  exact (l.le_opNorm v).trans (mul_le_mul_of_nonneg_left (norm_le_infSize v u) (norm_nonneg l))

/-- **[P0a.4.49b]** `w = (ℓ(v) + m) / (a Q)` is a finite sum of homogeneous terms. -/
theorem infPoly_ratio (a : ℝ) (l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) (m : ℂ) :
    (fun (v : EuclideanSpace ℝ (Fin r)) (u : ℂ) =>
      (a : ℂ)⁻¹ * (((l v : ℝ) : ℂ) + m) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) ^ (-1 : ℂ)) ∈ InfPoly r := by
  have h := Submodule.smul_mem _ (a : ℂ)⁻¹ (infPoly_mul
    (add_mem (infPoly_of_infHom (infHom_linear l)) (Submodule.smul_mem _ m (infPoly_of_infHom
      infHom_one)))
    (infPoly_of_infHom (infHom_cpow (-1))))
  convert h using 1
  funext v u
  simp [mul_assoc]

/-- **[P0a.4.50] Growth of the base:** `Re(a Q + ℓ(v) + m) ≥ a n² / 4` for large `n`. -/
theorem le_re_base {a : ℝ} (ha : 0 < a) (l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) (m : ℂ)
    {v : EuclideanSpace ℝ (Fin r)} {u : ℂ} (hx : (v, u) ∈ infDomain r) (h1 : 1 ≤ infSize v u)
    (h2 : 4 * (‖l‖ + ‖m‖) / a ≤ infSize v u) :
    a * infSize v u ^ 2 / 4 ≤ ((a : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) + (((l v : ℝ) : ℂ) + m)).re := by
  have hQ := infSize_sq_le_re hx
  have hv := norm_le_infSize v u
  set n := infSize v u
  rw [add_re, re_ofReal_mul, add_re ((l v : ℝ) : ℂ) m, ofReal_re (l v)]
  have hl : -(‖l‖ * n) ≤ l v := by
    have := (abs_le.1 (l.le_opNorm v)).1
    nlinarith [norm_nonneg l]
  have hm := (abs_le.1 (abs_re_le_norm m)).1
  have h3 : ‖l‖ * n + ‖m‖ ≤ (‖l‖ + ‖m‖) * n := by nlinarith [norm_nonneg m]
  rw [div_le_iff₀ ha] at h2
  have h4 : (‖l‖ + ‖m‖) * n ≤ a * n ^ 2 / 4 := by nlinarith
  have h5 : a * (n ^ 2 / 2) ≤ a * (((‖v‖ ^ 2 : ℝ) : ℂ) + u).re := mul_le_mul_of_nonneg_left hQ ha.le
  linarith

/-- **[P0a.4.50a]** The base has positive real part for `‖v‖` large, `‖u‖ < ‖v‖² / 4`. -/
theorem re_base_pos {a : ℝ} (ha : 0 < a) (l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) (m : ℂ)
    {v : EuclideanSpace ℝ (Fin r)} (hv : max 1 (4 * (‖l‖ + ‖m‖) / a) ≤ ‖v‖) {u : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) (‖v‖ ^ 2 / 4)) :
    0 < ((a : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) + (((l v : ℝ) : ℂ) + m)).re := by
  have hx : (v, u) ∈ infDomain r := mem_infDomain_of_norm_lt (by simpa using hu)
  have hn := hv.trans (norm_le_infSize v u)
  have := infSize_pos hx
  exact lt_of_lt_of_le (by positivity)
    (le_re_base ha l m hx ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn))

/-- **[P0a.4.51]** `‖c (v + p) + q‖² + (c ρ)² + μ = a Q + ℓ(v) + m` with `a = c²`,
`ℓ(v) = 2c ⟨c p + q, v⟩`, `m = ‖c p + q‖² + μ`, `u = ρ²`. -/
theorem base_eq (c : ℝ) (p q v : EuclideanSpace ℝ (Fin r)) (ρ : ℝ) (μ : ℂ) :
    ((‖c • (v + p) + q‖ ^ 2 + (c * ρ) ^ 2 : ℝ) : ℂ) + μ =
      ((c ^ 2 : ℝ) : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) + (ρ : ℂ) ^ 2) +
        ((((2 * c) • innerSL ℝ (c • p + q)) v : ℝ) + (((‖c • p + q‖ ^ 2 : ℝ) : ℂ) + μ)) := by
  have h : ‖c • (v + p) + q‖ ^ 2 =
      c ^ 2 * ‖v‖ ^ 2 + ((2 * c) • innerSL ℝ (c • p + q)) v + ‖c • p + q‖ ^ 2 := by
    rw [smul_add, add_assoc, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_comm]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [h]; push_cast; ring

/-- **[P0a.4.52] The translated, rescaled Gaussian is in the class** (no terms). -/
theorem infRegular_gaussian {c : ℝ} (hc : 0 < c) (p : EuclideanSpace ℝ (Fin r)) :
    InfRegular r (translate (rescale (gaussian r) c) p) := by
  set a : ℝ := c ^ 2
  have ha : 0 < a := by positivity
  set l := (2 * c) • innerSL ℝ (c • p + 0)
  set m : ℂ := ((‖c • p + 0‖ ^ 2 : ℝ) : ℂ) + 0
  refine ⟨fun v u => Complex.exp (-((a : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) + (((l v : ℝ) : ℂ) + m))),
    fun v ρ _ => ?_, ⟨0, fun v _ => by fun_prop⟩, fun N => ?_⟩
  · have h := base_eq c p 0 v ρ 0
    simp only [translate, rescale, gaussian]
    rw [← h]; push_cast; simp
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((isLittleO_exp_neg_mul_rpow_atTop (show 0 < a / 4 by positivity) (-N)).bound one_pos)
  refine ⟨0, zero_mem _, max R (max 1 (4 * (‖l‖ + ‖m‖) / a)), 1,
    (le_max_left _ _).trans (le_max_right _ _), zero_le_one, fun v u hx hn => ?_⟩
  have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have h2 := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have h3 := le_re_base ha l m hx h1 h2
  have h4 := hR _ ((le_max_left _ _).trans hn)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg (infSize_pos hx).le _)] at h4
  simp only [Pi.zero_apply, sub_zero, Complex.norm_exp, neg_re]
  refine (Real.exp_le_exp.2 ?_).trans h4
  have : infSize v u ≤ infSize v u ^ 2 := by nlinarith
  nlinarith

/-- **[P0a.4.53] Taylor expansion of `(1 + w)^{−b}`** to order `K`, for small `w`. -/
theorem exists_taylor_one_add_cpow (b : ℂ) (K : ℕ) : ∃ (P : ℕ → ℂ) (C ε : ℝ), 0 < C ∧ 0 < ε ∧
    ∀ w : ℂ, ‖w‖ < ε → ‖(1 + w) ^ (-b) - ∑ k ∈ Finset.range K, P k * w ^ k‖ ≤ C * ‖w‖ ^ K := by
  have han : AnalyticAt ℂ (fun u : ℂ => (1 + u) ^ (-b)) 0 :=
    (analyticAt_const.add analyticAt_id).cpow analyticAt_const (by simp)
  obtain ⟨P, hP⟩ := han
  obtain ⟨C, hC, hO⟩ := (hP.isBigO_sub_partialSum_pow K).exists_pos
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hO.bound
  refine ⟨P.coeff, C, ε, hC, hε, fun w hw => ?_⟩
  have h := hε' (y := w) (by simpa using hw)
  simp only [zero_add, norm_pow, norm_norm] at h
  convert h using 3
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, mul_comm]

/-- **[P0a.4.53a] Splitting of the power:** `(a Q (1 + w))^{−b} = a^{−b} Q^{−b} (1 + w)^{−b}` for
`a > 0`, `Re Q > 0`, `‖w‖ < 1`. -/
theorem base_cpow_split {a : ℝ} (ha : 0 < a) {Q w : ℂ} (hQ : 0 < Q.re) (hw : ‖w‖ < 1) (e : ℂ) :
    ((a : ℂ) * (Q * (1 + w))) ^ e = (a : ℂ) ^ e * (Q ^ e * (1 + w) ^ e) := by
  have h1 : 0 < (1 + w).re := by
    have := (abs_le.1 (abs_re_le_norm w)).1
    rw [add_re, one_re]; linarith
  have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hQ))
  have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  rw [ofReal_mul_cpow_of_pos ha, mul_cpow ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩]

/-- **[P0a.4.54] One propagator factor is in the class**, any complex mass and power. -/
theorem infRegular_propagatorC_factor (q : EuclideanSpace ℝ (Fin r)) (μ b : ℂ) {c : ℝ} (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin r)) :
    InfRegular r (fun v ρ => propagatorIntegrandC r q μ b (c • (v + p)) (c * ρ)) := by
  set a : ℝ := c ^ 2
  have ha : 0 < a := by positivity
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  set l := (2 * c) • innerSL ℝ (c • p + q)
  set m : ℂ := ((‖c • p + q‖ ^ 2 : ℝ) : ℂ) + μ
  refine ⟨fun v u => ((a : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) + (((l v : ℝ) : ℂ) + m)) ^ (-b),
    fun v ρ _ => ?_, ⟨max 1 (4 * (‖l‖ + ‖m‖) / a), fun v hv u hu => ?_⟩, fun N => ?_⟩
  · simp only [propagatorIntegrandC]
    rw [base_eq c p q v ρ μ]
  · have h := mem_slitPlane_iff.2 (Or.inl (re_base_pos ha l m hv hu))
    have hd : DifferentiableAt ℂ (fun u : ℂ =>
        (a : ℂ) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) + (((l v : ℝ) : ℂ) + m)) u := by fun_prop
    exact (hd.cpow_const h).differentiableWithinAt
  set K := ⌈N - 2 * b.re⌉₊
  obtain ⟨P, C₀, ε, hC₀, hε, hT⟩ := exists_taylor_one_add_cpow b K
  set w : EuclideanSpace ℝ (Fin r) → ℂ → ℂ := fun v u =>
    (a : ℂ)⁻¹ * (((l v : ℝ) : ℂ) + m) * (((‖v‖ ^ 2 : ℝ) : ℂ) + u) ^ (-1 : ℂ) with hw_def
  have hw : w ∈ InfPoly r := infPoly_ratio a l m
  obtain ⟨-, ⟨C₁, hC₁⟩, -, -⟩ := infHom_cpow (r := r) (-b)
  set W : ℝ := 2 * a⁻¹ * (‖l‖ + ‖m‖)
  have hW : 0 ≤ W := by positivity
  refine ⟨(a : ℂ) ^ (-b) • ((fun v u => (((‖v‖ ^ 2 : ℝ) : ℂ) + u) ^ (-b)) *
      ∑ k ∈ Finset.range K, P k • w ^ k),
    Submodule.smul_mem _ _ (infPoly_mul (infPoly_of_infHom (infHom_cpow (-b)))
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (infPoly_pow hw k))),
    max 1 (W / min ε 1 + 1), ‖(a : ℂ) ^ (-b)‖ * (|C₁| * (C₀ * W ^ K)), le_max_left _ _,
    by positivity, fun v u hx hn => ?_⟩
  have h1 : 1 ≤ infSize v u := (le_max_left _ _).trans hn
  have h2 : W / min ε 1 < infSize v u := by linarith [(le_max_right _ _).trans hn]
  have hQre := infSize_sq_le_re hx
  have hvn := norm_le_infSize v u
  have hQb := hC₁ v u hx
  set n := infSize v u
  have hn0 : 0 < n := by linarith
  have hQpos : 0 < (((‖v‖ ^ 2 : ℝ) : ℂ) + u).re := lt_of_lt_of_le (by positivity) hQre
  set Q := ((‖v‖ ^ 2 : ℝ) : ℂ) + u with hQ_def
  have hQ0 : Q ≠ 0 := fun h => by rw [h] at hQpos; simp at hQpos
  have hwv : w v u = (a : ℂ)⁻¹ * (((l v : ℝ) : ℂ) + m) * Q⁻¹ := by
    simp only [hw_def, ← hQ_def, cpow_neg_one]
  have hwn : ‖w v u‖ ≤ W / n := by
    have e1 : ‖((l v : ℝ) : ℂ) + m‖ ≤ (‖l‖ + ‖m‖) * n := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_real]
      have := l.le_opNorm v
      nlinarith [norm_nonneg l, norm_nonneg m]
    have e2 : ‖Q‖⁻¹ ≤ (n ^ 2 / 2)⁻¹ :=
      inv_anti₀ (by positivity) (hQre.trans (re_le_norm Q))
    rw [hwv, norm_mul, norm_mul, norm_inv, norm_inv, norm_real, Real.norm_of_nonneg ha.le]
    calc _ ≤ a⁻¹ * ((‖l‖ + ‖m‖) * n) * (n ^ 2 / 2)⁻¹ := by gcongr
      _ = _ := by simp only [W]; field_simp
  have hwε : ‖w v u‖ < min ε 1 := by
    refine hwn.trans_lt ?_
    have : 0 < min ε 1 := lt_min hε one_pos
    rw [div_lt_iff₀ this] at h2
    rw [div_lt_iff₀ hn0]; linarith
  have hbase : (a : ℂ) * Q + (((l v : ℝ) : ℂ) + m) = (a : ℂ) * (Q * (1 + w v u)) := by
    rw [hwv]; field_simp
  have hS : ((a : ℂ) ^ (-b) • ((fun (v : EuclideanSpace ℝ (Fin r)) (u : ℂ) =>
      (((‖v‖ ^ 2 : ℝ) : ℂ) + u) ^ (-b)) * ∑ k ∈ Finset.range K, P k • w ^ k)) v u =
      (a : ℂ) ^ (-b) * (Q ^ (-b) * ∑ k ∈ Finset.range K, P k * w v u ^ k) := by
    simp only [Pi.smul_apply, Pi.mul_apply, Finset.sum_apply, Pi.pow_apply, smul_eq_mul,
      hQ_def]
  have hpow : n ^ (2 * -b).re * (W / n) ^ K ≤ W ^ K * n ^ (-N) := by
    rw [div_pow, ← Real.rpow_natCast n K, div_eq_mul_inv, ← Real.rpow_neg hn0.le, mul_left_comm,
      ← Real.rpow_add hn0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 ?_) (by positivity)
    have := Nat.le_ceil (N - 2 * b.re)
    have e : (2 * -b).re = -(2 * b.re) := by simp
    rw [e]; linarith
  rw [hS]
  simp only [← hQ_def]
  rw [hbase, base_cpow_split ha hQpos (hwε.trans_le (min_le_right _ _)), ← mul_sub, ← mul_sub,
    norm_mul, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc _ ≤ (|C₁| * n ^ (2 * -b).re) * (C₀ * (W / n) ^ K) := by
        refine mul_le_mul (hQb.trans (by gcongr; exact le_abs_self C₁))
          ((hT _ (hwε.trans_le (min_le_left _ _))).trans (by gcongr)) (norm_nonneg _)
          (by positivity)
    _ = |C₁| * C₀ * (n ^ (2 * -b).re * (W / n) ^ K) := by ring
    _ ≤ |C₁| * C₀ * (W ^ K * n ^ (-N)) := by gcongr
    _ = _ := by ring

/-- **[P0a.4.54a] Complex-mass propagator products are in the class.** -/
theorem infRegular_propagatorProductC (l : List (EuclideanSpace ℝ (Fin r) × ℂ × ℂ)) {c : ℝ}
    (hc : 0 < c) (p : EuclideanSpace ℝ (Fin r)) :
    InfRegular r (translate (rescale (propagatorProductC r l) c) p) :=
  infRegular_list_prod (fun (t : EuclideanSpace ℝ (Fin r) × ℂ × ℂ) v ρ =>
    propagatorIntegrandC r t.1 t.2.1 t.2.2 (c • (v + p)) (c * ρ)) l
    fun t _ => infRegular_propagatorC_factor t.1 t.2.1 t.2.2 hc p

/-- **[P0a.4.54b]** The generators are in the class. -/
theorem infRegular_of_mem_wilsonGen {f : DRIntegrand r} (hf : f ∈ wilsonGen r) :
    InfRegular r f := by
  obtain ⟨c, p, hc, hg⟩ := hf
  rcases hg with rfl | ⟨l, ⟨-, rfl⟩ | ⟨l', -, rfl⟩⟩
  · exact infRegular_gaussian hc p
  · rw [← propagatorProductC_ofReal_sq]
    exact infRegular_propagatorProductC _ hc p
  · exact infRegular_propagatorProductC l' hc p

/-- **[P0a.4.55] Admissible integrands have a homogeneous expansion at infinity.** -/
theorem infRegular_of_mem_admissible {f : DRIntegrand r} (hf : f ∈ radialDimReg.admissible r) :
    InfRegular r f := by
  rw [radialDimReg_admissible_eq] at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact infRegular_of_mem_wilsonGen hg
  | zero => exact infRegular_zero
  | add g h _ _ hg hh => simpa using hg.add_smul hh 1
  | smul a g _ hg => simpa using hg.add_smul infRegular_zero a

end DR

end DISFact
