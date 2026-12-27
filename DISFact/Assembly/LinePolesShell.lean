import DISFact.Assembly.LinePoles

/-!
# The shell average of a residue sum (B62 V9.2 c, V9.3 b, abstract part)

No Feynman graphs. A family `G v η`, `v ∈ ℝ²`, of residue sums [R.15a.3.p2.v93b] with fixed
slopes `a`, constants `b v` and numerators `N v` continuous in `v`, is averaged over the circle `|v|² = tt`. If the
poles are apart on the circle, the limit `η → 0⁺` goes under the average. `σ = ±1` is the side of the cut, so the
lemmas serve the left and the right vertex, quark and antiquark.
-/

open MeasureTheory Filter Polynomial Finset Complex
open scoped Topology

namespace DISFact

namespace LF

/-! ### Continuity in the parameters -/

/-- **[R.15a.3.p2.v100a]** A polynomial of degree at most two from its values at `0, 1, −1`. -/
theorem eval_of_natDegree_le_two {p : ℂ[X]} (hp : p.natDegree ≤ 2) (z : ℂ) :
    p.eval z = p.eval 0 + (p.eval 1 - p.eval (-1)) / 2 * z +
      ((p.eval 1 + p.eval (-1)) / 2 - p.eval 0) * z ^ 2 := by
  have h : ∀ w, p.eval w = p.coeff 0 + p.coeff 1 * w + p.coeff 2 * w ^ 2 := fun w => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp [Finset.sum_range_succ]
  rw [h z, h 0, h 1, h (-1)]
  ring

/-- **[R.15a.3.p2.v100b] The value form of a family:** `G v η` is the residue sum [R.15a.3.p2.v93b] of a
numerator of degree at most two, continuous in `v`, for `η > 0`, where no slope vanishes and no two poles meet. -/
def LineForm {Ω : Type*} [TopologicalSpace Ω] (σ : ℝ) (G : Ω → ℝ → ℂ) (a : Fin 3 → ℝ)
    (b : Ω → Fin 3 → ℝ) (N : Ω → ℂ[X]) : Prop :=
  (∀ v, (N v).natDegree ≤ 2) ∧ (∀ y : ℝ, Continuous fun v => (N v).eval (y : ℂ)) ∧
    ((∀ j, a j ≠ 0) → ∀ v, (∀ i j, i ≠ j → a i * b v j ≠ a j * b v i) →
      ∀ η, 0 < η → G v η = lineSum σ a (b v) (N v) η)

/-- **[R.15a.3.p2.v100c]** The residue sum is jointly continuous in the parameters and in `η`. -/
theorem continuous_lineSum {Ω : Type*} [TopologicalSpace Ω] {σ : ℝ} {a : Fin 3 → ℝ}
    {b : Ω → Fin 3 → ℝ} {N : Ω → ℂ[X]} (ha : ∀ j, a j ≠ 0) (hb : Continuous b)
    (hd : ∀ v, (N v).natDegree ≤ 2) (hN : ∀ y : ℝ, Continuous fun v => (N v).eval (y : ℂ))
    (hab : ∀ v i j, i ≠ j → a i * b v j ≠ a j * b v i) :
    Continuous fun p : Ω × ℝ => lineSum σ a (b p.1) (N p.1) p.2 := by
  have hz : ∀ j, Continuous fun p : Ω × ℝ => linePole σ (a j) (b p.1 j) p.2 := fun j => by
    have h1 : Continuous fun p : Ω × ℝ => b p.1 j := (continuous_apply j).comp (hb.comp continuous_fst)
    unfold linePole
    fun_prop
  have h0 : Continuous fun v => (N v).eval 0 := by simpa using hN 0
  have h1 : Continuous fun v => (N v).eval 1 := by simpa using hN 1
  have h2 : Continuous fun v => (N v).eval (-1) := by simpa using hN (-1)
  unfold lineSum residue
  refine continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_))
  refine Continuous.div ?_ (continuous_finsetProd _ fun i _ => (hz j).sub (hz i)) fun p => ?_
  · simp only [eval_of_natDegree_le_two (hd _) (linePole _ _ _ _)]
    have := hz j
    have k0 := h0.comp (continuous_fst (X := Ω) (Y := ℝ))
    have k1 := h1.comp (continuous_fst (X := Ω) (Y := ℝ))
    have k2 := h2.comp (continuous_fst (X := Ω) (Y := ℝ))
    simp only [Function.comp_def] at k0 k1 k2
    fun_prop
  · exact Finset.prod_ne_zero_iff.mpr fun i hi =>
      sub_ne_zero.mpr ((linePole_injective ha (hab p.1) p.2).ne (Finset.ne_of_mem_erase hi).symm)

/-- **[R.15a.3.p2.v100n]** `1/t → 0` in `ℂ`. -/
theorem tendsto_ofReal_inv_atTop : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp tendsto_inv_atTop_zero).congr
    fun t => by simp

attribute [local irreducible] lineSum

/-! ### The circle -/

/-- **[R.15a.3.p2.v100d]** The point of the circle `|v|² = tt` at the angle `φ` ([GE.E30c] at `σ = 0`). -/
noncomputable def circlePt (tt φ : ℝ) : (EuclideanSpace ℝ (Fin 2)) := Real.sqrt (tt * (1 - 0)) • !₂[Real.cos φ, Real.sin φ]

/-- **[R.15a.3.p2.v100d]** Continuity in the angle. -/
theorem continuous_circlePt (tt : ℝ) : Continuous (circlePt tt) := by
  unfold circlePt
  have h : Continuous fun φ : ℝ => (![Real.cos φ, Real.sin φ] : Fin 2 → ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [Real.continuous_cos, Real.continuous_sin]
  have h2 : Continuous fun φ : ℝ => (!₂[Real.cos φ, Real.sin φ] : (EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp h
  fun_prop

/-- **[R.15a.3.p2.v100d]** The circle has radius `√tt`. -/
theorem norm_circlePt {tt : ℝ} (h : 0 ≤ tt) (φ : ℝ) : ‖circlePt tt φ‖ ^ 2 = tt := by
  rw [circlePt, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith),
    EuclideanSpace.norm_sq_eq]
  simp

/-- **[R.15a.3.p2.v100e] The shell value:** the circle average of the residue sum at `η = 0`. -/
noncomputable def shellSum (σ : ℝ) (a : Fin 3 → ℝ) (b : (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ) (N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]) (tt : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
    lineSum σ a (b (circlePt tt φ)) (N (circlePt tt φ)) 0

/-- **[R.15a.3.p2.v100f]** On a circle with poles apart, the residue sum is jointly continuous in `η` and the angle. -/
theorem continuous_circle_lineSum {σ : ℝ} {a : Fin 3 → ℝ} {b : (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ} {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]}
    (hd : ∀ v, (N v).natDegree ≤ 2) (hN : ∀ y : ℝ, Continuous fun v => (N v).eval (y : ℂ))
    (ha : ∀ j, a j ≠ 0) (hb : Continuous b) {tt : ℝ} (htt : 0 ≤ tt)
    (hab : ∀ v : (EuclideanSpace ℝ (Fin 2)), ‖v‖ ^ 2 = tt → ∀ i j, i ≠ j → a i * b v j ≠ a j * b v i) :
    Continuous (Function.uncurry fun (η φ : ℝ) =>
      lineSum σ a (b (circlePt tt φ)) (N (circlePt tt φ)) η) := by
  have hc := continuous_circlePt tt
  have hN' : ∀ y : ℝ, Continuous fun φ => (N (circlePt tt φ)).eval (y : ℂ) := fun y => (hN y).comp hc
  have hb' : Continuous fun φ => b (circlePt tt φ) := hb.comp hc
  have hab' : ∀ φ i j, i ≠ j → a i * b (circlePt tt φ) j ≠ a j * b (circlePt tt φ) i :=
    fun φ => hab (circlePt tt φ) (norm_circlePt htt φ)
  have hd' : ∀ φ, (N (circlePt tt φ)).natDegree ≤ 2 := fun φ => hd (circlePt tt φ)
  clear hab hd hN hb hc
  revert hb' hN' hab' hd'
  generalize hB : (fun φ => b (circlePt tt φ)) = b'
  generalize hM : (fun φ => N (circlePt tt φ)) = N'
  intro hN' hb' hab' hd'
  have hB' : ∀ φ, b (circlePt tt φ) = b' φ := fun φ => congrFun hB φ
  have hM' : ∀ φ, N (circlePt tt φ) = N' φ := fun φ => congrFun hM φ
  simp only [hB', hM'] at *
  have hC := (continuous_lineSum (σ := σ) (a := a) (b := b') (N := N') ha hb' hd' hN' hab').comp
    (continuous_swap (X := ℝ) (Y := ℝ))
  simpa only [Function.comp_def, Function.uncurry_def, Prod.fst_swap, Prod.snd_swap] using hC

/-- **[R.15a.3.p2.v100f] `η → 0⁺` under the circle average**, at fixed `tt` with poles apart on the circle. -/
theorem tendsto_circle_average {σ : ℝ} {G : (EuclideanSpace ℝ (Fin 2)) → ℝ → ℂ} {a : Fin 3 → ℝ} {b : (EuclideanSpace ℝ (Fin 2)) → Fin 3 → ℝ}
    {N : (EuclideanSpace ℝ (Fin 2)) → ℂ[X]} (h : LineForm σ G a b N) (ha : ∀ j, a j ≠ 0) (hb : Continuous b) {tt : ℝ}
    (htt : 0 ≤ tt) (hab : ∀ v : (EuclideanSpace ℝ (Fin 2)), ‖v‖ ^ 2 = tt → ∀ i j, i ≠ j → a i * b v j ≠ a j * b v i) :
    Tendsto (fun η : ℝ => (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), G (circlePt tt φ) η)
      (𝓝[>] 0) (𝓝 (shellSum σ a b N tt)) := by
  have hab' := fun φ => hab (circlePt tt φ) (norm_circlePt htt φ)
  have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (continuous_circle_lineSum (σ := σ) h.1 h.2.1 ha hb htt hab) 0 (2 * Real.pi)
  refine (((hI.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have e : ∀ φ, G (circlePt tt φ) η = lineSum σ a (b (circlePt tt φ)) (N (circlePt tt φ)) η :=
    fun φ => h.2.2 ha (circlePt tt φ) (hab' φ) η hη
  simp only [e]

/-! ### Poles apart on large circles -/

/-- **[R.15a.3.p2.v100g] The denominators of a loop on the circle:** `b_j(v) = B_j + ⟪w_j, v⟫ − c_j |v|²`. -/
noncomputable def circleB (B c : Fin 3 → ℝ) (w : Fin 3 → (EuclideanSpace ℝ (Fin 2))) (v : (EuclideanSpace ℝ (Fin 2))) (j : Fin 3) : ℝ :=
  B j + inner ℝ (w j) v - c j * ‖v‖ ^ 2

/-- **[R.15a.3.p2.v100g]** Continuity. -/
theorem continuous_circleB (B c : Fin 3 → ℝ) (w : Fin 3 → (EuclideanSpace ℝ (Fin 2))) : Continuous (circleB B c w) := by
  refine continuous_pi fun j => ?_
  unfold circleB
  fun_prop

/-- **[R.15a.3.p2.v100h]** For each pair of lines the leading coefficient of `a_i b_j − a_j b_i` is not `0`, or it is a
nonzero constant (two lines with the same slope whose poles differ by a constant). -/
def PolesApart (a B c : Fin 3 → ℝ) (w : Fin 3 → (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ i j, i ≠ j → a i * c j ≠ a j * c i ∨
    (a i * c j = a j * c i ∧ a i • w j = a j • w i ∧ a i * B j ≠ a j * B i)

/-- **[R.15a.3.p2.v100h] V9.2 b, abstract:** then the poles are distinct on every large circle. -/
theorem PolesApart.eventually {a B c : Fin 3 → ℝ} {w : Fin 3 → (EuclideanSpace ℝ (Fin 2))} (h : PolesApart a B c w) :
    ∀ᶠ tt : ℝ in atTop, ∀ v : (EuclideanSpace ℝ (Fin 2)), ‖v‖ ^ 2 = tt → ∀ i j, i ≠ j →
      a i * circleB B c w v j ≠ a j * circleB B c w v i := by
  have key : ∀ i j, ∀ᶠ tt : ℝ in atTop, i ≠ j → ∀ v : (EuclideanSpace ℝ (Fin 2)), ‖v‖ ^ 2 = tt →
      a i * circleB B c w v j ≠ a j * circleB B c w v i := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    have e : ∀ v : (EuclideanSpace ℝ (Fin 2)), a i * circleB B c w v j - a j * circleB B c w v i =
        (a j * c i - a i * c j) * ‖v‖ ^ 2 + inner ℝ (a i • w j - a j • w i) v +
          (a i * B j - a j * B i) := fun v => by
      simp only [circleB, inner_sub_left, real_inner_smul_left]; ring
    rcases h i j hij with h1 | ⟨h1, h2, h3⟩
    · filter_upwards [eventually_one_le_abs_quadratic (E := (EuclideanSpace ℝ (Fin 2))) (c := a i * B j - a j * B i)
        (w := a i • w j - a j • w i) (sub_ne_zero.mpr h1.symm)] with tt ht _ v hv he
      have := ht v hv
      rw [← e v, he, sub_self, abs_zero] at this
      linarith
    · refine Eventually.of_forall fun tt _ v _ he => h3 ?_
      have := e v
      rw [he, h1, h2] at this
      simp only [sub_self, zero_mul, inner_zero_left, zero_add] at this
      linarith
  have := (eventually_all.mpr fun i => eventually_all.mpr fun j => key i j)
  filter_upwards [this] with tt ht v hv i j hij
  exact ht i j hij v hv

/-! ### The coefficient `A₀` for a linear numerator free of `v` (V9.3 b) -/

/-- **[R.15a.3.p2.v100i]** On large circles the poles at `η = 0` scale with `tt`, uniformly in the angle. -/
theorem tendsto_linePole_circle (σ : ℝ) (a B c : Fin 3 → ℝ) (w : Fin 3 → (EuclideanSpace ℝ (Fin 2))) (j : Fin 3) :
    Tendsto (fun p : ℝ × ℝ => linePole σ (a j) (circleB B c w (circlePt p.1 p.2) j) 0 / p.1)
      (atTop ×ˢ ⊤) (𝓝 (linePole σ (a j) (-c j) 0)) := by
  have hq : Tendsto (fun p : ℝ × ℝ => circleB B c w (circlePt p.1 p.2) j / p.1) (atTop ×ˢ ⊤)
      (𝓝 (-c j)) := by
    have h1 : Tendsto (fun t : ℝ => |B j| / t + ‖w j‖ * (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := |B j|)).div_atTop tendsto_id
      have h2 := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul ‖w j‖
      simpa using this.add h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (h1.comp (tendsto_fst (f := atTop) (g := (⊤ : Filter ℝ))))
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (⊤ : Filter ℝ)] with p hp
    have hn := norm_circlePt hp.le p.2
    have hs : ‖circlePt p.1 p.2‖ = Real.sqrt p.1 := by
      rw [← hn, Real.sqrt_sq (norm_nonneg _), hn]
    have hsp := Real.sqrt_pos.mpr hp
    have e : circleB B c w (circlePt p.1 p.2) j / p.1 - -c j =
        B j / p.1 + inner ℝ (w j) (circlePt p.1 p.2) / p.1 := by
      rw [circleB, hn]; field_simp; ring
    have hi : |inner ℝ (w j) (circlePt p.1 p.2)| / p.1 ≤ ‖w j‖ * (Real.sqrt p.1)⁻¹ := by
      rw [div_le_iff₀ hp, mul_assoc]
      have : (Real.sqrt p.1)⁻¹ * p.1 = Real.sqrt p.1 := by
        nth_rewrite 2 [← Real.mul_self_sqrt hp.le]
        field_simp
      rw [this, ← hs]
      exact abs_real_inner_le_norm _ _
    rw [e, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos hp]
    exact add_le_add le_rfl hi
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp hq).neg.div_const (a j : ℂ)
  refine (h2.congr fun p => ?_).trans (le_of_eq ?_)
  · simp only [Function.comp, linePole]
    push_cast
    ring
  · simp [linePole]

/-- **[R.15a.3.p2.v100j]** Uniform convergence on the circle passes to the average. -/
theorem tendsto_average_of_uniform {F : ℝ → ℝ → ℂ} {A : ℂ}
    (hF : Tendsto (fun p : ℝ × ℝ => F p.1 p.2) (atTop ×ˢ ⊤) (𝓝 A))
    (hc : ∀ᶠ tt in atTop, Continuous (F tt)) :
    Tendsto (fun tt => (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), F tt φ) atTop (𝓝 A) := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hb : ∀ᶠ tt in atTop, ∀ φ, ‖F tt φ‖ ≤ ‖A‖ + 1 := by
    have := (hF.norm.eventually_le_const (lt_add_one ‖A‖))
    exact mem_prod_top.mp this
  have h : Tendsto (fun tt => ∫ φ in (0 : ℝ)..(2 * Real.pi), F tt φ) atTop
      (𝓝 (∫ _ in (0 : ℝ)..(2 * Real.pi), A)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖A‖ + 1) ?_ ?_
      intervalIntegrable_const (ae_of_all _ fun φ _ => ?_)
    · exact hc.mono fun tt h => h.aestronglyMeasurable
    · exact hb.mono fun tt h => ae_of_all _ fun φ _ => h φ
    · exact hF.comp (tendsto_id.prodMk tendsto_top)
  have h2 := h.const_mul (2 * Real.pi : ℂ)⁻¹
  rw [intervalIntegral.integral_const] at h2
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [sub_zero, Complex.real_smul]
  push_cast
  field_simp

/-- **[R.15a.3.p2.v100k]** A constant factor of the numerator. -/
theorem lineSum_C_mul (σ : ℝ) (a b : Fin 3 → ℝ) (k : ℂ) (N : ℂ[X]) (η : ℝ) :
    lineSum σ a b (C k * N) η = k * lineSum σ a b N η := by
  simp only [lineSum, residue, eval_mul, eval_C, mul_div_assoc, ← Finset.mul_sum]
  ring

/-- **[R.15a.3.p2.v100l]** `t` times the residue sum of a linear numerator, in the scaled poles. -/
theorem mul_lineSum_linear (σ : ℝ) (a b : Fin 3 → ℝ) (n₀ n₁ : ℂ) {t : ℝ} (ht : t ≠ 0) :
    (t : ℂ) * lineSum σ a b (C n₁ * X + C n₀) 0 =
      (∏ j, (a j : ℂ))⁻¹ * (2 * Real.pi * I * ∑ j ∈ univ.filter (fun j => σ * a j < 0),
        (n₁ * (linePole σ (a j) (b j) 0 / t) + n₀ / t) /
          ∏ k ∈ univ.erase j, (linePole σ (a j) (b j) 0 / t - linePole σ (a k) (b k) 0 / t)) := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  unfold lineSum residue
  rw [mul_left_comm, mul_left_comm (t : ℂ), Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∏ k ∈ univ.erase j, (linePole σ (a j) (b j) 0 / t - linePole σ (a k) (b k) 0 / t) =
      (∏ k ∈ univ.erase j, (linePole σ (a j) (b j) 0 - linePole σ (a k) (b k) 0)) / (t : ℂ) ^ 2 := by
    simp_rw [← sub_div]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [h]
  generalize ∏ k ∈ univ.erase j, (linePole σ (a j) (b j) 0 - linePole σ (a k) (b k) 0) = P
  simp only [eval_add, eval_mul, eval_C, eval_X]
  by_cases hP : P = 0
  · simp [hP]
  field_simp

/-- **[R.15a.3.p2.v100m] `A₀` of a linear numerator free of `v`:** if the ratios `c_j/a_j` are pairwise distinct, the
shell value is `A₀/tt` up to a smaller term, `A₀` the residue sum at the scaled poles. -/
theorem tendsto_mul_shellSum_linear {σ : ℝ} {a c : Fin 3 → ℝ} (B : Fin 3 → ℝ) (w : Fin 3 → (EuclideanSpace ℝ (Fin 2)))
    (n₀ n₁ : ℂ) (ha : ∀ j, a j ≠ 0) (hc : ∀ i j, i ≠ j → a i * c j ≠ a j * c i) :
    Tendsto (fun tt : ℝ => (tt : ℂ) * shellSum σ a (circleB B c w) (fun _ => C n₁ * X + C n₀) tt) atTop
      (𝓝 (lineSum σ a (fun j => -c j) (C n₁ * X) 0)) := by
  have hd : (C n₁ * X + C n₀ : ℂ[X]).natDegree ≤ 2 := natDegree_linear_le.trans (by norm_num)
  have hinj := linePole_injective (σ := σ) ha (b := fun j => -c j)
    (fun i j hij h => hc i j hij (by linarith)) 0
  have hF : Tendsto (fun p : ℝ × ℝ => (p.1 : ℂ) *
      lineSum σ a (circleB B c w (circlePt p.1 p.2)) (C n₁ * X + C n₀) 0) (atTop ×ˢ ⊤)
      (𝓝 (lineSum σ a (fun j => -c j) (C n₁ * X) 0)) := by
    have hz := tendsto_linePole_circle σ a B c w
    have h0 : Tendsto (fun p : ℝ × ℝ => n₀ / (p.1 : ℂ)) (atTop ×ˢ (⊤ : Filter ℝ)) (𝓝 0) := by
      have h1 := (tendsto_ofReal_inv_atTop.const_mul n₀).comp (tendsto_fst (g := (⊤ : Filter ℝ)))
      rw [mul_zero] at h1
      exact h1.congr fun p => (div_eq_mul_inv _ _).symm
    have hlim : Tendsto (fun p : ℝ × ℝ => (∏ j, (a j : ℂ))⁻¹ * (2 * Real.pi * I *
        ∑ j ∈ univ.filter (fun j => σ * a j < 0),
          (n₁ * (linePole σ (a j) (circleB B c w (circlePt p.1 p.2) j) 0 / p.1) + n₀ / p.1) /
            ∏ k ∈ univ.erase j, (linePole σ (a j) (circleB B c w (circlePt p.1 p.2) j) 0 / p.1 -
              linePole σ (a k) (circleB B c w (circlePt p.1 p.2) k) 0 / p.1))) (atTop ×ˢ ⊤)
        (𝓝 ((∏ j, (a j : ℂ))⁻¹ * (2 * Real.pi * I * ∑ j ∈ univ.filter (fun j => σ * a j < 0),
          (n₁ * linePole σ (a j) (-c j) 0 + 0) /
            ∏ k ∈ univ.erase j, (linePole σ (a j) (-c j) 0 - linePole σ (a k) (-c k) 0)))) := by
      refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_)).const_mul _
      refine (((hz j).const_mul n₁).add h0).div (tendsto_finsetProd _ fun k _ => (hz j).sub (hz k))
        (Finset.prod_ne_zero_iff.mpr fun k hk => ?_)
      exact sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hk).symm)
    have e : lineSum σ a (fun j => -c j) (C n₁ * X) 0 = (∏ j, (a j : ℂ))⁻¹ * (2 * Real.pi * I *
        ∑ j ∈ univ.filter (fun j => σ * a j < 0), (n₁ * linePole σ (a j) (-c j) 0) /
            ∏ k ∈ univ.erase j, (linePole σ (a j) (-c j) 0 - linePole σ (a k) (-c k) 0)) := by
      unfold lineSum residue
      simp only [eval_mul, eval_C, eval_X]
    rw [e]
    simp only [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (⊤ : Filter ℝ)] with p hp
    exact (mul_lineSum_linear σ a _ n₀ n₁ hp.ne').symm
  have hcont : ∀ᶠ tt : ℝ in atTop, Continuous fun φ => (tt : ℂ) *
      lineSum σ a (circleB B c w (circlePt tt φ)) (C n₁ * X + C n₀) 0 := by
    filter_upwards [PolesApart.eventually (B := B) (w := w) fun i j hij => Or.inl (hc i j hij),
      eventually_ge_atTop 0] with tt h1 h2
    have hC := continuous_circle_lineSum (σ := σ) (N := fun _ => C n₁ * X + C n₀) (fun _ => hd)
      (fun _ => continuous_const) ha (continuous_circleB B c w) h2 h1
    have hs : Continuous fun φ : ℝ => ((0 : ℝ), φ) := by fun_prop
    have h3 := (hC.comp hs).const_mul (tt : ℂ)
    simpa only [Function.comp_def, Function.uncurry_def] using h3
  refine (tendsto_average_of_uniform (F := fun tt φ => (tt : ℂ) *
    lineSum σ a (circleB B c w (circlePt tt φ)) (C n₁ * X + C n₀) 0) hF hcont).congr fun tt => ?_
  rw [shellSum, intervalIntegral.integral_const_mul]
  ring

/-- **[R.15a.3.p2.v100n]** If `tt G → A` then `G → 0`. -/
theorem tendsto_zero_of_mul {G : ℝ → ℂ} {A : ℂ}
    (h : Tendsto (fun tt : ℝ => (tt : ℂ) * G tt) atTop (𝓝 A)) : Tendsto G atTop (𝓝 0) := by
  have h2 := tendsto_ofReal_inv_atTop.mul h
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-- **[R.15a.3.p2.v100o]** `A₀` of [R.15a.3.p2.v100m] with one line (`1`) free of `v`: a step function of the signs of
the two other slopes. -/
theorem lineSum_step {σ : ℝ} {a : Fin 3 → ℝ} (ha : ∀ j, a j ≠ 0) (h02 : a 0 ≠ a 2) (n₁ : ℂ) :
    lineSum σ a (fun j => -(![1, 0, 1] : Fin 3 → ℝ) j) (C n₁ * X) 0 =
      2 * Real.pi * I * n₁ / (a 1 * (a 2 - a 0)) *
        ((if σ * a 0 < 0 then 1 else 0) - (if σ * a 2 < 0 then 1 else 0)) := by
  have h0 : (a 0 : ℂ) ≠ 0 := by exact_mod_cast ha 0
  have h1 : (a 1 : ℂ) ≠ 0 := by exact_mod_cast ha 1
  have h2 : (a 2 : ℂ) ≠ 0 := by exact_mod_cast ha 2
  have h3 : (a 2 : ℂ) - a 0 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast h02.symm
  have e0 : (univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
  have e1 : (univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
  have e2 : (univ.erase 2 : Finset (Fin 3)) = {0, 1} := by decide
  have r0 : residue (fun j => linePole σ (a j) (-(![1, 0, 1] : Fin 3 → ℝ) j) 0) (C n₁ * X) 0 =
      n₁ * (a 0 * a 2) / (a 2 - a 0) := by
    simp [residue, e0, linePole]
    field_simp
  have r1 : residue (fun j => linePole σ (a j) (-(![1, 0, 1] : Fin 3 → ℝ) j) 0) (C n₁ * X) 1 = 0 := by
    simp [residue, linePole]
  have r2 : residue (fun j => linePole σ (a j) (-(![1, 0, 1] : Fin 3 → ℝ) j) 0) (C n₁ * X) 2 =
      -(n₁ * (a 0 * a 2) / (a 2 - a 0)) := by
    have h4 : (a 0 : ℂ) - a 2 ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h3
    have h5 : (1 : ℂ) / a 2 - 1 / a 0 ≠ 0 := by
      rw [div_sub_div _ _ h2 h0]; exact div_ne_zero (by simpa using h4) (mul_ne_zero h2 h0)
    simp [residue, e2, linePole]
    field_simp
    ring
  rw [lineSum, Finset.sum_filter, Fin.sum_univ_three, r0, r1, r2, Fin.prod_univ_three]
  split_ifs <;> field_simp <;> ring

/-- **[R.15a.3.p2.v100p] Two lines with the same slope**, `D₀ = α y − tt`, `D₂ = α y + B − tt`, and a line `D₁ = a₁ y`:
the shell value is of order `tt⁻²`, so `A₀ = 0`. -/
theorem tendsto_mul_shellSum_same {σ : ℝ} {a : Fin 3 → ℝ} {B : ℝ} (n₀ n₁ : ℂ) (ha : ∀ j, a j ≠ 0)
    (h02 : a 0 = a 2) (hB : B ≠ 0) :
    Tendsto (fun tt : ℝ => (tt : ℂ) * shellSum σ a (circleB ![0, 0, B] ![1, 0, 1] (fun _ => 0))
      (fun _ => C n₁ * X + C n₀) tt) atTop (𝓝 0) := by
  have h0 : (a 0 : ℂ) ≠ 0 := by exact_mod_cast ha 0
  have h1 : (a 1 : ℂ) ≠ 0 := by exact_mod_cast ha 1
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  let K : ℂ := 2 * Real.pi * I * n₀ / a 1 *
    ((if σ * a 1 < 0 then 1 else 0) - (if σ * a 0 < 0 then 1 else 0))
  have h : ∀ tt : ℝ, 0 < tt → B < tt → (tt : ℂ) *
      shellSum σ a (circleB ![0, 0, B] ![1, 0, 1] (fun _ => 0)) (fun _ => C n₁ * X + C n₀) tt =
        K * ((tt - B : ℝ) : ℂ)⁻¹ := by
    intro tt ht hBt
    have htc : (tt : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hs : (tt : ℂ) - B ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hBt.ne'
    have hs' : (B : ℂ) - tt ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hs
    have hv : ∀ φ, circleB ![0, 0, B] ![1, 0, 1] (fun _ => 0) (circlePt tt φ) = ![-tt, 0, B - tt] := by
      intro φ
      funext j
      rw [circleB, norm_circlePt ht.le]
      fin_cases j <;> simp
    have e0 : (univ.erase 0 : Finset (Fin 3)) = {1, 2} := by decide
    have e1 : (univ.erase 1 : Finset (Fin 3)) = {0, 2} := by decide
    have e2 : (univ.erase 2 : Finset (Fin 3)) = {0, 1} := by decide
    have hz : (fun j => linePole σ (a j) ((![-tt, 0, B - tt] : Fin 3 → ℝ) j) 0) =
        ![(tt : ℂ) / a 0, 0, (tt - B) / a 0] := by
      funext j
      fin_cases j <;> simp [linePole, ← h02]
    simp only [shellSum, hv, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    rw [lineSum, hz, Finset.sum_filter, Fin.sum_univ_three, Fin.prod_univ_three, ← h02]
    have r0 : residue ![(tt : ℂ) / a 0, 0, (tt - B) / a 0] (C n₁ * X + C n₀) 0 =
        (n₁ * (tt / a 0) + n₀) / ((tt / a 0) * (B / a 0)) := by
      simp [residue, e0, ← sub_div]
    have r1 : residue ![(tt : ℂ) / a 0, 0, (tt - B) / a 0] (C n₁ * X + C n₀) 1 =
        n₀ / ((tt / a 0) * ((tt - B) / a 0)) := by
      simp [residue, e1]
    have r2 : residue ![(tt : ℂ) / a 0, 0, (tt - B) / a 0] (C n₁ * X + C n₀) 2 =
        (n₁ * ((tt - B) / a 0) + n₀) / ((-B / a 0) * ((tt - B) / a 0)) := by
      simp [residue, e2, ← sub_div]
    rw [r0, r1, r2]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [K]
    push_cast
    split_ifs <;> field_simp <;> ring
  have hl : Tendsto (fun tt : ℝ => K * ((tt - B : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => ((t - B : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      exact (tendsto_ofReal_inv_atTop.comp
        (tendsto_atTop_add_const_right atTop (-B) tendsto_id)).congr fun t => by
          simp [sub_eq_add_neg]
    simpa using h2.const_mul K
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop B] with tt h3 h4
  exact (h tt h3 h4).symm

/-- **[R.15a.3.p2.v100q] The step integrates to its length:** the `l⁻` integral of [R.15a.3.p2.v100o]. -/
theorem integral_step {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (δ : ℝ) :
    ∫ l : ℝ, ((if σ * (2 * l) < 0 then 1 else 0) - (if σ * (2 * (l + δ)) < 0 then 1 else 0) : ℂ) =
      σ * δ := by
  have key : ∀ (s : Set ℝ) (κ : ℂ), MeasurableSet s → (∀ l : ℝ, ((if σ * (2 * l) < 0 then 1 else 0) -
      (if σ * (2 * (l + δ)) < 0 then 1 else 0) : ℂ) = s.indicator (fun _ => κ) l) →
      ∫ l : ℝ, ((if σ * (2 * l) < 0 then 1 else 0) -
        (if σ * (2 * (l + δ)) < 0 then 1 else 0) : ℂ) = volume.real s * κ := by
    intro s κ hs h
    rw [integral_congr_ae (ae_of_all _ h), integral_indicator hs, setIntegral_const, Complex.real_smul]
  rcases hσ with rfl | rfl <;> rcases le_total 0 δ with hδ | hδ
  · rw [key (Set.Ico (-δ) 0) 1 measurableSet_Ico fun l => ?_]
    · simp [hδ]
    · simp only [Set.indicator_apply, Set.mem_Ico]
      split_ifs <;> first | (exfalso; grind) | simp
  · rw [key (Set.Ico 0 (-δ)) (-1) measurableSet_Ico fun l => ?_]
    · simp [hδ]
    · simp only [Set.indicator_apply, Set.mem_Ico]
      split_ifs <;> first | (exfalso; grind) | simp
  · rw [key (Set.Ioc (-δ) 0) (-1) measurableSet_Ioc fun l => ?_]
    · simp [hδ]
    · simp only [Set.indicator_apply, Set.mem_Ioc]
      split_ifs <;> first | (exfalso; grind) | simp
  · rw [key (Set.Ioc 0 (-δ)) 1 measurableSet_Ioc fun l => ?_]
    · simp [hδ]
    · simp only [Set.indicator_apply, Set.mem_Ioc]
      split_ifs <;> first | (exfalso; grind) | simp

end LF

end DISFact
