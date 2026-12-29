import DISFact.Assembly.HardKernelRealTopLimit
import DISFact.Assembly.HardKernelVertexNested

/-!
# [P4.h12.a3.k] The common integral of `T_{T,x} Γ` of the vertex and of the virtual quark–Wilson line PDF graph

Loop `l = (y X, l⁻, l_T)` at the target leg `k = (X, m, k_T)`: gluon `l²`, quark `(k − l)²`, eikonal propagator in `y X`. The `l⁻`
integral by residues gives one propagator in `l_T − y k_T` with the mass `y (1 − y)(k_T² − 2 X m) ∓ iη`, and `0` outside
`0 < y < 1`. The continued transverse integral is a tadpole; it commutes with the integral over `m = k⁻` ([P4.h11.c3.e3]). For
`Re ε < 0` the rest is below `y^{−1−Re ε}` times an integrable function of `(m, k_T)`, uniformly in `η`, so the limit
`η → 0⁺` exists and does not depend on the ratio of the two `i0`.
-/

namespace DISFact.WilsonOne

open Complex MeasureTheory Set Filter Topology _root_.DISFact.DR _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal
  _root_.DISFact.RegionReal

/-! ### The minus integral -/

/-- **[P4.h12.a3.k.h1]** The `l⁻` integral of gluon and quark line left of the cut [LF.20]. -/
theorem integral_two_lines_left {x : ℝ} (c E₀ E₁ : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) {η : ℝ} (hη : 0 < η) :
    ∫ t : ℝ, (Model.SM.feynmanDenom true ((2 * x * t - E₀ : ℝ) : ℂ) η *
      Model.SM.feynmanDenom true ((2 * (1 - x) * (c - t) - E₁ : ℝ) : ℂ) η)⁻¹ =
      if x ∈ Ioo (0 : ℝ) 1 then Real.pi * I / (((x * E₁ + (1 - x) * E₀ - 2 * x * (1 - x) * c : ℝ) : ℂ) - η * I) else 0 := by
  let X : Fin 2 → ℝ := ![x, x - 1]
  let r : Fin 2 → ℝ := ![0, -c]
  let E : Fin 2 → ℝ := ![E₀, E₁]
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have hX : ∀ j, X j ≠ 0 := by
    intro j; fin_cases j
    exacts [hx0, hx1']
  have h01 : LF.lfPole (X 0) (r 0) (E 0) η ≠ LF.lfPole (X 1) (r 1) (E 1) η := by
    intro h
    have h' := congrArg Complex.im h
    rw [LF.lfPole_im, LF.lfPole_im] at h'
    have h2 : -η / (2 * x) = -η / (2 * (x - 1)) := h'
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hx0) (mul_ne_zero two_ne_zero hx1')] at h2
    exact hη.ne' (by linarith)
  have hinj : Function.Injective fun j => LF.lfPole (X j) (r j) (E j) η := by
    intro i j h
    dsimp only at h
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h h01, absurd h.symm h01, rfl]
  have hdeg : (Polynomial.C 1 : Polynomial ℂ).natDegree + 2 ≤ 2 := by simp
  have hl : (fun t : ℝ => (Model.SM.feynmanDenom true ((2 * x * t - E₀ : ℝ) : ℂ) η *
      Model.SM.feynmanDenom true ((2 * (1 - x) * (c - t) - E₁ : ℝ) : ℂ) η)⁻¹) = fun t : ℝ =>
      (Polynomial.C 1 : Polynomial ℂ).eval (t : ℂ) / ∏ j, (2 * (X j : ℂ) * ((t : ℂ) + r j) - E j + η * I) := by
    funext t
    rw [Fin.prod_univ_two, Polynomial.eval_C, one_div]
    simp only [Model.SM.feynmanDenom, Chain.i0Sign, ite_true]
    refine congrArg _ ?_
    change _ = (2 * (x : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - E₀ + η * I) *
      (2 * ((x - 1 : ℝ) : ℂ) * ((t : ℂ) + ((-c : ℝ) : ℂ)) - E₁ + η * I)
    push_cast; ring
  rw [hl]
  split_ifs with hx
  · have hx' : x - 1 < 0 := by linarith [hx.2]
    have hf : (Finset.univ.filter fun j => X j < 0) = {1} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      fin_cases j
      · exact iff_of_false (fun h => absurd h.2 (not_lt.2 hx.1.le)) (by decide)
      · exact iff_of_true ⟨Finset.mem_univ _, hx'⟩ rfl
    have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [LF.integral_lfLoop X r E η hη hX hinj _ hdeg, hf, Finset.sum_singleton, LF.residue, he,
      Finset.prod_singleton, Fin.prod_univ_two, Polynomial.eval_C]
    simp only [LF.lfPole]
    change (2 * (x : ℂ) * (2 * ((x - 1 : ℝ) : ℂ)))⁻¹ * (2 * Real.pi * I *
      (1 / (-((-c : ℝ) : ℂ) + ((E₁ : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
        (-((0 : ℝ) : ℂ) + ((E₀ : ℂ) - η * I) / (2 * (x : ℂ)))))) = _
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    have hx1C : ((x - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx1'
    set N : ℂ := ((x * E₁ + (1 - x) * E₀ - 2 * x * (1 - x) * c : ℝ) : ℂ) - η * I with hN
    have hR : N ≠ 0 := fun h => by
      have := congrArg Complex.im h
      rw [hN, sub_im, ofReal_im, im_ofReal_mul, I_im, zero_im] at this
      exact hη.ne' (by linarith)
    have e : -((-c : ℝ) : ℂ) + ((E₁ : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
        (-((0 : ℝ) : ℂ) + ((E₀ : ℂ) - η * I) / (2 * (x : ℂ))) = N / (2 * (x : ℂ) * ((x - 1 : ℝ) : ℂ)) := by
      rw [hN]
      field_simp
      push_cast
      ring
    rw [e]
    field_simp
    try ring
  · refine LF.integral_lfLoop_eq_zero X r E η hη hX hinj _ hdeg ?_
    rcases lt_or_gt_of_ne hx0 with h | h
    · right; intro j; fin_cases j
      exacts [h, show x - 1 < 0 by linarith]
    · have h1 : 1 < x := lt_of_le_of_ne (not_lt.1 fun h' => hx ⟨h, h'⟩) hx1.symm
      left; intro j; fin_cases j
      exacts [h, show 0 < x - 1 by linarith]

/-- **[P4.h12.a3.k.h2]** The same on the side `b` of the cut. -/
theorem integral_two_lines (b : Bool) {x : ℝ} (c E₀ E₁ : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) {η : ℝ} (hη : 0 < η) :
    ∫ t : ℝ, (Model.SM.feynmanDenom b ((2 * x * t - E₀ : ℝ) : ℂ) η *
      Model.SM.feynmanDenom b ((2 * (1 - x) * (c - t) - E₁ : ℝ) : ℂ) η)⁻¹ =
      if x ∈ Ioo (0 : ℝ) 1 then
        Real.pi * sgI b / (((x * E₁ + (1 - x) * E₀ - 2 * x * (1 - x) * c : ℝ) : ℂ) - sgI b * η) else 0 := by
  have key := integral_two_lines_left c E₀ E₁ hx0 hx1 hη
  cases b
  · have h := congrArg (starRingEnd ℂ) key
    rw [← integral_conj] at h
    simp only [map_inv₀, map_mul, conj_feynmanDenom] at h
    rw [h]
    split_ifs
    · simp only [sgI, Bool.false_eq_true, ite_false, map_div₀, map_mul, map_sub, conj_ofReal, conj_I]
      ring
    · exact map_zero _
  · rw [key]
    simp only [sgI, ite_true, mul_comm I]

/-! ### The kernel -/

/-- **[P4.h12.a3.k.d1] The integrand** at the target leg `(X, m, k_T)` with weight `B`, at `l⁺ = y X`, `l_T = v`, `t = X l⁻`: gluon and
quark line on the side `b` at `η`, the eikonal propagator at `η'`. -/
noncomputable def virKer (b : Bool) (X η η' : ℝ) (B : LF.Momentum → ℂ) (y m : ℝ) (kT : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  Model.SM.eikonalProp (!b) (y * X) η' * (2 * X * (1 - y)) * B (m, kT) *
    (Model.SM.feynmanDenom b ((2 * y * t - (‖v‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) η *
      Model.SM.feynmanDenom b ((2 * (1 - y) * (X * m - t) - (‖kT - v‖ ^ 2 + ρ ^ 2) : ℝ) : ℂ) η)⁻¹

/-- **[P4.h12.a3.k.d2]** The factor in front of the tadpole. -/
noncomputable def virWt (b : Bool) (X η' y : ℝ) : ℂ :=
  Model.SM.eikonalProp (!b) (y * X) η' * (2 * X * (1 - y)) * (Real.pi * sgI b)

/-- **[P4.h12.a3.k.d3]** The mass `y (1 − y)(k_T² − 2 X m) − s iη` of the tadpole. -/
noncomputable def virMass (X η s y : ℝ) (k : LF.Momentum) : ℂ :=
  ((y * (1 - y) * (‖k.2‖ ^ 2 - 2 * X * k.1) : ℝ) : ℂ) - s * η * I

/-- **[P4.h12.a3.k.d4]** The integrand after the `l⁻` and `l_T` integrals. -/
noncomputable def virPhi (b : Bool) (X η η' : ℝ) (ε : ℂ) (B : LF.Momentum → ℂ) (y : ℝ) (k : LF.Momentum) : ℂ :=
  (Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (virWt b X η' y * B k * virMass X η (sgR b) y k ^ (-ε))

/-- **[P4.h12.a3.k.d5]** Weights at fixed `k⁺`: continuous, of rapid decay in `(k⁻, k_T)`. -/
structure LegAmp (B : LF.Momentum → ℂ) : Prop where
  /-- continuity -/
  cont : Continuous B
  /-- rapid decay -/
  decay : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖B k‖ * legSize k ^ N ≤ C

variable {b : Bool} {X η η' : ℝ} {B : LF.Momentum → ℂ}

/-- **[P4.h12.a3.k.h3]** `sgI = ± i`. -/
theorem sgI_eq (b : Bool) : sgI b = sgR b * I := by cases b <;> simp [sgI, sgR]

/-- **[P4.h12.a3.k.h4]** The `l⁻` integral of the kernel: one propagator in `l_T − y k_T`. -/
theorem integral_virKer (hη : 0 < η) {y : ℝ} (h0 : y ≠ 0) (h1 : y ≠ 1) (m : ℝ) (kT v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    ∫ t : ℝ, virKer b X η η' B y m kT t v ρ = if y ∈ Ioo (0 : ℝ) 1 then
      virWt b X η' y * B (m, kT) / (((‖v - y • kT‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + virMass X η (sgR b) y (m, kT)) else 0 := by
  unfold virKer
  rw [integral_const_mul, integral_two_lines b (X * m) _ _ h0 h1 hη]
  split_ifs
  · have hn : y * (‖kT - v‖ ^ 2 + ρ ^ 2) + (1 - y) * (‖v‖ ^ 2 + ρ ^ 2) - 2 * y * (1 - y) * (X * m) =
        (‖v - y • kT‖ ^ 2 + ρ ^ 2) + y * (1 - y) * (‖kT‖ ^ 2 - 2 * X * m) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_comm]
      ring
    have hd : (((y * (‖kT - v‖ ^ 2 + ρ ^ 2) + (1 - y) * (‖v‖ ^ 2 + ρ ^ 2) - 2 * y * (1 - y) * (X * m) : ℝ) : ℂ)) - sgI b * η =
        ((‖v - y • kT‖ ^ 2 + ρ ^ 2 : ℝ) : ℂ) + virMass X η (sgR b) y (m, kT) := by
      rw [hn, sgI_eq]; unfold virMass; dsimp only; push_cast; ring
    rw [hd]
    unfold virWt
    ring
  · exact mul_zero _

/-- **[P4.h12.a3.k.h5]** The mass is off the real axis. -/
theorem virMass_dist (hη : 0 < η) (y : ℝ) (k : LF.Momentum) : η ≤ |(virMass X η (sgR b) y k).im| := by
  have h : virMass X η (sgR b) y k = ((y * (1 - y) * (‖k.2‖ ^ 2 - 2 * X * k.1) : ℝ) : ℂ) + ((-(sgR b * η) : ℝ) : ℂ) * I := by
    unfold virMass; push_cast; ring
  rw [h, add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one, abs_neg, abs_mul, abs_sgR, one_mul, abs_of_pos hη]

/-- **[P4.h12.a3.k.h6]** Size of the mass. -/
theorem norm_virMass_le (hX : 0 < X) (hη : 0 ≤ η) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (k : LF.Momentum) :
    ‖virMass X η (sgR b) y k‖ ≤ (y + η) * ((1 + 2 * X) * legSize k) := by
  obtain ⟨h1, h2, h3, -⟩ := legSize_bounds k
  have hy1 : 0 ≤ 1 - y := by linarith [hy.2]
  have e1 : ‖(sgR b : ℂ) * η * I‖ = η := by
    rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_sgR, abs_of_nonneg hη, one_mul,
      mul_one]
  unfold virMass
  refine (norm_sub_le _ _).trans ?_
  rw [e1, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hy.1.le hy1)]
  have h4 : |‖k.2‖ ^ 2 - 2 * X * k.1| ≤ (1 + 2 * X) * legSize k := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖k.2‖), abs_of_pos (by positivity : 0 < 2 * X)]
    nlinarith
  have h5 : y * (1 - y) ≤ y := by nlinarith [hy.1]
  have h6 : 1 ≤ (1 + 2 * X) * legSize k := by nlinarith
  calc y * (1 - y) * |‖k.2‖ ^ 2 - 2 * X * k.1| + η ≤ y * ((1 + 2 * X) * legSize k) + η * ((1 + 2 * X) * legSize k) := by
        refine add_le_add (mul_le_mul h5 h4 (abs_nonneg _) hy.1.le) ?_
        exact le_mul_of_one_le_right hη h6
    _ = _ := by ring

/-- **[P4.h12.a3.k.h7]** At fixed `(y, k_T)` a weight and the masses form mixture data in `m`. -/
theorem LegAmp.mixedMass (hB : LegAmp B) (hX : 0 < X) (hη : 0 < η) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (kT : EuclideanSpace ℝ (Fin 2)) :
    MixedMass (volume : Measure ℝ) (fun m => B (m, kT)) (fun m => virMass X η (sgR b) y (m, kT)) η := by
  have hmB : AEStronglyMeasurable (fun m : ℝ => B (m, kT)) volume :=
    (hB.cont.comp (by fun_prop : Continuous fun m : ℝ => ((m, kT) : LF.Momentum))).aestronglyMeasurable
  have hmM : Measurable fun m : ℝ => virMass X η (sgR b) y (m, kT) := by
    unfold virMass; fun_prop
  refine ⟨hη, hmB, hmM, fun m => virMass_dist hη y _, fun N => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hB.decay (N + 2)
  set K := (y + η) * (1 + 2 * X)
  have hK : 0 ≤ K := by have := hy.1; positivity
  refine (integrable_inv_one_add_sq.const_mul (K ^ N * C)).mono'
    (hmB.norm.mul (hmM.norm.pow_const N).aestronglyMeasurable) (Eventually.of_forall fun m => ?_)
  obtain ⟨h1, -, -, -⟩ := legSize_bounds (m, kT)
  have hL : 0 < legSize (m, kT) := zero_lt_one.trans_le h1
  have h3 : 1 + m ^ 2 ≤ legSize (m, kT) ^ 2 := by
    have : |m| + 1 ≤ legSize (m, kT) := by unfold legSize; dsimp only; nlinarith [sq_nonneg ‖kT‖]
    nlinarith [abs_nonneg m, sq_abs m]
  have h4 := hC (m, kT)
  have h5 : ‖virMass X η (sgR b) y (m, kT)‖ ≤ K * legSize (m, kT) :=
    (norm_virMass_le hX hη.le hy (m, kT)).trans (le_of_eq (by ring))
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖B (m, kT)‖ * ‖virMass X η (sgR b) y (m, kT)‖ ^ N * (1 + m ^ 2)
      ≤ ‖B (m, kT)‖ * (K * legSize (m, kT)) ^ N * legSize (m, kT) ^ 2 := by gcongr
    _ = K ^ N * (‖B (m, kT)‖ * legSize (m, kT) ^ (N + 2)) := by rw [mul_pow, pow_add]; ring
    _ ≤ K ^ N * C := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- **[P4.h12.a3.k.h8]** The shift of the transverse momentum for either orientation `s = ±1` of the loop. -/
theorem norm_smul_sub_sq {s : ℝ} (hs : s * s = 1) (y : ℝ) (v kT : EuclideanSpace ℝ (Fin 2)) :
    ‖s • v - y • kT‖ = ‖v + -((s * y) • kT)‖ := by
  have hs1 : ‖s‖ = 1 := by
    rw [Real.norm_eq_abs]
    rcases mul_self_eq_one_iff.1 hs with e | e <;> simp [e]
  have hv : s • v - y • kT = s • (v + -((s * y) • kT)) := by
    rw [smul_add, smul_neg, smul_smul, show s * (s * y) = y by linear_combination y * hs, ← sub_eq_add_neg]
  rw [hv, norm_smul, hs1, one_mul]

/-- **[P4.h12.a3.k.a] Region side:** the continued integral over `l_T = s v`, `s = ±1`, at fixed target leg and `l⁺ = y X`. -/
theorem splitDR_virKer (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) {y : ℝ} (h0 : y ≠ 0) (h1 : y ≠ 1) (k : LF.Momentum)
    {s : ℝ} (hs : s * s = 1) :
    splitDR 2 (fun v ρ => ∫ t : ℝ, virKer b X η η' B y k.1 k.2 t (s • v) ρ) (2 - 2 * ε) =
      (Ioo (0 : ℝ) 1).indicator (fun y => virPhi b X η η' ε B y k) y := by
  simp only [integral_virKer hη h0 h1]
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · simp only [if_pos hy, indicator_of_mem hy]
    have hM : MixedMass (Measure.dirac ()) (fun _ : Unit => virWt b X η' y * B k) (fun _ => virMass X η (sgR b) y k) η :=
      ⟨hη, aestronglyMeasurable_const, measurable_const, fun _ => virMass_dist hη y k, fun N => integrable_const _⟩
    have h := hM.splitDR_mixIntegrand_eps (r := 2) one_le_two (-((s * y) • k.2)) hε hε1
    rw [integral_dirac] at h
    refine Eq.trans (congrFun (congrArg (splitDR 2) ?_) _) (h.trans rfl)
    funext v ρ
    rw [norm_smul_sub_sq hs]
    simp only [mixIntegrand, integral_dirac]
  · simp only [if_neg hy, indicator_of_notMem hy]
    exact splitDR_two_zero hε hε1

/-- **[P4.h12.a3.k.b] PDF side:** the integral over the target leg's minus component inside the continued integral. -/
theorem splitDR_integral_virKer (hB : LegAmp B) (hX : 0 < X) (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1) {y : ℝ}
    (h0 : y ≠ 0) (h1 : y ≠ 1) (kT : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : s * s = 1) :
    splitDR 2 (fun v ρ => ∫ m : ℝ, ∫ t : ℝ, virKer b X η η' B y m kT t (s • v) ρ) (2 - 2 * ε) =
      (Ioo (0 : ℝ) 1).indicator (fun y => ∫ m : ℝ, virPhi b X η η' ε B y (m, kT)) y := by
  simp only [integral_virKer hη h0 h1]
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · simp only [if_pos hy, indicator_of_mem hy]
    have hM := (hB.mixedMass (b := b) hX hη hy kT).const_mul (virWt b X η' y)
    have h := hM.splitDR_mixIntegrand_eps (r := 2) one_le_two (-((s * y) • kT)) hε hε1
    refine Eq.trans (congrFun (congrArg (splitDR 2) ?_) _) (h.trans ?_)
    · funext v ρ
      rw [norm_smul_sub_sq hs]
      rfl
    · rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun m => by unfold virPhi; rfl)
  · simp only [if_neg hy, indicator_of_notMem hy, integral_zero]
    exact splitDR_two_zero hε hε1

/-! ### Domination -/

/-- **[P4.h12.a3.k.h9]** The eikonal propagator at `i0 = κη` is at most a constant times `1/(y + η)`. -/
theorem norm_eikonalProp_le_add (s : Bool) (hX : 0 < X) {κ : ℝ} (hκ : 0 < κ) {y : ℝ} (hy : 0 < y) (hη : 0 ≤ η) :
    ‖Model.SM.eikonalProp s (y * X) (κ * η)‖ ≤ (min X κ / 2)⁻¹ * (y + η)⁻¹ := by
  have hc : 0 < min X κ := lt_min hX hκ
  have h1 : ‖Chain.sideConj s I‖ = 1 := by cases s <;> simp [Chain.sideConj]
  set z : ℂ := ((y * X : ℝ) : ℂ) + ((Chain.i0Sign s * (κ * η) : ℝ) : ℂ) * I with hz
  have hr : y * X ≤ ‖z‖ := by
    have h := abs_re_le_norm z
    rw [hz, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] at h
    exact (le_abs_self _).trans h
  have hi : κ * η ≤ ‖z‖ := by
    have h := abs_im_le_norm z
    rw [hz, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, abs_mul,
      show |Chain.i0Sign s| = 1 by cases s <;> simp [Chain.i0Sign], one_mul] at h
    exact (le_abs_self _).trans h
  have h2 : min X κ / 2 * (y + η) ≤ ‖z‖ := by
    have a1 : min X κ * y ≤ y * X := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hy.le
    have a2 : min X κ * η ≤ κ * η := mul_le_mul_of_nonneg_right (min_le_right _ _) hη
    linarith
  have e : Model.SM.eikonalProp s (y * X) (κ * η) = Chain.sideConj s I / z := rfl
  rw [e, norm_div, h1, one_div, ← mul_inv]
  exact inv_anti₀ (by positivity) h2

/-- **[P4.h12.a3.k.c] The majorant** `y^{−1−Re ε}` times an integrable function of `(k⁻, k_T)`, uniform in `η ≤ 1`. -/
theorem exists_virPhi_bound (b : Bool) (hX : 0 < X) (hB : LegAmp B) {κ : ℝ} (hκ : 0 < κ) {ε : ℂ} (hre : ε.re < 0)
    (hε1 : ‖ε‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η, 0 ≤ η → ∀ y ∈ Ioo (0 : ℝ) 1, ∀ k,
      ‖virPhi b X η (κ * η) ε B y k‖ ≤ C * (y ^ (-ε.re - 1) * legDom k) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := hB.decay 5
  set σ := -ε.re with hσ
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hσ1 : σ ≤ 1 := by have := (abs_le.1 (abs_re_le_norm ε)).1; rw [hσ]; linarith
  have hc : 0 < min X κ := lt_min hX hκ
  set K := 1 + 2 * X with hK
  have hK0 : 0 < K := by positivity
  set G := ‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖
  set E := Real.exp (Real.pi * |(-ε).im|)
  set M := (min X κ / 2)⁻¹ with hM
  have hM0 : 0 < M := by positivity
  refine ⟨G * (M * (2 * X * Real.pi)) * E * K ^ σ * C₀, by positivity, fun η hη y hy k => ?_⟩
  have hy0 : 0 < y := hy.1
  have hs : 0 < y + η := by linarith
  obtain ⟨l1, -, -, -⟩ := legSize_bounds k
  set L := legSize k
  have hL : 0 < L := zero_lt_one.trans_le l1
  have hw : ‖virWt b X (κ * η) y‖ ≤ M * (y + η)⁻¹ * (2 * X * Real.pi) := by
    have h2 : ‖(1 - y : ℂ)‖ ≤ 1 := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith [hy.2])]; linarith
    have h3 : ‖(2 * X : ℂ)‖ = 2 * X := by rw [norm_mul, norm_real, Real.norm_of_nonneg hX.le]; norm_num
    have h4 : ‖sgI b‖ = 1 := by cases b <;> simp [sgI]
    unfold virWt
    rw [norm_mul, norm_mul, norm_mul, norm_mul (Real.pi : ℂ), h3, h4, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc _ ≤ M * (y + η)⁻¹ * (2 * X * 1) * (Real.pi * 1) := by
          gcongr
          exact norm_eikonalProp_le_add _ hX hκ hy0 hη
      _ = _ := by ring
  have hm : ‖virMass X η (sgR b) y k ^ (-ε)‖ ≤ E * ((y + η) ^ σ * (K ^ σ * L)) := by
    refine (norm_cpow_le_exp _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [neg_re, ← hσ]
    calc _ ≤ ((y + η) * (K * L)) ^ σ := Real.rpow_le_rpow (norm_nonneg _) (norm_virMass_le hX hη hy k) hσ0.le
      _ = (y + η) ^ σ * (K ^ σ * L ^ σ) := by rw [Real.mul_rpow hs.le (by positivity), Real.mul_rpow hK0.le hL.le]
      _ ≤ _ := by
        gcongr
        calc L ^ σ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le l1 hσ1
          _ = L := Real.rpow_one L
  have hb : ‖B k‖ * L ≤ C₀ * legDom k := le_legDom k (by positivity) (by
    refine le_trans (le_of_eq ?_) (hC₀ k); ring)
  have hpow : (y + η) ^ σ * (y + η)⁻¹ ≤ y ^ (σ - 1) := by
    rw [← div_eq_mul_inv, ← Real.rpow_sub_one hs.ne']
    exact Real.rpow_le_rpow_of_nonpos hy0 (by linarith) (by linarith)
  have hD : 0 ≤ C₀ * legDom k := (by positivity : (0 : ℝ) ≤ ‖B k‖ * L).trans hb
  unfold virPhi
  rw [norm_mul, norm_mul (_ * _) (_ ^ _), norm_mul (virWt _ _ _ _)]
  calc _ ≤ G * (M * (y + η)⁻¹ * (2 * X * Real.pi) * ‖B k‖ * (E * ((y + η) ^ σ * (K ^ σ * L)))) := by gcongr
    _ = G * (M * (2 * X * Real.pi)) * E * K ^ σ * ((y + η) ^ σ * (y + η)⁻¹) * (‖B k‖ * L) := by ring
    _ ≤ G * (M * (2 * X * Real.pi)) * E * K ^ σ * (y ^ (σ - 1)) * (C₀ * legDom k) := by gcongr
    _ = _ := by ring

/-- **[P4.h12.a3.k.d6]** The integrand on the space of `(y, (k⁻, k_T))`, `0` outside `0 < y < 1`. -/
noncomputable def virInt (b : Bool) (X η η' : ℝ) (ε : ℂ) (B : LF.Momentum → ℂ) (z : ℝ × LF.Momentum) : ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun y => virPhi b X η η' ε B y z.2) z.1

/-- **[P4.h12.a3.k.d7]** The majorant on the same space. -/
noncomputable def virDom (σ : ℝ) (z : ℝ × LF.Momentum) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun y => y ^ (σ - 1)) z.1 * legDom z.2

/-- **[P4.h12.a3.k.h10]** It is integrable for `σ > 0`. -/
theorem integrable_virDom {σ : ℝ} (hσ : 0 < σ) : Integrable (virDom σ) := by
  refine Integrable.mul_prod ?_ integrable_legDom
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)

/-- **[P4.h12.a3.k.h11]** The integrand is below the majorant everywhere. -/
theorem norm_virInt_le_dom (b : Bool) (hX : 0 < X) (hB : LegAmp B) {κ : ℝ} (hκ : 0 < κ) {ε : ℂ} (hre : ε.re < 0)
    (hε1 : ‖ε‖ < 1) :
    ∃ C : ℝ, ∀ η, 0 ≤ η → ∀ z, ‖virInt b X η (κ * η) ε B z‖ ≤ C * virDom (-ε.re) z := by
  obtain ⟨C, hC0, hC⟩ := exists_virPhi_bound b hX hB hκ hre hε1
  refine ⟨C, fun η hη z => ?_⟩
  unfold virInt virDom
  by_cases h : z.1 ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h]; exact hC η hη z.1 h z.2
  · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero, zero_mul, mul_zero]

/-- **[P4.h12.a3.k.h12a]** The integrand is continuous in `(y, (k⁻, k_T))` for `0 < y < 1` at `η > 0`. -/
theorem continuousOn_virPhi (hX : 0 < X) (hη : 0 < η) (hB : LegAmp B) (ε : ℂ) :
    ContinuousOn (fun z : ℝ × LF.Momentum => virPhi b X η η' ε B z.1 z.2) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  have h1 : ContinuousOn (fun z : ℝ × LF.Momentum => B z.2) (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    (hB.cont.comp continuous_snd).continuousOn
  have h3 : ContinuousOn (fun z : ℝ × LF.Momentum => virWt b X η' z.1) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun z hz => by
    have h4 := continuousAt_eikonalProp (!b) (g := fun z : ℝ × LF.Momentum => z.1 * X) (h := fun _ => η') (y := z)
      (by fun_prop) continuousAt_const (mul_pos hz.1.1 hX).ne'
    have h5 : ContinuousAt (fun z : ℝ × LF.Momentum => (2 * X * (1 - (z.1 : ℂ)) : ℂ)) z := by fun_prop
    exact ((h4.mul h5).mul continuousAt_const).continuousWithinAt
  have h2 : ContinuousOn (fun z : ℝ × LF.Momentum => virMass X η (sgR b) z.1 z.2 ^ (-ε)) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun z _ => by
    have h4 : ContinuousAt (fun z : ℝ × LF.Momentum => virMass X η (sgR b) z.1 z.2) z := by unfold virMass; fun_prop
    exact (h4.cpow continuousAt_const
      (mem_slitPlane_iff.2 (Or.inr (abs_pos.1 (hη.trans_le (virMass_dist hη z.1 z.2)))))).continuousWithinAt
  exact continuousOn_const.mul ((h3.mul h1).mul h2)

/-- **[P4.h12.a3.k.h12]** Joint measurability. -/
theorem aestronglyMeasurable_virInt (hX : 0 < X) (hη : 0 < η) (hB : LegAmp B) (ε : ℂ) :
    AEStronglyMeasurable (virInt b X η η' ε B) := by
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set LF.Momentum)) := measurableSet_Ioo.prod MeasurableSet.univ
  have hc := continuousOn_virPhi (b := b) (η' := η') hX hη hB ε
  refine ((aestronglyMeasurable_indicator_iff hS).2 (hc.aestronglyMeasurable (μ := volume) hS)).congr (.of_forall fun z => ?_)
  unfold virInt
  by_cases h : z.1 ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem (show z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set LF.Momentum) from ⟨h, mem_univ _⟩)]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set LF.Momentum) => h h'.1]

/-- **[P4.h12.a3.k.h13]** The integrand is integrable in `(y, (k⁻, k_T))`; [P4.h13.reg.c.u.d] then gives both orders of integration. -/
theorem integrable_virInt (hX : 0 < X) (hη : 0 < η) (hB : LegAmp B) {κ : ℝ} (hκ : 0 < κ) {ε : ℂ} (hre : ε.re < 0)
    (hε1 : ‖ε‖ < 1) : Integrable (virInt b X η (κ * η) ε B) := by
  obtain ⟨C, hC⟩ := norm_virInt_le_dom b hX hB hκ hre hε1
  exact ((integrable_virDom (by linarith)).const_mul C).mono' (aestronglyMeasurable_virInt hX hη hB ε) (.of_forall (hC η hη.le))

/-! ### The limit `η → 0⁺` -/

/-- **[P4.h12.a3.k.e] The limit `η → 0⁺`**, eikonal `i0` at `κη`: it does not depend on `κ > 0`. The target density is `0` at timelike
`k`. -/
theorem tendsto_integral_virInt (b : Bool) (hX : 0 < X) (hB : LegAmp B) {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ k, B k ≠ 0 → 2 * X * k.1 ≤ ‖k.2‖ ^ 2) {ε : ℂ} (hre : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => ∫ z, virInt b X η (κ * η) ε B z) (𝓝[>] 0) (𝓝 (∫ z, virInt b X 0 0 ε B z)) := by
  obtain ⟨C, hC⟩ := norm_virInt_le_dom b hX hB hκ hre hε1
  refine tendsto_integral_filter_of_dominated_convergence (fun z => C * virDom (-ε.re) z) ?_ ?_
    ((integrable_virDom (by linarith)).const_mul C) (.of_forall fun z => ?_)
  · filter_upwards [self_mem_nhdsWithin] with η hη using aestronglyMeasurable_virInt hX hη hB ε
  · filter_upwards [self_mem_nhdsWithin] with η hη using .of_forall (hC η (le_of_lt hη))
  unfold virInt
  by_cases hy : z.1 ∈ Ioo (0 : ℝ) 1
  swap
  · simp only [indicator_of_notMem hy]; exact tendsto_const_nhds
  simp only [indicator_of_mem hy]
  by_cases hB0 : B z.2 = 0
  · simp only [virPhi, hB0, mul_zero, zero_mul]; exact tendsto_const_nhds
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hl : z.1 * X ≠ 0 := (mul_pos hy.1 hX).ne'
  have c0 : ContinuousAt (fun η : ℝ => Model.SM.eikonalProp (!b) (z.1 * X) (κ * η)) 0 :=
    continuousAt_eikonalProp (!b) (g := fun _ => z.1 * X) continuousAt_const (continuous_const.mul continuous_id).continuousAt hl
  have c1 : Tendsto (fun η : ℝ => virWt b X (κ * η) z.1) (𝓝 0) (𝓝 (virWt b X 0 z.1)) := by
    have := (c0.tendsto.mul_const (2 * X * (1 - z.1) : ℂ)).mul_const (Real.pi * sgI b)
    rw [mul_zero] at this
    exact this
  have c2 : ContinuousAt (fun η : ℝ => virMass X η (sgR b) z.1 z.2) 0 := by unfold virMass; fun_prop
  have hv : virMass X 0 (sgR b) z.1 z.2 = ((z.1 * (1 - z.1) * (‖z.2.2‖ ^ 2 - 2 * X * z.2.1) : ℝ) : ℂ) := by
    unfold virMass; push_cast; ring
  have hn : 0 ≤ z.1 * (1 - z.1) * (‖z.2.2‖ ^ 2 - 2 * X * z.2.1) :=
    mul_nonneg (mul_nonneg hy.1.le (by linarith [hy.2])) (sub_nonneg.2 (hs _ hB0))
  have c3 : Tendsto (fun η : ℝ => virMass X η (sgR b) z.1 z.2 ^ (-ε)) (𝓝 0) (𝓝 (virMass X 0 (sgR b) z.1 z.2 ^ (-ε))) := by
    rcases hn.eq_or_lt with h | h
    · have h0 : virMass X 0 (sgR b) z.1 z.2 = 0 := by rw [hv, ← h, ofReal_zero]
      have h1 : ContinuousAt (fun x : ℂ × ℂ => x.1 ^ x.2) (virMass X 0 (sgR b) z.1 z.2, -ε) := by
        rw [h0]; exact continuousAt_cpow_zero_of_re_pos (by rw [neg_re]; linarith)
      exact h1.tendsto.comp (c2.tendsto.prodMk_nhds tendsto_const_nhds)
    · exact (c2.cpow continuousAt_const (by rw [hv]; exact ofReal_mem_slitPlane.2 h)).tendsto
  exact ((c1.mul_const (B z.2)).mul c3).const_mul _

/-- **[P4.h12.a3.k.d8]** The common integral at equal `i0`: the PDF graph, without couplings. -/
noncomputable def virU (b : Bool) (X : ℝ) (B : LF.Momentum → ℂ) (C : ℂ → ℂ) (η : ℝ) (ε : ℂ) : ℂ :=
  C ε * ∫ z, virInt b X η η ε B z

/-- **[P4.h12.a3.k.g]** A family that is `w₀ C(ε)` times the integral at small `η`, with the eikonal `i0` at `κη`, `κ > 0`, has the
continued limit `w₀` times that of [P4.h12.a3.k.d8]. -/
theorem limCont_vir (b : Bool) (hX : 0 < X) (hB : LegAmp B) {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ k, B k ≠ 0 → 2 * X * k.1 ≤ ‖k.2‖ ^ 2) {v : ℝ → ℂ → ℂ} {C : ℂ → ℂ} {w₀ : ℂ}
    (hv : ∀ ε : ℂ, ε.re < 0 → ‖ε‖ < 1 → ∀ η, 0 < η → η ≤ 1 → v η ε = w₀ * C ε * ∫ z, virInt b X η (κ * η) ε B z) {ε : ℂ}
    (hε : ‖ε‖ < 1) : limCont v ε = w₀ * limCont (virU b X B C) ε := by
  have h1 : limCont v ε = limCont (fun η ε => w₀ * virU b X B C η ε) ε := by
    refine limCont_eq_of_tendsto (r := 1) (fun z hz hre => ?_) hε
    have hz1 := mem_ball_zero_iff.1 hz
    refine ⟨w₀ * C z * ∫ y, virInt b X 0 0 z B y, ?_, ?_⟩
    · refine ((tendsto_integral_virInt b hX hB hκ hs hre hz1).const_mul _).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with η hη using (hv z hre hz1 η hη.1 hη.2).symm
    · refine ((tendsto_integral_virInt b hX hB one_pos hs hre hz1).const_mul (w₀ * C z)).congr fun η => ?_
      unfold virU
      rw [one_mul, mul_assoc]
  rw [h1]
  exact limCont_const_mul (r := 1) (fun z _ _ => .of_forall fun η => rfl) (mem_ball_zero_iff.2 hε)

/-! ### The target density -/

/-- **[P4.h12.a3.k.h14]** The quark density at fixed `k⁺ = X < P⁺` is a weight, and vanishes at timelike momentum (H3). -/
theorem legAmp_densW {nf : ℕ} {T : TargetSubgraph nf} (hT : T.CollinearScaling) (f : Fin nf) (hX : 0 < X) (hP : X < T.Pplus) :
    LegAmp (densW T f X) ∧ ∀ k, densW T f X k ≠ 0 → 2 * X * k.1 ≤ ‖k.2‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := ladderAmp_densW hT f (half_pos hX)
  have hh : X / 2 < X := half_lt_self hX
  refine ⟨⟨?_, fun N => ?_⟩, h2 X hh⟩
  · exact h1.cont.comp_continuous (f := fun k : LF.Momentum => ((k, X) : LF.Momentum × ℝ)) (by fun_prop)
      fun k => ⟨mem_univ _, hh, hP⟩
  · obtain ⟨C, hC0, hC⟩ := h1.decay X hP N
    exact ⟨C, hC0, hC X hh le_rfl⟩

end DISFact.WilsonOne
