import DISFact.Assembly.HardKernelVertexRegionGen

/-!
# [P4.h13.reg.g1] The nested term of the vertex: the kernel and its continued limit

After both projections the nested term `T_{T} T_{T,3} Γ` has the kernel
`(1 − X) / [((k̂ − l)² + iη) (l² + iη) (−X Q² + iη)]`. The `l⁻` integral gives `πi/(l_T² − iη)` for `0 < X < 1` and `0`
outside, the `l_T` integral gives `π^{1−ε} Γ(ε) (−iη)^{−ε}`. The value is not `0` at fixed `η`: it is of the size
`η^{−Re ε} ln(1/η)`. For `Re ε < 0` the limit `η → 0⁺` is `0`, and so is its continuation [GE.E30].
-/

namespace DISFact.HardKernelReal

open MeasureTheory Complex Set Filter Topology _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.OrderTwo

/-! ### The kernel -/

/-- **[P4.h13.reg.g1.d1]** The kernel of the nested term left of the cut, at `m = k̂⁺ l⁻` and `l⁺ = X k̂⁺`. -/
noncomputable def nestedMinus (Q x R η lm : ℝ) : ℂ :=
  (1 - (x : ℂ)) / Model.SM.feynmanDenom true ((-(x * Q ^ 2) : ℝ) : ℂ) η *
    (Model.SM.feynmanDenom true ((2 * x * lm - R : ℝ) : ℂ) η *
      Model.SM.feynmanDenom true ((2 * x * lm - R - 2 * lm : ℝ) : ℂ) η)⁻¹

/-- **[P4.h13.reg.g1.d2]** The kernel on the side `s` of the cut. -/
noncomputable def nestedM (s : Bool) (Q x R η lm : ℝ) : ℂ :=
  if s then nestedMinus Q x R η lm else (starRingEnd ℂ) (nestedMinus Q x R η lm)

/-- **[P4.h13.reg.g1.h1]** The kernel is integrable in `l⁻` for `X ≠ 0, 1`. -/
theorem integrable_nestedM (s : Bool) (Q : ℝ) {x : ℝ} (R : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) {η : ℝ} (hη : 0 < η) :
    Integrable (nestedM s Q x R η) := by
  have key : Integrable (nestedMinus Q x R η) := by
    refine Integrable.const_mul ?_ _
    obtain ⟨c1, p1, b1⟩ := linear_denom_bound (a := 2 * x) (by simpa) (-R) hη
    obtain ⟨c2, p2, b2⟩ := linear_denom_bound (a := 2 * x - 2) (by
      intro h; exact hx1 (by linarith)) (-R) hη
    have e1 : ∀ m : ℝ, 2 * x * m + -R = 2 * x * m - R := fun m => by ring
    have e2 : ∀ m : ℝ, (2 * x - 2) * m + -R = 2 * x * m - R - 2 * m := fun m => by ring
    simp only [e1] at b1
    simp only [e2] at b2
    refine Integrable.mono' (g := fun m => (c1 * c2)⁻¹ * (1 + m ^ 2)⁻¹)
      (integrable_inv_one_add_sq.const_mul _) ?_ (Filter.Eventually.of_forall fun m => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      unfold Model.SM.feynmanDenom
      fun_prop
    have hm : 0 < 1 + |m| := by positivity
    rw [norm_inv, norm_mul, ← mul_inv]
    have hsq : 1 + m ^ 2 ≤ (1 + |m|) ^ 2 := by nlinarith [abs_nonneg m, sq_abs m]
    refine inv_anti₀ (by positivity) ?_
    calc c1 * c2 * (1 + m ^ 2) ≤ c1 * c2 * (1 + |m|) ^ 2 := by gcongr
      _ = (c1 * (1 + |m|)) * (c2 * (1 + |m|)) := by ring
      _ ≤ _ := mul_le_mul (b1 m) (b2 m) (by positivity) (norm_nonneg _)
  cases s
  · exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp key
  · exact key

/-- **[P4.h13.reg.g1.h2]** The `l⁻` integral of the two loop denominators [LF.20]. -/
theorem integral_two_denoms {x : ℝ} (R : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) {η : ℝ} (hη : 0 < η) :
    ∫ lm : ℝ, (Model.SM.feynmanDenom true ((2 * x * lm - R : ℝ) : ℂ) η *
      Model.SM.feynmanDenom true ((2 * x * lm - R - 2 * lm : ℝ) : ℂ) η)⁻¹ =
      if x ∈ Ioo (0 : ℝ) 1 then Real.pi * I / ((R : ℂ) - η * I) else 0 := by
  let X : Fin 2 → ℝ := ![x, x - 1]
  let r : Fin 2 → ℝ := ![0, 0]
  let E : Fin 2 → ℝ := ![R, R]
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
  have hl : (fun lm : ℝ => (Model.SM.feynmanDenom true ((2 * x * lm - R : ℝ) : ℂ) η *
      Model.SM.feynmanDenom true ((2 * x * lm - R - 2 * lm : ℝ) : ℂ) η)⁻¹) = fun t : ℝ =>
      (Polynomial.C 1 : Polynomial ℂ).eval (t : ℂ) / ∏ j, (2 * (X j : ℂ) * ((t : ℂ) + r j) - E j + η * I) := by
    funext t
    rw [Fin.prod_univ_two, Polynomial.eval_C, one_div]
    simp only [Model.SM.feynmanDenom, Chain.i0Sign, ite_true]
    refine congrArg _ ?_
    change _ = (2 * (x : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - R + η * I) *
      (2 * ((x - 1 : ℝ) : ℂ) * ((t : ℂ) + ((0 : ℝ) : ℂ)) - R + η * I)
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
      (1 / (-((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
        (-((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * (x : ℂ)))))) = _
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
    have hx1C : ((x - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx1'
    have hR : (R : ℂ) - η * I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this
      exact hη.ne' this
    have e : -((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * ((x - 1 : ℝ) : ℂ)) -
        (-((0 : ℝ) : ℂ) + ((R : ℂ) - η * I) / (2 * (x : ℂ))) =
        ((R : ℂ) - η * I) / (2 * (x : ℂ) * ((x - 1 : ℝ) : ℂ)) := by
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

/-- **[P4.h13.reg.g1.h3]** The `l⁻` integral of the nested kernel. -/
theorem integral_nestedM (s : Bool) (Q : ℝ) {x : ℝ} (R : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) {η : ℝ} (hη : 0 < η) :
    ∫ lm : ℝ, nestedM s Q x R η lm =
      if x ∈ Ioo (0 : ℝ) 1 then (1 - (x : ℂ)) / (((-(x * Q ^ 2) : ℝ) : ℂ) + sgI s * η) *
        (Real.pi * sgI s / ((R : ℂ) + -(sgI s * η))) else 0 := by
  have key : ∫ lm : ℝ, nestedMinus Q x R η lm =
      if x ∈ Ioo (0 : ℝ) 1 then (1 - (x : ℂ)) / (((-(x * Q ^ 2) : ℝ) : ℂ) + I * η) *
        (Real.pi * I / ((R : ℂ) + -(I * η))) else 0 := by
    unfold nestedMinus
    rw [integral_const_mul, integral_two_denoms R hx0 hx1 hη]
    split_ifs
    · simp only [Model.SM.feynmanDenom, Chain.i0Sign, ite_true, mul_comm I, ← sub_eq_add_neg]
      ring_nf
    · exact mul_zero _
  cases s
  · simp only [nestedM, Bool.false_eq_true, ite_false]
    rw [integral_conj, key]
    split_ifs
    · simp only [sgI, Bool.false_eq_true, ite_false, map_mul, map_div₀, map_sub, map_add, map_neg, map_one, conj_ofReal,
        conj_I]
    · exact map_zero _
  · simpa only [nestedM, sgI, ite_true] using key

/-- **[P4.h13.reg.g1.h4]** The dimensionally regularized integral of `0`. -/
theorem radialDimReg_zero (z : ℂ) (r : ℕ) : radialDimReg.integral z r 0 = 0 := by
  have v0 := DR.radialDimReg_linear_of_good (DR.splitGood_zero r) (DR.splitGood_zero r) 1
  refine DR.eq_of_codiscrete_of_analyticAt (G := fun _ => 0) (DR.meromorphicNFOn_radialDimReg r 0) analyticAt_const ?_
  filter_upwards [v0] with w hw
  rw [smul_zero, add_zero, one_mul] at hw
  exact left_eq_add.1 hw

/-- **[P4.h13.reg.g1.d3]** The `X` integrand of the nested term after the `l⁻` and `l_T` integrals. -/
noncomputable def nestedX (s : Bool) (Q : ℝ) (ε : ℂ) (η x : ℝ) : ℂ :=
  (1 - (x : ℂ)) / (((-(x * Q ^ 2) : ℝ) : ℂ) + sgI s * η) *
    (Real.pi * sgI s * ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (-(sgI s * η)) ^ (-ε)))

/-- **[P4.h13.reg.g1.h5] The `l_T` integral**: one massive tadpole with mass squared `∓iη`. -/
theorem radialDimReg_nestedM (c : ℂ) (s : Bool) (Q : ℝ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) {η : ℝ} (hη : 0 < η) :
    radialDimReg.integral (FR.transverseDim ε) 2
        (fun v ρ => c * ∫ lm : ℝ, nestedM s Q x (‖v‖ ^ 2 + ρ ^ 2) η lm) =
      c * (Ioo (0 : ℝ) 1).indicator (nestedX s Q ε η) x := by
  simp only [integral_nestedM s Q _ hx0 hx1 hη]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · obtain ⟨_, hi⟩ := etaShift_facts s hη
    have hs := mem_slitPlane_iff.2 (Or.inr hi)
    have h := radialDimReg_two_tadpoles_parallel (r := 2) one_le_two hs hs h0 h1
      (c * ((1 - (x : ℂ)) / (((-(x * Q ^ 2) : ℝ) : ℂ) + sgI s * η) * (Real.pi * sgI s))) 0
    simp only [if_pos hx, Set.indicator_of_mem hx, nestedX]
    refine Eq.trans (congrArg _ (funext fun v => funext fun ρ => ?_)) (h.trans ?_) <;> ring
  · simp only [if_neg hx, Set.indicator_of_notMem hx, mul_zero]
    exact radialDimReg_zero _ _

/-! ### The limit `η → 0⁺` -/

/-- **[P4.h13.reg.g1.h6]** The eikonal denominator against a product of powers of `X` and `η`. -/
theorem rpow_mul_rpow_le_norm (s : Bool) {q η θ : ℝ} (hq : 0 < q) (hη : 0 < η) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    q ^ (1 - θ) * η ^ θ ≤ ‖((-q : ℝ) : ℂ) + sgI s * η‖ := by
  set z : ℂ := ((-q : ℝ) : ℂ) + sgI s * η with hz
  have hr : q ≤ ‖z‖ := by
    have := abs_re_le_norm z
    have e : z.re = -q := by rw [hz]; cases s <;> simp [sgI]
    rwa [e, abs_neg, abs_of_pos hq] at this
  have hi : η ≤ ‖z‖ := by
    have := abs_im_le_norm z
    have e : |z.im| = η := by rw [hz]; cases s <;> simp [sgI, abs_of_pos hη]
    rwa [e] at this
  have hp : 0 < ‖z‖ := hq.trans_le hr
  calc q ^ (1 - θ) * η ^ θ ≤ ‖z‖ ^ (1 - θ) * ‖z‖ ^ θ :=
        mul_le_mul (Real.rpow_le_rpow hq.le hr (by linarith)) (Real.rpow_le_rpow hη.le hi h0)
          (Real.rpow_nonneg hη.le _) (Real.rpow_nonneg hp.le _)
    _ = ‖z‖ := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]

/-- **[P4.h13.reg.g1.h7]** The bound of the `X` integrand, with `σ = −Re ε`. -/
theorem norm_nestedX_le (s : Bool) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) {η : ℝ} (hη : 0 < η)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖nestedX s Q ε η x‖ ≤ ((Q ^ 2) ^ (-ε.re / 2 - 1) * (Real.pi * (‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ *
      Real.exp (Real.pi * |(-ε).im|))) * η ^ (-ε.re / 2)) * x ^ (-ε.re / 2 - 1) := by
  set θ : ℝ := -ε.re / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hq : 0 < x * Q ^ 2 := mul_pos hx.1 hQ2
  have hsg : ‖sgI s‖ = 1 := by cases s <;> simp [sgI]
  have hnum : ‖1 - (x : ℂ)‖ ≤ 1 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hx.2])]
    linarith [hx.1]
  have hden := rpow_mul_rpow_le_norm s hq hη hθ0.le hθ1.le
  have hpos : 0 < (x * Q ^ 2) ^ (1 - θ) * η ^ θ := by positivity
  have hA : ‖(1 - (x : ℂ)) / (((-(x * Q ^ 2) : ℝ) : ℂ) + sgI s * η)‖ ≤
      x ^ (θ - 1) * (Q ^ 2) ^ (θ - 1) * η ^ (-θ) := by
    rw [norm_div]
    refine (div_le_div₀ zero_le_one hnum hpos hden).trans (le_of_eq ?_)
    rw [Real.mul_rpow hx.1.le hQ2.le, Real.rpow_neg hη.le, show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hx.1.le,
      Real.rpow_neg hQ2.le, one_div, mul_inv, mul_inv]
  have hc : ‖(-(sgI s * η)) ^ (-ε)‖ ≤ Real.exp (Real.pi * |(-ε).im|) * η ^ (θ + θ) := by
    refine (norm_cpow_le_exp _ _).trans (le_of_eq ?_)
    rw [norm_neg, norm_mul, hsg, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos hη, neg_re,
      show -ε.re = θ + θ by rw [hθ]; ring]
  have hB : ‖Real.pi * sgI s * ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε * (-(sgI s * η)) ^ (-ε))‖ ≤
      Real.pi * (‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * (Real.exp (Real.pi * |(-ε).im|) * η ^ (θ + θ))) := by
    rw [norm_mul, norm_mul, hsg, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      norm_mul ((Real.pi : ℂ) ^ (1 - ε) * Gamma ε)]
    gcongr
  unfold nestedX
  rw [norm_mul]
  refine (mul_le_mul hA hB (norm_nonneg _) (by have := hx.1; positivity)).trans (le_of_eq ?_)
  have e : η ^ (-θ) * η ^ (θ + θ) = η ^ θ := by rw [← Real.rpow_add hη]; congr 1; ring
  rw [← e]
  ring

/-- **[P4.h13.reg.g1.h8] The nested kernel vanishes in the limit `η → 0⁺`** for `−1 < Re ε < 0`. -/
theorem tendsto_integral_nestedX (s : Bool) {Q : ℝ} (hQ : 0 < Q) {ε : ℂ} (h0 : ε.re < 0) (h1 : -1 < ε.re) :
    Tendsto (fun η : ℝ => ∫ x in Ioo (0 : ℝ) 1, nestedX s Q ε η x) (𝓝[>] 0) (𝓝 0) := by
  set θ : ℝ := -ε.re / 2 with hθ
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  set A : ℝ := (Q ^ 2) ^ (θ - 1) * (Real.pi * (‖(Real.pi : ℂ) ^ (1 - ε) * Gamma ε‖ * Real.exp (Real.pi * |(-ε).im|)))
    with hA
  have hint : IntegrableOn (fun x : ℝ => x ^ (θ - 1)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
  have hlim : Tendsto (fun η : ℝ => A * η ^ θ * ∫ x in Ioo (0 : ℝ) 1, x ^ (θ - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const (0 : ℝ) θ (Or.inr hθ0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).const_mul A |>.mul_const (∫ x in Ioo (0 : ℝ) 1, x ^ (θ - 1))
    simpa [Real.zero_rpow hθ0.ne'] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx => norm_nestedX_le s hQ h0 h1 hη hx))

/-! ### Terms with the nested kernel -/

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.reg.g1.d4]** A two-loop term with one cut line whose pre-integrand is a constant times a target density
times the nested kernel; the fields are those of `VertexForm` [P4.h13.reg.e14.a.d1]. -/
structure NestedForm (t : Term Γ) (s : Bool) (o u : Fin Γ.g.loops) (hq : Fin Γ.g.nH) (a b : ℤ)
    (Q pp qm : ℝ) (C : ℂ → ℂ) (dens : LC → ℂ) : Prop where
  one : OneCutLoop t o u hq a
  loops : Γ.g.loops = 2
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one u (Pi.single u 1)
  q : t.factorTerm.kin.q = ⟨-pp, qm, 0⟩
  hb : b = 1 ∨ b = -1
  pre : ∀ (ℓ : LoopMomenta Γ) (m ρ η : ℝ) (ε : ℂ), ε ≠ 0 → -(b * (ℓ u).1) / pp ≠ 0 →
    preIntegrandD t ⟨Pi.single u 1, oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * dens ⟨pp, a * (ℓ o).1, (a : ℝ) • (ℓ o).2⟩ *
        nestedM s Q (-(b * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) η (pp * -(b * m))

namespace NestedForm

variable {t : Term Γ} {s : Bool} {o u : Fin Γ.g.loops} {hq : Fin Γ.g.nH} {a b : ℤ} {Q pp qm : ℝ}
  {C : ℂ → ℂ} {dens : LC → ℂ}

/-- **[P4.h13.reg.g1.h9]** The value [GE.E29l] at fixed `l⁺`, `l_T`, for `X ≠ 0, 1`. -/
theorem termEvalDBlobAt_eq (h : NestedForm t s o u hq a b Q pp qm C dens) (hp : 0 < pp) (hqm : 0 < qm)
    (ℓ : LoopMomenta Γ) (ρ : ℝ) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0)
    (h0 : -(b * (ℓ u).1) / pp ≠ 0) (h1 : -(b * (ℓ u).1) / pp ≠ 1) :
    termEvalDBlobAt t true (Pi.single u 1) (-ρ ^ 2) ℓ η ε =
      (vertexFormConst C qm ε * dens ⟨pp, a * (ℓ o).1, (a : ℝ) • (ℓ o).2⟩ * (pp : ℂ)⁻¹) *
          ∫ m : ℝ, nestedM s Q (-(b * (ℓ u).1) / pp) (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) η m := by
  have hpre := fun m => h.pre ℓ m ρ η ε hε h0
  set X : ℝ := -(b * (ℓ u).1) / pp with hX
  have hs : ∀ m : ℝ, pp * -(b * m) = (-(pp * b)) * m := fun m => by ring
  have ha : -(pp * (b : ℝ)) ≠ 0 := by
    rcases h.hb with e | e <;> rw [e] <;> simp [hp.ne']
  have habs : |(-(pp * (b : ℝ)))⁻¹| = pp⁻¹ := by
    rw [abs_inv, abs_neg, abs_mul, abs_of_pos hp]
    rcases h.hb with e | e <;> rw [e] <;> simp
  have hV := integrable_nestedM s Q (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) h0 h1 hη
  have hint : Integrable fun m : ℝ => preIntegrandD t ⟨Pi.single u 1,
      oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) := by
    simp only [hpre, hs]
    exact (hV.comp_mul_left' ha).const_mul _
  have hL : 4 * Γ.g.loops = 8 := by rw [h.loops]
  have hq2 : t.factorTerm.kin.q.minus = qm := congrArg LC.minus h.q
  refine (h.one.termEvalDBlobAt_eq (-ρ ^ 2) η ℓ ε hint).trans ?_
  rw [hq2, ite_eq_left hqm, abs_of_pos hqm]
  have hI : ∫ m : ℝ, preIntegrandD t ⟨Pi.single u 1,
      oneCutMom o u a t.factorTerm.kin.q.plus ℓ m, -ρ ^ 2, true⟩ η (4 - 2 * ε) =
      C ε * dens ⟨pp, a * (ℓ o).1, (a : ℝ) • (ℓ o).2⟩ *
          ((pp : ℂ)⁻¹ * ∫ m : ℝ, nestedM s Q X (‖(ℓ u).2‖ ^ 2 + ρ ^ 2) η m) := by
    simp only [hpre, hs]
    rw [integral_const_mul, Measure.integral_comp_mul_left, habs, real_smul, ofReal_inv]
  refine (congrArg (fun z => _ * (_ * z)) hI).trans ?_
  rw [hL]
  unfold vertexFormConst
  push_cast
  ring

set_option maxHeartbeats 1000000 in
/-- **[P4.h13.reg.g1.h10]** The hard loop's value [GE.E29n]. -/
theorem hardValueOne_eq (h : NestedForm t s o u hq a b Q pp qm C dens) (hp : 0 < pp)
    (hqm : 0 < qm) (z : {k // k ≠ u} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0)
    (hε1 : ‖ε‖ < 1) :
    hardValueOne radialDimReg t u (Pi.single u 1) z η ε =
      vertexFormConst C qm ε *
        dens ⟨pp, a * (z ⟨o, h.one.ne⟩).1, (a : ℝ) • (z ⟨o, h.one.ne⟩).2⟩ *
        ∫ X in Ioo (0 : ℝ) 1, nestedX s Q ε η X := by
  have hwo : ∀ lp v, withHard u z lp v o = z ⟨o, h.one.ne⟩ := fun lp v => by
    simp [withHard, h.one.ne]
  have hwu : ∀ lp v, withHard u z lp v u = (lp, v) := fun lp v => by simp [withHard]
  set dn := dens ⟨pp, a * (z ⟨o, h.one.ne⟩).1, (a : ℝ) • (z ⟨o, h.one.ne⟩).2⟩ with hdens
  set c : ℝ := -(b : ℝ) / pp with hc
  have hc0 : c ≠ 0 := by rw [hc]; rcases h.hb with e | e <;> rw [e] <;> simp [hp.ne']
  have habs : |c⁻¹| = pp := by
    rw [hc, abs_inv, abs_div, abs_neg, abs_of_pos hp]
    rcases h.hb with e | e <;> rw [e] <;> simp
  have hX : ∀ lp : ℝ, -((b : ℝ) * lp) / pp = c * lp := fun lp => by rw [hc]; ring
  unfold hardValueOne
  rw [show pinPlus t u = none from pinPlus_dis _ h.pdf _, h.one.hard]
  dsimp only
  have hae : (fun lp : ℝ => radialDimReg.integral (FR.transverseDim ε) 2 fun v ρ =>
      termEvalDBlobAt t true (Pi.single u 1) (-ρ ^ 2) (withHard u z lp v) η ε) =ᵐ[volume]
      fun lp => (vertexFormConst C qm ε * dn * (pp : ℂ)⁻¹) *
        (Ioo (0 : ℝ) 1).indicator (nestedX s Q ε η) (c * lp) := by
    have hz : ∀ᵐ lp : ℝ, lp ∉ ({0, c⁻¹} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
    filter_upwards [hz] with lp hlp
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hlp
    have h0 : c * lp ≠ 0 := mul_ne_zero hc0 hlp.1
    have h1 : c * lp ≠ 1 := fun e => hlp.2 (eq_inv_of_mul_eq_one_right e)
    rw [← radialDimReg_nestedM _ s Q h0 h1 hε hε1 hη]
    refine congrArg (radialDimReg.integral (FR.transverseDim ε) 2) (funext fun v => funext fun ρ => ?_)
    have := h.termEvalDBlobAt_eq hp hqm (withHard u z lp v) ρ hη hε
      (by rw [hwu, hX]; exact h0) (by rw [hwu, hX]; exact h1)
    rw [this, hwu, hwo, hX]
  rw [integral_congr_ae hae, integral_const_mul,
    Measure.integral_comp_mul_left (fun y => (Ioo (0 : ℝ) 1).indicator (nestedX s Q ε η) y), habs, real_smul,
    integral_indicator measurableSet_Ioo]
  have hpC : (pp : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

/-- **[P4.h13.reg.g1.h11]** The outer integral tends to `0` for `η → 0⁺`, `Re ε < 0`. -/
theorem tendsto_integral_hardValueOne (h : NestedForm t s o u hq a b Q pp qm C dens) (hQ0 : 0 < Q)
    (hp : 0 < pp) (hqm : 0 < qm) {ε : ℂ} (hε : ε.re < 0) (hε1 : ‖ε‖ < 1) :
    Tendsto (fun η : ℝ => ∫ z, hardValueOne radialDimReg t u (Pi.single u 1) z η ε
        ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus t i.1)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : ε ≠ 0 := fun e => by simp [e] at hε
  have hre : -1 < ε.re := (abs_lt.1 ((abs_re_le_norm ε).trans_lt hε1)).1
  have hT := (tendsto_integral_nestedX s hQ0 hε hre).const_mul
    (∫ p : LF.Momentum, vertexFormConst C qm ε * dens ⟨pp, a * p.1, (a : ℝ) • p.2⟩)
  rw [mul_zero] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [← integral_mul_const]
  exact (integral_one_loop t h.pdf h.one.ne h.one.all _
    (fun p => vertexFormConst C qm ε * dens ⟨pp, a * p.1, (a : ℝ) • p.2⟩ * ∫ X in Ioo (0 : ℝ) 1, nestedX s Q ε η X)
    fun z => h.hardValueOne_eq hp hqm z hη h0 hε1).symm

/-- **[P4.h13.reg.g1] The bare value [GE.E30] of a term with the nested kernel is `0`** near `ε = 0`. -/
theorem termEvalDBare_eq_zero (h : NestedForm t s o u hq a b Q pp qm C dens) (hQ0 : 0 < Q) (hp : 0 < pp)
    (hqm : 0 < qm) : termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun _ => 0 := by
  have hl : DR.limCont (fun (η : ℝ) (ε : ℂ) => ∫ z, hardValueOne radialDimReg t u (Pi.single u 1) z η ε
      ∂pinMeasure (fun i : {i // i ≠ u} => pinPlus t i.1)) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    refine DR.limCont_eventuallyEq (MeromorphicAt.const _ _) ?_
    have hb : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
    filter_upwards [hb, self_mem_nhdsWithin] with z hz hre
    exact h.tendsto_integral_hardValueOne hQ0 hp hqm hre (mem_ball_zero_iff.1 hz)
  filter_upwards [hl] with ε hε
  unfold termEvalDBare
  rw [h.pct, h.ons, h.shape]
  simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false]
  exact (congrArg _ hε).trans (mul_zero _)

end NestedForm

/-- **[P4.h13.reg.g1.h12]** The nested form of a term of a labelling, from that of its pull-back. -/
theorem NestedForm.of_unrelabel {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    {t : Term (Γ.relabel σV σH)} {s : Bool} {o u : Fin Γ.g.loops}
    {hq : Fin Γ.g.nH} {a b : ℤ} {Q pp qm : ℝ} {C : ℂ → ℂ} {dens : LC → ℂ}
    (h : NestedForm t.unrelabel s o u hq a b Q pp qm C dens) (hct : t.pdfCt = none)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      preIntegrandD t ⟨Pi.single u 1, L, lsq, true⟩ η d =
        preIntegrandD t.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) :
    NestedForm (Γ := Γ.relabel σV σH) t s o u (σH hq) a b Q pp qm C dens where
  one := h.one.of_unrelabel
  loops := h.loops
  pdf := h.pdf
  pct := hct
  ons := (onShellInsertion_unrelabel_term t).trans h.ons
  shape := (hardShape_unrelabel t.route).trans h.shape
  q := h.q
  hb := h.hb
  pre := fun ℓ m ρ η ε hε h0 => (hpre _ _ _ _).trans (h.pre ℓ m ρ η ε hε h0)

end DISFact.HardKernelReal
