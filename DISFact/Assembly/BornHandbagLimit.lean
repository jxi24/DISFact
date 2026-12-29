import DISFact.Assembly.BornHandbagLimitCore

/-!
# [H.B1.h1], [H.B1.h18]–[H.B1.h29] The `Q → ∞` limit of the bare Born handbags, from H3 only

Step 1 of the plan for [H.B1] (B130). H3 gives the input [H.B1.h5] of the abstract limit [H.B1.h17]; the Born functional
tends to `2x e² v̸`, and the limit is the value [R.15a.3.p2.v129e] of the region term at `i = F2`.
-/

namespace DISFact.CtGraphs

open DISFact.GE MeasureTheory Filter Topology

variable {nf : ℕ} {ι : Type*} [Fintype ι]

section H3

/-- **[H.B1.h18]** Two-leg target amplitude as a function of the common leg momentum. -/
noncomputable def legAmp (T : TargetSubgraph nf) (l r : FieldKind nf)
    (spins : ι → ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
    (colors : ι → ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx)
    (x : ι) (y : ℝ × ℝ × TPlane) : ℂ :=
  T.amp [(l, true), (r, false)] ![⟨y.1, y.2.1, y.2.2⟩, ⟨y.1, y.2.1, y.2.2⟩] (spins x) (colors x)

/-- **[H.B1.h19]** Decay in `k⁻` and `k_T` from decay in `k²` and `k_T`, for `k⁺ ≥ A₀ > 0`. -/
theorem weights_le_of_decay {A₀ M t m w : ℝ} (hA₀ : 0 < A₀) (hM : 0 < M) (ht : A₀ ≤ t) :
    1 + |m| ≤ (1 + M ^ 2 / (2 * A₀)) * (1 + (|2 * t * m - w ^ 2| + w ^ 2) / M ^ 2) ∧
      (1 + w) ^ 2 ≤ 2 * (1 + M ^ 2) * (1 + (|2 * t * m - w ^ 2| + w ^ 2) / M ^ 2) := by
  set X := |2 * t * m - w ^ 2| + w ^ 2 with hX
  have h1 : 2 * A₀ * |m| ≤ X := by
    have h2 : |2 * t * m| ≤ X := by
      have := abs_add_le (2 * t * m - w ^ 2) (w ^ 2)
      rwa [sub_add_cancel, abs_of_nonneg (sq_nonneg w)] at this
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * t)] at h2
    nlinarith [abs_nonneg m]
  have h3 : w ^ 2 ≤ X := le_add_of_nonneg_left (abs_nonneg _)
  have hX0 : 0 ≤ X := (sq_nonneg w).trans h3
  constructor
  · have h4 : |m| ≤ X / (2 * A₀) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e : (1 + M ^ 2 / (2 * A₀)) * (1 + X / M ^ 2) = 1 + X / (2 * A₀) + (X / M ^ 2 + M ^ 2 / (2 * A₀)) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ X / M ^ 2 + M ^ 2 / (2 * A₀) := by positivity
    linarith
  · have e : 2 * (1 + M ^ 2) * (1 + X / M ^ 2) = 2 + 2 * X + 2 * (M ^ 2 + X / M ^ 2) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ M ^ 2 + X / M ^ 2 := by positivity
    nlinarith [sq_nonneg (w - 1)]

/-- **[H.B1.h20]** [H3] gives [H.B1.h5] for a two-leg amplitude: `leg_support`, `holder` at an interior margin, and
`decay` at power `3/2` per leg, up to `k⁺ = P⁺`. -/
theorem bornAmp_of_H3 {T : TargetSubgraph nf} (hT : T.CollinearScaling) (l r : FieldKind nf)
    (spins : ι → ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.spinIdx)
    (colors : ι → ∀ j : Fin 2, (([(l, true), (r, false)] : List (FieldKind nf × Bool)).get j).1.colorIdx) :
    BornAmp T.Pplus (legAmp T l r spins colors) := by
  have hks : ∀ (m : LC) (j : Fin 2), (![m, m] : Fin 2 → LC) j = m := by
    intro m j
    fin_cases j <;> rfl
  have hP := T.Pplus_pos
  let legs : List (FieldKind nf × Bool) := [(l, true), (r, false)]
  refine ⟨fun x y hne => ?_, fun x y0 hpos hlt => ?_, fun A₀ hA₀ => ?_⟩
  · simpa only [hks] using hT.leg_support _ _ _ _ hne ⟨0, Nat.zero_lt_succ _⟩
  · set t0 := y0.1 / T.Pplus with ht0def
    have ht0 : 0 < t0 ∧ t0 < 1 := ⟨div_pos hpos hP, (div_lt_one hP).2 hlt⟩
    set δ := min t0 (1 - t0) / 2 with hδdef
    have hδ : 0 < δ := half_pos (lt_min ht0.1 (by linarith))
    have hδ1 : δ < t0 := by
      have := min_le_left t0 (1 - t0); rw [hδdef]; linarith
    have hδ2 : t0 < 1 - δ := by
      have := min_le_right t0 (1 - t0); rw [hδdef]; linarith
    have hct : ContinuousAt (fun y : ℝ × ℝ × TPlane => y.1 / T.Pplus) y0 := continuousAt_fst.div_const _
    refine continuousAt_amp_of_holder hT legs (spins x) (colors x)
      (fun y : ℝ × ℝ × TPlane => ![⟨y.1, y.2.1, y.2.2⟩, ⟨y.1, y.2.1, y.2.2⟩]) y0 ?_ hδ ?_
    · have hd : Continuous (fun y : ℝ × ℝ × TPlane => T.collinearDist (legs := legs)
          ![⟨y.1, y.2.1, y.2.2⟩, ⟨y.1, y.2.1, y.2.2⟩] ![⟨y0.1, y0.2.1, y0.2.2⟩, ⟨y0.1, y0.2.1, y0.2.2⟩]) := by
        simp only [TargetSubgraph.collinearDist, hks, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          List.length_cons, List.length_nil]
        fun_prop
      have h0 : T.collinearDist (legs := legs) ![⟨y0.1, y0.2.1, y0.2.2⟩, ⟨y0.1, y0.2.1, y0.2.2⟩]
          ![⟨y0.1, y0.2.1, y0.2.2⟩, ⟨y0.1, y0.2.1, y0.2.2⟩] = 0 := by
        simp [TargetSubgraph.collinearDist]
      have := hd.tendsto y0
      rwa [h0] at this
    · filter_upwards [hct.eventually_lt continuousAt_const hδ2, continuousAt_const.eventually_lt hct hδ1,
        continuousAt_const.eventually_lt continuousAt_fst hpos] with y h1 h2 h3
      exact interiorConserving_two_leg_handbag T l r _ h2.le h1.le h3
  · obtain ⟨η, N₀, -, h1, hN₀, hdec⟩ := hT.decayMargin.uniform
    choose C hC0 hC using fun x : ι => hdec legs (spins x) (colors x) (3 / 2) hN₀.le
    have hM := T.m_pos
    set κ := (A₀ / T.Pplus) ^ (1 - η) with hκ
    have hκ0 : 0 < κ := Real.rpow_pos_of_pos (div_pos hA₀ hP) _
    set c1 := 1 + T.m ^ 2 / (2 * A₀) with hc1
    set c2 := 2 * (1 + T.m ^ 2) with hc2
    have hc10 : 0 < c1 := by positivity
    have hc20 : 0 < c2 := by positivity
    refine ⟨(∑ x, |C x|) * ((κ ^ 2)⁻¹ * (c1 ^ (5 / 4 : ℝ) * c2 ^ (7 / 4 : ℝ))), by positivity, fun x y hy => ?_⟩
    have h := hC x ![⟨y.1, y.2.1, y.2.2⟩, ⟨y.1, y.2.1, y.2.2⟩]
    simp only [TargetSubgraph.decayWeight, hks, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, List.length_cons, List.length_nil, legs] at h
    obtain ⟨w1, w2⟩ := weights_le_of_decay (m := y.2.1) (w := ‖y.2.2‖) hA₀ hM hy
    have ed : LC.dot ⟨y.1, y.2.1, y.2.2⟩ ⟨y.1, y.2.1, y.2.2⟩ = 2 * y.1 * y.2.1 - ‖y.2.2‖ ^ 2 := by
      rw [LC.dot, real_inner_self_eq_norm_sq]; ring
    simp only [ed] at h
    set b := 1 + (|2 * y.1 * y.2.1 - ‖y.2.2‖ ^ 2| + ‖y.2.2‖ ^ 2) / T.m ^ 2 with hb
    have hb0 : 0 < b := by positivity
    have hκ1 : κ ≤ |y.1 / T.Pplus| ^ (1 - η) := by
      refine Real.rpow_le_rpow (div_pos hA₀ hP).le ?_ (by linarith)
      exact (div_le_div_of_nonneg_right hy hP.le).trans (le_abs_self _)
    have eb : (b ^ (-(3 / 2 : ℝ))) ^ (0 + 1 + 1) = b ^ (-(5 / 4) : ℝ) * b ^ (-(7 / 4) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
      norm_num
    rw [eb] at h
    have hCx : C x ≤ ∑ x, |C x| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |C x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x))
    have hS0 : 0 ≤ ∑ x, |C x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : κ ^ 2 * ‖legAmp T l r spins colors x y‖ ≤ (∑ x, |C x|) * (b ^ (-(5 / 4) : ℝ) * b ^ (-(7 / 4) : ℝ)) :=
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0.le hκ1 2) (norm_nonneg _)).trans h).trans
        (mul_le_mul_of_nonneg_right hCx (by positivity))
    have h3 : b ^ (-(5 / 4) : ℝ) ≤ c1 ^ (5 / 4 : ℝ) * (1 + |y.2.1|) ^ (-(5 / 4) : ℝ) := by
      have a := Real.rpow_le_rpow_of_nonpos (by positivity) w1 (by norm_num : (-(5 / 4) : ℝ) ≤ 0)
      rw [Real.mul_rpow hc10.le hb0.le, Real.rpow_neg hc10.le, inv_mul_le_iff₀ (by positivity)] at a
      exact a
    have h5 : b ^ (-(7 / 4) : ℝ) ≤ c2 ^ (7 / 4 : ℝ) * (1 + ‖y.2.2‖) ^ (-(7 / 2) : ℝ) := by
      have a := Real.rpow_le_rpow_of_nonpos (by positivity) w2 (by norm_num : (-(7 / 4) : ℝ) ≤ 0)
      rw [Real.mul_rpow hc20.le hb0.le, Real.rpow_neg hc20.le, inv_mul_le_iff₀ (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at a
      exact a.trans_eq (by norm_num)
    have h4 : b ^ (-(5 / 4) : ℝ) * b ^ (-(7 / 4) : ℝ) ≤ (c1 ^ (5 / 4 : ℝ) * c2 ^ (7 / 4 : ℝ)) * ((1 + |y.2.1|) ^ (-(5 / 4) : ℝ) * (1 + ‖y.2.2‖) ^ (-(7 / 2) : ℝ)) :=
      (mul_le_mul h3 h5 (by positivity) (by positivity)).trans_eq (by ring)
    calc ‖legAmp T l r spins colors x y‖ = (κ ^ 2)⁻¹ * (κ ^ 2 * ‖legAmp T l r spins colors x y‖) := by
          field_simp
      _ ≤ (κ ^ 2)⁻¹ * ((∑ x, |C x|) * ((c1 ^ (5 / 4 : ℝ) * c2 ^ (7 / 4 : ℝ)) * ((1 + |y.2.1|) ^ (-(5 / 4) : ℝ) * (1 + ‖y.2.2‖) ^ (-(7 / 2) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 hS0)) (by positivity)
      _ = _ := by ring

end H3

section Final

/-- **[H.B1.h21]** Matrix entry of `v̸` as a functional of `v`. -/
noncomputable def slashEntry (i j : Fin 4) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℂ ℂ i j) ∘ₗ DiracModel4.γ)

/-- **[H.B1.h22]** Matrix entry of `P̸ v̸ P̸` as a functional of `v`. -/
noncomputable def momEntry (P : Fin 4 → ℂ) (i j : Fin 4) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℂ ℂ i j) ∘ₗ
    (LinearMap.mulRight ℂ (DiracModel4.γ P) ∘ₗ LinearMap.mulLeft ℂ (DiracModel4.γ P) ∘ₗ DiracModel4.γ))

variable {th : QCDTheory} (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) {x : ℝ} (μr : ℝ)

/-- **[H.B1.h23]** The `F2` Born functional at `Q`: `e² r v̸ + e² β P̸ v̸ P̸`, `r` the projector ratio, `β` the momentum part. -/
noncomputable def bornFunctional (x Q : ℝ) (d : ℂ) (i j : Fin 4) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
  ((th.charge f : ℂ) ^ 2 * f2Ratio (disKin th ct T .F2 x Q μr)) • slashEntry i j +
    ((th.charge f : ℂ) ^ 2 * (photonSplit d T.P (disKin th ct T .F2 x Q μr).q Q .F2).2) • momEntry (cvec T.P) i j

/-- **[H.B1.h24]** [H.B1.h23] is the entry of the Born matrix. -/
theorem handbagMat_entry_F2 (Q : ℝ) {d : ℂ} (hd : d ≠ 2) (i j : Fin 4) (v : LC) :
    (((th.charge f : ℂ) ^ 2) • handbagMat (disKin th ct T .F2 x Q μr) d v) i j =
      bornFunctional ct T f μr x Q d i j (cvec v) := by
  have hP : (disKin th ct T .F2 x Q μr).projectorP = T.P := rfl
  have hd' : d - 2 ≠ 0 := sub_ne_zero.mpr hd
  have h1 : -(photonSplit d T.P (disKin th ct T .F2 x Q μr).q Q .F2).1 * (2 - d) =
      f2Ratio (disKin th ct T .F2 x Q μr) := by
    rw [f2Ratio, hP, show (disKin th ct T .F2 x Q μr).Q = Q from rfl]
    simp only [photonSplit]
    rw [div_mul_eq_div_div_swap]
    field_simp
    ring
  rw [bornFunctional, ← h1]
  simp only [handbagMat, photonChainMat, hP, show (disKin th ct T .F2 x Q μr).Q = Q from rfl,
    show (disKin th ct T .F2 x Q μr).i = .F2 from rfl, slashEntry, momEntry, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Matrix.entryLinearMap_apply]
  ring

/-- **[H.B1.h25]** The projector ratio tends to `2x`. -/
theorem tendsto_f2Ratio_disKin (hx : 0 < x) :
    Tendsto (fun Q => f2Ratio (disKin th ct T .F2 x Q μr)) atTop (𝓝 (2 * x : ℂ)) := by
  have h2 : Tendsto (fun Q : ℝ => (Q ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h3 : Tendsto (fun Q : ℝ => (1 + 4 * x ^ 2 * T.m ^ 2 / Q ^ 2) / (2 * x)) atTop (𝓝 (1 / (2 * x))) := by
    have := ((h2.const_mul (4 * x ^ 2 * T.m ^ 2)).const_add 1).div_const (2 * x)
    simpa [div_eq_mul_inv] using this
  have h4 := ((Complex.continuous_ofReal.tendsto _).comp h3).inv₀
    (by exact_mod_cast (by positivity : (1 / (2 * x) : ℝ) ≠ 0))
  have e : ((1 / (2 * x) : ℝ) : ℂ)⁻¹ = 2 * x := by push_cast; simp
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Q hQ
  simp only [Function.comp_apply]
  rw [← inv_f2Ratio_disKin ct T .F2 hx hQ.ne' μr, inv_inv]

/-- **[H.B1.h26]** The momentum part of the projector tends to `0`. -/
theorem tendsto_photonSplit_snd (hx : 0 < x) (d : ℂ) :
    Tendsto (fun Q => (photonSplit d T.P (disKin th ct T .F2 x Q μr).q Q .F2).2) atTop (𝓝 0) := by
  have h2 : Tendsto (fun Q : ℝ => (((Q ^ 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero))
    rw [Complex.ofReal_zero] at this
    exact this
  have h3 := (((tendsto_f2Ratio_disKin ct T μr hx).pow 2).mul_const ((d - 1) / (d - 2) * (2 * x))).mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with Q hQ
  have h1 : LC.dot T.P (disKin th ct T .F2 x Q μr).q = Q ^ 2 / (2 * x) := dot_P_photonMom T hx hQ.ne'
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [f2Ratio, show (disKin th ct T .F2 x Q μr).projectorP = T.P from rfl,
    show (disKin th ct T .F2 x Q μr).Q = Q from rfl]
  simp only [photonSplit, h1]
  generalize (LC.dot T.P T.P : ℂ) + ((Q ^ 2 / (2 * x) : ℝ) : ℂ) ^ 2 / (Q : ℂ) ^ 2 = S
  push_cast
  rw [div_pow, div_mul_eq_div_div]
  field_simp

/-- **[H.B1.h27]** Limit of the Born functional: `2x e² v̸`. -/
theorem tendsto_bornFunctional (hx : 0 < x) (d : ℂ) (i j : Fin 4) :
    Tendsto (fun Q => bornFunctional ct T f μr x Q d i j) atTop
      (𝓝 (((th.charge f : ℂ) ^ 2 * (2 * x)) • slashEntry i j)) := by
  have h := (((tendsto_f2Ratio_disKin ct T μr hx).const_mul ((th.charge f : ℂ) ^ 2)).smul_const (slashEntry i j)).add
    (((tendsto_photonSplit_snd ct T μr hx d).const_mul ((th.charge f : ℂ) ^ 2)).smul_const (momEntry (cvec T.P) i j))
  rw [mul_zero, zero_smul ℂ (momEntry (cvec T.P) i j), add_zero] at h
  exact h

/-- **[H.B1.h28]** The Nachtmann variable tends to `x`. -/
theorem tendsto_xNachtmann (m x : ℝ) : Tendsto (fun Q => xNachtmann m x Q) atTop (𝓝 x) := by
  have h2 : Tendsto (fun Q : ℝ => (Q ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have h3 : Tendsto (fun Q : ℝ => 1 + 4 * x ^ 2 * m ^ 2 / Q ^ 2) atTop (𝓝 1) := by
    have := (h2.const_mul (4 * x ^ 2 * m ^ 2)).const_add 1
    simpa [div_eq_mul_inv] using this
  have h4 := ((Real.continuous_sqrt.tendsto 1).comp h3).const_add 1
  have h5 := (tendsto_const_nhds (x := 2 * x) (f := atTop (α := ℝ))).div h4 (by rw [Real.sqrt_one]; norm_num)
  rw [Real.sqrt_one, show 2 * x / (1 + 1) = x by ring] at h5
  exact h5

/-- **[H.B1.h29]** Limit of the bare handbag integral for either leg order, `idx` the Dirac labels of the Born matrix. -/
theorem tendsto_integral_legs (hT : T.CollinearScaling) (hx₀ : 0 < x) (hx₁ : x < 1) {d : ℂ} (hd : d ≠ 2)
    (l r : FieldKind th.nf)
    (spins : (Fin 3 × Fin 4 × Fin 4) → ∀ j : Fin 2,
      (([(l, true), (r, false)] : List (FieldKind th.nf × Bool)).get j).1.spinIdx)
    (colors : (Fin 3 × Fin 4 × Fin 4) → ∀ j : Fin 2,
      (([(l, true), (r, false)] : List (FieldKind th.nf × Bool)).get j).1.colorIdx)
    (idx : (Fin 3 × Fin 4 × Fin 4) → Fin 4 × Fin 4) (dens : LC → ℂ)
    (hdens : ∀ t m v, dens ⟨t, m, v⟩ = ∑ y, ((1 / 2 : ℂ) • gammaPlus) (idx y).1 (idx y).2 *
      T.amp [(l, true), (r, false)] ![⟨t, m, v⟩, ⟨t, m, v⟩] (spins y) (colors y)) :
    Tendsto (fun Q => ∫ p : LF.Momentum, (LF.cutFactor p.1 : ℂ) * ∑ y,
        T.amp [(l, true), (r, false)] ![legMom (disKin th ct T .F2 x Q μr).q p, legMom (disKin th ct T .F2 x Q μr).q p]
          (spins y) (colors y) *
          (((th.charge f : ℂ) ^ 2) • handbagMat (disKin th ct T .F2 x Q μr) d (LF.onShell p)) (idx y).1 (idx y).2) atTop
      (𝓝 ((4 * Real.pi * x * (th.charge f : ℂ) ^ 2) * ∫ kT : TPlane, ∫ m : ℝ, dens ⟨x * T.Pplus, m, kT⟩)) := by
  have hP := T.Pplus_pos
  set A : ℝ → ℝ := fun Q => xNachtmann T.m x Q * T.Pplus with hAdef
  set s : ℝ → ℝ := fun Q => Q ^ 2 / (2 * xNachtmann T.m x Q * T.Pplus) with hsdef
  set φ : ℝ → (Fin 3 × Fin 4 × Fin 4) → (Fin 4 → ℂ) →L[ℂ] ℂ :=
    fun Q y => bornFunctional ct T f μr x Q d (idx y).1 (idx y).2 with hφdef
  set φ₀ : (Fin 3 × Fin 4 × Fin 4) → (Fin 4 → ℂ) →L[ℂ] ℂ :=
    fun y => ((th.charge f : ℂ) ^ 2 * (2 * x)) • slashEntry (idx y).1 (idx y).2 with hφ₀def
  have hA : Tendsto A atTop (𝓝 (x * T.Pplus)) := (tendsto_xNachtmann T.m x).mul_const _
  have hs : Tendsto s atTop atTop := by
    have h1 : Tendsto (fun Q => (2 * xNachtmann T.m x Q * T.Pplus)⁻¹) atTop (𝓝 (2 * x * T.Pplus)⁻¹) :=
      (((tendsto_xNachtmann T.m x).const_mul 2).mul_const _).inv₀ (by positivity)
    exact (tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_mul_pos (by positivity) h1
  have hleg : ∀ Q p, legMom (disKin th ct T .F2 x Q μr).q p =
      ⟨p.1 + A Q, LF.onShellMinus p.1 p.2 - s Q, p.2⟩ := fun Q p => by
    obtain ⟨h1, h2, h3⟩ := legMom_comps (disKin th ct T .F2 x Q μr).q rfl p
    have e1 : p.1 - (disKin th ct T .F2 x Q μr).q.plus = p.1 + A Q := sub_neg_eq_add _ _
    rw [e1] at h1
    calc legMom (disKin th ct T .F2 x Q μr).q p = ⟨(legMom (disKin th ct T .F2 x Q μr).q p).plus,
          (legMom (disKin th ct T .F2 x Q μr).q p).minus, (legMom (disKin th ct T .F2 x Q μr).q p).perp⟩ := rfl
      _ = _ := by rw [h1, h2, h3]; rfl
  have hfun : ∀ Q, (fun p : LF.Momentum => (LF.cutFactor p.1 : ℂ) * ∑ y,
        T.amp [(l, true), (r, false)] ![legMom (disKin th ct T .F2 x Q μr).q p, legMom (disKin th ct T .F2 x Q μr).q p]
          (spins y) (colors y) *
          (((th.charge f : ℂ) ^ 2) • handbagMat (disKin th ct T .F2 x Q μr) d (LF.onShell p)) (idx y).1 (idx y).2) =
      bornCutFun (legAmp T l r spins colors) (φ Q) (A Q) (s Q) := fun Q => by
    funext p
    simp only [bornCutFun, legAmp, hφdef, handbagMat_entry_F2 ct T f μr Q hd, hleg]
  have hint : ∀ Q, Integrable (bornCutFun (legAmp T l r spins colors) (φ Q) (A Q) (s Q)) := fun Q => by
    have h := integrable_target_handbag_cut (disKin th ct T .F2 x Q μr) hT l r spins colors (φ Q)
      (disKin_q_plus_neg ct T .F2 Q μr hx₀) rfl
    rw [← hfun Q]
    simp only [handbagMat_entry_F2 ct T f μr Q hd]
    exact h
  obtain ⟨hi, ht⟩ := tendsto_integral_bornCutFun (bornAmp_of_H3 hT l r spins colors) hP (φ := φ) (φ₀ := φ₀) hA
    (mul_pos hx₀ hP) (mul_lt_of_lt_one_left hP hx₁) hs
    (fun y => tendsto_bornFunctional ct T f μr hx₀ d _ _) (Eventually.of_forall hint)
  simp only [hfun]
  have hL : bornLim (legAmp T l r spins colors) φ₀ (x * T.Pplus) = fun z =>
      (4 * Real.pi * x * (th.charge f : ℂ) ^ 2) * dens ⟨x * T.Pplus, z.1, z.2⟩ := by
    funext z
    rw [bornLim, hdens, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : φ₀ y (cvec ⟨0, 1, 0⟩) = (th.charge f : ℂ) ^ 2 * (2 * x) * gammaPlus (idx y).1 (idx y).2 := by
      rw [← gamma_cvec_n_eq_gammaPlus]
      rfl
    rw [e, legAmp, Matrix.smul_apply, smul_eq_mul]
    ring
  have hv : ∫ z, bornLim (legAmp T l r spins colors) φ₀ (x * T.Pplus) z =
      (4 * Real.pi * x * (th.charge f : ℂ) ^ 2) * ∫ kT : TPlane, ∫ m : ℝ, dens ⟨x * T.Pplus, m, kT⟩ := by
    rw [Measure.volume_eq_prod] at hi ⊢
    rw [integral_prod_symm _ hi, hL]
    simp only [integral_const_mul]
  rw [hv] at ht
  exact ht

/-- **[H.B1.h1] The `Q → ∞` limit of the bare Born handbags** from H3 only: the value [R.15a.3.p2.v129e] of the region
term at `i = F2`. -/
theorem tendsto_bornSum_F2 (D : DimReg) (hT : T.CollinearScaling) (hx₀ : 0 < x) (hx₁ : x < 1) {ε : ℂ} (hε : ε ≠ 1) :
    Tendsto (fun Q => bornSum D ct T f .F2 x Q μr ε) atTop (𝓝 ((2 * x : ℂ) * bornTreeT T f x)) := by
  have hd : (4 - 2 * ε : ℂ) ≠ 2 := fun h => hε (by linear_combination (-1 / 2 : ℂ) * h)
  have hq := tendsto_integral_legs ct T f μr hT hx₀ hx₁ hd (.quark f) (.antiquark f)
    (fun x => Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (fun x => Fin.cons x.1 (Fin.cons x.1 finZeroElim))
    (fun y => (y.2.2, y.2.1)) (T.treeQuarkDensity f)
    (fun t m v => treeQuarkDensity_eq_sum_handbagAmp (disKin th ct T .F2 x 1 μr) f t m v)
  have ha := tendsto_integral_legs ct T f μr hT hx₀ hx₁ hd (.antiquark f) (.quark f)
    (fun x => Fin.cons x.2.1 (Fin.cons x.2.2 finZeroElim)) (fun x => Fin.cons x.1 (Fin.cons x.1 finZeroElim))
    (fun y => (y.2.1, y.2.2)) (T.treeAntiquarkDensity f)
    (fun t m v => treeAntiquarkDensity_eq_sum_antiHandbagAmp (disKin th ct T .F2 x 1 μr) f t m v)
  have h := (hq.const_mul handbagConst).add (ha.const_mul handbagConst)
  have e : handbagConst * ((4 * Real.pi * x * (th.charge f : ℂ) ^ 2) *
        ∫ kT : TPlane, ∫ m : ℝ, T.treeQuarkDensity f ⟨x * T.Pplus, m, kT⟩) +
      handbagConst * ((4 * Real.pi * x * (th.charge f : ℂ) ^ 2) *
        ∫ kT : TPlane, ∫ m : ℝ, T.treeAntiquarkDensity f ⟨x * T.Pplus, m, kT⟩) = (2 * x : ℂ) * bornTreeT T f x := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [bornTreeT, handbagConst]
    field_simp
  rw [e] at h
  refine h.congr fun Q => ?_
  rw [bornSum, (evalD_handbag_eq D ct T f .F2 x Q μr ε).1, (evalD_antiHandbagB_eq D ct T f .F2 x Q μr ε).1]
  rfl

end Final

end DISFact.CtGraphs
